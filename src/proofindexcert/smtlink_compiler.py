"""Law PI2 & PI4: Smtlink-3 Rewrite-Driven Typed SMT-LIB Compiler & Anti-Vacuity Runner.

Lowers typed source obligations (``Nat``, ``Int``, ``UInt32``, ``Bool``) into SMT-LIB2
and Z3 ASTs while explicitly collecting and enforcing domain/truncation/wraparound/div0
guards (``PI2``) and mandatory ``SAT(H)`` hypothesis inhabitation checks (``PI4``).
Fails closed on ``z3.unknown`` or solver timeout.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from typing import Any, Literal

import z3

from proofindexcert.ir import (
    SchemaValidationError,
    SmtGuardViolationError,
    SolverUnknownError,
    VacuousProofError,
)

SmtSortName = Literal["Nat", "Int", "UInt32", "Bool"]
UINT32_MOD = 1 << 32


@dataclass(frozen=True, slots=True)
class SmtTerm:
    """Typed source-level arithmetic/propositional expression for Smtlink-3 lowering."""

    op: str
    sort: SmtSortName = "Nat"
    name: str = ""
    val: int | bool = 0
    a: SmtTerm | None = None
    b: SmtTerm | None = None

    @classmethod
    def var(cls, name: str, sort: SmtSortName) -> SmtTerm:
        return cls("var", sort=sort, name=name)

    @classmethod
    def const(cls, val: int | bool, sort: SmtSortName) -> SmtTerm:
        return cls("const", sort=sort, val=val)

    @classmethod
    def add(cls, a: SmtTerm, b: SmtTerm) -> SmtTerm:
        return cls("add", sort=a.sort, a=a, b=b)

    @classmethod
    def sub(cls, a: SmtTerm, b: SmtTerm) -> SmtTerm:
        return cls("sub", sort=a.sort, a=a, b=b)

    @classmethod
    def mul(cls, a: SmtTerm, b: SmtTerm) -> SmtTerm:
        return cls("mul", sort=a.sort, a=a, b=b)

    @classmethod
    def div(cls, a: SmtTerm, b: SmtTerm) -> SmtTerm:
        return cls("div", sort=a.sort, a=a, b=b)

    @classmethod
    def eq(cls, a: SmtTerm, b: SmtTerm) -> SmtTerm:
        return cls("eq", sort="Bool", a=a, b=b)

    @classmethod
    def le(cls, a: SmtTerm, b: SmtTerm) -> SmtTerm:
        return cls("le", sort="Bool", a=a, b=b)

    @classmethod
    def lt(cls, a: SmtTerm, b: SmtTerm) -> SmtTerm:
        return cls("lt", sort="Bool", a=a, b=b)

    @classmethod
    def ge(cls, a: SmtTerm, b: SmtTerm) -> SmtTerm:
        return cls("ge", sort="Bool", a=a, b=b)

    @classmethod
    def gt(cls, a: SmtTerm, b: SmtTerm) -> SmtTerm:
        return cls("gt", sort="Bool", a=a, b=b)

    @classmethod
    def ne(cls, a: SmtTerm, b: SmtTerm) -> SmtTerm:
        return cls("ne", sort="Bool", a=a, b=b)

    @classmethod
    def land(cls, a: SmtTerm, b: SmtTerm) -> SmtTerm:
        return cls("and", sort="Bool", a=a, b=b)

    @classmethod
    def lor(cls, a: SmtTerm, b: SmtTerm) -> SmtTerm:
        return cls("or", sort="Bool", a=a, b=b)

    @classmethod
    def lnot(cls, a: SmtTerm) -> SmtTerm:
        return cls("not", sort="Bool", a=a)

    @classmethod
    def to_int(cls, a: SmtTerm) -> SmtTerm:
        """Exact embedding ``Nat``/``UInt32`` -> unbounded ``Int`` (like Lean ``.toNat``)."""
        return cls("to_int", sort="Int", a=a)


@dataclass(frozen=True, slots=True)
class RewriteGuard:
    """Single Smtlink-3 domain/truncation/wraparound/div0 guard emitted during lowering."""

    rule_id: str
    description: str
    smtlib: str


@dataclass(frozen=True, slots=True)
class SmtCompileResult:
    """Certified Smtlink-3 compilation & Z3 anti-vacuity proof receipt."""

    smtlib2: str
    logic: str
    guards: tuple[RewriteGuard, ...]
    anti_vacuity_sat: bool
    anti_vacuity_witness: dict[str, str]
    goal_valid: bool
    guards_discharged: bool
    counterexample: dict[str, str] | None
    status: Literal["CERTIFIED_VALID", "REFUTED_WITH_COUNTEREXAMPLE"]


def _strict_check(solver: z3.Solver) -> Any:
    res = solver.check()
    if res == z3.unknown:
        reason = solver.reason_unknown()
        raise SolverUnknownError(f"Fail-closed: Z3 returned unknown ({reason})")
    return res


def _model_to_dict(model: Any) -> dict[str, str]:
    out: dict[str, str] = {}
    for decl in sorted(model.decls(), key=lambda d: d.name()):
        out[decl.name()] = str(model.eval(decl(), model_completion=True))
    return out


class SmtlinkCompiler:
    """Rewrite-driven typed Smtlink-3 compiler with explicit guard collection & PI4 gate."""

    def __init__(self, *, timeout_ms: int = 5000) -> None:
        self.timeout_ms = timeout_ms

    def compile_and_certify(
        self,
        *,
        variables: dict[str, SmtSortName],
        hypotheses: Sequence[SmtTerm],
        goal: SmtTerm,
        enforce_guards: bool = True,
        require_anti_vacuity: bool = True,
    ) -> SmtCompileResult:
        """Lower source obligation to SMT-LIB2, check domain guards (PI2), check SAT(H) (PI4),
        and verify UNSAT(H & ~goal) fail-closed.
        """
        z3_vars: dict[str, Any] = {}
        type_hyps: list[Any] = []
        type_smtlib: list[str] = []

        for vname, vsort in sorted(variables.items()):
            if vsort == "Bool":
                z3_vars[vname] = z3.Bool(vname)
            elif vsort == "Int":
                z3_vars[vname] = z3.Int(vname)
            elif vsort == "Nat":
                v = z3.Int(vname)
                z3_vars[vname] = v
                type_hyps.append(v >= 0)
                type_smtlib.append(f"(>= {vname} 0)")
            elif vsort == "UInt32":
                v = z3.Int(vname)
                z3_vars[vname] = v
                type_hyps.append(z3.And(v >= 0, v < UINT32_MOD))
                type_smtlib.append(f"(and (>= {vname} 0) (< {vname} {UINT32_MOD}))")
            else:
                raise SchemaValidationError(f"Unsupported Smtlink sort: {vsort!r}")

        collected_guards: list[tuple[RewriteGuard, Any]] = []
        uses_nonlinear = False

        def lower_exact_source(t: SmtTerm) -> Any:
            """Exact source semantics (saturating Nat sub, mod-2^32 UInt32 add, div0=0)."""
            nonlocal uses_nonlinear
            op = t.op
            if op == "var":
                if t.name not in z3_vars:
                    raise SchemaValidationError(f"Undeclared variable {t.name!r}")
                return z3_vars[t.name]
            if op == "const":
                if t.sort == "Bool":
                    return z3.BoolVal(bool(t.val))
                return z3.IntVal(int(t.val))
            assert t.a is not None
            if op == "not":
                return z3.Not(lower_exact_source(t.a))
            if op == "to_int":
                return lower_exact_source(t.a)
            assert t.b is not None
            la = lower_exact_source(t.a)
            lb = lower_exact_source(t.b)
            if op == "add":
                if t.sort == "UInt32":
                    return (la + lb) % UINT32_MOD
                return la + lb
            if op == "sub":
                if t.sort == "Nat":
                    return z3.If(la >= lb, la - lb, z3.IntVal(0))
                if t.sort == "UInt32":
                    return (la - lb) % UINT32_MOD
                return la - lb
            if op == "mul":
                uses_nonlinear = True
                if t.sort == "UInt32":
                    return (la * lb) % UINT32_MOD
                return la * lb
            if op == "div":
                uses_nonlinear = True
                return z3.If(lb == 0, z3.IntVal(0), la / lb)
            if op == "eq":
                return la == lb
            if op == "ne":
                return la != lb
            if op == "le":
                return la <= lb
            if op == "lt":
                return la < lb
            if op == "ge":
                return la >= lb
            if op == "gt":
                return la > lb
            if op == "and":
                return z3.And(la, lb)
            if op == "or":
                return z3.Or(la, lb)
            raise SchemaValidationError(f"Unsupported SmtTerm op: {op!r}")

        def lower_int_with_guards(t: SmtTerm) -> tuple[Any, str]:
            """Rewrite-driven lowering to unbounded Int collecting explicit Smtlink-3 guards."""
            nonlocal uses_nonlinear
            op = t.op
            if op == "var":
                if t.name not in z3_vars:
                    raise SchemaValidationError(f"Undeclared variable {t.name!r}")
                return z3_vars[t.name], t.name
            if op == "const":
                if t.sort == "Bool":
                    bval = bool(t.val)
                    return z3.BoolVal(bval), ("true" if bval else "false")
                ival = int(t.val)
                smt_i = str(ival) if ival >= 0 else f"(- {-ival})"
                return z3.IntVal(ival), smt_i
            assert t.a is not None
            if op == "not":
                ea, sa = lower_int_with_guards(t.a)
                return z3.Not(ea), f"(not {sa})"
            if op == "to_int":
                return lower_int_with_guards(t.a)
            assert t.b is not None
            ea, sa = lower_int_with_guards(t.a)
            eb, sb = lower_int_with_guards(t.b)

            if op == "add":
                if t.sort == "UInt32":
                    g_smt = f"(< (+ {sa} {sb}) {UINT32_MOD})"
                    collected_guards.append(
                        (
                            RewriteGuard(
                                rule_id="PI2_UINT32_ADD_NOWRAP",
                                description="UInt32 addition must not wrap modulo 2^32",
                                smtlib=g_smt,
                            ),
                            (ea + eb) < UINT32_MOD,
                        )
                    )
                return ea + eb, f"(+ {sa} {sb})"
            if op == "sub":
                if t.sort == "Nat":
                    g_smt = f"(>= {sa} {sb})"
                    collected_guards.append(
                        (
                            RewriteGuard(
                                rule_id="PI2_NAT_SUB_NO_TRUNC",
                                description="Nat saturating subtraction requires a >= b",
                                smtlib=g_smt,
                            ),
                            ea >= eb,
                        )
                    )
                elif t.sort == "UInt32":
                    g_smt = f"(>= {sa} {sb})"
                    collected_guards.append(
                        (
                            RewriteGuard(
                                rule_id="PI2_UINT32_SUB_NO_UNDERFLOW",
                                description="UInt32 subtraction requires a >= b",
                                smtlib=g_smt,
                            ),
                            ea >= eb,
                        )
                    )
                return ea - eb, f"(- {sa} {sb})"
            if op == "mul":
                uses_nonlinear = True
                if t.sort == "UInt32":
                    g_smt = f"(< (* {sa} {sb}) {UINT32_MOD})"
                    collected_guards.append(
                        (
                            RewriteGuard(
                                rule_id="PI2_UINT32_MUL_NOWRAP",
                                description="UInt32 multiplication must not wrap modulo 2^32",
                                smtlib=g_smt,
                            ),
                            (ea * eb) < UINT32_MOD,
                        )
                    )
                return ea * eb, f"(* {sa} {sb})"
            if op == "div":
                uses_nonlinear = True
                g_smt = f"(not (= {sb} 0))"
                collected_guards.append(
                    (
                        RewriteGuard(
                            rule_id="PI2_DIV_NONZERO",
                            description="Division lowering requires divisor != 0",
                            smtlib=g_smt,
                        ),
                        eb != 0,
                    )
                )
                return ea / eb, f"(div {sa} {sb})"
            if op == "eq":
                return ea == eb, f"(= {sa} {sb})"
            if op == "ne":
                return ea != eb, f"(not (= {sa} {sb}))"
            if op == "le":
                return ea <= eb, f"(<= {sa} {sb})"
            if op == "lt":
                return ea < eb, f"(< {sa} {sb})"
            if op == "ge":
                return ea >= eb, f"(>= {sa} {sb})"
            if op == "gt":
                return ea > eb, f"(> {sa} {sb})"
            if op == "and":
                return z3.And(ea, eb), f"(and {sa} {sb})"
            if op == "or":
                return z3.Or(ea, eb), f"(or {sa} {sb})"
            raise SchemaValidationError(f"Unsupported SmtTerm op: {op!r}")

        lowered_hyps: list[Any] = []
        hyp_smtlibs: list[str] = []
        for h in hypotheses:
            zh, sh = lower_int_with_guards(h)
            lowered_hyps.append(zh)
            hyp_smtlibs.append(sh)

        lowered_goal, goal_smt = lower_int_with_guards(goal)
        exact_hyps = [lower_exact_source(h) for h in hypotheses]
        exact_goal = lower_exact_source(goal)

        all_hyps_z3 = [*type_hyps, *lowered_hyps]

        # Step 1 (PI4): Mandatory SAT(H) anti-vacuity inhabitation gate
        sat_solver = z3.Solver()
        sat_solver.set("timeout", self.timeout_ms)
        sat_solver.add(all_hyps_z3)
        sat_res = _strict_check(sat_solver)
        if sat_res != z3.sat:
            if require_anti_vacuity:
                raise VacuousProofError(
                    "Mandatory PI4 anti-vacuity gate failed: hypothesis context H is UNSAT (BUG4)"
                )
            anti_vac_witness: dict[str, str] = {}
        else:
            anti_vac_witness = _model_to_dict(sat_solver.model())

        # Step 2 (PI2): Discharge every collected Smtlink-3 domain/truncation/wraparound/div0 guard
        guards_discharged = True
        for guard, g_expr in collected_guards:
            g_solver = z3.Solver()
            g_solver.set("timeout", self.timeout_ms)
            g_solver.add(all_hyps_z3)
            g_solver.add(z3.Not(g_expr))
            g_res = _strict_check(g_solver)
            if g_res == z3.sat:
                guards_discharged = False
                cex = _model_to_dict(g_solver.model())
                if enforce_guards:
                    raise SmtGuardViolationError(
                        f"Smtlink-3 guard {guard.rule_id} failed ({guard.description}); "
                        f"counterexample={cex}"
                    )

        # Step 3: Check UNSAT(H & ~lowered_goal) AND verify exact source semantics match!
        refute_solver = z3.Solver()
        refute_solver.set("timeout", self.timeout_ms)
        refute_solver.add(all_hyps_z3)
        refute_solver.add(z3.Not(lowered_goal))
        ref_res = _strict_check(refute_solver)

        # Also cross-check exact source semantics so dropped guards can never sneak through
        exact_solver = z3.Solver()
        exact_solver.set("timeout", self.timeout_ms)
        exact_solver.add(type_hyps)
        exact_solver.add(exact_hyps)
        exact_solver.add(z3.Not(exact_goal))
        exact_res = _strict_check(exact_solver)

        if ref_res == z3.unsat and exact_res == z3.unsat:
            goal_valid = True
            counterexample: dict[str, str] | None = None
            status: Literal["CERTIFIED_VALID", "REFUTED_WITH_COUNTEREXAMPLE"] = "CERTIFIED_VALID"
        else:
            goal_valid = False
            cex_solver = exact_solver if exact_res == z3.sat else refute_solver
            counterexample = _model_to_dict(cex_solver.model())
            status = "REFUTED_WITH_COUNTEREXAMPLE"

        # Emit clean SMT-LIB2 artifact
        logic = "QF_NIA" if uses_nonlinear else "QF_LIA"
        lines: list[str] = [
            f"; ProofIndexCert Smtlink-3 Certified SMT-LIB2 Obligation ({logic})",
            f"(set-logic {logic})",
        ]
        for vname, vsort in sorted(variables.items()):
            smt_sort = "Bool" if vsort == "Bool" else "Int"
            lines.append(f"(declare-const {vname} {smt_sort})")
        for ts in type_smtlib:
            lines.append(f"(assert {ts}) ; type-domain")
        for hs in hyp_smtlibs:
            lines.append(f"(assert {hs}) ; hypothesis")
        for g, _ in collected_guards:
            lines.append(f"; guard [{g.rule_id}]: {g.smtlib}")
        lines.append(f"(assert (not {goal_smt})) ; negated goal")
        lines.append("(check-sat)")
        smtlib2 = "\n".join(lines) + "\n"

        return SmtCompileResult(
            smtlib2=smtlib2,
            logic=logic,
            guards=tuple(g for g, _ in collected_guards),
            anti_vacuity_sat=(sat_res == z3.sat),
            anti_vacuity_witness=anti_vac_witness,
            goal_valid=goal_valid,
            guards_discharged=guards_discharged,
            counterexample=counterexample,
            status=status,
        )
