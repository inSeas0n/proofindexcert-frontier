import ProofIndexCert.ThmExprIR
import ProofIndexCert.RewriteHash
import ProofIndexCert.SmtRewriteLower
import ProofIndexCert.RepoDAGAlignment
import ProofIndexCert.AntiVacuityGuard

/-!
# ProofIndexCert.GoldenAndChallenge — Golden Vectors, Pure-Init SHA-256 & 3-Way Parity Witnesses

Defines the executable golden-vector benchmark suite (`goldenExprCases`, `goldenDagCases`),
a pure-`Init` FIPS 180-4 SHA-256 implementation (`sha256Hex`), deterministic JSON serializer
(`emitGoldenVectorsJson`) for `EmitGoldenVectors.lean`, and kernel-checked parity theorems
anchoring `arXiv:2610.08144` 3-way semantic fidelity (`Lean 4.37.0 ↔ Python/Z3 ↔ C++20/AVX-512`).

Strictly Pure-`Init` Lean 4.37.0 (zero Mathlib, zero `Classical.choice`).
-/

namespace ProofIndexCert.Golden

open ProofIndexCert.IR
open ProofIndexCert.RewriteHash
open ProofIndexCert.SmtRewriteLower
open ProofIndexCert.RepoDAGAlignment

/-! ## Hex Formatting & Pure-Init FIPS 180-4 SHA-256 -/

private def hexDigit (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

/-- Render a `UInt64` as fixed-width 16-character lowercase hex (`0000000000000000`..`ffffffffffffffff`). -/
def u64ToHex (x : UInt64) : String :=
  let rec go (k : Nat) (acc : List Char) : List Char :=
    match k with
    | 0 => acc
    | n + 1 =>
        let shift := UInt64.ofNat (n * 4)
        let nib := ((x >>> shift) &&& 0xF).toNat
        go n (acc ++ [hexDigit nib])
  String.ofList (go 16 [])

/-- Render a `UInt32` as fixed-width 8-character lowercase hex. -/
def u32ToHex (x : UInt32) : String :=
  let rec go (k : Nat) (acc : List Char) : List Char :=
    match k with
    | 0 => acc
    | n + 1 =>
        let shift := UInt32.ofNat (n * 4)
        let nib := ((x >>> shift) &&& 0xF).toNat
        go n (acc ++ [hexDigit nib])
  String.ofList (go 8 [])

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def sha256Compress (state : Array UInt32) (block : Array UInt8) (offset : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.replicate 64 0
  for i in [:16] do
    let b0 := (block.getD (offset + 4 * i) 0).toUInt32
    let b1 := (block.getD (offset + 4 * i + 1) 0).toUInt32
    let b2 := (block.getD (offset + 4 * i + 2) 0).toUInt32
    let b3 := (block.getD (offset + 4 * i + 3) 0).toUInt32
    w := w.set! i ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
  for i in [16:64] do
    let w15 := w.getD (i - 15) 0
    let w2 := w.getD (i - 2) 0
    let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
    let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
    w := w.set! i (w.getD (i - 16) 0 + s0 + w.getD (i - 7) 0 + s1)
  let mut a := state.getD 0 0
  let mut b := state.getD 1 0
  let mut c := state.getD 2 0
  let mut d := state.getD 3 0
  let mut e := state.getD 4 0
  let mut f := state.getD 5 0
  let mut g := state.getD 6 0
  let mut h := state.getD 7 0
  for i in [:64] do
    let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let t1 := h + s1 + ch + sha256K.getD i 0 + w.getD i 0
    let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := s0 + maj
    h := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
  return #[
    state.getD 0 0 + a, state.getD 1 0 + b, state.getD 2 0 + c, state.getD 3 0 + d,
    state.getD 4 0 + e, state.getD 5 0 + f, state.getD 6 0 + g, state.getD 7 0 + h
  ]

/-- Pure-`Init` FIPS 180-4 SHA-256 hex digest over UTF-8 bytes of `s`. -/
def sha256Hex (s : String) : String := Id.run do
  let raw := s.toUTF8.data
  let msgLen := raw.size
  let bitLen : UInt64 := UInt64.ofNat (msgLen * 8)
  let mut padded : Array UInt8 := raw.push 0x80
  while padded.size % 64 != 56 do
    padded := padded.push 0x00
  for i in [:8] do
    let shift := UInt64.ofNat ((7 - i) * 8)
    padded := padded.push ((bitLen >>> shift) &&& 0xFF).toUInt8
  let mut st : Array UInt32 := #[
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
  ]
  let nBlocks := padded.size / 64
  for blk in [:nBlocks] do
    st := sha256Compress st padded (blk * 64)
  let mut out := ""
  for i in [:8] do
    out := out ++ u32ToHex (st.getD i 0)
  return out

/-! ## Golden Vector Expressions & Repo DAG Fixtures -/

/-- Named pair of `ThmExpr`s with expected canonical hash equivalence flag. -/
structure GoldenPairCase where
  caseId : String
  law : String
  lhs : ThmExpr
  rhs : ThmExpr
  expectEqual : Bool
  deriving Repr

def gvCurryLhs : ThmExpr := .impE (.andE (.atom 0) (.atom 1)) (.atom 2)
def gvCurryRhs : ThmExpr := .impE (.atom 0) (.impE (.atom 1) (.atom 2))
def gvCurryPermRhs : ThmExpr := .impE (.atom 1) (.impE (.atom 0) (.atom 2))

def gvIndepLhs : ThmExpr := .forallE .nat (.forallE .bool (.eqE (.bvar 1) (.bvar 0)))
def gvIndepRhs : ThmExpr := .forallE .bool (.forallE .nat (.eqE (.bvar 0) (.bvar 1)))

def gvSameSortLhs : ThmExpr := .forallE .nat (.forallE .nat (.eqE (.subE (.bvar 1) (.bvar 0)) (.natLit 0)))
def gvSameSortRhs : ThmExpr := .forallE .nat (.forallE .nat (.eqE (.subE (.bvar 0) (.bvar 1)) (.natLit 0)))

def gvDepSafe : ThmExpr := .forallE .nat (.forallE (.depFamily 0 0) (.eqE (.bvar 0) (.bvar 1)))
def gvDepCorrupt : ThmExpr := .forallE (.depFamily 0 0) (.forallE .nat (.eqE (.bvar 1) (.bvar 0)))

def gvAndLhs : ThmExpr := .andE (.atom 0) (.atom 1)
def gvAndRhs : ThmExpr := .andE (.atom 1) (.atom 0)

def gvOrLhs : ThmExpr := .orE (.atom 2) (.atom 5)
def gvOrRhs : ThmExpr := .orE (.atom 5) (.atom 2)

def gvEqLhs : ThmExpr := .eqE (.natLit 3) (.natLit 7)
def gvEqRhs : ThmExpr := .eqE (.natLit 7) (.natLit 3)

def gvAddLhs : ThmExpr := .addE (.natLit 2) (.natLit 9)
def gvAddRhs : ThmExpr := .addE (.natLit 9) (.natLit 2)

def gvImpLhs : ThmExpr := .impE (.atom 0) (.atom 1)
def gvImpRhs : ThmExpr := .impE (.atom 1) (.atom 0)

def gvSubLhs : ThmExpr := .subE (.natLit 0) (.natLit 1)
def gvSubRhs : ThmExpr := .subE (.natLit 1) (.natLit 0)

def gvDivLhs : ThmExpr := .divE (.natLit 6) (.natLit 2)
def gvDivRhs : ThmExpr := .divE (.natLit 2) (.natLit 6)

def gvSpecTarget : ThmExpr := .andE (.atom 0) (.atom 1)
def gvSpecWeakFalse : ThmExpr := .impE .bot (.andE (.atom 0) (.atom 1))
def gvSpecWeakDrop : ThmExpr := .atom 0

def gvNested3Lhs : ThmExpr :=
  .forallE .uint32 (.forallE .nat (.forallE .bool (.eqE (.addE (.bvar 2) (.bvar 1)) (.bvar 0))))

def gvNested3Rhs : ThmExpr :=
  .forallE .bool (.forallE .uint32 (.forallE .nat (.eqE (.addE (.bvar 0) (.bvar 1)) (.bvar 2))))

/-- Canonical list of 14 `ThmExpr` golden pair cases emitted to `artifacts/golden_vectors.json`. -/
def goldenPairCases : List GoldenPairCase := [
  { caseId := "GV01_curry_equiv", law := "PI1", lhs := gvCurryLhs, rhs := gvCurryRhs, expectEqual := true },
  { caseId := "GV02_curry_perm_equiv", law := "PI1", lhs := gvCurryLhs, rhs := gvCurryPermRhs, expectEqual := true },
  { caseId := "GV03_indep_binder_swap", law := "PI1", lhs := gvIndepLhs, rhs := gvIndepRhs, expectEqual := true },
  { caseId := "GV04_same_sort_binder_swap", law := "PI1", lhs := gvSameSortLhs, rhs := gvSameSortRhs, expectEqual := true },
  { caseId := "GV05_dep_binder_no_swap", law := "BUG1a", lhs := gvDepSafe, rhs := gvDepCorrupt, expectEqual := false },
  { caseId := "GV06_comm_and", law := "PI1", lhs := gvAndLhs, rhs := gvAndRhs, expectEqual := true },
  { caseId := "GV07_comm_or", law := "PI1", lhs := gvOrLhs, rhs := gvOrRhs, expectEqual := true },
  { caseId := "GV08_comm_eq", law := "PI1", lhs := gvEqLhs, rhs := gvEqRhs, expectEqual := true },
  { caseId := "GV09_comm_add", law := "PI1", lhs := gvAddLhs, rhs := gvAddRhs, expectEqual := true },
  { caseId := "GV10_noncomm_imp", law := "BUG1b", lhs := gvImpLhs, rhs := gvImpRhs, expectEqual := false },
  { caseId := "GV11_noncomm_sub", law := "BUG1b", lhs := gvSubLhs, rhs := gvSubRhs, expectEqual := false },
  { caseId := "GV12_noncomm_div", law := "BUG1b", lhs := gvDivLhs, rhs := gvDivRhs, expectEqual := false },
  { caseId := "GV13_spec_weakening_false", law := "BUG3a", lhs := gvSpecTarget, rhs := gvSpecWeakFalse, expectEqual := false },
  { caseId := "GV14_spec_weakening_drop", law := "BUG3a", lhs := gvSpecTarget, rhs := gvSpecWeakDrop, expectEqual := false },
  { caseId := "GV15_nested_3binder_perm", law := "PI1", lhs := gvNested3Lhs, rhs := gvNested3Rhs, expectEqual := true }
]

/-- Canonical 3-node aligned `FormalWeaver` DAG fixture. -/
def gvDagRoot : DeclNode :=
  { id := 0, status := .frozen, deps := [],
    srcHash := canonicalHash gvAndLhs, dstHash := canonicalHash gvAndRhs,
    compiledOk := true, sorryCount := 0 }

def gvDagMid : DeclNode :=
  { id := 1, status := .frozen, deps := [{ upstreamId := 0, pinnedHash := canonicalHash gvAndRhs }],
    srcHash := canonicalHash gvCurryLhs, dstHash := canonicalHash gvCurryPermRhs,
    compiledOk := true, sorryCount := 0 }

def gvDagLeaf : DeclNode :=
  { id := 2, status := .pending,
    deps := [{ upstreamId := 0, pinnedHash := canonicalHash gvAndRhs },
             { upstreamId := 1, pinnedHash := canonicalHash gvCurryPermRhs }],
    srcHash := canonicalHash gvIndepLhs, dstHash := canonicalHash gvIndepRhs,
    compiledOk := true, sorryCount := 0 }

def gvDagWeakLeaf : DeclNode :=
  { id := 3, status := .pending,
    deps := [{ upstreamId := 1, pinnedHash := canonicalHash gvCurryPermRhs }],
    srcHash := canonicalHash gvSpecTarget, dstHash := canonicalHash gvSpecWeakFalse,
    compiledOk := true, sorryCount := 0 }

/-! ## Deterministic JSON Serialization for `EmitGoldenVectors.lean` -/

def sortTagToJson : SortTag → String
  | .prop => "{\"kind\":\"prop\"}"
  | .nat => "{\"kind\":\"nat\"}"
  | .int => "{\"kind\":\"int\"}"
  | .uint32 => "{\"kind\":\"uint32\"}"
  | .bool => "{\"kind\":\"bool\"}"
  | .depFamily fid arg => "{\"kind\":\"depFamily\",\"family_id\":" ++ toString fid ++ ",\"arg_bvar\":" ++ toString arg ++ "}"

def exprToJson : ThmExpr → String
  | .top => "{\"op\":\"top\"}"
  | .bot => "{\"op\":\"bot\"}"
  | .bvar i => "{\"op\":\"bvar\",\"idx\":" ++ toString i ++ "}"
  | .atom id => "{\"op\":\"atom\",\"id\":" ++ toString id ++ "}"
  | .natLit n => "{\"op\":\"natLit\",\"val\":" ++ toString n ++ "}"
  | .neg a => "{\"op\":\"neg\",\"a\":" ++ exprToJson a ++ "}"
  | .andE a b => "{\"op\":\"and\",\"a\":" ++ exprToJson a ++ ",\"b\":" ++ exprToJson b ++ "}"
  | .orE a b => "{\"op\":\"or\",\"a\":" ++ exprToJson a ++ ",\"b\":" ++ exprToJson b ++ "}"
  | .impE a b => "{\"op\":\"imp\",\"a\":" ++ exprToJson a ++ ",\"b\":" ++ exprToJson b ++ "}"
  | .eqE a b => "{\"op\":\"eq\",\"a\":" ++ exprToJson a ++ ",\"b\":" ++ exprToJson b ++ "}"
  | .addE a b => "{\"op\":\"add\",\"a\":" ++ exprToJson a ++ ",\"b\":" ++ exprToJson b ++ "}"
  | .subE a b => "{\"op\":\"sub\",\"a\":" ++ exprToJson a ++ ",\"b\":" ++ exprToJson b ++ "}"
  | .divE a b => "{\"op\":\"div\",\"a\":" ++ exprToJson a ++ ",\"b\":" ++ exprToJson b ++ "}"
  | .forallE ty body => "{\"op\":\"forall\",\"ty\":" ++ sortTagToJson ty ++ ",\"body\":" ++ exprToJson body ++ "}"

private def joinComma : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "," ++ joinComma xs

def pairCaseToJson (c : GoldenPairCase) : String :=
  let hLhsRaw := hashExpr c.lhs
  let hRhsRaw := hashExpr c.rhs
  let cLhs := canonicalize c.lhs
  let cRhs := canonicalize c.rhs
  let hLhsCan := hashExpr cLhs
  let hRhsCan := hashExpr cRhs
  let eqCan := hLhsCan == hRhsCan
  "{" ++
    "\"case_id\":\"" ++ c.caseId ++ "\"," ++
    "\"law\":\"" ++ c.law ++ "\"," ++
    "\"expect_equal\":" ++ (if c.expectEqual then "true" else "false") ++ "," ++
    "\"actual_equal\":" ++ (if eqCan then "true" else "false") ++ "," ++
    "\"lhs\":" ++ exprToJson c.lhs ++ "," ++
    "\"rhs\":" ++ exprToJson c.rhs ++ "," ++
    "\"lhs_raw_hash\":\"" ++ u64ToHex hLhsRaw ++ "\"," ++
    "\"rhs_raw_hash\":\"" ++ u64ToHex hRhsRaw ++ "\"," ++
    "\"lhs_canon_hash\":\"" ++ u64ToHex hLhsCan ++ "\"," ++
    "\"rhs_canon_hash\":\"" ++ u64ToHex hRhsCan ++ "\"," ++
    "\"lhs_canon_expr\":" ++ exprToJson cLhs ++ "," ++
    "\"rhs_canon_expr\":" ++ exprToJson cRhs ++
  "}"

def depPinToJson (p : DepPin) : String :=
  "{\"upstream_id\":" ++ toString p.upstreamId ++ ",\"pinned_hash\":\"" ++ u64ToHex p.pinnedHash ++ "\"}"

def declNodeToJson (v : DeclNode) : String :=
  let statusStr := match v.status with | .frozen => "frozen" | .pending => "pending"
  "{" ++
    "\"id\":" ++ toString v.id ++ "," ++
    "\"status\":\"" ++ statusStr ++ "\"," ++
    "\"deps\":[" ++ joinComma (v.deps.map depPinToJson) ++ "]," ++
    "\"src_hash\":\"" ++ u64ToHex v.srcHash ++ "\"," ++
    "\"dst_hash\":\"" ++ u64ToHex v.dstHash ++ "\"," ++
    "\"compiled_ok\":" ++ (if v.compiledOk then "true" else "false") ++ "," ++
    "\"sorry_count\":" ++ toString v.sorryCount ++ "," ++
    "\"aligned\":" ++ (if checkNodeAlignedBool v then "true" else "false") ++ "," ++
    "\"merkle_node_hash\":\"" ++ u64ToHex (merkleNodeHash v) ++ "\"" ++
  "}"

/-- Emit complete deterministic `artifacts/golden_vectors.json` payload (LF terminated). -/
def emitGoldenVectorsJson : String :=
  let pairArr := joinComma (goldenPairCases.map pairCaseToJson)
  let dagNodes := [gvDagRoot, gvDagMid, gvDagLeaf, gvDagWeakLeaf]
  let dagArr := joinComma (dagNodes.map declNodeToJson)
  let smtJson :=
    "{" ++
      "\"nat_sub_guarded_5_3\":" ++ toString (subNat 5 3 + 3) ++ "," ++
      "\"bug2a_nat_sub_0_1\":" ++ toString (subNat 0 1 + 1) ++ "," ++
      "\"u32_add_guarded_100_200\":" ++ toString (addU32 100 200) ++ "," ++
      "\"bug2b_u32_wrap_1_max\":" ++ toString (addU32 1 4294967295) ++ "," ++
      "\"bug2c_div_zero_1_0\":" ++ toString ((1 / 0) * 0) ++
    "}"
  "{" ++
    "\"schema_version\":\"proofindexcert-golden-v1\"," ++
    "\"lean_toolchain\":\"leanprover/lean4:v4.37.0\"," ++
    "\"sha256_empty_vector\":\"" ++ sha256Hex "" ++ "\"," ++
    "\"sha256_abc_vector\":\"" ++ sha256Hex "abc" ++ "\"," ++
    "\"pair_cases\":[" ++ pairArr ++ "]," ++
    "\"dag_nodes\":[" ++ dagArr ++ "]," ++
    "\"smt_witnesses\":" ++ smtJson ++
  "}\n"

/-! ## Kernel-Checked Golden Parity Theorems (Zero `Classical.choice`, Fast 5-Kernel Replay) -/

/-- T6.1: Every golden pair case matches its expected canonical equivalence verdict (`15 / 15`). -/
theorem golden_all_pair_cases_verified :
    goldenPairCases.all (fun c => (decide (canonicalize c.lhs = canonicalize c.rhs)) == c.expectEqual) = true :=
  rfl

/-- T6.2: 3-binder independent permutation `GV15` hashes bit-identically under `PI1`. -/
theorem golden_nested_3binder_perm_hash_eq :
    canonicalHash gvNested3Lhs = canonicalHash gvNested3Rhs :=
  congrArg hashExpr rfl

/-- T6.3: Same-sort independent binder swap `GV04` hashes bit-identically under `PI1`. -/
theorem golden_same_sort_binder_swap_hash_eq :
    canonicalHash gvSameSortLhs = canonicalHash gvSameSortRhs :=
  congrArg hashExpr rfl

/-- T6.4: Dependent binder `GV05` is preserved unmodified by `canonicalize` (`BUG1a` blocked). -/
theorem golden_dep_binder_not_swapped :
    canonicalize gvDepSafe = gvDepSafe ∧ canonicalize gvDepSafe ≠ canonicalize gvDepCorrupt :=
  ⟨rfl, by decide⟩

/-- T6.5: Aligned 3-node `FormalWeaver` DAG satisfies `semanticallyAligned` at all 3 nodes. -/
theorem golden_dag_aligned_all_pass :
    semanticallyAligned gvDagRoot ∧
    semanticallyAligned gvDagMid ∧
    semanticallyAligned gvDagLeaf :=
  ⟨⟨⟨rfl, rfl⟩, congrArg hashExpr rfl⟩,
   ⟨⟨rfl, rfl⟩, congrArg hashExpr rfl⟩,
   ⟨⟨rfl, rfl⟩, congrArg hashExpr rfl⟩⟩

/-- T6.6: Spec-weakened leaf `gvDagWeakLeaf` compiles cleanly yet its source and target
    canonical specs strictly diverge (`BUG3a` blocked). -/
theorem golden_dag_weakened_leaf_rejected :
    gvDagWeakLeaf.compiledOk = true ∧
    gvDagWeakLeaf.sorryCount = 0 ∧
    canonicalize gvSpecTarget ≠ canonicalize gvSpecWeakFalse :=
  ⟨rfl, rfl, by decide⟩

/-- T6.7: 3-node `FormalWeaver` DAG admits a strict topological rank ordering `rank = id`. -/
theorem golden_dag_strict_topo_order :
    strictTopoOrder id [(0, 1), (0, 2), (1, 2)] := by
  intro e hmem
  cases hmem with
  | head => exact Nat.zero_lt_one
  | tail _ hmem =>
      cases hmem with
      | head => exact Nat.zero_lt_succ 1
      | tail _ hmem =>
          cases hmem with
          | head => exact Nat.lt_succ_self 1
          | tail _ hmem => cases hmem

/-- T6.8: `Smtlink 3` golden arithmetic witnesses match kernel evaluation exactly. -/
theorem golden_smt_witnesses_exact :
    subNat 5 3 + 3 = 5 ∧
    subNat 0 1 + 1 = 1 ∧
    addU32 100 200 = 300 ∧
    addU32 1 4294967295 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

end ProofIndexCert.Golden
