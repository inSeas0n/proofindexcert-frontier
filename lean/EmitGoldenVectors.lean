import ProofIndexCert

/-!
# EmitGoldenVectors.lean — Executable 3-Way Semantic-Fidelity Golden Emitter (`arXiv:2610.08144`)

Run via:
`lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean`
from inside `lean/`, emitting:
- `../artifacts/golden_vectors.json` (LF-terminated canonical JSON)
- `../artifacts/golden_vectors.json.sha256` (LF-terminated pure-`Init` SHA-256 digest)
-/

def main : IO Unit := do
  let jsonStr := ProofIndexCert.Golden.emitGoldenVectorsJson
  let digest := ProofIndexCert.Golden.sha256Hex jsonStr
  let outDir : System.FilePath := ".." / "artifacts"
  IO.FS.createDirAll outDir
  let jsonPath := outDir / "golden_vectors.json"
  let shaPath := outDir / "golden_vectors.json.sha256"
  IO.FS.writeFile jsonPath jsonStr
  IO.FS.writeFile shaPath (digest ++ "  golden_vectors.json\n")
  IO.println s!"Wrote {jsonPath} ({jsonStr.utf8ByteSize} bytes) sha256={digest}"
