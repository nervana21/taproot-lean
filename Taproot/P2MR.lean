import Taproot.BIP341

/-!
# P2MR: Merkle-root script-path commitment

A P2MR output commits directly to a Merkle root of script leaves. A spend
reveals a leaf and path such that recomputing the root equals the committed
value. There is **no** internal-key tweak and **no** key-path arm.

This module reuses BIP341's `ScriptTree`, `computeRoot`, and Merkle binding
lemmas. Hashes stay abstract (`leafHash` / `branch`); collision-freeness is an
explicit hypothesis for binding. Leaf type `L` is opaque. Byte encodings and
PQ leaf verification are out of scope.
-/

namespace Taproot.P2MR

open BIP341

variable {L T : Type*} [LinearOrder T] [DecidableEq T]
  (leafHash : L → T) (branch : T → T → T)

/-- P2MR script-path check: the recomputed Merkle root equals the committed root. -/
def verifyScriptPath (committedRoot : T) (l : L) (path : List T) : Bool :=
  decide (computeRoot leafHash branch l path = committedRoot)

/-- Verify succeeds exactly when the committed root is the recomputed Merkle root. -/
theorem verifyScriptPath_root_eq {committedRoot : T} {l : L} {path : List T}
    (hv : verifyScriptPath leafHash branch committedRoot l path = true) :
    committedRoot = computeRoot leafHash branch l path := by
  simpa [verifyScriptPath, eq_comm] using hv

/-- **Script-path spending**: every leaf of the committed script tree passes
the root-equality check with its Merkle path. -/
theorem verifyScriptPath_of_mem (t : ScriptTree L) {l : L} {path : List T}
    (hmem : (l, path) ∈ t.paths leafHash branch) :
    verifyScriptPath leafHash branch (t.root leafHash branch) l path = true := by
  simp [verifyScriptPath, computeRoot_of_mem leafHash branch t hmem]

/-- **Only committed scripts can be spent**: with collision-free hashes, any
leaf and path that pass the root-equality check under `t.root` are a leaf of
`t` with its own path. -/
theorem mem_of_verifyScriptPath (hleaf : Function.Injective leafHash)
    (hbranch : ∀ a b c d, branch a b = branch c d → a = c ∧ b = d)
    (hsep : ∀ l a b, leafHash l ≠ branch a b) (t : ScriptTree L)
    {l : L} {path : List T}
    (hv : verifyScriptPath leafHash branch (t.root leafHash branch) l path = true) :
    (l, path) ∈ t.paths leafHash branch :=
  mem_of_computeRoot hleaf hbranch hsep t
    (verifyScriptPath_root_eq leafHash branch hv).symm

end Taproot.P2MR
