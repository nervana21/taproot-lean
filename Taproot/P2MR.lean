import Taproot.BIP341

/-!
# P2MR: Merkle-root script-path commitment

A P2MR output commits directly to a Merkle root of script leaves. A spend
reveals a leaf and path such that recomputing the root equals the committed
value. There is **no** internal-key tweak and **no** key-path arm.

This module reuses BIP341's `ScriptTree`, `computeRoot`, and `findCollision`.
Hashes stay abstract (`leafHash` / `branch`) and trees may have any shape and
unequal leaf depths. Binding is stated first as a reduction with a computable
extractor and zero hash or length hypotheses. Every spend that passes the root
check is either a committed leaf with its path, or `findCollision` builds an
explicit collision witness from the tree and the spend. Byte exact tagged
hashes and the reduction down to raw SHA-256 live in `Taproot.P2MRBytes`. PQ
leaf verification is out of scope.

```lean
#eval findCollision id (fun a b => 10 * a + b + 100) (.node (.leaf 1) (.leaf 2)) 1 [2]
```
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

/-- Extractor form of P2MR binding. Any spend that passes the root check under
`t.root` either belongs to `t.paths`, or `findCollision` extracts an explicit
collision witness from `t`, `l`, and `path`. -/
theorem mem_or_extract_of_verifyScriptPath [DecidableEq L] (t : ScriptTree L)
    {l : L} {path : List T}
    (hv : verifyScriptPath leafHash branch (t.root leafHash branch) l path = true) :
    (l, path) ∈ t.paths leafHash branch ∨
      ∃ w, findCollision leafHash branch t l path = some w ∧
        w.IsCollision leafHash branch :=
  mem_or_extract_of_computeRoot t (verifyScriptPath_root_eq leafHash branch hv).symm

/-- **Only committed scripts can be spent**: with collision-free hashes, any
leaf and path that pass the root-equality check under `t.root` are a leaf of
`t` with its own path. -/
theorem mem_of_verifyScriptPath (hleaf : Function.Injective leafHash)
    (hbranch : ∀ a b c d, branch a b = branch c d → a = c ∧ b = d)
    (hsep : ∀ l a b, leafHash l ≠ branch a b) (t : ScriptTree L)
    {l : L} {path : List T}
    (hv : verifyScriptPath leafHash branch (t.root leafHash branch) l path = true) :
    (l, path) ∈ t.paths leafHash branch := by
  classical
  rcases mem_or_extract_of_verifyScriptPath leafHash branch t hv with hmem | ⟨w, _, hw⟩
  · exact hmem
  · exact absurd hw (CollisionWitness.not_isCollision hleaf hbranch hsep w)

example :
    findCollision id (fun a b => 10 * a + b + 100) (.node (.leaf 1) (.leaf 2)) 1 [2] = none := by
  decide

end Taproot.P2MR
