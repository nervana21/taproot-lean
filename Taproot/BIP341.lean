import Taproot.BIP340

/-!
# BIP341: Taproot

The Taproot output key commits to an internal key `P` and an optional script
tree: `Q = P + t·G`, where `t = hash_TapTweak(P ‖ merkle_root)`. We prove:

* **Key tweaking is consistent**: tweaking the secret key the BIP341 way gives
  exactly the secret key of the tweaked public key `Q`.
* **Key-path spending works**: a BIP340 signature made with the tweaked secret
  key verifies under the output key.
* **Script-path spending works**: for every leaf of the script tree, the
  control block built from its Merkle path passes BIP341's commitment check.

As in `BIP340`, the hashes are arbitrary functions and byte encodings are left
out: `tweak` is `int(hash_TapTweak(p ‖ root)) mod n`, `leafHash` is
`hash_TapLeaf`, and `branch` is `hash_TapBranch` on its two (sorted) children.
-/

namespace Taproot.BIP341

open Curve BIP340

variable {n : ℕ} [Fact n.Prime] {E X : Type*} [AddCommGroup E] [DecidableEq E] [DecidableEq X]
  (C : Curve n E X)

section Tweak

variable {T : Type*} (tweak : X → Option T → ZMod n)

/-- `taproot_tweak_pubkey(p, root)`: the output key `x(Q)` and the parity of `Q`'s y. -/
def outputKey (p : X) (root : Option T) : Option (X × Bool) :=
  match C.liftX p with
  | none => none
  | some P =>
    let Q := P + (tweak p root).val • C.G
    if Q = 0 then none else some (C.x Q, C.hasEvenY Q)

/-- `taproot_tweak_seckey(sk, root)`. -/
def tweakSeckey (sk : ZMod n) (root : Option T) : Option (ZMod n) :=
  if sk = 0 then none else
  let d := C.evenScalar sk + tweak (C.x (C.mulG sk)) root
  if d = 0 then none else some d

omit [DecidableEq X] in
/-- **Tweaking is consistent**: the tweaked secret key `d` satisfies `d·G = Q`,
so the output key is exactly `d`'s public key. -/
theorem outputKey_of_tweakSeckey {sk d : ZMod n} {root : Option T} {p : X}
    (hpk : pubkey C sk = some p) (hd : tweakSeckey C tweak sk root = some d) :
    outputKey C tweak p root = some (C.x (C.mulG d), C.hasEvenY (C.mulG d)) := by
  unfold pubkey at hpk
  unfold tweakSeckey at hd
  dsimp only at hd
  split_ifs at hpk hd with hsk hd0
  cases hpk
  cases hd
  have hQ : C.mulG (C.evenScalar sk) + (tweak (C.x (C.mulG sk)) root).val • C.G =
      C.mulG (C.evenScalar sk + tweak (C.x (C.mulG sk)) root) := by
    rw [map_add, ← mulG_eq_val_smul]
  simp only [outputKey, C.liftX_x_mulG hsk, hQ, C.mulG_ne_zero hd0, ite_false]

/-- **Key-path spending**: signing with the tweaked secret key gives a
signature that verifies under the output key `x(Q)`. -/
theorem keyPath_verify {M : Type*} (challenge : X → X → M → ZMod n)
    (nonce : ZMod n → X → M → ZMod n) {sk d : ZMod n} {root : Option T} {p q : X}
    {parity : Bool} {m : M} {sig : X × ZMod n}
    (hpk : pubkey C sk = some p) (hd : tweakSeckey C tweak sk root = some d)
    (hQ : outputKey C tweak p root = some (q, parity))
    (hsig : sign C challenge nonce d m = some sig) :
    verify C challenge q m sig = true := by
  rw [outputKey_of_tweakSeckey C tweak hpk hd] at hQ
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hQ)
  have hd0 : d ≠ 0 := by
    unfold tweakSeckey at hd; dsimp only at hd; split_ifs at hd with _ h; cases hd; exact h
  exact verify_sign C challenge nonce (by simp [pubkey, hd0]) hsig

end Tweak

section ScriptPath

variable {L T : Type*} [LinearOrder T] (leafHash : L → T) (branch : T → T → T)

/-- `hash_TapBranch` of two children, sorted first (as BIP341 does). -/
def tapBranch (a b : T) : T :=
  if a ≤ b then branch a b else branch b a

theorem tapBranch_comm (a b : T) : tapBranch branch a b = tapBranch branch b a := by
  unfold tapBranch
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h.le, not_le.mpr h]
  · rfl
  · simp [h.le, not_le.mpr h]

/-- A Taproot script tree: leaves are scripts, nodes are pairs of subtrees. -/
inductive ScriptTree (L : Type*)
  | leaf (l : L)
  | node (left right : ScriptTree L)

namespace ScriptTree

/-- The Merkle root of a script tree. -/
def root : ScriptTree L → T
  | leaf l => leafHash l
  | node a b => tapBranch branch (a.root) (b.root)

/-- Every leaf together with its Merkle path (sibling hashes, bottom-up),
as put in the control block. -/
def paths : ScriptTree L → List (L × List T)
  | leaf l => [(l, [])]
  | node a b =>
    (a.paths.map fun lp => (lp.1, lp.2 ++ [b.root leafHash branch])) ++
    (b.paths.map fun lp => (lp.1, lp.2 ++ [a.root leafHash branch]))

end ScriptTree

/-- The Merkle root recomputed from a leaf and its path, as in BIP341 script-path validation. -/
def computeRoot (l : L) (path : List T) : T :=
  path.foldl (tapBranch branch) (leafHash l)

/-- Recomputing the root from any leaf's path gives the tree's root. -/
theorem computeRoot_of_mem (t : ScriptTree L) {l : L} {path : List T}
    (h : (l, path) ∈ t.paths leafHash branch) :
    computeRoot leafHash branch l path = t.root leafHash branch := by
  induction t generalizing l path with
  | leaf l' =>
    simp only [ScriptTree.paths, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | node a b iha ihb =>
    simp only [ScriptTree.paths, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨⟨l', p'⟩, hmem, rfl, rfl⟩ | ⟨⟨l', p'⟩, hmem, rfl, rfl⟩
    · simp only [computeRoot, List.foldl_append, List.foldl_cons, List.foldl_nil] at iha ⊢
      rw [iha hmem, ScriptTree.root]
    · simp only [computeRoot, List.foldl_append, List.foldl_cons, List.foldl_nil] at ihb ⊢
      rw [ihb hmem, ScriptTree.root, tapBranch_comm]

/-- BIP341 script-path commitment check: given the output key `q`, the parity
bit and internal key `p` from the control block, and a leaf with its Merkle
path, recompute `Q = P + t·G` and compare. -/
def verifyScriptPath (tweak : X → Option T → ZMod n) (q : X) (parity : Bool) (p : X)
    (l : L) (path : List T) : Bool :=
  match C.liftX p with
  | none => false
  | some P =>
    let Q := P + (tweak p (some (computeRoot leafHash branch l path))).val • C.G
    decide (Q ≠ 0) && decide (C.x Q = q) && (C.hasEvenY Q == parity)

omit [Fact n.Prime] in
/-- **Script-path spending**: if `q` is the output key committing to script
tree `t`, every leaf of `t` passes the commitment check with its Merkle path. -/
theorem verifyScriptPath_of_mem (tweak : X → Option T → ZMod n) (t : ScriptTree L)
    {p q : X} {parity : Bool} {l : L} {path : List T}
    (hQ : outputKey C tweak p (some (t.root leafHash branch)) = some (q, parity))
    (hmem : (l, path) ∈ t.paths leafHash branch) :
    verifyScriptPath C leafHash branch tweak q parity p l path = true := by
  unfold outputKey at hQ
  unfold verifyScriptPath
  rw [computeRoot_of_mem leafHash branch t hmem]
  split at hQ
  · cases hQ
  · dsimp only at hQ ⊢
    split_ifs at hQ with h0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hQ)
    simp [h0]

/-! ### Binding: only committed leaves can be spent

The converse of `verifyScriptPath_of_mem`, assuming the hashes have no
collisions: `hash_TapLeaf` is injective, `hash_TapBranch` is injective on
pairs, the two never collide with each other (they use different tags), and
`hash_TapTweak(p ‖ ·)` is injective. Contrapositively, spending a script that
is not in the committed tree requires finding a hash collision.

`findCollision` makes that contrapositive constructive. From a non-member
`(l, path)` that recomputes the root, it builds an explicit `CollisionWitness`
out of the tree's leaves and subtree roots and the spend's own path. -/

section Binding

variable {leafHash branch}

theorem tapBranch_inj (hbranch : ∀ a b c d, branch a b = branch c d → a = c ∧ b = d)
    {a b c d : T} (h : tapBranch branch a b = tapBranch branch c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold tapBranch at h
  split_ifs at h
  · exact Or.inl (hbranch _ _ _ _ h)
  · obtain ⟨h1, h2⟩ := hbranch _ _ _ _ h
    exact Or.inr ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := hbranch _ _ _ _ h
    exact Or.inr ⟨h2, h1⟩
  · obtain ⟨h1, h2⟩ := hbranch _ _ _ _ h
    exact Or.inl ⟨h2, h1⟩

theorem computeRoot_concat (l : L) (path : List T) (b : T) :
    computeRoot leafHash branch l (path ++ [b]) =
      tapBranch branch (computeRoot leafHash branch l path) b := by
  simp [computeRoot, List.foldl_append]

/-- `(a, b)` ordered so the smaller element comes first, matching `tapBranch`. -/
def sortedPair (a b : T) : T × T :=
  if a ≤ b then (a, b) else (b, a)

theorem tapBranch_eq_branch_sortedPair (a b : T) :
    tapBranch branch a b = branch (sortedPair a b).1 (sortedPair a b).2 := by
  unfold tapBranch sortedPair; split_ifs <;> rfl

theorem sortedPair_eq_iff (a b c d : T) :
    sortedPair a b = sortedPair c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold sortedPair
  constructor
  · split_ifs <;> rintro ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rcases lt_trichotomy a b with h | rfl | h
      · simp [h.le, not_le.mpr h]
      · rfl
      · simp [h.le, not_le.mpr h]

/-- Explicit collision witness between two leaves, two branch pairs, or a leaf and a branch. -/
inductive CollisionWitness (L T : Type*)
  | leaf (l l' : L)
  | node (a b c d : T)
  | sep (l : L) (a b : T)
  deriving DecidableEq, Repr

omit [LinearOrder T] in
/-- `w` exhibits distinct inputs with equal hash output, or equal outputs
between a leaf and a branch. -/
def CollisionWitness.IsCollision (leafHash : L → T) (branch : T → T → T) :
    CollisionWitness L T → Prop
  | .leaf l l'    => l ≠ l' ∧ leafHash l = leafHash l'
  | .node a b c d => (a, b) ≠ (c, d) ∧ branch a b = branch c d
  | .sep l a b    => leafHash l = branch a b

omit [LinearOrder T] in
instance CollisionWitness.instDecidableIsCollision [DecidableEq L] [DecidableEq T]
    (leafHash : L → T) (branch : T → T → T) (w : CollisionWitness L T) :
    Decidable (w.IsCollision leafHash branch) := by
  cases w <;> unfold CollisionWitness.IsCollision <;> infer_instance

omit [LinearOrder T] in
/-- Emit `some w` only when `w` is a verified collision. -/
def CollisionWitness.guard [DecidableEq L] [DecidableEq T]
    (leafHash : L → T) (branch : T → T → T) (w : CollisionWitness L T) :
    Option (CollisionWitness L T) :=
  if w.IsCollision leafHash branch then some w else none

omit [LinearOrder T] in
theorem CollisionWitness.guard_eq_some [DecidableEq L] [DecidableEq T]
    {w w' : CollisionWitness L T}
    (h : w.guard leafHash branch = some w') :
    w' = w ∧ w.IsCollision leafHash branch := by
  unfold guard at h
  split_ifs at h with hc
  exact ⟨(Option.some.inj h).symm, hc⟩

omit [LinearOrder T] in
theorem CollisionWitness.guard_isSome [DecidableEq L] [DecidableEq T]
    {w : CollisionWitness L T} (hc : w.IsCollision leafHash branch) :
    (w.guard leafHash branch).isSome = true := by
  simp [guard, hc]

omit [LinearOrder T] in
theorem CollisionWitness.not_isCollision
    (hleaf : Function.Injective leafHash)
    (hbranch : ∀ a b c d, branch a b = branch c d → a = c ∧ b = d)
    (hsep : ∀ l a b, leafHash l ≠ branch a b)
    (w : CollisionWitness L T) : ¬ w.IsCollision leafHash branch := by
  cases w with
  | leaf l l' => rintro ⟨hne, heq⟩; exact hne (hleaf heq)
  | node a b c d =>
    rintro ⟨hne, heq⟩
    obtain ⟨rfl, rfl⟩ := hbranch a b c d heq
    exact hne rfl
  | sep l a b => exact hsep l a b

/-- Walk `t` against `(l, path)` and extract an explicit collision witness
built from leaves and subtree roots of `t` and `computeRoot` prefixes of `path`
whenever `(l, path)` recomputes `t.root` without belonging to `t.paths`. -/
def findCollision [DecidableEq L] (leafHash : L → T) (branch : T → T → T) :
    ScriptTree L → L → List T → Option (CollisionWitness L T)
  | .leaf l', l, path =>
    match path with
    | [] => CollisionWitness.guard leafHash branch (.leaf l l')
    | d :: ds =>
      let rest := (d :: ds).dropLast
      let c := (d :: ds).getLast (List.cons_ne_nil d ds)
      let p := sortedPair (computeRoot leafHash branch l rest) c
      CollisionWitness.guard leafHash branch (.sep l' p.1 p.2)
  | .node a b, l, path =>
    match path with
    | [] =>
      let p := sortedPair (a.root leafHash branch) (b.root leafHash branch)
      CollisionWitness.guard leafHash branch (.sep l p.1 p.2)
    | d :: ds =>
      let rest := (d :: ds).dropLast
      let c := (d :: ds).getLast (List.cons_ne_nil d ds)
      let x := computeRoot leafHash branch l rest
      if x = a.root leafHash branch ∧ c = b.root leafHash branch then
        findCollision leafHash branch a l rest
      else if x = b.root leafHash branch ∧ c = a.root leafHash branch then
        findCollision leafHash branch b l rest
      else
        let p₁ := sortedPair x c
        let p₂ := sortedPair (a.root leafHash branch) (b.root leafHash branch)
        CollisionWitness.guard leafHash branch (.node p₁.1 p₁.2 p₂.1 p₂.2)

/-- Extractor soundness. Any witness returned by `findCollision` is a genuine collision. -/
theorem findCollision_sound [DecidableEq L] (t : ScriptTree L) {l : L} {path : List T}
    {w : CollisionWitness L T}
    (h : findCollision leafHash branch t l path = some w) :
    w.IsCollision leafHash branch := by
  induction t generalizing path with
  | leaf l' =>
    unfold findCollision at h
    split at h <;>
      · obtain ⟨rfl, hc⟩ := CollisionWitness.guard_eq_some h; exact hc
  | node a b iha ihb =>
    unfold findCollision at h
    split at h
    · obtain ⟨rfl, hc⟩ := CollisionWitness.guard_eq_some h; exact hc
    · dsimp only at h
      split_ifs at h
      · exact iha h
      · exact ihb h
      · obtain ⟨rfl, hc⟩ := CollisionWitness.guard_eq_some h; exact hc

/-- Extractor completeness. If `(l, path)` recomputes `t.root` and is not in
`t.paths`, `findCollision` returns `some` witness. -/
theorem findCollision_complete [DecidableEq L] (t : ScriptTree L) {l : L} {path : List T}
    (hroot : computeRoot leafHash branch l path = t.root leafHash branch)
    (hmem : (l, path) ∉ t.paths leafHash branch) :
    (findCollision leafHash branch t l path).isSome = true := by
  induction t generalizing path with
  | leaf l' =>
    cases path with
    | nil =>
      simp only [computeRoot, List.foldl_nil, ScriptTree.root] at hroot
      simp only [ScriptTree.paths, List.mem_singleton, Prod.mk.injEq, and_true] at hmem
      exact CollisionWitness.guard_isSome ⟨hmem, hroot⟩
    | cons d ds =>
      have hcat := List.dropLast_append_getLast (List.cons_ne_nil d ds)
      rw [← hcat, computeRoot_concat, ScriptTree.root, tapBranch_eq_branch_sortedPair] at hroot
      exact CollisionWitness.guard_isSome hroot.symm
  | node a b iha ihb =>
    cases path with
    | nil =>
      simp only [computeRoot, List.foldl_nil, ScriptTree.root,
        tapBranch_eq_branch_sortedPair] at hroot
      exact CollisionWitness.guard_isSome hroot
    | cons d ds =>
      simp only [findCollision]
      have hcat := List.dropLast_append_getLast (List.cons_ne_nil d ds)
      rw [← hcat] at hroot hmem
      rw [computeRoot_concat, ScriptTree.root] at hroot
      simp only [ScriptTree.paths, List.mem_append, List.mem_map, Prod.mk.injEq,
        not_or, not_exists, not_and] at hmem
      split_ifs with ha hb
      · apply iha ha.1
        intro hm
        exact hmem.1 (l, (d :: ds).dropLast) hm rfl (by simp [ha.2])
      · apply ihb hb.1
        intro hm
        exact hmem.2 (l, (d :: ds).dropLast) hm rfl (by simp [hb.2])
      · apply CollisionWitness.guard_isSome
        refine ⟨?_, ?_⟩
        · intro heq
          have hsp : sortedPair (computeRoot leafHash branch l (d :: ds).dropLast)
              ((d :: ds).getLast (List.cons_ne_nil d ds)) =
              sortedPair (a.root leafHash branch) (b.root leafHash branch) :=
            Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj heq).2
          rcases (sortedPair_eq_iff _ _ _ _).mp hsp with h1 | h2
          · exact ha h1
          · exact hb h2
        · simpa only [tapBranch_eq_branch_sortedPair] using hroot

/-- Extractor form of Merkle binding. Any `(l, path)` that recomputes `t.root`
either belongs to `t.paths`, or `findCollision` extracts an explicit hash
collision witness from `t`, `l`, and `path`. -/
theorem mem_or_extract_of_computeRoot [DecidableEq L] (t : ScriptTree L) {l : L} {path : List T}
    (h : computeRoot leafHash branch l path = t.root leafHash branch) :
    (l, path) ∈ t.paths leafHash branch ∨
      ∃ w, findCollision leafHash branch t l path = some w ∧
        w.IsCollision leafHash branch := by
  by_cases hmem : (l, path) ∈ t.paths leafHash branch
  · exact Or.inl hmem
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (findCollision_complete t h hmem)
    exact Or.inr ⟨w, hw, findCollision_sound t hw⟩

/-- **Merkle binding**: with collision-free hashes, a leaf and path that
recompute the root of `t` are exactly one of `t`'s leaves with its path. -/
theorem mem_of_computeRoot (hleaf : Function.Injective leafHash)
    (hbranch : ∀ a b c d, branch a b = branch c d → a = c ∧ b = d)
    (hsep : ∀ l a b, leafHash l ≠ branch a b) (t : ScriptTree L) {l : L} {path : List T}
    (h : computeRoot leafHash branch l path = t.root leafHash branch) :
    (l, path) ∈ t.paths leafHash branch := by
  classical
  by_contra hmem
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (findCollision_complete t h hmem)
  exact CollisionWitness.not_isCollision hleaf hbranch hsep w (findCollision_sound t hw)

theorem ScriptTree.root_prop {P : T → Prop}
    (hleaf : ∀ l, P (leafHash l)) (hbranch : ∀ x y, P (branch x y)) :
    ∀ t : ScriptTree L, P (t.root leafHash branch)
  | .leaf l => hleaf l
  | .node a b => by
    simp only [ScriptTree.root, tapBranch]
    split_ifs <;> exact hbranch _ _

theorem computeRoot_prop {P : T → Prop}
    (hleaf : ∀ l, P (leafHash l)) (hbranch : ∀ x y, P (branch x y))
    (l : L) (path : List T) :
    P (computeRoot leafHash branch l path) := by
  induction path using List.reverseRecOn with
  | nil => exact hleaf l
  | append_singleton rest c _ =>
    rw [computeRoot_concat]
    unfold tapBranch
    split_ifs <;> exact hbranch _ _

/-- Every `.node a b c d` witness returned by `findCollision` draws `a`, `b`, `c`, `d`
from hash outputs and elements of `path`. -/
theorem findCollision_node_prop [DecidableEq L] {P : T → Prop}
    (hleaf : ∀ l, P (leafHash l)) (hbranch : ∀ x y, P (branch x y))
    (t : ScriptTree L) {l : L} {path : List T}
    (hpath : ∀ s ∈ path, P s) {a b c d : T}
    (hw : findCollision leafHash branch t l path = some (.node a b c d)) :
    P a ∧ P b ∧ P c ∧ P d := by
  have hsp {u v : T} (hu : P u) (hv : P v) :
      P (sortedPair u v).1 ∧ P (sortedPair u v).2 := by
    unfold sortedPair
    split_ifs
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩
  induction t generalizing path with
  | leaf l' =>
    unfold findCollision at hw
    split at hw <;>
      · obtain ⟨heq, -⟩ := CollisionWitness.guard_eq_some hw; cases heq
  | node ta tb iha ihb =>
    unfold findCollision at hw
    split at hw
    · obtain ⟨heq, -⟩ := CollisionWitness.guard_eq_some hw; cases heq
    · rename_i x₀ xs
      dsimp only at hw
      have hpath' : ∀ s ∈ (x₀ :: xs).dropLast, P s := fun s hs =>
        hpath s (List.dropLast_subset _ hs)
      split_ifs at hw
      · exact iha hpath' hw
      · exact ihb hpath' hw
      · obtain ⟨heq, -⟩ := CollisionWitness.guard_eq_some hw
        injection heq with ha' hb' hc' hd'
        subst ha' hb' hc' hd'
        have hp₁ := hsp (computeRoot_prop hleaf hbranch l (x₀ :: xs).dropLast)
          (hpath _ (List.getLast_mem (List.cons_ne_nil x₀ xs)))
        have hp₂ := hsp (ta.root_prop hleaf hbranch) (tb.root_prop hleaf hbranch)
        exact ⟨hp₁.1, hp₁.2, hp₂.1, hp₂.2⟩

omit [DecidableEq E] [DecidableEq X] in
/-- If the recomputed output key matches (same x and parity), the tweaks agree. -/
theorem tweak_eq_of_match {P : E} {t t' : ZMod n}
    (h0 : P + t.val • C.G ≠ 0) (h0' : P + t'.val • C.G ≠ 0)
    (hx : C.x (P + t.val • C.G) = C.x (P + t'.val • C.G))
    (hy : C.hasEvenY (P + t.val • C.G) = C.hasEvenY (P + t'.val • C.G)) : t = t' := by
  have := C.eq_of_x_eq h0 h0' hx hy
  rw [add_right_inj, ← mulG_eq_val_smul, ← mulG_eq_val_smul] at this
  exact C.mulG_injective this

/-- **Script-path binding**: if `q` is the output key committing to `root`
(or to no scripts, `root = none`), and `hash_TapTweak(p ‖ ·)` is injective,
then any leaf and path passing the control-block check recompute exactly
`root`. -/
theorem computeRoot_of_verifyScriptPath (tweak : X → Option T → ZMod n) {p q : X}
    (htweak : Function.Injective (tweak p)) {root : Option T} {parity : Bool}
    {l : L} {path : List T}
    (hQ : outputKey C tweak p root = some (q, parity))
    (hv : verifyScriptPath C leafHash branch tweak q parity p l path = true) :
    root = some (computeRoot leafHash branch l path) := by
  unfold outputKey at hQ
  unfold verifyScriptPath at hv
  split at hQ
  · cases hQ
  · rename_i P hP
    rw [hP] at hv
    dsimp only at hQ hv
    split_ifs at hQ with h0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hQ)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    obtain ⟨⟨h0', hx⟩, hy⟩ := hv
    exact htweak (tweak_eq_of_match C h0 h0' hx.symm hy.symm)

/-- **Only committed scripts can be spent**: with collision-free hashes, a
leaf passing the control-block check for an output committing to script tree
`t` is a leaf of `t`, with its own Merkle path. -/
theorem mem_of_verifyScriptPath (tweak : X → Option T → ZMod n) (t : ScriptTree L) {p q : X}
    (htweak : Function.Injective (tweak p)) (hleaf : Function.Injective leafHash)
    (hbranch : ∀ a b c d, branch a b = branch c d → a = c ∧ b = d)
    (hsep : ∀ l a b, leafHash l ≠ branch a b) {parity : Bool} {l : L} {path : List T}
    (hQ : outputKey C tweak p (some (t.root leafHash branch)) = some (q, parity))
    (hv : verifyScriptPath C leafHash branch tweak q parity p l path = true) :
    (l, path) ∈ t.paths leafHash branch :=
  mem_of_computeRoot hleaf hbranch hsep t
    (Option.some.inj (computeRoot_of_verifyScriptPath C tweak htweak hQ hv)).symm

/-- **Key-path-only outputs have no script path**: if the output key commits
to no script tree, no leaf passes the control-block check. -/
theorem verifyScriptPath_of_none (tweak : X → Option T → ZMod n) {p q : X}
    (htweak : Function.Injective (tweak p)) {parity : Bool} {l : L} {path : List T}
    (hQ : outputKey C tweak p none = some (q, parity)) :
    verifyScriptPath C leafHash branch tweak q parity p l path = false := by
  by_contra hv
  rw [Bool.not_eq_false] at hv
  cases computeRoot_of_verifyScriptPath C tweak htweak hQ hv

end Binding

end ScriptPath

end Taproot.BIP341
