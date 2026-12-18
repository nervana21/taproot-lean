import Taproot.P2MR

/-!
# P2MR Byte Bridge and SHA-256 Reduction

Connects the abstract `ScriptTree` commitment and collision extractor in
`Taproot.P2MR` to byte exact BIP-341 and BIP-360 tagged hashing, taking
`sha256` as a parameter.

The byte level definitions `asciiBytes`, `encodeCompactSize`, `taggedHash`,
`tapLeafHash`, `bytesLe`, `tapBranchHash`, and `p2mrScriptPubKey` restate the
specification from `BtcPQSigs/Sha256.lean` in `crypto-bitcoin-pq-sigs-lean4`
by Ivan Bešević (MIT License).

Our reduction and `merkle_diff_leaf_implies_tapbranch_collision` in
`crypto-bitcoin-pq-sigs-lean4` prove different statements rather than one
subsuming the other. Their theorem compares any two equal depth paths and
includes a sibling swap case. Ours compares an arbitrary spend against the
committed `ScriptTree` at any depth (handling unequal leaf depths) and uses a
computable extractor `findCollision` plus `toSha256` to construct two explicit
inputs `x ≠ y` with `sha256 x = sha256 y` from the tree and the spend itself.

In `p2mr_bytes_mem_or_sha256_collision`, `hpath` requires every sibling hash
in `path` to have length 32 bytes. BIP-360 control blocks have byte length
`1 + 32 * m`, which enforces 32 byte siblings at parse time.
-/

namespace Taproot.P2MRBytes

open BIP341

/-- ASCII codepoints of `s` as byte values. -/
def asciiBytes (s : String) : List Nat :=
  s.toList.map Char.toNat

/-- Bitcoin `CompactSize` unsigned integer encoding (1, 3, 5, or 9 bytes). -/
def encodeCompactSize (n : Nat) : List Nat :=
  if n < 253 then
    [n]
  else if n ≤ 0xFFFF then
    [0xfd, n % 256, (n / 256) % 256]
  else if n ≤ 0xFFFFFFFF then
    [0xfe, n % 256, (n / 256) % 256, (n / 65536) % 256, (n / 16777216) % 256]
  else
    [ 0xff,
      n % 256, (n / 256) % 256, (n / 65536) % 256, (n / 16777216) % 256,
      (n / 4294967296) % 256, (n / 1099511627776) % 256,
      (n / 281474976710656) % 256, (n / 72057594037927936) % 256 ]

/-- BIP-340, BIP-341, and BIP-360 tagged hash `SHA256(SHA256(tag) || SHA256(tag) || msg)`. -/
def taggedHash (sha256 : List Nat → List Nat) (tag : String) (msg : List Nat) : List Nat :=
  let th := sha256 (asciiBytes tag)
  sha256 (th ++ th ++ msg)

/-- BIP-341 and BIP-360 `TapLeaf` hash. -/
def tapLeafHash (sha256 : List Nat → List Nat) (leafVersion : Nat) (script : List Nat) :
    List Nat :=
  taggedHash sha256 "TapLeaf" (leafVersion :: encodeCompactSize script.length ++ script)

/-- Serialized leaf payload hashed under `"TapLeaf"` for `(leafVersion, script)`. -/
def tapLeafMsg (leaf : Nat × List Nat) : List Nat :=
  leaf.1 :: encodeCompactSize leaf.2.length ++ leaf.2

/-- Uncurried `TapLeaf` hash on `(leafVersion, script)` pairs for `ScriptTree`. -/
def tapLeaf (sha256 : List Nat → List Nat) (leaf : Nat × List Nat) : List Nat :=
  tapLeafHash sha256 leaf.1 leaf.2

/-- Lexicographic comparison on byte lists. -/
def bytesLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a < b then true
    else if b < a then false
    else bytesLe as bs

/-- Unsorted `TapBranch` hash passed as `branch` to `BIP341.tapBranch`. -/
def rawTapBranch (sha256 : List Nat → List Nat) (a b : List Nat) : List Nat :=
  taggedHash sha256 "TapBranch" (a ++ b)

/-- BIP-341 and BIP-360 `TapBranch` hash with lexicographic child sorting. -/
def tapBranchHash (sha256 : List Nat → List Nat) (a b : List Nat) : List Nat :=
  if bytesLe a b then
    taggedHash sha256 "TapBranch" (a ++ b)
  else
    taggedHash sha256 "TapBranch" (b ++ a)

/-- BIP-360 P2MR `scriptPubKey` (`OP_2 = 0x52`, `PUSH32 = 0x20`, 32 byte Merkle root). -/
def p2mrScriptPubKey (merkleRoot : List Nat) : List Nat :=
  [0x52, 0x20] ++ merkleRoot

private theorem cons_le_cons_iff (x : Nat) (xs ys : List Nat) :
    x :: xs ≤ x :: ys ↔ xs ≤ ys := by
  refine ⟨fun h => ?_, List.cons_le_cons x⟩
  rw [le_iff_lt_or_eq] at h
  rcases h with hlt | heq
  · cases hlt with
    | rel hxx => exact absurd hxx (lt_irrefl x)
    | cons hlt' => exact le_of_lt hlt'
  · exact le_of_eq (List.cons.inj heq).2

/-- `bytesLe` agrees with Mathlib's lexicographic `LinearOrder` on `List Nat`. -/
theorem bytesLe_iff_le : ∀ a b : List Nat, bytesLe a b = true ↔ a ≤ b
  | [], [] => by simp [bytesLe]
  | [], b :: bs => by
    simp only [bytesLe, true_iff]
    exact le_of_lt (show ([] : List Nat) < b :: bs from List.Lex.nil)
  | a :: as, [] => by
    simp only [bytesLe, Bool.false_eq_true, false_iff, not_le]
    exact (List.Lex.nil : ([] : List Nat) < a :: as)
  | x :: xs, y :: ys => by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · simp only [bytesLe, hxy, ↓reduceIte, true_iff]
      exact le_of_lt (show x :: xs < y :: ys from List.Lex.rel hxy)
    · simp only [bytesLe, lt_irrefl, ↓reduceIte, cons_le_cons_iff]
      exact bytesLe_iff_le xs ys
    · have hnxy : ¬ x < y := asymm hyx
      simp only [bytesLe, hnxy, hyx, ↓reduceIte, Bool.false_eq_true, false_iff, not_le]
      exact (List.Lex.rel hyx : y :: ys < x :: xs)

/-- Sorted `tapBranchHash` equals `BIP341.tapBranch` instantiated with `rawTapBranch`. -/
theorem tapBranchHash_eq (sha256 : List Nat → List Nat) (a b : List Nat) :
    tapBranchHash sha256 a b = tapBranch (rawTapBranch sha256) a b := by
  unfold tapBranchHash tapBranch rawTapBranch
  by_cases h : a ≤ b
  · simp [(bytesLe_iff_le a b).mpr h, h]
  · have hb : bytesLe a b = false :=
      Bool.eq_false_iff.mpr (mt (bytesLe_iff_le a b).mp h)
    simp [hb, h]

/-- `BIP341.computeRoot` over `rawTapBranch` computes the exact fold of `tapBranchHash`. -/
theorem computeRoot_eq_foldl_tapBranchHash (sha256 : List Nat → List Nat)
    (l : Nat × List Nat) (path : List (List Nat)) :
    computeRoot (tapLeaf sha256) (rawTapBranch sha256) l path =
      path.foldl (tapBranchHash sha256) (tapLeaf sha256 l) := by
  have hfun : tapBranch (rawTapBranch sha256) = tapBranchHash sha256 := by
    funext a b
    exact (tapBranchHash_eq sha256 a b).symm
  simp [computeRoot, hfun]

/-! ### Reduction from Tagged Hash Collisions to Raw `sha256` Collisions -/

theorem encodeCompactSize_length (n : Nat) :
    (encodeCompactSize n).length =
      if n < 253 then 1
      else if n ≤ 0xFFFF then 3
      else if n ≤ 0xFFFFFFFF then 5
      else 9 := by
  unfold encodeCompactSize
  split_ifs <;> rfl

theorem encodeCompactSize_length_mono {m n : Nat} (h : m ≤ n) :
    (encodeCompactSize m).length ≤ (encodeCompactSize n).length := by
  rw [encodeCompactSize_length, encodeCompactSize_length]
  split_ifs <;> omega

/-- `v :: encodeCompactSize s.length ++ s` is injective in `(v, s)`. -/
theorem compactSize_msg_inj : Function.Injective tapLeafMsg := by
  rintro ⟨v₁, s₁⟩ ⟨v₂, s₂⟩ h
  simp only [tapLeafMsg, List.cons_append, List.cons.injEq] at h
  obtain ⟨rfl, hrest⟩ := h
  have hlen : (encodeCompactSize s₁.length).length + s₁.length =
      (encodeCompactSize s₂.length).length + s₂.length := by
    simpa only [List.length_append] using congrArg List.length hrest
  have hslen : s₁.length = s₂.length := by
    rcases Nat.lt_trichotomy s₁.length s₂.length with hlt | heq | hgt
    · have := encodeCompactSize_length_mono (Nat.le_of_lt hlt); omega
    · exact heq
    · have := encodeCompactSize_length_mono (Nat.le_of_lt hgt); omega
  rw [hslen] at hrest
  exact Prod.ext rfl (List.append_cancel_left hrest)

/-- Repeated 32 byte tag hash prefix `SHA256(tag) || SHA256(tag)`. -/
def tagPrefix (sha256 : List Nat → List Nat) (tag : String) : List Nat :=
  let th := sha256 (asciiBytes tag)
  th ++ th

/-- `.node` witnesses carry 32 byte child hashes. -/
def ValidNodeLengths : CollisionWitness (Nat × List Nat) (List Nat) → Prop
  | .leaf _ _ => True
  | .node a b c d => a.length = 32 ∧ b.length = 32 ∧ c.length = 32 ∧ d.length = 32
  | .sep _ _ _ => True

theorem findCollision_validNodeLengths (sha256 : List Nat → List Nat)
    (hlen : ∀ x, (sha256 x).length = 32)
    (t : ScriptTree (Nat × List Nat)) {l : Nat × List Nat} {path : List (List Nat)}
    (hpath : ∀ c ∈ path, c.length = 32)
    {w : CollisionWitness (Nat × List Nat) (List Nat)}
    (hw : findCollision (tapLeaf sha256) (rawTapBranch sha256) t l path = some w) :
    ValidNodeLengths w := by
  cases w with
  | leaf _ _ => trivial
  | sep _ _ _ => trivial
  | node a b c d =>
    exact findCollision_node_prop (P := fun s => s.length = 32)
      (fun _ => hlen _) (fun _ _ => hlen _) t hpath hw

/-- Turn a `TapLeaf`, `TapBranch`, or tag separation witness into two explicit `sha256` inputs. -/
def toSha256 (sha256 : List Nat → List Nat) :
    CollisionWitness (Nat × List Nat) (List Nat) → List Nat × List Nat
  | .leaf l l' =>
    (tagPrefix sha256 "TapLeaf" ++ tapLeafMsg l,
     tagPrefix sha256 "TapLeaf" ++ tapLeafMsg l')
  | .node a b c d =>
    (tagPrefix sha256 "TapBranch" ++ (a ++ b),
     tagPrefix sha256 "TapBranch" ++ (c ++ d))
  | .sep l a b =>
    if sha256 (asciiBytes "TapLeaf") = sha256 (asciiBytes "TapBranch") then
      (asciiBytes "TapLeaf", asciiBytes "TapBranch")
    else
      (tagPrefix sha256 "TapLeaf" ++ tapLeafMsg l,
       tagPrefix sha256 "TapBranch" ++ (a ++ b))

/-- Every valid `CollisionWitness` reduces to an explicit `sha256` collision `x ≠ y`. -/
theorem tagged_collision_to_sha256 (sha256 : List Nat → List Nat)
    (hlen : ∀ x, (sha256 x).length = 32)
    {w : CollisionWitness (Nat × List Nat) (List Nat)}
    (hvlen : ValidNodeLengths w)
    (hc : w.IsCollision (tapLeaf sha256) (rawTapBranch sha256)) :
    (toSha256 sha256 w).1 ≠ (toSha256 sha256 w).2 ∧
      sha256 (toSha256 sha256 w).1 = sha256 (toSha256 sha256 w).2 := by
  cases w with
  | leaf l l' =>
    obtain ⟨hne, heq⟩ := hc
    refine ⟨?_, heq⟩
    intro hin
    exact hne (compactSize_msg_inj (List.append_cancel_left hin))
  | node a b c d =>
    obtain ⟨hne, heq⟩ := hc
    obtain ⟨ha, -, hc_len, -⟩ := hvlen
    refine ⟨?_, heq⟩
    intro hin
    have hab : a ++ b = c ++ d := List.append_cancel_left hin
    obtain ⟨rfl, rfl⟩ := List.append_inj hab (ha.trans hc_len.symm)
    exact hne rfl
  | sep l a b =>
    dsimp only [toSha256]
    split_ifs with htag
    · exact ⟨by decide, htag⟩
    · refine ⟨?_, hc⟩
      intro hin
      have hin' : sha256 (asciiBytes "TapLeaf") ++
          (sha256 (asciiBytes "TapLeaf") ++ tapLeafMsg l) =
          sha256 (asciiBytes "TapBranch") ++
          (sha256 (asciiBytes "TapBranch") ++ (a ++ b)) := by
        simpa only [tagPrefix, List.append_assoc] using hin
      exact htag (List.append_inj hin' ((hlen _).trans (hlen _).symm)).1

/-- Byte level P2MR binding reduction. For any `ScriptTree` of `(leafVersion, script)`
leaves, if `sha256` outputs 32 bytes (`hlen`) and every sibling hash in `path`
is 32 bytes (`hpath`), then any spend `(l, path)` passing `P2MR.verifyScriptPath`
is either a committed leaf of `t` with its path, or `toSha256` applied to the
witness extracted by `findCollision` yields two explicit inputs `x ≠ y` with
`sha256 x = sha256 y`. -/
theorem p2mr_bytes_mem_or_sha256_collision
    (sha256 : List Nat → List Nat)
    (hlen : ∀ x, (sha256 x).length = 32)
    (t : ScriptTree (Nat × List Nat))
    {l : Nat × List Nat} {path : List (List Nat)}
    (hpath : ∀ c ∈ path, c.length = 32)
    (hv : P2MR.verifyScriptPath (tapLeaf sha256) (rawTapBranch sha256)
      (t.root (tapLeaf sha256) (rawTapBranch sha256)) l path = true) :
    (l, path) ∈ t.paths (tapLeaf sha256) (rawTapBranch sha256) ∨
      ∃ w,
        findCollision (tapLeaf sha256) (rawTapBranch sha256) t l path = some w ∧
        (toSha256 sha256 w).1 ≠ (toSha256 sha256 w).2 ∧
        sha256 (toSha256 sha256 w).1 = sha256 (toSha256 sha256 w).2 := by
  rcases P2MR.mem_or_extract_of_verifyScriptPath
      (tapLeaf sha256) (rawTapBranch sha256) t hv with hmem | ⟨w, hw, hc⟩
  · exact Or.inl hmem
  · obtain ⟨hne, hsha⟩ := tagged_collision_to_sha256 sha256 hlen
      (findCollision_validNodeLengths sha256 hlen t hpath hw) hc
    exact Or.inr ⟨w, hw, hne, hsha⟩

end Taproot.P2MRBytes
