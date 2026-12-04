import No95Obstruction

/-!
An arbitrary row bijection is represented by its inverse map on the eight
physical groups. A permutation of the eight logical columns takes every
logical four-column half to exactly four physical groups.
-/
namespace No95

theorem perm_filter_length {xs ys : List Nat} (h : xs.Perm ys)
    (p : Nat → Bool) : (xs.filter p).length = (ys.filter p).length := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
      cases hx : p x <;> simp [hx, ih]
  | swap x y rest =>
      cases hx : p x <;> cases hy : p y <;> simp [hx, hy] <;> omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem length_filter_comp_map (xs : List Nat) (f : Nat → Nat)
    (p : Nat → Bool) :
    (xs.filter (fun x => p (f x))).length =
      ((xs.map f).filter p).length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      cases hx : p (f x) <;> simp [hx, ih]

def inverseOccupied (inv : Nat → Nat) (logicalHalf : Nat → Bool) : List Nat :=
  (List.range 8).filter (fun g => logicalHalf (inv g))

theorem inverse_half_has_four_groups (inv : Nat → Nat)
    (hPerm : ((List.range 8).map inv).Perm (List.range 8))
    (logicalHalf : Nat → Bool)
    (hHalf : ((List.range 8).filter logicalHalf).length = 4) :
    (inverseOccupied inv logicalHalf).length = 4 := by
  unfold inverseOccupied
  rw [length_filter_comp_map]
  exact (perm_filter_length hPerm logicalHalf).trans hHalf

theorem arbitrary_two_row_overlap_constant
    (invCommon invOther : Nat → Nat)
    (hCommonPerm : ((List.range 8).map invCommon).Perm (List.range 8))
    (commonHalf otherHalf : Nat → Bool)
    (hCommonHalf : ((List.range 8).filter commonHalf).length = 4) :
    let shared := inverseOccupied invCommon commonHalf
    (shared.filter (fun g => otherHalf (invOther g))).length +
      (shared.filter (fun g => !otherHalf (invOther g))).length = 4 := by
  dsimp
  exact half_row_constant_excess _
    (inverse_half_has_four_groups invCommon hCommonPerm commonHalf hCommonHalf)
    (fun g => otherHalf (invOther g))

-- With at most one block from each occupied row per physical group, the
-- paper's local max(0, multiplicity - 1) is one exactly when both rows use it.
def localTwoRowExcess (common other : Bool) : Nat :=
  (if common then 1 else 0) + (if other then 1 else 0) - 1

theorem local_two_row_excess_eq_duplicate (common other : Bool) :
    localTwoRowExcess common other =
      (if common && other then 1 else 0) := by
  cases common <;> cases other <;> decide

def twoRowDuplicateScore (common other : Nat → Bool) : Nat :=
  ((List.range 8).filter (fun g => common g && other g)).length

theorem filter_filter_length (xs : List Nat) (p q : Nat → Bool) :
    ((xs.filter p).filter q).length =
      (xs.filter (fun x => p x && q x)).length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      cases hp : p x <;> cases hq : q x <;>
        simp [hp, hq, Bool.and_comm]

theorem arbitrary_two_row_duplicate_score
    (invCommon invOther : Nat → Nat)
    (hCommonPerm : ((List.range 8).map invCommon).Perm (List.range 8))
    (commonHalf otherHalf : Nat → Bool)
    (hCommonHalf : ((List.range 8).filter commonHalf).length = 4) :
    let common := fun g => commonHalf (invCommon g)
    let other := fun g => otherHalf (invOther g)
    twoRowDuplicateScore common other +
      twoRowDuplicateScore common (fun g => !other g) = 4 := by
  dsimp
  have h := arbitrary_two_row_overlap_constant
    invCommon invOther hCommonPerm commonHalf otherHalf hCommonHalf
  dsimp at h
  unfold twoRowDuplicateScore
  rw [← filter_filter_length, ← filter_filter_length]
  exact h

end No95
