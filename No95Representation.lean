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

end No95
