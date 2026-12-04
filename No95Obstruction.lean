import Lean
import No95Lean

/-!
The elementary obstruction used for the exceptional two-phase profiles.
The shared logical half has four distinct physical groups. The other row's
two complementary halves partition the physical groups under a row bijection.
Every group of the shared half is therefore duplicated in exactly one phase.
-/
namespace No95

theorem split_intersections (shared : List Nat) (inOtherHalf : Nat → Bool) :
    (shared.filter inOtherHalf).length +
      (shared.filter (fun g => !inOtherHalf g)).length = shared.length := by
  induction shared with
  | nil => rfl
  | cons g rest ih =>
      cases h : inOtherHalf g <;> simp [h] <;> omega

theorem half_row_constant_excess (shared : List Nat)
    (hShared : shared.length = 4) (inOtherHalf : Nat → Bool) :
    (shared.filter inOtherHalf).length +
      (shared.filter (fun g => !inOtherHalf g)).length = 4 := by
  rw [split_intersections, hShared]

theorem half_row_not_both_conflict_free (shared : List Nat)
    (hShared : shared.length = 4) (inOtherHalf : Nat → Bool) :
    ¬ ((shared.filter inOtherHalf).length = 0 ∧
       (shared.filter (fun g => !inOtherHalf g)).length = 0) := by
  intro ⟨hFirst, hSecond⟩
  have h := half_row_constant_excess shared hShared inOtherHalf
  simp [hFirst, hSecond] at h

-- A globally affine F₂ map has vanishing parallelogram difference.
-- The displayed quadratic map violates it on row bit r₁ and column bit x₁.
theorem quadratic_not_globally_affine :
    quadratic 0 ^^^ quadratic 16 ^^^ quadratic 2 ^^^ quadratic 18 ≠ 0 := by
  decide

theorem quadratic_degree_two_formula :
    (List.range 32).all (fun z =>
      quadratic z ==
        (z % 8 ^^^
          (((z / 16 % 2) * (z / 2 % 2)) ^^^
           ((z / 16 % 2) * (z / 8 % 2))))) = true := by
  decide

end No95
