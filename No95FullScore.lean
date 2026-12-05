import No95FinalBridge

/-! The exact four-row local multiplicity score in the 128-bit model. -/
namespace No95

def paperFourRowScore (phase : Nat) (inv : Nat → Nat → Nat) : Nat :=
  (List.range 8).foldl (fun total g =>
    total + (((List.range 4).filter
      (fun r => phase.testBit (8*r + inv r g))).length - 1)) 0

private theorem four_row_filter_two (c s : Nat) (hc : c < 4)
    (hs : s < 4) (hne : c ≠ s) (p : Nat → Bool)
    (hOther : ∀ r, r < 4 → r ≠ c → r ≠ s → p r = false) :
    ((List.range 4).filter p).length =
      (if p c then 1 else 0) + (if p s then 1 else 0) := by
  have hcCases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  have hsCases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hcCases with rfl | rfl | rfl | rfl <;>
    rcases hsCases with rfl | rfl | rfl | rfl <;>
    simp_all [List.range, List.filter_cons]

theorem paper_four_row_score_eq_two
    (phase c s : Nat) (inv : Nat → Nat → Nat)
    (hc : c < 4) (hs : s < 4) (hne : c ≠ s)
    (hBound : ∀ r g, inv r g < 8)
    (hEmpty : ∀ r, r < 4 → r ≠ c → r ≠ s →
      logicalSlice phase r = []) :
    paperFourRowScore phase inv =
      paperTwoRowScore
        (fun g => phase.testBit (8*c + inv c g))
        (fun g => phase.testBit (8*s + inv s g)) := by
  have hOther (g r : Nat) (hr : r < 4) (hrc : r ≠ c)
      (hrs : r ≠ s) :
      phase.testBit (8*r + inv r g) = false := by
    by_contra hp
    have hp' : phase.testBit (8*r + inv r g) = true := by
      cases hb : phase.testBit (8*r + inv r g) <;> simp_all
    have hm : inv r g ∈ logicalSlice phase r := by
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (hBound r g), hp'⟩
    rw [hEmpty r hr hrc hrs] at hm
    cases hm
  have hLocal (g : Nat) :
      ((List.range 4).filter
        (fun r => phase.testBit (8*r + inv r g))).length - 1 =
      localTwoRowExcess
        (phase.testBit (8*c + inv c g))
        (phase.testBit (8*s + inv s g)) := by
    rw [four_row_filter_two c s hc hs hne _ (hOther g)]
    rfl
  unfold paperFourRowScore paperTwoRowScore
  congr 1
  funext total g
  rw [hLocal g]

end No95
