import No95Representation

/-! The exact four-row local multiplicity score in the 128-bit model. -/
namespace No95

def logicalSliceFour (phase row : Nat) : List Nat :=
  (List.range 8).filter (fun x => phase.testBit (8 * row + x))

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
  rw [show List.range 4 = [0, 1, 2, 3] from by decide]
  have hp0 : 0 ≠ c → 0 ≠ s → p 0 = false := hOther 0 (by decide)
  have hp1 : 1 ≠ c → 1 ≠ s → p 1 = false := hOther 1 (by decide)
  have hp2 : 2 ≠ c → 2 ≠ s → p 2 = false := hOther 2 (by decide)
  have hp3 : 3 ≠ c → 3 ≠ s → p 3 = false := hOther 3 (by decide)
  rcases hcCases with rfl | rfl | rfl | rfl <;>
    rcases hsCases with rfl | rfl | rfl | rfl <;>
    cases h0 : p 0 <;> cases h1 : p 1 <;>
      cases h2 : p 2 <;> cases h3 : p 3 <;>
      simp_all [List.filter_cons, Nat.add_comm]

theorem paper_four_row_score_eq_two
    (phase c s : Nat) (inv : Nat → Nat → Nat)
    (hc : c < 4) (hs : s < 4) (hne : c ≠ s)
    (hBound : ∀ r g, inv r g < 8)
    (hEmpty : ∀ r, r < 4 → r ≠ c → r ≠ s →
      logicalSliceFour phase r = []) :
    paperFourRowScore phase inv =
      paperTwoRowScore
        (fun g => phase.testBit (8*c + inv c g))
        (fun g => phase.testBit (8*s + inv s g)) := by
  have hOther (g r : Nat) (hr : r < 4) (hrc : r ≠ c)
      (hrs : r ≠ s) :
      phase.testBit (8*r + inv r g) = false := by
    cases hb : phase.testBit (8*r + inv r g) with
    | false => rfl
    | true =>
      have hm : inv r g ∈ logicalSliceFour phase r := by
        exact List.mem_filter.mpr ⟨List.mem_range.mpr (hBound r g), hb⟩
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
  have hf (xs : List Nat) (acc : Nat) :
      xs.foldl (fun total g => total +
        (((List.range 4).filter
          (fun r => phase.testBit (8*r + inv r g))).length - 1)) acc =
      xs.foldl (fun total g => total +
        localTwoRowExcess
          (phase.testBit (8*c + inv c g))
          (phase.testBit (8*s + inv s g))) acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [hLocal x]
      exact ih _
  exact hf (List.range 8) 0

end No95
