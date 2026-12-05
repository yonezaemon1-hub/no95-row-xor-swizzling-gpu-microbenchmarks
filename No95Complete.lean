import No95FinalBridge
import No95FullScore

/-! The 168 exceptional pairs have exactly four total duplicate excess
in the original four-row, eight-group multiplicity objective, for every
row-bijective layout represented by bounded inverse permutations. -/
namespace No95

def fullBridgeConditions (a b : Nat) : Bool :=
  let c := commonRowIndex a b
  let s := splitRowIndex a b
  Bool.and ((decide (c < 4) && decide (s < 4)) && decide (c ≠ s))
    ((List.range 4).all (fun r =>
      if r != c && r != s then
        (logicalSlice a r == []) && (logicalSlice b r == [])
      else true))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem all_exceptions_have_full_bridge_conditions :
    exceptionalPairs.all (fun (i,j) =>
      fullBridgeConditions (certifiedPhase i) (certifiedPhase j)) = true := by
  decide

theorem full_bridge_conditions_elim (a b : Nat)
    (h : fullBridgeConditions a b = true) :
    let c := commonRowIndex a b
    let s := splitRowIndex a b
    c < 4 ∧ s < 4 ∧ c ≠ s ∧
    (∀ r, r < 4 → r ≠ c → r ≠ s →
      logicalSliceFour a r = []) ∧
    (∀ r, r < 4 → r ≠ c → r ≠ s →
      logicalSliceFour b r = []) := by
  dsimp
  unfold fullBridgeConditions at h
  have andTrue (p q : Bool) (hpq : (p && q) = true) :
      p = true ∧ q = true := by
    cases p <;> cases q <;> simp_all
  obtain ⟨hHead, hTail⟩ := andTrue _ _ h
  obtain ⟨hBounds, hNe⟩ := andTrue _ _ hHead
  obtain ⟨hC, hS⟩ := andTrue _ _ hBounds
  have hc : commonRowIndex a b < 4 := by simpa using hC
  have hs : splitRowIndex a b < 4 := by simpa using hS
  have hn : commonRowIndex a b ≠ splitRowIndex a b := by simpa using hNe
  refine ⟨hc, hs, hn, ?_, ?_⟩
  · intro r hr hrc hrs
    have hm : r ∈ List.range 4 := by simpa using hr
    have he := (List.all_eq_true.mp hTail) r hm
    simp [hrc, hrs] at he
    simpa [logicalSliceFour, logicalSlice] using he.1
  · intro r hr hrc hrs
    have hm : r ∈ List.range 4 := by simpa using hr
    have he := (List.all_eq_true.mp hTail) r hm
    simp [hrc, hrs] at he
    simpa [logicalSliceFour, logicalSlice] using he.2

theorem every_exception_full_four_row_score (i j : Nat)
    (hPair : (i,j) ∈ exceptionalPairs)
    (inv : Nat → Nat → Nat)
    (hPerm : ((List.range 8).map
      (inv (commonRowIndex (certifiedPhase i) (certifiedPhase j)))).Perm
      (List.range 8))
    (hBound : ∀ r g, inv r g < 8) :
    paperFourRowScore (certifiedPhase i) inv +
      paperFourRowScore (certifiedPhase j) inv = 4 := by
  have hAll := all_exceptions_have_full_bridge_conditions
  simp only [List.all_eq_true] at hAll
  obtain ⟨hc, hs, hn, ha, hb⟩ :=
    full_bridge_conditions_elim (certifiedPhase i) (certifiedPhase j)
      (hAll (i,j) hPair)
  let a := certifiedPhase i
  let b := certifiedPhase j
  let c := commonRowIndex a b
  let s := splitRowIndex a b
  change paperFourRowScore a inv + paperFourRowScore b inv = 4
  rw [paper_four_row_score_eq_two a c s inv hc hs hn hBound ha,
    paper_four_row_score_eq_two b c s inv hc hs hn hBound hb]
  exact every_exception_inverse_row_score i j hPair inv hPerm hBound

end No95
