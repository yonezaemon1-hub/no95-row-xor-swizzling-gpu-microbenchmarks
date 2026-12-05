import No95PairCertificate
import No95Representation

/-!
Deterministic row witnesses for all 168 certified exceptional phase pairs.
The common and complementary rows are selected from the proved row profile.
-/
namespace No95

def logicalSlice (phase row : Nat) : List Nat :=
  (List.range 8).filter (fun x => phase.testBit (8 * row + x))

def commonRowIndex (a b : Nat) : Nat :=
  ((List.range 4).filter (fun r => pairProfile a b r == (4,4,4))).headD 0

def splitRowIndex (a b : Nat) : Nat :=
  ((List.range 4).filter (fun r => pairProfile a b r == (4,4,0))).headD 0

def rowBridgeConditions (a b : Nat) : Bool :=
  let c := commonRowIndex a b
  let s := splitRowIndex a b
  c < 4 && s < 4 && c != s &&
  (logicalSlice a c).length == 4 &&
  (List.range 8).all (fun x =>
    a.testBit (8*c+x) == b.testBit (8*c+x)) &&
  (List.range 8).all (fun x =>
    b.testBit (8*s+x) == !a.testBit (8*s+x)) &&
  (List.range 4).all (fun r =>
    if r != c && r != s then
      logicalSlice a r == [] && logicalSlice b r == []
    else true)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem all_exceptions_have_row_bridge_conditions :
    exceptionalPairs.all (fun (i,j) =>
      rowBridgeConditions (certifiedPhase i) (certifiedPhase j)) = true := by
  decide


def scoreBridgeConditions (a b : Nat) : Bool :=
  let c := commonRowIndex a b
  let s := splitRowIndex a b
  Bool.and ((logicalSlice a c).length == 4)
    (Bool.and
      ((List.range 8).all (fun x =>
        a.testBit (8*c+x) == b.testBit (8*c+x)))
      ((List.range 8).all (fun x =>
        b.testBit (8*s+x) == !a.testBit (8*s+x))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem all_exceptions_have_score_bridge_conditions :
    exceptionalPairs.all (fun (i,j) =>
      scoreBridgeConditions (certifiedPhase i) (certifiedPhase j)) = true := by
  decide

theorem score_bridge_conditions_elim (a b : Nat)
    (h : scoreBridgeConditions a b = true) :
    (logicalSlice a (commonRowIndex a b)).length = 4 ∧
    (∀ x, x < 8 →
      a.testBit (8 * commonRowIndex a b + x) =
        b.testBit (8 * commonRowIndex a b + x)) ∧
    (∀ x, x < 8 →
      b.testBit (8 * splitRowIndex a b + x) =
        !a.testBit (8 * splitRowIndex a b + x)) := by
  unfold scoreBridgeConditions at h
  have andTrue (p q : Bool) (hpq : (p && q) = true) :
      p = true ∧ q = true := by
    cases p <;> cases q <;> simp_all
  obtain ⟨hFour, hRest⟩ := andTrue _ _ h
  obtain ⟨hSame, hComplement⟩ := andTrue _ _ hRest
  constructor
  · simpa [logicalSlice] using hFour
  constructor
  · intro x hx
    have hm : x ∈ List.range 8 := by simpa using hx
    have he := (List.all_eq_true.mp hSame) x hm
    simpa using he
  · intro x hx
    have hm : x ∈ List.range 8 := by simpa using hx
    have he := (List.all_eq_true.mp hComplement) x hm
    simpa using he

theorem every_exception_inverse_row_score (i j : Nat)
    (hPair : (i,j) ∈ exceptionalPairs)
    (inv : Nat → Nat → Nat)
    (hPerm : ((List.range 8).map
      (inv (commonRowIndex (certifiedPhase i) (certifiedPhase j)))).Perm
      (List.range 8))
    (hBound : ∀ r g, inv r g < 8) :
    let a := certifiedPhase i
    let b := certifiedPhase j
    let c := commonRowIndex a b
    let s := splitRowIndex a b
    paperTwoRowScore
        (fun g => a.testBit (8*c + inv c g))
        (fun g => a.testBit (8*s + inv s g)) +
      paperTwoRowScore
        (fun g => b.testBit (8*c + inv c g))
        (fun g => b.testBit (8*s + inv s g)) = 4 := by
  dsimp
  have hAll := all_exceptions_have_score_bridge_conditions
  simp only [List.all_eq_true] at hAll
  obtain ⟨hFour, hSame, hComplement⟩ :=
    score_bridge_conditions_elim (certifiedPhase i) (certifiedPhase j)
      (hAll (i,j) hPair)
  exact phase_profile_inverse_score
    (certifiedPhase i) (certifiedPhase j)
    (commonRowIndex (certifiedPhase i) (certifiedPhase j))
    (splitRowIndex (certifiedPhase i) (certifiedPhase j))
    (inv (commonRowIndex (certifiedPhase i) (certifiedPhase j)))
    (inv (splitRowIndex (certifiedPhase i) (certifiedPhase j)))
    hPerm (fun g => hBound _ g) (fun g => hBound _ g)
    hSame hComplement hFour

end No95
