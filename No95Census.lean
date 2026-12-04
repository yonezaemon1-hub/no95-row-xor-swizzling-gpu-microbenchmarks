import No95Lean

/-!
The paper's affine-phase generator, formalized as finite computation.
The five-bit word z encodes a row (two bits) and a column (three bits).
Every independent ordered triple a<b<c spans eight points over F₂.
The four cosets of each 3-space appear among its 32 translations.
-/

namespace No95

def span8 (a b c : Nat) : List Nat :=
  [0, a, b, c, a ^^^ b, a ^^^ c, b ^^^ c, a ^^^ b ^^^ c]

def basisTriples : List (Nat × Nat × Nat) :=
  (List.range 32).flatMap (fun a =>
    ((List.range 32).filter (fun b => a < b)).flatMap (fun b =>
      (((List.range 32).filter (fun c => b < c && (span8 a b c).eraseDups.length == 8)).map
        (fun c => (a, b, c)))))

def spanMask (a b c : Nat) : Nat :=
  (span8 a b c).foldl (fun mask x => mask ||| (1 <<< x)) 0

def flats : List Nat :=
  (basisTriples.map (fun ⟨a, b, c⟩ => spanMask a b c)).eraseDups

def translateMask (mask t : Nat) : Nat :=
  (List.range 32).foldl (fun acc x =>
    if mask.testBit x then acc ||| (1 <<< (x ^^^ t)) else acc) 0

def affinePhaseMasks : List Nat :=
  (flats.flatMap (fun mask => (List.range 32).map (translateMask mask))).eraseDups

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem independent_three_space_count : flats.length = 155 := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem affine_phase_count : affinePhaseMasks.length = 620 := by
  decide

end No95
