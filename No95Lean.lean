import Init

/-!
Research No.95: the fixed three-phase 4-row, 8-group calculation.

This file checks the concrete quadratic witness and the exact minimum over
the 512 normalized row-XOR layouts. It does not formalize the enumeration
of all 620 affine phases or the classification of their 191,890 pairs.

The phases are encoded as z = 8*r+x, with r in 0..3 and x in 0..7.
For a list of eight blocks, excess = 8 minus the number of distinct groups.
No GPU timing or hardware claim is part of the theorem statements.
-/

namespace No95

def phaseA : List Nat := [1, 4, 11, 14, 19, 22, 25, 28]
def phaseB : List Nat := [2, 7, 8, 13, 17, 20, 27, 30]
def phaseC : List Nat := [3, 7, 9, 13, 19, 23, 25, 29]
def phases : List (List Nat) := [phaseA, phaseB, phaseC]

-- In F₂⁵, ternary-XOR closure characterizes an affine subset.
-- This finite certificate checks the displayed lists directly.
def ternaryClosed (p : List Nat) : Bool :=
  p.all (fun a => p.all (fun b => p.all (fun c => p.contains (a ^^^ b ^^^ c))))

theorem displayed_phases_ternary_closed :
    phases.all (fun p => p.length == 8 && p.eraseDups.length == 8 && ternaryClosed p) = true := by
  decide

def excess (g : Nat → Nat) (p : List Nat) : Nat :=
  8 - ((p.map g).eraseDups).length

def totalExcess (g : Nat → Nat) : Nat :=
  (phases.map (excess g)).foldl (· + ·) 0

-- This is the paper's Q(r,x) = x XOR (r₁ AND (x₁ XOR r₀)).
def quadratic (z : Nat) : Nat :=
  let r := z / 8
  let x := z % 8
  x ^^^ ((r / 2 % 2) * ((x / 2 % 2) ^^^ (r % 2)))

-- n encodes (c₁,c₂,c₃) in base eight; c₀ = 0.
def normalizedXor (n z : Nat) : Nat :=
  let r := z / 8
  let x := z % 8
  let c := if r == 0 then 0
    else if r == 1 then n % 8
    else if r == 2 then n / 8 % 8
    else n / 64 % 8
  x ^^^ c

-- n encodes all four offsets c₀,c₁,c₂,c₃ in base eight (0 <= n < 4096).
def anyRowXor (n z : Nat) : Nat :=
  let r := z / 8
  let x := z % 8
  let c := if r == 0 then n % 8
    else if r == 1 then n / 8 % 8
    else if r == 2 then n / 64 % 8
    else n / 512 % 8
  x ^^^ c

-- All four row restrictions of Q have eight different images.
theorem quadratic_rows_bijective :
    (List.range 4).all (fun r =>
      (((List.range 8).map (fun x => quadratic (8*r+x))).eraseDups.length == 8)) = true := by
  decide

-- The explicit three phases have zero excess under Q.
theorem quadratic_zero : totalExcess quadratic = 0 := by
  decide

-- The paper's shift tuple (0,3,0,3), encoded as 3 + 64*3 = 195.
theorem xor_four_attained : totalExcess (normalizedXor 195) = 4 := by
  decide

-- Exhaustive proof of the lower bound within the normalized 512 layouts.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem normalized_xor_min_four :
    (List.range 512).all (fun n => decide (4 ≤ totalExcess (normalizedXor n))) = true := by
  decide

-- This avoids treating normalization by a common shift as an unproved axiom.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem all_row_xor_min_four :
    (List.range 4096).all (fun n => decide (4 ≤ totalExcess (anyRowXor n))) = true := by
  decide

end No95
