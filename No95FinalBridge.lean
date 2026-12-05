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

end No95
