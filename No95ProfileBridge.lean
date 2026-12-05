import No95PairCertificate
import No95Obstruction

/-!
An explicit logical-row witness for each certified exceptional phase pair.
The occupied common row has identical four-column slices. The other row has
two disjoint four-column slices whose union is all eight columns.
-/
namespace No95

def logicalSlice (phase row : Nat) : List Nat :=
  (List.range 8).filter (fun x => phase.testBit (8 * row + x))

def hasComplementaryRowWitness (a b : Nat) : Bool :=
  (List.range 4).any (fun common =>
    (List.range 4).any (fun split =>
      common != split &&
      (logicalSlice a common).length == 4 &&
      logicalSlice a common == logicalSlice b common &&
      (logicalSlice a split).length == 4 &&
      (logicalSlice b split).length == 4 &&
      (logicalSlice a split ++ logicalSlice b split).eraseDups.length == 8 &&
      (List.range 4).all (fun r =>
        if r != common && r != split then
          logicalSlice a r == [] && logicalSlice b r == []
        else true)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem every_exception_has_complementary_row_witness :
    exceptionalPairs.all (fun (i,j) =>
      hasComplementaryRowWitness (certifiedPhase i) (certifiedPhase j)) = true := by
  decide

-- For any physical four-group images of those logical halves, the paper's
-- duplicate-excess score is constant. This theorem keeps the two hypotheses
-- visible; proving that every row-bijective map induces these masks is a
-- separate representation lemma.
theorem witnessed_pair_mask_score (i j shared other : Nat)
    (hPair : (i,j) ∈ exceptionalPairs)
    (hShared : shared < 256) (hOther : other < 256)
    (hSharedFour : (maskBlocks shared).length = 4)
    (hOtherFour : (maskBlocks other).length = 4) :
    hasComplementaryRowWitness (certifiedPhase i) (certifiedPhase j) = true ∧
      twoPhaseHalfExcess shared other = 4 := by
  have h := every_exception_has_complementary_row_witness
  simp only [List.all_eq_true] at h
  exact ⟨h (i,j) hPair,
    any_four_group_masks_constant_excess shared other hShared hOther hSharedFour hOtherFour⟩

end No95
