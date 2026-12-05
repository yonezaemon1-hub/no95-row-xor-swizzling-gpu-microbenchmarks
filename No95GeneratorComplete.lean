import No95Census
import Lean

/-! Coverage of rank-three affine cosets by the finite phase generator.
The generator lists canonical sorted bases, and swaps preserve their span. -/
namespace No95

theorem span_mask_swap_first (a b c : Nat) :
    spanMask a b c = spanMask b a c := by
  simp only [spanMask, span8, List.foldl_cons, List.foldl_nil, Nat.zero_or]
  have hab : a ^^^ b = b ^^^ a := by ac_rfl
  have habc : a ^^^ b ^^^ c = b ^^^ a ^^^ c := by ac_rfl
  rw [habc, hab]
  ac_rfl

theorem span_mask_swap_last (a b c : Nat) :
    spanMask a b c = spanMask a c b := by
  simp only [spanMask, span8, List.foldl_cons, List.foldl_nil, Nat.zero_or]
  have hbc : b ^^^ c = c ^^^ b := by ac_rfl
  have habc : a ^^^ b ^^^ c = a ^^^ c ^^^ b := by ac_rfl
  rw [habc, hbc]
  ac_rfl

theorem canonical_basis_in_generator (a b c t : Nat)
    (ha : a < 32) (hb : b < 32) (hc : c < 32) (ht : t < 32)
    (hab : a < b) (hbc : b < c)
    (hind : (span8 a b c).eraseDups.length = 8) :
    translateMask (spanMask a b c) t ∈ affinePhaseMasks := by
  have hBasis : (a,b,c) ∈ basisTriples := by
    unfold basisTriples
    apply List.mem_flatMap.mpr
    refine ⟨a, List.mem_range.mpr ha, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨b, List.mem_filter.mpr ⟨List.mem_range.mpr hb, by simpa using hab⟩, ?_⟩
    apply List.mem_map.mpr
    refine ⟨c, ?_, rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hc, by simp [hbc, hind]⟩
  have hFlat : spanMask a b c ∈ flats := by
    simp only [flats, List.mem_eraseDups, List.mem_map]
    exact ⟨(a,b,c), hBasis, rfl⟩
  unfold affinePhaseMasks
  simp only [List.mem_eraseDups, List.mem_flatMap, List.mem_map]
  exact ⟨spanMask a b c, hFlat, t, List.mem_range.mpr ht, rfl⟩


-- A finite field F₂⁵ has precisely 32 elements. These checks establish
-- independence invariance under the adjacent transpositions of a basis.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rank_preserved_by_first_swap :
    (List.range 32).all (fun a =>
      (List.range 32).all (fun b =>
        (List.range 32).all (fun c =>
          decide ((span8 a b c).eraseDups.length =
            (span8 b a c).eraseDups.length)))) = true := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rank_preserved_by_last_swap :
    (List.range 32).all (fun a =>
      (List.range 32).all (fun b =>
        (List.range 32).all (fun c =>
          decide ((span8 a b c).eraseDups.length =
            (span8 a c b).eraseDups.length)))) = true := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem independent_basis_distinct :
    (List.range 32).all (fun a =>
      (List.range 32).all (fun b =>
        (List.range 32).all (fun c =>
          if (span8 a b c).eraseDups.length == 8 then
            a != b && a != c && b != c
          else true))) = true := by
  decide

end No95
