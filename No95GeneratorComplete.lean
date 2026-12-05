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


theorem rank_swap_first_bounded (a b c : Nat)
    (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    (span8 a b c).eraseDups.length =
      (span8 b a c).eraseDups.length := by
  have h := rank_preserved_by_first_swap
  simp only [List.all_eq_true] at h
  simpa using h a (List.mem_range.mpr ha) b
    (List.mem_range.mpr hb) c (List.mem_range.mpr hc)

theorem rank_swap_last_bounded (a b c : Nat)
    (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    (span8 a b c).eraseDups.length =
      (span8 a c b).eraseDups.length := by
  have h := rank_preserved_by_last_swap
  simp only [List.all_eq_true] at h
  simpa using h a (List.mem_range.mpr ha) b
    (List.mem_range.mpr hb) c (List.mem_range.mpr hc)

theorem independent_basis_distinct_bounded (a b c : Nat)
    (ha : a < 32) (hb : b < 32) (hc : c < 32)
    (hind : (span8 a b c).eraseDups.length = 8) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have h := independent_basis_distinct
  simp only [List.all_eq_true] at h
  have he := h a (List.mem_range.mpr ha) b
    (List.mem_range.mpr hb) c (List.mem_range.mpr hc)
  simpa [hind, and_assoc] using he

/-- Every affine coset of the span of an arbitrary independent triple in
F₂⁵ appears in the 620-element phase list, without an ordering hypothesis
on the chosen basis. -/
theorem every_independent_affine_coset_generated (a b c t : Nat)
    (ha : a < 32) (hb : b < 32) (hc : c < 32) (ht : t < 32)
    (hind : (span8 a b c).eraseDups.length = 8) :
    translateMask (spanMask a b c) t ∈ affinePhaseMasks := by
  obtain ⟨hneab, hneac, hnebc⟩ :=
    independent_basis_distinct_bounded a b c ha hb hc hind
  by_cases hab : a < b
  · by_cases hbc : b < c
    · exact canonical_basis_in_generator a b c t ha hb hc ht hab hbc hind
    · have hcb : c < b := by omega
      by_cases hac : a < c
      · have hr : (span8 a c b).eraseDups.length = 8 := by
          rw [← rank_swap_last_bounded a b c ha hb hc]
          exact hind
        rw [span_mask_swap_last a b c]
        exact canonical_basis_in_generator a c b t ha hc hb ht hac hcb hr
      · have hca : c < a := by omega
        have hr1 : (span8 a c b).eraseDups.length = 8 := by
          rw [← rank_swap_last_bounded a b c ha hb hc]
          exact hind
        have hr2 : (span8 c a b).eraseDups.length = 8 := by
          rw [← rank_swap_first_bounded a c b ha hc hb]
          exact hr1
        rw [span_mask_swap_last a b c, span_mask_swap_first a c b]
        exact canonical_basis_in_generator c a b t hc ha hb ht hca hab hr2
  · have hba : b < a := by omega
    by_cases hac : a < c
    · have hr : (span8 b a c).eraseDups.length = 8 := by
        rw [← rank_swap_first_bounded a b c ha hb hc]
        exact hind
      rw [span_mask_swap_first a b c]
      exact canonical_basis_in_generator b a c t hb ha hc ht hba hac hr
    · have hca : c < a := by omega
      by_cases hbc : b < c
      · have hr1 : (span8 b a c).eraseDups.length = 8 := by
          rw [← rank_swap_first_bounded a b c ha hb hc]
          exact hind
        have hr2 : (span8 b c a).eraseDups.length = 8 := by
          rw [← rank_swap_last_bounded b a c hb ha hc]
          exact hr1
        rw [span_mask_swap_first a b c, span_mask_swap_last b a c]
        exact canonical_basis_in_generator b c a t hb hc ha ht hbc hca hr2
      · have hcb : c < b := by omega
        have hr1 : (span8 b a c).eraseDups.length = 8 := by
          rw [← rank_swap_first_bounded a b c ha hb hc]
          exact hind
        have hr2 : (span8 b c a).eraseDups.length = 8 := by
          rw [← rank_swap_last_bounded b a c hb ha hc]
          exact hr1
        have hr3 : (span8 c b a).eraseDups.length = 8 := by
          rw [← rank_swap_first_bounded b c a hb hc ha]
          exact hr2
        rw [span_mask_swap_first a b c, span_mask_swap_last b a c,
          span_mask_swap_first b c a]
        exact canonical_basis_in_generator c b a t hc hb ha ht hcb hba hr3


/-- A rank-three affine phase in the fixed five-bit space: the coset of
three independent F₂ vectors, encoded by the eight distinct XOR sums. -/
def IsRankThreeAffinePhase (phase : Nat) : Prop :=
  ∃ a b c t : Nat, a < 32 ∧ b < 32 ∧ c < 32 ∧ t < 32 ∧
    (span8 a b c).eraseDups.length = 8 ∧
    phase = translateMask (spanMask a b c) t

/-- Completeness of the 620-mask generator for every rank-three affine
phase in F₂⁵, independent of the choice or ordering of a basis. -/
theorem all_rank_three_affine_phases_generated (phase : Nat)
    (hAffine : IsRankThreeAffinePhase phase) :
    phase ∈ affinePhaseMasks := by
  rcases hAffine with ⟨a, b, c, t, ha, hb, hc, ht, hind, rfl⟩
  exact every_independent_affine_coset_generated a b c t
    ha hb hc ht hind

end No95
