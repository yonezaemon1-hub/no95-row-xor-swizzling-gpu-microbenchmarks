import No95AffineDegree
import No95FullScore
import Lean

namespace No95

private theorem unique_groups (xs : List Nat) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | x :: rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, unique_groups _⟩
    simp
termination_by xs.length
decreasing_by have := List.length_filter_le (fun y => !(y == x)) rest; simp; omega

private theorem sum_add (gs : List Nat) (f h : Nat → Nat) :
    (gs.map (fun u => f u + h u)).sum = (gs.map f).sum + (gs.map h).sum := by
  induction gs with
  | nil => rfl
  | cons u us ih => simp [ih]; omega

private theorem indicators (gs : List Nat) (x : Nat) :
    (gs.map (fun u => if x == u then 1 else 0)).sum = gs.count x := by
  induction gs with
  | nil => rfl
  | cons u rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases h : x = u
    · subst u; simp [Nat.add_comm]
    · simp [h, List.count_cons_of_ne (Ne.symm h)]

private theorem count_total (gs xs : List Nat) (hn : gs.Nodup) (hs : xs ⊆ gs) :
    (gs.map (fun u => xs.count u)).sum = xs.length := by
  induction xs with
  | nil =>
    simp only [List.count_nil, List.length_nil]
    clear hs hn
    induction gs <;> simp [*]
  | cons x rest ih =>
    have hx := hn.count_of_mem (hs (List.mem_cons_self ..))
    have ht := ih (fun _ h => hs (List.mem_cons_of_mem _ h))
    simp only [List.count_cons, List.length_cons]
    rw [sum_add, indicators, hx, ht]

private theorem discount (gs xs : List Nat) :
    (gs.map (fun u => xs.count u - 1)).sum +
      (gs.filter xs.contains).length = (gs.map (fun u => xs.count u)).sum := by
  induction gs with
  | nil => rfl
  | cons u rest ih =>
    by_cases h : u ∈ xs
    · have := List.count_pos_iff.mpr h
      simp [h]; omega
    · simp [h, List.count_eq_zero_of_not_mem h, ih]

/-- For eight requests, the list score equals the sum of multiplicity
minus one over occupied groups, including when the requests collide. -/
theorem excess_eq_sum_group_counts (g : Nat → Nat) (p : List Nat)
    (hp : p.length = 8) (hb : ∀ z ∈ p, g z < 8) :
    excess g p = ((List.range 8).map (fun u => (p.map g).count u - 1)).sum := by
  let xs := p.map g
  have hs : xs ⊆ List.range 8 := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
    exact List.mem_range.mpr (hb z hz)
  have he : ((List.range 8).filter xs.contains).Perm xs.eraseDups := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_range (n := 8)).filter _) (unique_groups xs)).mpr
    intro u
    simp only [List.mem_filter, List.contains_iff_mem, List.mem_eraseDups]
    exact ⟨And.right, fun h => ⟨hs h,h⟩⟩
  have h := discount (List.range 8) xs
  rw [he.length_eq, count_total _ _ (List.nodup_range) hs] at h
  have hl : xs.length = 8 := by simpa [xs] using hp
  change 8 - xs.eraseDups.length = _
  change 8 - xs.eraseDups.length = ((List.range 8).map (fun u => xs.count u - 1)).sum
  omega

/-- A forward row bijection determines the logical column at each physical group. -/
noncomputable def inverseOfRows {g : Nat → Nat} (h : BijectiveRows g) (r u : Nat) : Nat :=
  if e : r < 4 ∧ u < 8 then (h.surjective r e.1 u e.2).choose else 0

theorem inverseOfRows_spec {g : Nat → Nat} (h : BijectiveRows g)
    {r u : Nat} (hr : r < 4) (hu : u < 8) :
    inverseOfRows h r u < 8 ∧ g (8*r+inverseOfRows h r u) = u := by
  simpa [inverseOfRows, hr, hu] using (h.surjective r hr u hu).choose_spec

private theorem nodup_map_on (xs : List Nat) (f : Nat → Nat) (hn : xs.Nodup)
    (hi : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
      have eq := hi x (by simp [hx]) a (by simp) he
      exact ha (eq ▸ hx)
    · exact ih ht (fun x hx y hy => hi x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))

private theorem fold_sum (gs : List Nat) (f : Nat → Nat) (a : Nat) :
    gs.foldl (fun n g => n + f g) a = a + (gs.map f).sum := by
  induction gs generalizing a with
  | nil => simp
  | cons g gs ih => simp [ih, Nat.add_assoc]

theorem excess_eq_paper_four_row_score {g : Nat → Nat} (hb : BijectiveRows g)
    (mask : Nat) (hEight : ((List.range 32).filter mask.testBit).length = 8) :
    excess g ((List.range 32).filter mask.testBit) = paperFourRowScore mask (inverseOfRows hb) := by
  let blocks := (List.range 32).filter mask.testBit
  have bound {z : Nat} (hz : z ∈ blocks) : z < 32 := List.mem_range.mp (List.mem_filter.mp hz).1
  have hgrp (z : Nat) (hz : z ∈ blocks) : g z < 8 := by
    have := bound hz
    have hh := hb.bounded (z/8) (by omega) (z%8) (by omega)
    rwa [show 8*(z/8)+z%8 = z from by omega] at hh
  have occ (u : Nat) (hu : u < 8) :
      (blocks.map g).count u =
      ((List.range 4).filter (fun r => mask.testBit (8*r + inverseOfRows hb r u))).length := by
    let rs := (List.range 4).filter (fun r => mask.testBit (8*r + inverseOfRows hb r u))
    let enc := fun r => 8*r + inverseOfRows hb r u
    have hrb {r : Nat} (hr : r ∈ rs) : r < 4 := List.mem_range.mp (List.mem_filter.mp hr).1
    have hn := nodup_map_on rs enc ((List.nodup_range).filter _) (by
      intro r hr s hs he
      have := (inverseOfRows_spec hb (hrb hr) hu).1
      have := (inverseOfRows_spec hb (hrb hs) hu).1
      dsimp [enc] at he
      omega)
    have perm : (blocks.filter (fun z => g z == u)).Perm (rs.map enc) := by
      apply (List.perm_ext_iff_of_nodup (((List.nodup_range).filter _).filter _) hn).mpr
      intro z
      constructor
      · intro hz
        obtain ⟨hm,he⟩ := List.mem_filter.mp hz
        have hz' := bound hm
        have hr : z/8 < 4 := by omega
        have hx : z%8 < 8 := by omega
        have hi := inverseOfRows_spec hb hr hu
        have de : 8*(z/8)+z%8 = z := by omega
        have eq := hb.injective _ hr _ hx _ hi.1 (by rw [de,hi.2]; exact beq_iff_eq.mp he)
        have ez : enc (z/8) = z := by dsimp [enc]; omega
        exact List.mem_map.mpr ⟨z/8, List.mem_filter.mpr ⟨List.mem_range.mpr hr, by
          change mask.testBit (enc (z/8)) = true
          rw [ez]; exact (List.mem_filter.mp hm).2⟩, ez⟩
      · intro hz
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
        have hh := hrb hr
        have hi := inverseOfRows_spec hb hh hu
        exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (by dsimp [enc]; omega),
          (List.mem_filter.mp hr).2⟩, beq_iff_eq.mpr hi.2⟩
    rw [List.count_eq_length_filter, List.filter_map, List.length_map]
    simpa [rs,Function.comp_def] using perm.length_eq
  rw [excess_eq_sum_group_counts g _ hEight hgrp]
  unfold paperFourRowScore
  rw [fold_sum, Nat.zero_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  rw [occ u (List.mem_range.mp hu)]

end No95
