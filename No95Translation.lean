import Lean

/-! Translation closure in any binary group width. Phase weights travel
with the phase, and translating a column leaves the vector offset fixed. -/
namespace No95.Translation

structure Phase (R O W : Type) (w : Nat) where
  weight : W
  access : R → BitVec w → O → Bool

variable {R O W : Type} {w : Nat}
abbrev Layout (R : Type) (w : Nat) := R → BitVec w → BitVec w

def translate (d : BitVec w) (p : Phase R O W w) : Phase R O W w :=
  ⟨p.weight, fun r x o => p.access r (x ^^^ d) o⟩

def Closed (ps : List (Phase R O W w)) : Prop :=
  ∀ d, (ps.map (translate d)).Perm ps

def record (rows : List R) (offsets : List O) (inv : Layout R w) (g : BitVec w)
    (p : Phase R O W w) : W × List Nat :=
  (p.weight, offsets.map (fun o => (rows.filter (fun r => p.access r (inv r g) o)).length))

def shifts (c : R → BitVec w) : Layout R w := fun r g => g ^^^ c r

theorem anchored_records (ps : List (Phase R O W w)) (closed : Closed ps)
    (rows : List R) (offsets : List O) (inv : Layout R w) (anchor g : BitVec w) :
    (ps.map (record rows offsets (shifts (fun r => inv r anchor ^^^ anchor)) g)).Perm
      (ps.map (record rows offsets inv anchor)) := by
  let d := g ^^^ anchor
  have eq : record (W := W) rows offsets (shifts (fun r => inv r anchor ^^^ anchor)) g =
      record rows offsets inv anchor ∘ translate d := by
    funext p
    simp only [record, shifts, translate, Function.comp_apply]
    have swap (r : R) : g ^^^ (inv r anchor ^^^ anchor) = inv r anchor ^^^ d := by
      dsimp [d]; ac_rfl
    simp only [swap]
  rw [eq, ← List.map_map]
  exact (closed d).map _

private theorem least_on {G A : Type} [LE A]
    (refl : ∀ x : A, x ≤ x) (trans : ∀ {x y z : A}, x ≤ y → y ≤ z → x ≤ z)
    (total : ∀ x y : A, x ≤ y ∨ y ≤ x) (v : G → A) (a : G) (gs : List G) :
    ∃ m ∈ a :: gs, ∀ g ∈ a :: gs, v m ≤ v g := by
  induction gs generalizing a with
  | nil => exact ⟨a, by simp, by simpa using refl (v a)⟩
  | cons b rest ih =>
    obtain ⟨m,hm,least⟩ := ih b
    rcases total (v a) (v m) with h | h
    · refine ⟨a, by simp, ?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact refl _
      · exact trans h (least g hg)
    · exact ⟨m, List.mem_cons_of_mem _ hm, fun g hg => (List.mem_cons.mp hg).elim
        (fun e => e ▸ h) (least g)⟩

/-- Separately for each symmetric local score, a row-XOR layout has at
every group a value no greater than the original value at that group. -/
theorem closure_dominance (ps : List (Phase R O W w)) (closed : Closed ps)
    (rows : List R) (os : List O) (inv : Layout R w) (a : BitVec w) (gs : List (BitVec w))
    (cost : List (W × List Nat) → Nat) (symm : ∀ {l k}, l.Perm k → cost l = cost k) :
    ∃ c : R → BitVec w, ∀ g ∈ a :: gs,
      cost (ps.map (record rows os (shifts c) g)) ≤ cost (ps.map (record rows os inv g)) := by
  obtain ⟨m, _, least⟩ := least_on Nat.le_refl Nat.le_trans Nat.le_total (fun g => cost (ps.map (record rows os inv g))) a gs
  exact ⟨fun r => inv r m ^^^ m, fun g hg =>
    (symm (anchored_records ps closed rows os inv m g)) ▸ least g hg⟩

def weighted (xs : List (Nat × List Nat)) : Nat :=
  xs.foldr (fun p s => p.1 * (p.2.map (fun n => n-1)).sum + s) 0

def peak (xs : List (W × List Nat)) : Nat :=
  xs.foldr (fun p s => max (p.2.foldr max 0) s) 0

private theorem total_mono {G : Type} (gs : List G) (v u : G → Nat)
    (h : ∀ g ∈ gs, v g ≤ u g) : (gs.map v).sum ≤ (gs.map u).sum := by
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih => exact Nat.add_le_add (h g (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem peak_mono {G : Type} (gs : List G) (v u : G → Nat)
    (h : ∀ g ∈ gs, v g ≤ u g) : (gs.map v).foldr max 0 ≤ (gs.map u).foldr max 0 := by
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    have h1 := h g (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.foldr_cons]; omega

theorem translation_weighted_excess (ps : List (Phase R O Nat w)) (hc : Closed ps)
    (rs : List R) (os : List O) (inv : Layout R w) (a : BitVec w) (gs : List (BitVec w)) :
    ∃ c, ((a::gs).map (fun g => weighted (ps.map (record rs os (shifts c) g)))).sum ≤
      ((a::gs).map (fun g => weighted (ps.map (record rs os inv g)))).sum := by
  obtain ⟨c,h⟩ := closure_dominance ps hc rs os inv a gs weighted
    (by intro l k h; unfold weighted; exact h.foldr_eq' (fun _ _ _ _ _ => by omega) _)
  exact ⟨c, total_mono _ _ _ h⟩

theorem translation_maximum_peak (ps : List (Phase R O W w)) (hc : Closed ps)
    (rs : List R) (os : List O) (inv : Layout R w) (a : BitVec w) (gs : List (BitVec w)) :
    ∃ c, ((a::gs).map (fun g => peak (ps.map (record rs os (shifts c) g)))).foldr max 0 ≤
      ((a::gs).map (fun g => peak (ps.map (record rs os inv g)))).foldr max 0 := by
  obtain ⟨c,h⟩ := closure_dominance ps hc rs os inv a gs peak
    (by intro l k h; unfold peak; exact h.foldr_eq' (fun _ _ _ _ _ => by omega) _)
  exact ⟨c, peak_mono _ _ _ h⟩


/-- The weighted result also applies to real or rational weights using
their usual zero, addition, order and cost per phase. -/
theorem translation_weighted_ordered {A : Type} [LE A] [Add A] [Zero A]
    (refl : ∀ x : A, x ≤ x) (trans : ∀ {x y z : A}, x ≤ y → y ≤ z → x ≤ z)
    (total : ∀ x y : A, x ≤ y ∨ y ≤ x)
    (swap : ∀ x y z : A, x + (y + z) = y + (x + z))
    (mono : ∀ {x y u v : A}, x ≤ y → u ≤ v → x+u ≤ y+v)
    (charge : W → Nat → A)
    (ps : List (Phase R O W w)) (hc : Closed ps) (rs : List R) (os : List O)
    (inv : Layout R w) (a : BitVec w) (gs : List (BitVec w)) :
    let localCost := fun layout g => (ps.map (record rs os layout g)).foldr
      (fun p s => charge p.1 ((p.2.map (fun n => n-1)).sum) + s) 0
    ∃ c, ((a::gs).map (localCost (shifts c))).sum ≤ ((a::gs).map (localCost inv)).sum := by
  intro cost
  obtain ⟨m, _, hm⟩ := least_on refl trans total (cost inv) a gs
  let c := fun r => inv r m ^^^ m
  have point (g : BitVec w) (hg : g ∈ a::gs) : cost (shifts c) g ≤ cost inv g := by
    have eq : cost (shifts c) g = cost inv m :=
      (anchored_records ps hc rs os inv m g).foldr_eq' (f := fun p s => charge p.1 ((p.2.map (fun n => n-1)).sum) + s) (fun _ _ _ _ _ => swap _ _ _) _
    rw [eq]; exact hm g hg
  have sumle (ls : List (BitVec w)) (h : ∀ g ∈ ls, cost (shifts c) g ≤ cost inv g) :
      (ls.map (cost (shifts c))).sum ≤ (ls.map (cost inv)).sum := by
    induction ls with
    | nil => exact refl _
    | cons x xs ih => exact mono (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))
  exact ⟨c, sumle _ point⟩

end No95.Translation
