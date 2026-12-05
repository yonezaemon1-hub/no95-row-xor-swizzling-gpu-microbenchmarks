import Lean

/-! Bellman recurrence for one row-interaction component. The anchor row
is fixed in physical-group order and can be included in the local cost.
The remaining row stocks are multisets represented by lists of signatures. -/
namespace No95.DP

abbrev Stock (k : Nat) := Fin k → List Nat
abbrev Column (k : Nat) := Fin k → Nat

def choices : {k : Nat} → Stock k → List (Column k)
  | 0, _ => [Fin.elim0]
  | k+1, s => (s 0).eraseDups.flatMap fun a =>
      (choices (k := k) (fun i => s i.succ)).map (fun c => Fin.cases a c)

theorem choice_iff {k : Nat} (s : Stock k) (c : Column k) :
    c ∈ choices s ↔ ∀ i, c i ∈ s i := by
  induction k with
  | zero =>
    have h : c = Fin.elim0 := funext (fun i => i.elim0)
    simp [choices, h]
  | succ k ih =>
    simp only [choices, List.mem_flatMap, List.mem_eraseDups, List.mem_map]
    constructor
    · rintro ⟨a, ha, tail, ht, rfl⟩ i
      exact Fin.cases ha (fun j => (ih _ _).mp ht j) i
    · intro h
      refine ⟨c 0, h 0, fun i => c i.succ, (ih _ _).mpr (fun i => h i.succ), ?_⟩
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

def consume {k} (s : Stock k) (c : Column k) : Stock k := fun i => (s i).erase (c i)

/-- The columns, in physical order, use exactly the given multiset in every row. -/
def Realizes {k} (s : Stock k) (cs : List (Column k)) : Prop :=
  ∀ i, (cs.map (fun c => c i)).Perm (s i)

private theorem realizes_cons {k} (s : Stock k) (c : Column k) (cs : List (Column k)) :
    Realizes s (c :: cs) ↔ c ∈ choices s ∧ Realizes (consume s c) cs := by
  simp only [Realizes, choice_iff, List.map_cons, List.cons_perm_iff_perm_erase, consume]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun ⟨h,t⟩ i => ⟨h i,t i⟩⟩

def costOf {k} (localCost : Nat → Column k → Nat) : Nat → List (Column k) → Nat
  | _, [] => 0
  | j, c::cs => localCost j c + costOf localCost (j+1) cs

def bellman {k} (cost : Nat → Column k → Nat) : Nat → Nat → Stock k → Option Nat
  | 0, _, s => if (List.finRange k).all (fun i => (s i).isEmpty) then some 0 else none
  | n+1, j, s => ((choices s).filterMap (fun c =>
      (bellman cost n (j+1) (consume s c)).map (fun v => cost j c + v))).min?

/-- The stored value is attained by a layout, and bounds every legal layout. -/
theorem bellman_exact {k} (cost : Nat → Column k → Nat) (n j : Nat) (s : Stock k) :
    (∀ v, bellman cost n j s = some v →
      ∃ cs, cs.length = n ∧ Realizes s cs ∧ costOf cost j cs = v) ∧
    (∀ cs, cs.length = n → Realizes s cs →
      ∃ v, bellman cost n j s = some v ∧ v ≤ costOf cost j cs) := by
  induction n generalizing s j with
  | zero =>
    have empty : (List.finRange k).all (fun i => (s i).isEmpty) = true ↔ Realizes s [] := by
      simp [Realizes, List.all_eq_true]
    constructor
    · intro v h
      simp only [bellman] at h
      split at h
      · rename_i he
        cases h
        exact ⟨[], rfl, empty.mp he, rfl⟩
      · contradiction
    · intro cs hl hr
      have hh := List.eq_nil_of_length_eq_zero hl
      subst cs
      exact ⟨0, by simp [bellman, empty.mpr hr], Nat.zero_le _⟩
  | succ n ih =>
    let values := fun (c : Column k) => (bellman cost n (j+1) (consume s c)).map (fun v => cost j c + v)
    let vs := (choices s).filterMap values
    constructor
    · intro v h
      obtain ⟨c,hc,hv⟩ := List.mem_filterMap.mp (List.min?_mem (xs := vs) h)
      cases hb : bellman cost n (j+1) (consume s c) with
      | none => simp [values,hb] at hv
      | some u =>
        have he : cost j c + u = v := by simpa [values,hb] using hv
        obtain ⟨tail,hl,hr,hcost⟩ := (ih (j+1) (consume s c)).1 u hb
        exact ⟨c::tail, by simp [hl], (realizes_cons ..).mpr ⟨hc,hr⟩, by simp [costOf,hcost,he]⟩
    · intro cs hl hr
      cases cs with
      | nil => simp at hl
      | cons c tail =>
        obtain ⟨hc,hrt⟩ := (realizes_cons ..).mp hr
        obtain ⟨u,hu,hbound⟩ := (ih (j+1) (consume s c)).2 tail (by simpa using hl) hrt
        have mem : cost j c + u ∈ vs := List.mem_filterMap.mpr ⟨c,hc,by simp [values,hu]⟩
        cases hm : vs.min? with
        | none => simp [List.min?_eq_none_iff.mp hm] at mem
        | some v =>
          exact ⟨v, hm, Nat.le_trans ((List.min?_eq_some_iff.mp hm).2 _ mem)
            (Nat.add_le_add_left hbound _)⟩

/-- Lift a signature order to an actual permutation of the logical columns,
even when several columns have identical signatures. -/
private theorem lift_order (sig : Nat → Nat) (wanted cols : List Nat)
    (h : wanted.Perm (cols.map sig)) :
    ∃ order : List Nat, order.Perm cols ∧ order.map sig = wanted := by
  induction wanted generalizing cols with
  | nil =>
    have hl := h.length_eq
    have e : cols = [] := List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
    exact ⟨[], by simp [e], rfl⟩
  | cons b bs ih =>
    have mem := h.subset (List.mem_cons_self (a := b) (l := bs))
    obtain ⟨x,hx,ex⟩ := List.mem_map.mp mem
    have split := List.perm_cons_erase hx
    have tail : bs.Perm ((cols.erase x).map sig) := by
      have both := h.trans (split.map sig)
      rw [List.map_cons, ex] at both
      exact both.cons_inv
    obtain ⟨order,ho,hs⟩ := ih _ tail
    exact ⟨x::order, (ho.cons x).trans split.symm, by simp [ex,hs]⟩

theorem signature_paths_are_layouts {k} (sig : Fin k → Nat → Nat)
    (groups : Nat) (cs : List (Column k)) :
    Realizes (fun i => (List.range groups).map (sig i)) cs ↔
      ∀ i, ∃ order : List Nat, order.Perm (List.range groups) ∧
        order.map (sig i) = cs.map (fun c => c i) := by
  constructor
  · intro hr i
    exact lift_order _ _ _ (hr i)
  · intro h i
    obtain ⟨order, hp, he⟩ := h i
    rw [← he]
    exact hp.map _

/-- The anchored component's duplicate excess. Bit p of each signature
indicates membership in phase p. -/
def duplicateCost {k} (phases : Nat) (anchor : Nat → Nat) (j : Nat) (c : Column k) : Nat :=
  ((List.range phases).map (fun p =>
    ((if (anchor j).testBit p then 1 else 0) +
      ((List.finRange k).filter (fun i => (c i).testBit p)).length) - 1)).sum

end No95.DP
