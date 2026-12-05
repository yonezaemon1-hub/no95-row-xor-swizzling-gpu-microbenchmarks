import No95AffineDegree

/-! Algebraic normal form on the five input bits, with three output bits. -/
namespace No95

structure Monomial where
  bits : List (Fin 5)
  weight : Fin 8

def Monomial.value (term : Monomial) (z : Nat) : Nat :=
  if term.bits.all (fun i => z.testBit i.val) then term.weight.val else 0

def polynomialValue (ts : List Monomial) (z : Nat) : Nat :=
  ts.foldr (fun t acc => t.value z ^^^ acc) 0

def HasDegreeAtMost (d : Nat) (g : Nat → Nat) : Prop :=
  ∃ ts : List Monomial, (∀ t ∈ ts, t.bits.length ≤ d) ∧
    ∀ z, z < 32 → g z = polynomialValue ts z

private theorem polynomial_lt (ts : List Monomial) (z : Nat) :
    polynomialValue ts z < 8 := by
  induction ts with
  | nil => simp [polynomialValue]
  | cons t ts ih =>
    apply Nat.xor_lt_two_pow (n := 3) _ ih
    unfold Monomial.value
    split
    · exact t.weight.isLt
    · decide

private theorem affine_term_xor (t : Monomial) (hd : t.bits.length ≤ 1) (u v : Nat) :
    t.value (u ^^^ v) = t.value u ^^^ t.value v ^^^ t.value 0 := by
  obtain ⟨bits, w⟩ := t
  cases bits with
  | nil => simp [Monomial.value]
  | cons i rest =>
    cases rest with
    | cons j tail => simp at hd
    | nil =>
      cases hu : u.testBit i.val <;> cases hv : v.testBit i.val <;>
        simp [Monomial.value, Nat.testBit_xor, hu, hv]

private theorem affine_polynomial_xor (ts : List Monomial)
    (hd : ∀ t ∈ ts, t.bits.length ≤ 1) (u v : Nat) :
    polynomialValue ts (u ^^^ v) = polynomialValue ts u ^^^
      polynomialValue ts v ^^^ polynomialValue ts 0 := by
  induction ts with
  | nil => simp [polynomialValue]
  | cons t ts ih =>
    have hh := affine_term_xor t (hd t (by simp)) u v
    have ht := ih (fun a h => hd a (List.mem_cons_of_mem _ h))
    change t.value (u ^^^ v) ^^^ polynomialValue ts (u ^^^ v) = _
    rw [hh, ht]
    change _ = (t.value u ^^^ polynomialValue ts u) ^^^
      (t.value v ^^^ polynomialValue ts v) ^^^ (t.value 0 ^^^ polynomialValue ts 0)
    ac_rfl

private theorem block_bits :
    (∀ r s : Fin 4, 8*(r.val ^^^ s.val) = (8*r.val) ^^^ (8*s.val)) ∧
    (∀ r : Fin 4, ∀ x : Fin 8, 8*r.val+x.val = (8*r.val) ^^^ x.val) := by decide

private theorem cancel_origin (x y o : Nat) :
    (x ^^^ y ^^^ o) ^^^ o = (x ^^^ o) ^^^ (y ^^^ o) := by
  calc
    _ = x ^^^ y := by simp [Nat.xor_assoc]
    _ = (x ^^^ y) ^^^ (o ^^^ o) := by simp
    _ = _ := by ac_rfl

theorem degree_one_is_globally_affine {g : Nat → Nat} (hg : HasDegreeAtMost 1 g) :
    GloballyAffine g := by
  obtain ⟨ts, hd, hrep⟩ := hg
  let p := polynomialValue ts
  let m := fun x => p x ^^^ p 0
  let n := fun r => p (8*r) ^^^ p 0
  have hxor := affine_polynomial_xor ts hd
  have hrxor (r s : Nat) (hr : r < 4) (hs : s < 4) :
      8 * (r ^^^ s) = (8*r) ^^^ (8*s) := block_bits.1 ⟨r,hr⟩ ⟨s,hs⟩
  refine ⟨m, n, p 0, polynomial_lt ts 0, ?_, ?_, ?_⟩
  · constructor
    · intro x _
      exact Nat.xor_lt_two_pow (n := 3) (polynomial_lt ts x) (polynomial_lt ts 0)
    · intro x hx y hy
      dsimp [m,p]
      rw [hxor]
      exact cancel_origin _ _ _
  · constructor
    · intro r _
      exact Nat.xor_lt_two_pow (n := 3) (polynomial_lt ts (8*r)) (polynomial_lt ts 0)
    · intro r hr s hs
      dsimp [n,p]
      rw [hrxor r s hr hs, hxor]
      exact cancel_origin _ _ _
  · intro r hr x hx
    have hblock := block_bits.2 (⟨r,hr⟩ : Fin 4) (⟨x,hx⟩ : Fin 8)
    dsimp at hblock
    rw [hrep _ (by omega), hblock, hxor]
    dsimp [p,m,n]
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    ac_rfl

private def quadraticTerms : List Monomial :=
  [⟨[0],1⟩, ⟨[1],2⟩, ⟨[2],4⟩, ⟨[4,1],1⟩, ⟨[4,3],1⟩]

theorem quadratic_has_degree_at_most_two : HasDegreeAtMost 2 quadratic := by
  refine ⟨quadraticTerms, ?_, ?_⟩
  · intro t ht
    simp [quadraticTerms] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl <;> decide
  · have h : ∀ z : Fin 32, quadratic z.val = polynomialValue quadraticTerms z.val := by decide
    intro z hz
    exact h ⟨z,hz⟩

theorem quadratic_bijective_rows : BijectiveRows quadratic := by
  have h : ∀ r : Fin 4, ∀ x : Fin 8,
      quadratic (8*r.val+x.val) < 8 ∧
      quadratic (8*r.val+quadratic (8*r.val+x.val)) = x.val := by decide
  constructor
  · intro r hr x hx
    exact (h ⟨r,hr⟩ ⟨x,hx⟩).1
  · intro r hr x hx y hy he
    calc
      x = _ := (h ⟨r,hr⟩ ⟨x,hx⟩).2.symm
      _ = _ := congrArg (fun u => quadratic (8*r+u)) he
      _ = y := (h ⟨r,hr⟩ ⟨y,hy⟩).2
  · intro r hr y hy
    exact ⟨_, (h ⟨r,hr⟩ ⟨y,hy⟩).1, (h ⟨r,hr⟩ ⟨y,hy⟩).2⟩

/-- In the fixed coordinates every row-bijective degree-≤1 map incurs at
least four duplicates on A,B,C. The displayed degree-≤2 map incurs zero. -/
theorem minimum_zero_excess_degree_two :
    (∃ g, BijectiveRows g ∧ HasDegreeAtMost 2 g ∧ totalExcess g = 0) ∧
    (∀ g, BijectiveRows g → HasDegreeAtMost 1 g → 4 ≤ totalExcess g) :=
  ⟨⟨quadratic, quadratic_bijective_rows, quadratic_has_degree_at_most_two, quadratic_zero⟩,
    fun _ hb hd => affine_three_phase_lower_bound (degree_one_is_globally_affine hd) hb⟩

end No95

