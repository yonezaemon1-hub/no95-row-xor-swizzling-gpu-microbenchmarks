import No95Obstruction

/-! Degree at most one over F₂, in the manuscript's fixed 2+3 coordinates. -/
namespace No95

/-- The group labels of each row form a bijection of the eight columns. -/
structure BijectiveRows (g : Nat → Nat) : Prop where
  bounded : ∀ r, r < 4 → ∀ x, x < 8 → g (8*r+x) < 8
  injective : ∀ r, r < 4 → ∀ x, x < 8 → ∀ y, y < 8 →
    g (8*r+x) = g (8*r+y) → x = y
  surjective : ∀ r, r < 4 → ∀ u, u < 8 → ∃ x, x < 8 ∧ g (8*r+x) = u

/-- Binary linear maps on the encoded words. Over F₂, preserving XOR is
additivity, and scalar multiplication only uses 0 and 1. -/
structure BinaryLinear (size : Nat) (m : Nat → Nat) : Prop where
  bounded : ∀ x, x < size → m x < 8
  additive : ∀ x, x < size → ∀ y, y < size → m (x ^^^ y) = m x ^^^ m y

/-- The matrix form Mx + Nr + b of a globally affine group map. -/
def GloballyAffine (g : Nat → Nat) : Prop :=
  ∃ m n : Nat → Nat, ∃ b : Nat, b < 8 ∧ BinaryLinear 8 m ∧ BinaryLinear 4 n ∧
    ∀ r, r < 4 → ∀ x, x < 8 → g (8*r+x) = m x ^^^ (n r ^^^ b)

private theorem xor_group_lt {a b : Nat} (ha : a < 8) (hb : b < 8) :
    a ^^^ b < 8 := Nat.xor_lt_two_pow (n := 3) ha hb

/-- Relabeling physical groups injectively commutes with duplicate removal. -/
theorem eraseDups_map_inj (f : Nat → Nat) (hf : ∀ x y, f x = f y → x = y)
    (xs : List Nat) : (xs.map f).eraseDups = xs.eraseDups.map f := by
  have eqb (x y : Nat) : (f x == f y) = (x == y) := by
    by_cases h : x = y
    · simp [h]
    · have h' : f x ≠ f y := fun e => h (hf x y e)
      rw [beq_false_of_ne h, beq_false_of_ne h']
  have loop (as seen : List Nat) :
      List.eraseDupsBy.loop (· == ·) (as.map f) (seen.map f) =
        (List.eraseDupsBy.loop (· == ·) as seen).map f := by
    induction as generalizing seen with
    | nil => simp [List.eraseDupsBy.loop]
    | cons x rest ih =>
      have h : (seen.map f).any (fun y => f x == y) =
          seen.any (fun y => x == y) := by
        simp [List.any_map, Function.comp_def, eqb]
      simp only [List.map_cons, List.eraseDupsBy.loop, h]
      cases seen.any (fun y => x == y) with
      | false => exact ih (x :: seen)
      | true => exact ih seen
  exact loop xs []

private theorem relabel_excess (f g : Nat → Nat) (hf : ∀ x y, f x = f y → x = y)
    (p : List Nat) : excess (f ∘ g) p = excess g p := by
  unfold excess
  rw [← List.map_map, eraseDups_map_inj f hf, List.length_map]

private def packOffsets (c : Nat → Nat) : Nat :=
  c 0 + 8 * c 1 + 64 * c 2 + 512 * c 3

private theorem unpackOffsets (c : Nat → Nat) (hc : ∀ r, r < 4 → c r < 8) :
    packOffsets c < 4096 ∧
    ∀ r, r < 4 → ∀ x, x < 8 → anyRowXor (packOffsets c) (8*r+x) = x ^^^ c r := by
  have h0 := hc 0 (by decide)
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have h3 := hc 3 (by decide)
  constructor
  · unfold packOffsets
    omega
  · intro r hr x hx
    have hd : (8*r+x)/8 = r := by omega
    have hm : (8*r+x)%8 = x := by omega
    have cases_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    unfold anyRowXor
    rw [hd, hm]
    rcases cases_r with rfl|rfl|rfl|rfl <;> simp [packOffsets] <;> apply congrArg (fun t => x ^^^ t) <;> omega

/-- A *single* group relabeling and a *single* encoded shift tuple work for
every request on the 32 blocks, hence for any family of phases. -/
theorem affine_relabels_to_row_xor {g : Nat → Nat} (ha : GloballyAffine g)
    (hb : BijectiveRows g) :
    ∃ k, k < 4096 ∧ ∃ f : Nat → Nat, (∀ u v, f u = f v → u = v) ∧
      ∀ z, z < 32 → g z = f (anyRowXor k z) := by
  classical
  obtain ⟨m, n, b, hB, hm, hn, form⟩ := ha
  let d := fun r => n r ^^^ b
  have pick (r : Nat) (hr : r < 4) : ∃ x, x < 8 ∧ g x = d r := by
    simpa using hb.surjective 0 (by decide) (d r) (xor_group_lt (hn.bounded r hr) hB)
  let c := fun r => if h : r < 4 then (pick r h).choose else 0
  have spec (r : Nat) (hr : r < 4) : c r < 8 ∧ g (c r) = d r := by
    simpa [c, hr] using (pick r hr).choose_spec
  obtain ⟨hk, unpack⟩ := unpackOffsets c (fun r hr => (spec r hr).1)
  let f := fun u => if u < 8 then g u else u
  have bounded0 (u : Nat) (hu : u < 8) : g u < 8 := by
    simpa using hb.bounded 0 (by decide) u hu
  have inj0 (u v : Nat) (hu : u < 8) (hv : v < 8) (e : g u = g v) : u = v :=
    hb.injective 0 (by decide) u hu v hv (by simpa using e)
  refine ⟨packOffsets c, hk, f, ?_, ?_⟩
  · intro u v e
    by_cases hu : u < 8 <;> by_cases hv : v < 8 <;> simp [f, hu, hv] at e
    · exact inj0 u v hu hv e
    · have := bounded0 u hu
      omega
    · have := bounded0 v hv
      omega
    · exact e
  · intro z hz
    let r := z / 8
    let x := z % 8
    have hr : r < 4 := by dsimp [r]; omega
    have hx : x < 8 := Nat.mod_lt _ (by decide)
    have hz' : z = 8*r+x := by dsimp [r,x]; omega
    have hcx := spec r hr
    have hxy := xor_group_lt hx hcx.1
    have dc : m (c r) ^^^ d 0 = d r := by
      calc
        _ = g (c r) := by simpa [d] using (form 0 (by decide) (c r) hcx.1).symm
        _ = d r := hcx.2
    calc
      g z = g (8*r+x) := congrArg g hz'
      _ = m x ^^^ d r := form r hr x hx
      _ = m (x ^^^ c r) ^^^ d 0 := by rw [hm.additive x hx (c r) hcx.1, Nat.xor_assoc, dc]
      _ = g (x ^^^ c r) := by simpa [d] using (form 0 (by decide) _ hxy).symm
      _ = f (anyRowXor (packOffsets c) (8*r+x)) := by simp [unpack r hr x hx, f, hxy]
      _ = f (anyRowXor (packOffsets c) z) := congrArg (fun v => f (anyRowXor (packOffsets c) v)) hz'.symm

/-- Equality in exactly the `excess` used by the row-XOR minimum. -/
theorem affine_score_reduction {g : Nat → Nat} (ha : GloballyAffine g)
    (hb : BijectiveRows g) :
    ∃ k, k < 4096 ∧ ∀ p : List Nat, (∀ z ∈ p, z < 32) →
      excess g p = excess (anyRowXor k) p := by
  obtain ⟨k, hk, f, hinj, he⟩ := affine_relabels_to_row_xor ha hb
  refine ⟨k, hk, ?_⟩
  intro p hp
  have hmap : p.map g = p.map (f ∘ anyRowXor k) :=
    List.map_congr_left (fun z hz => he z (hp z hz))
  unfold excess
  rw [hmap]
  exact relabel_excess f _ hinj p

theorem affine_three_phase_lower_bound {g : Nat → Nat} (ha : GloballyAffine g)
    (hb : BijectiveRows g) : 4 ≤ totalExcess g := by
  obtain ⟨k, hk, h⟩ := affine_score_reduction ha hb
  have ha' : ∀ z ∈ phaseA, z < 32 := by simp [phaseA]
  have hb' : ∀ z ∈ phaseB, z < 32 := by simp [phaseB]
  have hc' : ∀ z ∈ phaseC, z < 32 := by simp [phaseC]
  have lower := (List.all_eq_true.mp all_row_xor_min_four) k (List.mem_range.mpr hk)
  have same : totalExcess g = totalExcess (anyRowXor k) := by
    simp only [totalExcess, phases, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      h phaseA ha', h phaseB hb', h phaseC hc']
  rw [same]
  simpa using lower

end No95

