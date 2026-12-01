module

public import LeanEval.Ore.Lie.ExcResidue.F4Four.PendingDefs
public import LeanEval.Ore.Lie.ExcResidue.Q4Glue
public import LeanEval.Ore.Lie.ExcResidue.GaussTwo

/-!
# F4(4), A₂×A₁ Levi `a`: Gauss Step 1 ⇒ core form (piece (b))

`core_F4four_of_two`: every non-central `g` of `adjointGroup F4 K` (`|K| = 4`) has a conjugate `x * π A * y`
with `x ∈ oppRadical`, `A ∈ LSub w`, `y ∈ parabolicRadical`.  Inputs: `gauss_step1_vtu`
(`g ~ v t u` with `t ∈ torusGroup`), the splits `negUnipotent_split` / `posUnipotent_split`, the covers of
the Levi unipotents by `twoHom_cover_lower/upper`, and `torus_le_range_F4four`: every torus element is
`π` of an element of `LSub w` (the `J`-torus lies in `π (G1)`, and `h_{α3}(w^n) = π (zD w)^n`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Four

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall CFSG.LeanEval.Ore.ExcResidue.Q2Bit CFSG.LeanEval.Ore.ExcResidue.F4Three

variable {K : Type} [Field K]

/-- `G1 ↪ LSub w`. -/
@[expose] def incG1L (w : Kˣ) : G1 K →* LSub w :=
  (incG1 (K := K)).codRestrict (LSub w) fun A => Subgroup.subset_closure (Or.inl ⟨A, rfl⟩)

theorem torusElt_pow' (i : Fin Tag.F4.rank) (u : Kˣ) (n : ℕ) :
    torusElt Tag.F4 K i (u ^ n) = (torusElt Tag.F4 K i u) ^ n := by
  induction n with
  | zero => simp [torusElt_one]
  | succ n ih => rw [pow_succ, torusElt_mul, ih, pow_succ]

theorem units_eq_pow [Finite K] (hK : Nat.card K = 4) {w : Kˣ} (hw : w ≠ 1) (u : Kˣ) :
    ∃ n : ℕ, u = w ^ n := by
  have hcard : Nat.card Kˣ = 3 := by rw [Nat.card_units, hK]
  have h3 : w ^ 3 = 1 := by rw [← hcard]; exact pow_card_eq_one'
  have hord : orderOf w = 3 := by
    have hd : orderOf w ∣ 3 := orderOf_dvd_of_pow_eq_one h3
    rcases (Nat.dvd_prime Nat.prime_three).1 hd with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hw
    · exact h
  have hz : Subgroup.zpowers w = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord, hcard]
  have hu : u ∈ Subgroup.zpowers w := by rw [hz]; trivial
  exact (mem_powers_iff_mem_zpowers).2 hu |> fun h => by
    obtain ⟨n, hn⟩ := h
    exact ⟨n, hn.symm⟩

section core

variable [Finite K] [CharP K 2] (w : Kˣ) {π : LSub w →* ModGL Tag.F4 K}

theorem torus_le_range_F4four (hK : Nat.card K = 4) (hw : w ≠ 1)
    (hπ : TwoHomSpec nodeF4A2 nodeF4A1 (π.comp (incG1L w)))
    (hz : π ⟨zD w, Subgroup.subset_closure (Or.inr rfl)⟩ = torusElt Tag.F4 K 2 w) :
    ∀ t ∈ torusGroup Tag.F4 K, ∃ c : LSub w, π c = t := by
  obtain ⟨ε₁, ε₂, π₁, π₂, h₁, h₂, hπ'⟩ := hπ
  have hrange : ∀ t ∈ torusGroup Tag.F4 K, t ∈ π.range := by
    intro t ht
    refine (Subgroup.closure_le π.range).2 ?_ ht
    rintro _ ⟨⟨j, u⟩, rfl⟩
    simp only
    fin_cases j
    · obtain ⟨A, hA⟩ := torusElt_mem_range h₁ (0 : Fin 2) u
      refine ⟨incG1L w (A, 1), ?_⟩
      have := hπ' A 1
      simp only [MonoidHom.comp_apply] at this
      rw [this, map_one, mul_one]
      exact hA
    · obtain ⟨A, hA⟩ := torusElt_mem_range h₁ (1 : Fin 2) u
      refine ⟨incG1L w (A, 1), ?_⟩
      have := hπ' A 1
      simp only [MonoidHom.comp_apply] at this
      rw [this, map_one, mul_one]
      exact hA
    · obtain ⟨n, rfl⟩ := units_eq_pow hK hw u
      refine ⟨(⟨zD w, Subgroup.subset_closure (Or.inr rfl)⟩ : LSub w) ^ n, ?_⟩
      rw [map_pow, hz]
      exact (torusElt_pow' 2 w n).symm
    · obtain ⟨A, hA⟩ := torusElt_mem_range h₂ (0 : Fin 1) u
      refine ⟨incG1L w (1, A), ?_⟩
      have := hπ' 1 A
      simp only [MonoidHom.comp_apply] at this
      rw [this, map_one, one_mul]
      exact hA
  intro t ht
  exact hrange t ht

theorem core_F4four_of_two (hK : Nat.card K = 4) (hw : w ≠ 1)
    (hπ : TwoHomSpec nodeF4A2 nodeF4A1 (π.comp (incG1L w)))
    (hz : π ⟨zD w, Subgroup.subset_closure (Or.inr rfl)⟩ = torusElt Tag.F4 K 2 w) :
    ∀ g : adjointGroup Tag.F4 K, g ∉ Subgroup.center (adjointGroup Tag.F4 K) →
      ∃ k : adjointGroup Tag.F4 K, ∃ x ∈ oppRadical Tag.F4 K Ja, ∃ A : LSub w,
        ∃ y ∈ parabolicRadical Tag.F4 K Ja,
          ((k * g * k⁻¹ : adjointGroup Tag.F4 K) : ModGL Tag.F4 K) = x * π A * y := by
  intro g hg
  obtain ⟨k, v, hv, t, ht, u, hu, e⟩ := ExcResidue.gauss_step1_vtu g hg
  obtain ⟨x, hx, vl, hvl, rfl⟩ := negUnipotent_split Ja hv
  obtain ⟨ul, hul, y, hy, rfl⟩ := posUnipotent_split Ja hu
  obtain ⟨L, -, -, hL⟩ := twoHom_cover_lower pathRoots2OK_F4A hπ hvl
  obtain ⟨U', -, -, hU'⟩ := twoHom_cover_upper pathRoots2OK_F4A hπ hul
  obtain ⟨c, hc⟩ := torus_le_range_F4four w hK hw hπ hz t ht
  refine ⟨k, x, hx, incG1L w L * c * incG1L w U', y, hy, ?_⟩
  simp only [MonoidHom.comp_apply] at hL hU'
  rw [e, map_mul, map_mul, hL, hc, hU']
  group

end core

end CFSG.LeanEval.Ore.ExcResidue.F4Four
