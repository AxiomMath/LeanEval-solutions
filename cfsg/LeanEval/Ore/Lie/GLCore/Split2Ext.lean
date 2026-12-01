module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Projection

/-!
# split_two: extension lemma for the functionals `Lm`

`exists_adjust`: given a linear map `L¹ : V → K³` and a subspace `S₀` and two vectors `c, t` such that
`L¹` is nonzero on those among them lying in `S₀`, there is `θ : V → K³` vanishing on `S₀` with
`(L¹ + θ) c ≠ 0` and `(L¹ + θ) t ≠ 0`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem exists_avoid_two (a b : Fin 3 → K) : ∃ ε : Fin 3 → K, ε ≠ a ∧ ε ≠ b := by
  by_contra h
  push Not at h
  have h0 := h 0
  have h1 := h (Pi.single 0 1)
  have h2 := h (Pi.single 1 1)
  have n01 : (0 : Fin 3 → K) ≠ Pi.single 0 1 := by
    intro e; have := congrFun e 0; simp at this
  have n02 : (0 : Fin 3 → K) ≠ Pi.single 1 1 := by
    intro e; have := congrFun e 1; simp at this
  have n12 : (Pi.single 0 1 : Fin 3 → K) ≠ Pi.single 1 1 := by
    intro e; have := congrFun e 0; simp at this
  by_cases ha0 : (0 : Fin 3 → K) = a
  · by_cases ha1 : (Pi.single 0 1 : Fin 3 → K) = a
    · exact n01 (ha0.trans ha1.symm)
    · have hb1 : (Pi.single 0 1 : Fin 3 → K) = b := h1 ha1
      by_cases ha2 : (Pi.single 1 1 : Fin 3 → K) = a
      · exact n02 (ha0.trans ha2.symm)
      · have hb2 : (Pi.single 1 1 : Fin 3 → K) = b := h2 ha2
        exact n12 (hb1.trans hb2.symm)
  · have hb0 : (0 : Fin 3 → K) = b := h0 ha0
    by_cases ha1 : (Pi.single 0 1 : Fin 3 → K) = a
    · by_cases ha2 : (Pi.single 1 1 : Fin 3 → K) = a
      · exact n12 (ha1.trans ha2.symm)
      · have hb2 : (Pi.single 1 1 : Fin 3 → K) = b := h2 ha2
        exact n02 (hb0.trans hb2.symm)
    · have hb1 : (Pi.single 0 1 : Fin 3 → K) = b := h1 ha1
      exact n01 (hb0.trans hb1.symm)

theorem exists_vanishing_dual (p : Submodule K V) (x : V) (hx : x ∉ p) :
    ∃ f : V →ₗ[K] K, (∀ s ∈ p, f s = 0) ∧ f x ≠ 0 := by
  obtain ⟨f, hf, hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨f, fun s hs => ?_, hf⟩
  have : f s ∈ p.map f := Submodule.mem_map_of_mem hs
  rw [hp] at this
  simpa using this

/-- Choose a value `e` with `a + μ • e ≠ 0` (`μ ≠ 0`). -/
theorem exists_nonzero_shift (a : Fin 3 → K) (μ : K) (hμ : μ ≠ 0) :
    ∃ e : Fin 3 → K, a + μ • e ≠ 0 := by
  by_cases ha : a = 0
  · refine ⟨μ⁻¹ • Pi.single 0 1, ?_⟩
    rw [ha, zero_add, smul_smul, mul_inv_cancel₀ hμ, one_smul]
    intro e; have := congrFun e 0; simp at this
  · exact ⟨0, by simpa using ha⟩

theorem exists_adjust (S₀ : Submodule K V) (L : V →ₗ[K] (Fin 3 → K)) (c t : V)
    (hc : c ∈ S₀ → L c ≠ 0) (ht : t ∈ S₀ → L t ≠ 0) :
    ∃ θ : V →ₗ[K] (Fin 3 → K), (∀ s ∈ S₀, θ s = 0) ∧ L c + θ c ≠ 0 ∧ L t + θ t ≠ 0 := by
  by_cases hcS : c ∈ S₀
  · by_cases htS : t ∈ S₀
    · exact ⟨0, fun _ _ => rfl, by simpa using hc hcS, by simpa using ht htS⟩
    · obtain ⟨f, hf0, hft⟩ := exists_vanishing_dual S₀ t htS
      obtain ⟨e, he⟩ := exists_nonzero_shift (L t) (f t) hft
      refine ⟨f.smulRight e, fun s hs => by simp [hf0 s hs], ?_, ?_⟩
      · simp [hf0 c hcS]; exact hc hcS
      · simpa using he
  · obtain ⟨f, hf0, hfc⟩ := exists_vanishing_dual S₀ c hcS
    obtain ⟨e, he⟩ := exists_nonzero_shift (L c) (f c) hfc
    by_cases htS : t ∈ S₀
    · refine ⟨f.smulRight e, fun s hs => by simp [hf0 s hs], by simpa using he, ?_⟩
      simp [hf0 t htS]; exact ht htS
    · by_cases htc : t ∈ S₀ ⊔ Submodule.span K {c}
      · obtain ⟨s, hs, y, hy, rfl⟩ := Submodule.mem_sup.mp htc
        obtain ⟨l, rfl⟩ := Submodule.mem_span_singleton.mp hy
        have hl : l ≠ 0 := by
          rintro rfl
          apply htS; simpa using hs
        obtain ⟨ε, h1, h2⟩ := exists_avoid_two (-(L c)) (-(l⁻¹ • L (s + l • c)))
        refine ⟨f.smulRight ((f c)⁻¹ • ε), fun s' hs' => by simp [hf0 s' hs'], ?_, ?_⟩
        · simp only [LinearMap.smulRight_apply, smul_smul, mul_inv_cancel₀ hfc, one_smul]
          intro h; apply h1; exact (eq_neg_of_add_eq_zero_right h)
        · have hfs : f (s + l • c) = l * f c := by simp [hf0 s hs]
          simp only [LinearMap.add_apply, LinearMap.smulRight_apply, hfs, smul_smul]
          have : l * f c * (f c)⁻¹ = l := by field_simp
          rw [this]
          intro h; apply h2
          have : l • ε = -(L (s + l • c)) := eq_neg_of_add_eq_zero_right h
          have h3 : ε = l⁻¹ • (l • ε) := by rw [smul_smul, inv_mul_cancel₀ hl, one_smul]
          rw [h3, this, smul_neg]
      · obtain ⟨g, hg0, hgt⟩ := exists_vanishing_dual _ t htc
        have hgc : g c = 0 := hg0 c (Submodule.mem_sup_right (Submodule.mem_span_singleton_self c))
        have hgS : ∀ s ∈ S₀, g s = 0 := fun s hs => hg0 s (Submodule.mem_sup_left hs)
        obtain ⟨e2, he2⟩ := exists_nonzero_shift (L t + f t • e) (g t) hgt
        refine ⟨f.smulRight e + g.smulRight e2, fun s hs => by simp [hf0 s hs, hgS s hs], ?_, ?_⟩
        · simpa [hgc] using he
        · simpa [add_assoc] using he2

end CFSG.LeanEval.Ore.GLCore
