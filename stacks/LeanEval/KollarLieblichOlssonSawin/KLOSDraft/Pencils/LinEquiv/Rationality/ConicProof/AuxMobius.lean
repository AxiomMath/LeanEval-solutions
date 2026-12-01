module

public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.RatDeriv

set_option maxSynthPendingDepth 3

/-!
# Conic proof: helper lemmas for the Möbius form of `τ_g X`
-/

@[expose] public noncomputable section

namespace KLOS.Conic.Mobius

open scoped Polynomial

variable {K : Type*} [Field K]

lemma psi_mem_adjoin (ψ : RatFunc K ≃+* RatFunc K) (σ : K → K)
    (hψ : ∀ c, ψ (RatFunc.C c) = RatFunc.C (σ c)) (f : RatFunc K) :
    ψ f ∈ IntermediateField.adjoin K {ψ RatFunc.X} := by
  have hp : ∀ p : K[X], ψ (algebraMap K[X] (RatFunc K) p) ∈
      IntermediateField.adjoin K {ψ RatFunc.X} := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | monomial n a =>
      have : algebraMap K[X] (RatFunc K) (Polynomial.monomial n a) =
          RatFunc.C a * RatFunc.X ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp
      rw [this, map_mul, map_pow, hψ]
      refine mul_mem ?_ (pow_mem (IntermediateField.mem_adjoin_simple_self K _) n)
      exact IntermediateField.algebraMap_mem _ (σ a)
  rw [← RatFunc.num_div_denom f, map_div₀]
  exact div_mem (hp _) (hp _)

lemma max_natDegree_eq_one (ψ : RatFunc K ≃+* RatFunc K) (σ : K → K)
    (hψ : ∀ c, ψ (RatFunc.C c) = RatFunc.C (σ c)) :
    max (ψ RatFunc.X).num.natDegree (ψ RatFunc.X).denom.natDegree = 1 := by
  rw [← RatFunc.finrank_eq_max_natDegree]
  rw [finrank_eq_one_iff_of_nonzero' (1 : RatFunc K) one_ne_zero]
  intro w
  obtain ⟨y, rfl⟩ := ψ.surjective w
  exact ⟨⟨ψ y, psi_mem_adjoin ψ σ hψ y⟩, by first | exact mul_one _ | simp [Algebra.smul_def] | exact smul_eq_mul _ _ ▸ mul_one _⟩

lemma X_ne_C (c : K) : (RatFunc.X : RatFunc K) ≠ RatFunc.C c := by
  intro h
  have h2 : (Polynomial.X : K[X]) = Polynomial.C c := by
    apply RatFunc.algebraMap_injective K
    simpa using h
  have := congrArg (fun p => Polynomial.coeff p 1) h2
  simp at this

lemma mobius (ψ : RatFunc K ≃+* RatFunc K) (σ : K → K) (hσ : Function.Surjective σ)
    (hψ : ∀ c, ψ (RatFunc.C c) = RatFunc.C (σ c)) :
    ∃ α β γ δ : K, α * δ - β * γ ≠ 0 ∧ RatFunc.C γ * RatFunc.X + RatFunc.C δ ≠ 0 ∧
      ψ RatFunc.X * (RatFunc.C γ * RatFunc.X + RatFunc.C δ) =
        RatFunc.C α * RatFunc.X + RatFunc.C β := by
  have hmax := max_natDegree_eq_one ψ σ hψ
  set u := ψ RatFunc.X with hu_def
  have hn : u.num.natDegree ≤ 1 := hmax ▸ le_max_left _ _
  have hd : u.denom.natDegree ≤ 1 := hmax ▸ le_max_right _ _
  have hnum := Polynomial.eq_X_add_C_of_natDegree_le_one hn
  have hden := Polynomial.eq_X_add_C_of_natDegree_le_one hd
  set α := u.num.coeff 1
  set β := u.num.coeff 0
  set γ := u.denom.coeff 1
  set δ := u.denom.coeff 0
  have hdne : (algebraMap K[X] (RatFunc K)) u.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 u.denom_ne_zero
  have hmeq : (algebraMap K[X] (RatFunc K)) u.denom = RatFunc.C γ * RatFunc.X + RatFunc.C δ := by
    conv_lhs => rw [hden]
    simp
  have hneq : (algebraMap K[X] (RatFunc K)) u.num = RatFunc.C α * RatFunc.X + RatFunc.C β := by
    conv_lhs => rw [hnum]
    simp
  have hm : RatFunc.C γ * RatFunc.X + RatFunc.C δ ≠ 0 := hmeq ▸ hdne
  have heq : u * (RatFunc.C γ * RatFunc.X + RatFunc.C δ) = RatFunc.C α * RatFunc.X + RatFunc.C β := by
    rw [← hmeq, ← hneq]
    exact ((div_eq_iff hdne).1 (RatFunc.num_div_denom u)).symm
  refine ⟨α, β, γ, δ, ?_, hm, heq⟩
  intro hΔ
  have hαδ : α * δ = β * γ := by linear_combination hΔ
  have hγδ : γ ≠ 0 ∨ δ ≠ 0 := by
    by_contra h
    push Not at h
    apply hm
    rw [h.1, h.2]; simp
  obtain ⟨l, hl⟩ : ∃ l : K, RatFunc.C α * RatFunc.X + RatFunc.C β =
      RatFunc.C l * (RatFunc.C γ * RatFunc.X + RatFunc.C δ) := by
    by_cases hγ : γ = 0
    · have hδ : δ ≠ 0 := hγδ.resolve_left (not_not.2 hγ)
      have hα : α = 0 := by
        rw [hγ] at hαδ
        simpa [hδ] using hαδ
      refine ⟨β / δ, ?_⟩
      rw [hα, hγ]
      have hCδ : (RatFunc.C δ : RatFunc K) ≠ 0 := (map_ne_zero RatFunc.C).2 hδ
      simp only [map_zero, zero_mul, zero_add, map_div₀]
      field_simp
    · have hCγ : (RatFunc.C γ : RatFunc K) ≠ 0 := (map_ne_zero RatFunc.C).2 hγ
      refine ⟨α / γ, ?_⟩
      have : β = α / γ * δ := by
        rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hγ]; exact hαδ
      rw [this]
      simp only [map_mul, map_div₀]
      field_simp
  have hul : u = RatFunc.C l := by
    rw [hl] at heq
    exact mul_right_cancel₀ hm heq
  obtain ⟨c', hc'⟩ := hσ l
  have : ψ RatFunc.X = ψ (RatFunc.C c') := by rw [hψ, hc']; exact hul
  exact X_ne_C c' (ψ.injective this)

lemma ratDeriv_mul_sq {u : RatFunc K} {α β γ δ : K}
    (heq : u * (RatFunc.C γ * RatFunc.X + RatFunc.C δ) = RatFunc.C α * RatFunc.X + RatFunc.C β) :
    ratDeriv K u * (RatFunc.C γ * RatFunc.X + RatFunc.C δ) ^ 2 = RatFunc.C (α * δ - β * γ) := by
  have h := congrArg (ratDeriv K) heq
  simp only [ratDeriv_mul, ratDeriv_add, ratDeriv_C, ratDeriv_X] at h
  simp only [map_sub, map_mul]
  linear_combination (RatFunc.C γ * RatFunc.X + RatFunc.C δ) * h - RatFunc.C γ * heq

/-- The key stability computation: `ψ` maps `R' · (a + bX + cX²)` to `R' · (a₂ + b₂X + c₂X²)`. -/
lemma map_deriv_mul_quad (ψ : RatFunc K ≃+* RatFunc K) (σ : K → K)
    (hψ : ∀ c, ψ (RatFunc.C c) = RatFunc.C (σ c)) {R : RatFunc K} (hR : ψ R = R)
    {α β γ δ : K} (hΔ : α * δ - β * γ ≠ 0) (hm : RatFunc.C γ * RatFunc.X + RatFunc.C δ ≠ 0)
    (heq : ψ RatFunc.X * (RatFunc.C γ * RatFunc.X + RatFunc.C δ) =
      RatFunc.C α * RatFunc.X + RatFunc.C β) (a b c : K) :
    ∃ a₂ b₂ c₂ : K, ψ (ratDeriv K R * (RatFunc.C a + RatFunc.C b * RatFunc.X +
        RatFunc.C c * RatFunc.X ^ 2)) =
      ratDeriv K R * (RatFunc.C a₂ + RatFunc.C b₂ * RatFunc.X + RatFunc.C c₂ * RatFunc.X ^ 2) := by
  have hchain := ratDeriv_ringEquiv ψ σ hψ R
  rw [hR] at hchain
  have hDu := ratDeriv_mul_sq heq
  have hCΔ : (RatFunc.C (α * δ - β * γ) : RatFunc K) ≠ 0 := (map_ne_zero RatFunc.C).2 hΔ
  have hR2 : ratDeriv K R * (RatFunc.C γ * RatFunc.X + RatFunc.C δ) ^ 2 =
      ψ (ratDeriv K R) * RatFunc.C (α * δ - β * γ) := by
    linear_combination (RatFunc.C γ * RatFunc.X + RatFunc.C δ) ^ 2 * hchain +
      ψ (ratDeriv K R) * hDu
  have e0 : RatFunc.C (α * δ - β * γ) * RatFunc.C ((α * δ - β * γ)⁻¹ *
      (σ a * δ ^ 2 + σ b * β * δ + σ c * β ^ 2)) =
      RatFunc.C (σ a) * RatFunc.C δ ^ 2 + RatFunc.C (σ b) * RatFunc.C β * RatFunc.C δ +
        RatFunc.C (σ c) * RatFunc.C β ^ 2 := by
    rw [← map_mul, mul_inv_cancel_left₀ hΔ]; simp only [map_add, map_mul, map_pow]
  have e1 : RatFunc.C (α * δ - β * γ) * RatFunc.C ((α * δ - β * γ)⁻¹ *
      (2 * σ a * γ * δ + σ b * (α * δ + β * γ) + 2 * σ c * α * β)) =
      2 * RatFunc.C (σ a) * RatFunc.C γ * RatFunc.C δ +
        RatFunc.C (σ b) * (RatFunc.C α * RatFunc.C δ + RatFunc.C β * RatFunc.C γ) +
        2 * RatFunc.C (σ c) * RatFunc.C α * RatFunc.C β := by
    rw [← map_mul, mul_inv_cancel_left₀ hΔ]; simp only [map_add, map_mul, map_pow, map_ofNat]
  have e2 : RatFunc.C (α * δ - β * γ) * RatFunc.C ((α * δ - β * γ)⁻¹ *
      (σ a * γ ^ 2 + σ b * α * γ + σ c * α ^ 2)) =
      RatFunc.C (σ a) * RatFunc.C γ ^ 2 + RatFunc.C (σ b) * RatFunc.C α * RatFunc.C γ +
        RatFunc.C (σ c) * RatFunc.C α ^ 2 := by
    rw [← map_mul, mul_inv_cancel_left₀ hΔ]; simp only [map_add, map_mul, map_pow]
  refine ⟨(α * δ - β * γ)⁻¹ * (σ a * δ ^ 2 + σ b * β * δ + σ c * β ^ 2),
    (α * δ - β * γ)⁻¹ * (2 * σ a * γ * δ + σ b * (α * δ + β * γ) + 2 * σ c * α * β),
    (α * δ - β * γ)⁻¹ * (σ a * γ ^ 2 + σ b * α * γ + σ c * α ^ 2), ?_⟩
  rw [map_mul, map_add, map_add, map_mul, map_mul, map_pow, hψ, hψ, hψ]
  apply mul_right_cancel₀ (pow_ne_zero 2 hm)
  linear_combination
    (ψ (ratDeriv K R) * RatFunc.C (σ b) * (RatFunc.C γ * RatFunc.X + RatFunc.C δ) +
      ψ (ratDeriv K R) * RatFunc.C (σ c) * (ψ RatFunc.X * (RatFunc.C γ * RatFunc.X + RatFunc.C δ) +
        (RatFunc.C α * RatFunc.X + RatFunc.C β))) * heq
    - (RatFunc.C ((α * δ - β * γ)⁻¹ * (σ a * δ ^ 2 + σ b * β * δ + σ c * β ^ 2)) +
      RatFunc.C ((α * δ - β * γ)⁻¹ * (2 * σ a * γ * δ + σ b * (α * δ + β * γ) + 2 * σ c * α * β))
        * RatFunc.X +
      RatFunc.C ((α * δ - β * γ)⁻¹ * (σ a * γ ^ 2 + σ b * α * γ + σ c * α ^ 2)) *
        RatFunc.X ^ 2) * hR2
    - ψ (ratDeriv K R) * e0 - ψ (ratDeriv K R) * RatFunc.X * e1
    - ψ (ratDeriv K R) * RatFunc.X ^ 2 * e2

lemma smul_eq_C_mul (c : K) (x : RatFunc K) : c • x = RatFunc.C c * x := by
  rw [Algebra.smul_def]; rfl

lemma mem_span_quad (x : RatFunc K) :
    x ∈ Submodule.span K {(1 : RatFunc K), RatFunc.X, RatFunc.X ^ 2} ↔
      ∃ a b c : K, x = RatFunc.C a + RatFunc.C b * RatFunc.X + RatFunc.C c * RatFunc.X ^ 2 := by
  rw [Submodule.mem_span_insert]
  constructor
  · rintro ⟨a, z, hz, rfl⟩
    rw [Submodule.mem_span_pair] at hz
    obtain ⟨b, c, rfl⟩ := hz
    refine ⟨a, b, c, ?_⟩
    simp only [smul_eq_C_mul]
    ring
  · rintro ⟨a, b, c, rfl⟩
    refine ⟨a, RatFunc.C b * RatFunc.X + RatFunc.C c * RatFunc.X ^ 2, ?_, ?_⟩
    · rw [Submodule.mem_span_pair]
      exact ⟨b, c, by simp only [smul_eq_C_mul]⟩
    · simp only [smul_eq_C_mul]; ring

lemma finrank_span_quad : Module.finrank K
    (Submodule.span K {(1 : RatFunc K), RatFunc.X, RatFunc.X ^ 2}) = 3 := by
  have hli : LinearIndependent K ![(1 : RatFunc K), RatFunc.X, RatFunc.X ^ 2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, smul_eq_C_mul] at hg
    have h2 : algebraMap K[X] (RatFunc K) (Polynomial.C (g 0) + Polynomial.C (g 1) * Polynomial.X
        + Polynomial.C (g 2) * Polynomial.X ^ 2) = 0 := by
      simpa using hg
    have h3 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective K)).1 h2
    have c0 := congrArg (fun p => Polynomial.coeff p 0) h3
    have c1 := congrArg (fun p => Polynomial.coeff p 1) h3
    have c2 := congrArg (fun p => Polynomial.coeff p 2) h3
    simp [Polynomial.coeff_X, Polynomial.coeff_C] at c0 c1 c2
    intro i
    fin_cases i <;> simp [c0, c1, c2]
  have hr : Set.range ![(1 : RatFunc K), RatFunc.X, RatFunc.X ^ 2] =
      {(1 : RatFunc K), RatFunc.X, RatFunc.X ^ 2} := by
    ext x; simp [Fin.exists_fin_succ, eq_comm]; tauto
  rw [← hr, finrank_span_eq_card hli]
  simp

end KLOS.Conic.Mobius

end
