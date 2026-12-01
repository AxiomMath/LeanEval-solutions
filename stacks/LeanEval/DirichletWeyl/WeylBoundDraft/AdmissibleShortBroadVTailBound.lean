module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadVTail
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmallXPowerAbsorption

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortBroadVTailBound
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson PhysicalProfileDyadic
open AdmissibleShortBroadPhysicalMassBound

def radius : ℝ := 1/8

def compact {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M K : ℕ) : ℂ :=
  AdmissibleShortBroadVTail.family χ T Δ M K (AdmissibleShortPhysicalVTail.cutoff radius)

def exterior {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M K : ℕ) : ℂ :=
  AdmissibleShortBroadVTail.family χ T Δ M K (AdmissibleShortPhysicalVTail.exterior radius)

lemma exists_power (δ B : ℝ)(hδ : 0<δ) : ∃N : ℕ,∀{T Δ : ℝ},1≤T → T^δ≤Δ →
    T/(1+Δ*radius)^N≤(8:ℝ)^N*T^(-B) := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((B+1)/δ)
  refine ⟨N,?_⟩
  intro T Δ hT hΔ
  have hT0 : 0<T := by linarith
  have hD : 0<Δ := (Real.rpow_pos_of_pos hT0 δ).trans_le hΔ
  have hN' : B+1≤δ*(N:ℝ) := by
    have h := (div_le_iff₀ hδ).mp hN
    nlinarith
  have hRad : 0<radius := by norm_num [radius]
  have he : (T^δ)^N=T^(δ*(N:ℝ)) := by rw [←Real.rpow_natCast,←Real.rpow_mul hT0.le]
  calc
    _ ≤ T/(Δ*radius)^N := div_le_div_of_nonneg_left hT0.le (by positivity) (by gcongr;linarith)
    _ = (8:ℝ)^N*(T/Δ^N) := by
      unfold radius
      rw [mul_pow]
      field_simp
      rw [←mul_pow]
      norm_num
    _ ≤ (8:ℝ)^N*(T/(T^δ)^N) := by gcongr
    _ = (8:ℝ)^N*T^(1-δ*(N:ℝ)) := by rw [he,Real.rpow_sub hT0,Real.rpow_one]
    _ ≤ (8:ℝ)^N*T^(-B) := by gcongr;linarith

/-- The compact physical v removal has every height saving with the true broad-family loss. -/
theorem exists_polynomial_bound (δ B : ℝ)(hδ : 0<δ)(M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(K : ℕ),
      2≤T → T^δ≤Δ → Δ^2≤T →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      ‖exterior χ T Δ M K‖≤C*((q:ℝ)*T)^loss M*T^(-B) := by
  obtain ⟨N,hN⟩ := exists_power δ B hδ
  obtain ⟨C,hC,hc⟩ := AdmissibleShortBroadVTail.exists_bound N
  refine ⟨C*8^N,by positivity,?_⟩
  intro q iq χ T Δ K hT hΔ hDT hK
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hD : 1≤Δ := (Real.one_le_rpow (by linarith) hδ.le).trans hΔ
  apply (hc q χ T Δ radius M K (by nlinarith) hD hDT (by norm_num [radius]) hK).trans
  calc
    _ = C*((q:ℝ)*T)^loss M*(T/(1+Δ*radius)^N) := by ring
    _ ≤ C*((q:ℝ)*T)^loss M*(8^N*T^(-B)) := by gcongr;exact hN (by linarith) hΔ
    _ = _ := by ring

/-- Uniform arbitrary conductor saving for the actual original v-exterior, before projection. -/
theorem exists_bound (δ γ A : ℝ)(hδ : 0<δ)(hγ : 0<γ)(hA : 0≤A)(M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(K : ℕ),
      2*(q:ℝ)^γ≤T → T^δ≤Δ → Δ^2≤T →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      ‖exterior χ T Δ M K‖≤C*((q:ℝ)*T)^(-A) := by
  obtain ⟨C,hC,hc⟩ := exists_polynomial_bound δ ((loss M+A)*(1+γ⁻¹)) hδ M
  refine ⟨C,hC,?_⟩
  intro q iq χ T Δ K hT hΔ hDT hK
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  obtain ⟨hT2,hqT⟩ := SmallXPowerAbsorption.threshold hq hγ.le (by norm_num : (1:ℝ)≤2) hT
  apply (hc q χ T Δ K hT2 hΔ hDT hK).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (SmallXPowerAbsorption.absorb (by linarith : (0:ℝ)<q) (by linarith) hγ hqT (loss_nonneg M) hA) hC.le

lemma original_split {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(M K : ℕ) :
    AdmissibleShortBroadSpatialComplement.retained χ T Δ M K=
      compact χ T Δ M K+exterior χ T Δ M K :=
  AdmissibleShortBroadVTail.original_split χ hΔ hDT M K radius

end DirichletWeylBound.AdmissibleShortBroadVTailBound
