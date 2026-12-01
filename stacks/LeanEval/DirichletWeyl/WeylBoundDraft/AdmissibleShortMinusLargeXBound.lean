module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortMinusLargeXTerm
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortMinusLargeXProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPhysicalMassBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmallXPowerAbsorption

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortMinusLargeXBound
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortMinusLargeXProfile

def value {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M K : ℕ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    ∑k∈outer q T K v,AdmissibleShortPhysicalSpectrum.series χ true T Δ M v e k

/-- Arbitrary height decay for the original MINUS large-X family, with explicit finite-cutoff cost. -/
theorem exists_polynomial_bound (δ B : ℝ)(hδ : 0<δ)(M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive →
    ∀(T Δ : ℝ)(K : ℕ),2≤T → T^δ≤Δ → Δ^2≤T →
      (∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K) →
      ‖value χ T Δ M K‖≤C*((q:ℝ)*T)^AdmissibleShortPhysicalMassBound.loss M*T^(-B) := by
  obtain ⟨C,hC,hc⟩ := AdmissibleShortMinusLargeXTerm.exists_term_bound δ B hδ
  obtain ⟨D,hD,hd⟩ := AdmissibleShortPhysicalMassBound.exists_bound
  refine ⟨D*C,mul_pos hD hC,?_⟩
  intro q iq χ hχ T Δ K hT hΔ hDT hK
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  unfold value
  rw [AdmissibleShortPhysicalMassBound.original_eq χ hχ]
  have hh := hd q T M K (outer q T K) _ (C*T^(-B)) (by nlinarith) (by positivity)
    (fun v=>Finset.filter_subset ..) hK (by
      intro v _ e z _ hm
      let : NeZero z.2.2.val := ⟨z.2.2.ne_zero⟩
      have hb := hc q z.2.2.val χ T Δ ((v.1+1:ℕ):ℝ) v.2 (by linarith) hΔ hDT (by positivity)
        (outer_argument T K v z hm) (octant e (HActualMellin.frequency z))
      exact hb.trans_eq (by ring))
  exact hh.trans_eq (by ring)

/-- Original H large-X removal has arbitrary conductor saving above a fixed power threshold. -/
theorem exists_bound (δ γ A : ℝ)(hδ : 0<δ)(hγ : 0<γ)(hA : 0≤A)(M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive →
    ∀(T Δ : ℝ)(K : ℕ),2*(q:ℝ)^γ≤T → T^δ≤Δ → Δ^2≤T →
      (∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K) →
      ‖value χ T Δ M K‖≤C*((q:ℝ)*T)^(-A) := by
  obtain ⟨C,hC,hc⟩ := exists_polynomial_bound δ
    ((AdmissibleShortPhysicalMassBound.loss M+A)*(1+γ⁻¹)) hδ M
  refine ⟨C,hC,?_⟩
  intro q iq χ hχ T Δ K hT hΔ hDT hK
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hq0 : (0:ℝ)<q := by linarith
  obtain ⟨hT2,hqT⟩ := SmallXPowerAbsorption.threshold hq hγ.le (by norm_num : (1:ℝ)≤2) hT
  apply (hc q χ hχ T Δ K hT2 hΔ hDT hK).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (SmallXPowerAbsorption.absorb hq0 (by linarith) hγ hqT
      (AdmissibleShortPhysicalMassBound.loss_nonneg M) hA) hC.le

/-- The actual finiteNEW MINUS expression reduces to original centerX≤8T H packets.
This controls the removed original tail, not its separate spectral projections. -/
theorem exists_reduction_bound (δ γ A : ℝ)(hδ : 0<δ)(hγ : 0<γ)(hA : 0≤A)(M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive →
    ∀(T Δ : ℝ)(K : ℕ),2*(q:ℝ)^γ≤T → T^δ≤Δ → Δ^2≤T →
      (∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K) →
      ‖AdmissibleShortFiniteRestriction.finite χ true T Δ M-
        (AdmissibleShortHFullFamily.zeroResidual χ true T Δ M+
          ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
            ∑k∈inner q T K v,AdmissibleShortPhysicalSpectrum.series χ true T Δ M v e k)‖≤C*((q:ℝ)*T)^(-A) := by
  obtain ⟨C,hC,hc⟩ := exists_bound δ γ A hδ hγ hA M
  refine ⟨C,hC,?_⟩
  intro q iq χ hχ T Δ K hT hΔ hDT hK
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hT2 := (SmallXPowerAbsorption.threshold hq hγ.le (by norm_num : (1:ℝ)≤2) hT).1
  have hD : 1≤Δ := (Real.one_le_rpow (by linarith) hδ.le).trans hΔ
  rw [finite_eq χ hχ T (by linarith) M K (by positivity) hK]
  simp only [Finset.sum_add_distrib]
  convert hc q χ hχ T Δ K hT hΔ hDT hK using 1
  dsimp [value]
  congr 1
  ring

end DirichletWeylBound.AdmissibleShortMinusLargeXBound
