module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhOuterPhysical
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadPhysicalMassBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhOuterPower

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.AdmissibleShortSinhBroadOuter
open ProductMellin PhysicalProfileDyadic HOctantPoisson AdmissibleShortSinhOuterPhysical

/-- The actual broad finite cutoff and multiplier are retained in the outer family. -/
def family {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R : ℝ)(M : ℕ)
    (S : DyadicTailSummation.Index→Finset (Index 4)) : ℂ :=
  AdmissibleShortBroadPhysicalMassBound.family q T M S (fun v e z=>positive χ T Δ ((v.1+1:ℕ):ℝ) R v.2 z.2.2
    (octant e (HActualMellin.frequency z)))

theorem exists_family_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R : ℝ)(M K : ℕ)
      (S : DyadicTailSummation.Index→Finset (Index 4)),
      2≤(q:ℝ)*T → 1≤Δ → Δ^2≤T → (∀v,S v⊆packets 4 K) →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      ‖family χ T Δ R M S‖≤C*T/(1+Δ/2)^N*((q:ℝ)*T)^AdmissibleShortBroadPhysicalMassBound.loss M := by
  obtain ⟨C,hC,hb⟩ := exists_fourier_bound N
  obtain ⟨D,hD,hd⟩ := AdmissibleShortBroadPhysicalMassBound.exists_bound
  refine ⟨D*C,by positivity,?_⟩
  intro q _ χ T Δ R M K S hQ hΔ hDT hS hK
  have hT : 0<T := by nlinarith only [hΔ,hDT]
  have hh := hd q T M K S (fun v e z=>positive χ T Δ ((v.1+1:ℕ):ℝ) R v.2 z.2.2
    (octant e (HActualMellin.frequency z))) (C*T/(1+Δ/2)^N) hQ (by positivity) hS hK (by
      intro v hv e z hz hm
      let : NeZero z.2.2.val := ⟨z.2.2.ne_zero⟩
      exact (norm_term_le χ T Δ ((v.1+1:ℕ):ℝ) R v.2 (octant e (HActualMellin.frequency z))).trans
        (hb χ T Δ ((v.1+1:ℕ):ℝ) ((q*z.2.2.val:ℕ):ℝ) R v.2 _ hΔ hDT (by positivity)))
  exact hh.trans_eq (by ring)

theorem exists_rapid_bound (γ δ A : ℝ)(hγ : 0<γ)(hδ : 0<δ)(hA : 0≤A)(M : ℕ) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R : ℝ)(K : ℕ)
      (S : DyadicTailSummation.Index→Finset (Index 4)),
      2≤T → (q:ℝ)^γ≤T → 1≤Δ → T^δ≤Δ → Δ^2≤T →
      (∀v,S v⊆packets 4 K) →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      ‖family χ T Δ R M S‖≤C*((q:ℝ)*T)^(-A) := by
  obtain ⟨N,hN⟩ := SinhOuterPower.exists_saving γ δ (AdmissibleShortBroadPhysicalMassBound.loss M) A
    hγ hδ (AdmissibleShortBroadPhysicalMassBound.loss_nonneg M) hA
  obtain ⟨C,hC,hc⟩ := exists_family_bound N
  refine ⟨C*(2:ℝ)^N,by positivity,?_⟩
  intro q _ χ T Δ R K S hT hhigh hΔ hwidth hDT hS hK
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hQ : 2≤(q:ℝ)*T := by nlinarith only [hq,hT]
  apply (hc q χ T Δ R M K S hQ hΔ hDT hS hK).trans
  calc
    _ = C*(T/(1+Δ/2)^N*((q:ℝ)*T)^AdmissibleShortBroadPhysicalMassBound.loss M) := by ring
    _ ≤ C*((2:ℝ)^N*((q:ℝ)*T)^(-A)) := mul_le_mul_of_nonneg_left
      (hN q T Δ (by linarith only [hq]) (by linarith only [hT]) (by linarith only [hΔ]) hhigh hwidth) hC.le
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortSinhBroadOuter
