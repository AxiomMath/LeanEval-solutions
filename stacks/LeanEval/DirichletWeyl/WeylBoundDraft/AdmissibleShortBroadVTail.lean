module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPhysicalVTail
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortBroadVTail
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson PhysicalProfileDyadic
open AdmissibleShortRetainedHArithmetic AdmissibleShortBroadPhysicalMassBound

/-- The literal original selected broad family with an additional physical v multiplier. -/
def family {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M K : ℕ)(κ : ℝ→ℂ) : ℂ :=
  AdmissibleShortBroadPhysicalMassBound.family q T M (AdmissibleShortHeightProfile.large q T K)
    (fun v e z=>value χ T Δ ((v.1+1:ℕ):ℝ) v.2 1 κ z.2.2 (octant e (HActualMellin.frequency z))+
      value χ T Δ ((v.1+1:ℕ):ℝ) v.2 (-1) κ z.2.2 (octant e (HActualMellin.frequency z)))

lemma original_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(M K : ℕ) :
    family χ T Δ M K (fun _=>1)=AdmissibleShortBroadSpatialComplement.retained χ T Δ M K := by
  unfold family AdmissibleShortBroadSpatialComplement.retained
  congr 1
  funext v e z
  exact value_one χ hΔ hDT (by positivity) v.2 z.2.2 _

/-- Exact physical-cutoff decomposition of the entire retained original family. -/
lemma original_split {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(M K : ℕ)(R : ℝ) :
    AdmissibleShortBroadSpatialComplement.retained χ T Δ M K=
      family χ T Δ M K (AdmissibleShortPhysicalVTail.cutoff R)+
      family χ T Δ M K (AdmissibleShortPhysicalVTail.exterior R) := by
  rw [←original_eq χ hΔ hDT]
  unfold family
  rw [←family_add]
  congr 1
  funext v e z
  rw [AdmissibleShortPhysicalVTail.value_split χ hΔ hDT (by positivity),
    AdmissibleShortPhysicalVTail.value_split χ hΔ hDT (by positivity)]
  ring

/-- Exact H series reconstruction of the compact physical part (and of any multiplier). -/
lemma series_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (T Δ : ℝ)(M K : ℕ)(κ : ℝ→ℂ) :
    family χ T Δ M K κ=
      ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
        ∑k∈AdmissibleShortHeightProfile.large q T K v,
          (AdmissibleShortRetainedHSeries.series χ T Δ M v e k 1 κ+
            AdmissibleShortRetainedHSeries.series χ T Δ M v e k (-1) κ) := by
  simp_rw [Finset.sum_add_distrib,AdmissibleShortRetainedHSeries.sum_series_eq χ hχ]
  simp only [family,AdmissibleShortBroadPhysicalMassBound.family,mul_add,Finset.sum_add_distrib]

/-- Arbitrary physical v-exterior decay survives the true arithmetic and dyadic family sum.
The cutoff and original harmonic d-weight introduce only the fixed recorded polynomial loss. -/
theorem exists_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R : ℝ)(M K : ℕ),
      2≤(q:ℝ)*T → 1≤Δ → Δ^2≤T → 0<R →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      ‖family χ T Δ M K (AdmissibleShortPhysicalVTail.exterior R)‖≤
        C*T*((q:ℝ)*T)^loss M/(1+Δ*R)^N := by
  obtain ⟨A,hA,ha⟩ := AdmissibleShortPhysicalVTail.exists_value_bound N
  obtain ⟨B,hB,hb⟩ := AdmissibleShortBroadPhysicalMassBound.exists_bound
  refine ⟨B*(2*A),by positivity,?_⟩
  intro q iq χ T Δ R M K hQ hΔ hDT hR hK
  have hT : 0<T := by nlinarith
  have h := hb q T M K (AdmissibleShortHeightProfile.large q T K)
    (fun v e z=>value χ T Δ ((v.1+1:ℕ):ℝ) v.2 1 (AdmissibleShortPhysicalVTail.exterior R)
        z.2.2 (octant e (HActualMellin.frequency z))+
      value χ T Δ ((v.1+1:ℕ):ℝ) v.2 (-1) (AdmissibleShortPhysicalVTail.exterior R)
        z.2.2 (octant e (HActualMellin.frequency z)))
    (2*A*T/(1+Δ*R)^N) hQ (by positivity) (fun v=>Finset.filter_subset ..) hK ?_
  · exact h.trans_eq (by ring)
  intro v hv e z hz hm
  apply (norm_add_le _ _).trans
  exact (add_le_add (ha q χ T Δ _ R v.2 1 z.2.2 _ hΔ hDT (by positivity) hR)
    (ha q χ T Δ _ R v.2 (-1) z.2.2 _ hΔ hDT (by positivity) hR)).trans_eq (by ring)

end DirichletWeylBound.AdmissibleShortBroadVTail
