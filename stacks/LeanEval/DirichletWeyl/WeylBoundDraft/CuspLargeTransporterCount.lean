module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspTransporterCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspLargeTransporterMatrix

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspLargeTransporterCount
open HyperbolicQuotient CompactOrbitMass CuspBandRestriction CuspScaling CuspTransporterCount
open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise

/-- Original integral codes of actual large-band transporters grow at most linearly in height. -/
theorem code_le {q : ℕ} [NeZero q] (σ : KloostermanCosets.SL2) {a : ℝ} (ha : 1 ≤ a)
    (g : effectiveGamma0 q)
    (hg : g ∈ transporters (q := q) (scaledBox (q := q) σ a (2*a))
      (scaledBox_compact (q := q) σ (zero_lt_one.trans_le ha))) :
    ∀ i, |(code g i:ℝ)| ≤ CuspTransporterConjugation.conjugationConstant (scaling q σ)*a := by
  obtain ⟨v,⟨u,hu,he⟩,hv⟩ := (transporter_mem _ _ g).mp hg
  obtain ⟨z,hz,rfl⟩ := hu
  obtain ⟨w,hw,rfl⟩ := hv
  have he' : mapGL ℝ (lift g).val • (scaling q σ • z) = scaling q σ • w := by
    rwa [lift_smul]
  have hb := CuspLargeTransporterMatrix.conjugated_entries_le ha (scaling q σ) (mapGL ℝ (lift g).val)
    (by simp) z w hz hw he'
  intro i
  simpa only [code,mapGL_coe_matrix,Matrix.SpecialLinearGroup.map_apply_coe,RingHom.mapMatrix_apply,
    Matrix.map_apply,algebraMap_int_eq,Int.coe_castRingHom] using hb i.1 i.2

/-- The genuine large-band transporter cardinality is at most quartic in height. -/
theorem exists_card_bound {q : ℕ} [NeZero q] (σ : KloostermanCosets.SL2) : ∃ C : ℝ, 0 < C ∧
    ∀ a : ℝ, ∀ ha : 1 ≤ a,
      ((transporters (q := q) (scaledBox (q := q) σ a (2*a))
        (scaledBox_compact (q := q) σ (zero_lt_one.trans_le ha))).card:ℝ) ≤ C*a^4 := by
  let K := CuspTransporterConjugation.conjugationConstant (scaling q σ)
  have hK : 0 < K := CuspTransporterConjugation.conjugationConstant_pos _
  refine ⟨(2*K+3)^4,by positivity,?_⟩
  intro a ha
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hb := CuspTransporterCountScalar.card_le
    (transporters (q := q) (scaledBox (q := q) σ a (2*a)) (scaledBox_compact (q := q) σ ha0))
    code code_injective hK.le (by positivity : 0 < 1/a) ((div_le_iff₀ ha0).mpr (by simpa using ha))
    (fun g hg i => show |(code g i:ℝ)| ≤ K/(1/a) from by
      simpa [div_div] using code_le σ ha g hg i)
  convert hb using 1 <;> field_simp

end DirichletWeylBound.CuspLargeTransporterCount
