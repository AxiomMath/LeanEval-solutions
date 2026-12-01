module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspBandRestriction
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspTransporterConjugation
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspTransporterCountScalar

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspTransporterCount
open HyperbolicQuotient CompactOrbitMass CuspBandRestriction CuspScaling
open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise

/-- A genuine integral Gamma0 lift of each element of the effective group. -/
def lift {q : ℕ} (g : effectiveGamma0 q) : CongruenceSubgroup.Gamma0 q :=
  (gamma0Projection_surjective q g).choose

@[simp] theorem projection_lift {q : ℕ} (g : effectiveGamma0 q) : gamma0Projection q (lift g) = g :=
  (gamma0Projection_surjective q g).choose_spec

theorem lift_injective {q : ℕ} : Function.Injective (@lift q) := by
  intro g h he
  have := congrArg (gamma0Projection q) he
  simpa using this

/-- Coding by all four original integral entries preserves the effective group without center multiplicity. -/
def code {q : ℕ} (g : effectiveGamma0 q) (i : Fin 2 × Fin 2) : ℤ := (lift g).val i.1 i.2

theorem code_injective {q : ℕ} : Function.Injective (@code q) := by
  intro g h he
  apply lift_injective
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  exact congrFun he (i,j)

/-- Integral lifts have exactly the actual effective action. -/
theorem lift_smul {q : ℕ} (g : effectiveGamma0 q) (z : UpperHalfPlane) :
    mapGL ℝ (lift g).val • z = g • z := by
  change gamma0Projection q (lift g) • z = g • z
  rw [projection_lift]

/-- Every actual compact transporter satisfies the explicit entry bound in the original integral basis. -/
theorem code_le {q : ℕ} [NeZero q] (σ : KloostermanCosets.SL2) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (g : effectiveGamma0 q)
    (hg : g ∈ transporters (q := q) (scaledBox (q := q) σ a (2*a)) (scaledBox_compact (q := q) σ ha)) :
    ∀ i, |(code g i:ℝ)| ≤ CuspTransporterConjugation.conjugationConstant (scaling q σ)/a := by
  obtain ⟨v,⟨u,hu,he⟩,hv⟩ := (transporter_mem _ _ g).mp hg
  obtain ⟨z,hz,rfl⟩ := hu
  obtain ⟨w,hw,rfl⟩ := hv
  have he' : mapGL ℝ (lift g).val • (scaling q σ • z) = scaling q σ • w := by
    rwa [lift_smul]
  have hb := CuspTransporterConjugation.entries_le ha ha1 (scaling q σ) (mapGL ℝ (lift g).val)
    (by simp) z w hz hw he'
  intro i
  simpa only [code,mapGL_coe_matrix,Matrix.SpecialLinearGroup.map_apply_coe,RingHom.mapMatrix_apply,
    Matrix.map_apply,algebraMap_int_eq,Int.coe_castRingHom] using hb i.1 i.2

/-- Quantitative actual transporter count: the constant depends only on the fixed normalized chart. -/
theorem exists_card_bound {q : ℕ} [NeZero q] (σ : KloostermanCosets.SL2) : ∃ C : ℝ, 0 < C ∧
    ∀ a : ℝ, ∀ ha : 0 < a, a ≤ 1 →
      ((transporters (q := q) (scaledBox (q := q) σ a (2*a)) (scaledBox_compact (q := q) σ ha)).card:ℝ) ≤ C/a^4 := by
  let K := CuspTransporterConjugation.conjugationConstant (scaling q σ)
  have hK : 0 < K := CuspTransporterConjugation.conjugationConstant_pos _
  refine ⟨(2*K+3)^4,by positivity,?_⟩
  intro a ha ha1
  exact CuspTransporterCountScalar.card_le _ code code_injective hK.le ha ha1
    (fun g hg => code_le σ ha ha1 g hg)

end DirichletWeylBound.CuspTransporterCount
