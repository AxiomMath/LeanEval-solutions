module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicQuotient
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.RelativePrincipalDomain
open UpperHalfPlane MeasureTheory Set HyperbolicQuotient Function
open scoped Pointwise

variable (H : Subgroup EffectiveModular) (K : Subgroup H)

instance countableCosets : Countable (H ⧸ K) :=
  Function.Surjective.countable Quotient.mk_surjective

/-- Actual stabilizer-domain tiles inside a principal effective modular domain. -/
def tile (i : H ⧸ K) : Set ℍ := (Quotient.out i)⁻¹ • subgroupDomain H

def domain : Set ℍ := ⋃ i : H ⧸ K, tile H K i

lemma measurable_tile (i : H ⧸ K) : MeasurableSet (tile H K i) :=
  (measurableSet_subgroupDomain H).const_smul _

lemma measurable_domain : MeasurableSet (domain H K) := MeasurableSet.iUnion (measurable_tile H K)

lemma ae_covers : ∀ᵐ z : ℍ, ∃ k : K, k • z ∈ domain H K := by
  filter_upwards [ae_covers_subgroupDomain H] with z hz
  obtain ⟨g,hg⟩ := hz
  obtain ⟨k,hk⟩ := QuotientGroup.mk_out_eq_mul K g
  refine ⟨k⁻¹,Set.mem_iUnion.mpr ⟨(g : H ⧸ K),?_⟩⟩
  unfold tile
  rw [hk]
  refine ⟨g • z,hg,?_⟩
  simp only [mul_inv_rev,mul_smul,inv_smul_smul]
  rfl

lemma eq_one (k : K) {z : ℍ} (hz : z ∈ domain H K) (hkz : k • z ∈ domain H K) : k=1 := by
  obtain ⟨i,u,hu,rfl⟩ := Set.mem_iUnion.mp hz
  obtain ⟨j,v,hv,he⟩ := Set.mem_iUnion.mp hkz
  have hg : (Quotient.out j * k.val * (Quotient.out i)⁻¹) • u ∈ subgroupDomain H := by
    have hhe := congrArg (fun z : ℍ => Quotient.out j • z) he
    simp only [smul_inv_smul] at hhe
    rw [mul_smul,mul_smul]
    change Quotient.out j • (k • ((Quotient.out i)⁻¹ • u)) ∈ subgroupDomain H
    rw [←hhe]
    exact hv
  have h := eq_one_of_subgroupDomain H _ hu hg
  have hr : (Quotient.out j)⁻¹*Quotient.out i=k.val := by
    have hh := congrArg (fun a : H => (Quotient.out j)⁻¹*a*Quotient.out i) h
    simpa [mul_assoc] using hh.symm
  have hij : j=i := by
    have hh : ((Quotient.out j:H):H⧸K)=((Quotient.out i:H):H⧸K) := QuotientGroup.eq.mpr (hr ▸ k.property)
    simpa using hh
  subst j
  apply Subtype.ext
  simpa using hr.symm

lemma fundamental : IsFundamentalDomain K (domain H K) volume := by
  apply IsFundamentalDomain.mk'' (measurable_domain H K).nullMeasurableSet (ae_covers H K)
  · intro k hk
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    rintro z ⟨w,hw,rfl⟩ hz
    exact hk (eq_one H K k hw hz)
  · intro k
    exact (measurePreserving_smul k volume).quasiMeasurePreserving

lemma disjoint_tiles : Pairwise (Disjoint on tile H K) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,he⟩ ⟨v,hv,hv'⟩
  change (Quotient.out i)⁻¹ • u = z at he
  change (Quotient.out j)⁻¹ • v = z at hv'
  have h : (Quotient.out j*(Quotient.out i)⁻¹) • u ∈ subgroupDomain H := by
    rw [mul_smul,he,←hv',smul_inv_smul]
    exact hv
  have heq := eq_one_of_subgroupDomain H _ hu h
  have ho : Quotient.out i=Quotient.out j := by
    have hh := congrArg (fun g : H => g*Quotient.out i) heq
    simpa only [mul_assoc,inv_mul_cancel,mul_one,one_mul] using hh.symm
  exact hij (by simpa using congrArg (fun g : H => (g:H⧸K)) ho)

lemma integral_tile {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℍ → E) (i : H ⧸ K) :
    (∫ z in tile H K i, f z) = ∫ z in subgroupDomain H, f ((Quotient.out i)⁻¹ • z) :=
  (measurePreserving_smul (Quotient.out i)⁻¹ volume).setIntegral_image_emb
    (measurableEmbedding_const_smul _) f (subgroupDomain H)

/-- Actual countable unfolding onto a genuine stabilizer fundamental domain; all
integrability and absolute-sum hypotheses are explicit. -/
lemma unfold_integral (f : ℍ → ℂ)
    (hi : ∀ i : H⧸K, IntegrableOn (fun z => f ((Quotient.out i)⁻¹ • z)) (subgroupDomain H))
    (hs : Summable (fun i : H⧸K => ∫ z in subgroupDomain H, ‖f ((Quotient.out i)⁻¹ • z)‖)) :
    IntegrableOn f (domain H K) ∧
      (∫ z in domain H K, f z) = ∑' i : H⧸K, ∫ z in subgroupDomain H, f ((Quotient.out i)⁻¹ • z) := by
  have ht (i : H⧸K) : IntegrableOn f (tile H K i) :=
    ((measurePreserving_smul (Quotient.out i)⁻¹ volume).integrableOn_image
      (measurableEmbedding_const_smul _)).mpr (hi i)
  have hi' : IntegrableOn f (domain H K) := integrableOn_iUnion_of_summable_integral_norm ht
    (by simpa only [integral_tile] using hs)
  refine ⟨hi',?_⟩
  rw [domain,integral_iUnion (measurable_tile H K) (disjoint_tiles H K) hi']
  exact tsum_congr (integral_tile H K f)

end DirichletWeylBound.RelativePrincipalDomain
