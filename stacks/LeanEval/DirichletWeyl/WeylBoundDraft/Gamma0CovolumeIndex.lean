module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticConstantVector
public import Mathlib.GroupTheory.Index

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.Gamma0CovolumeIndex
open Complex MeasureTheory HyperbolicQuotient QuadraticConstantVector
open scoped Pointwise ENNReal

/-- Distinct effective subgroup cosets give disjoint original translated open modular domains. -/
lemma translates_disjoint (H : Subgroup EffectiveModular) :
    Pairwise (fun i j : EffectiveModular ⧸ H =>
      Disjoint (i.out⁻¹ • ModularGroup.fdo) (j.out⁻¹ • ModularGroup.fdo)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,he⟩ ⟨v,hv,hf⟩
  change i.out⁻¹ • u=z at he
  change j.out⁻¹ • v=z at hf
  have hg : (j.out*i.out⁻¹) • u∈ModularGroup.fdo := by
    rw [mul_smul,he,←hf,smul_inv_smul]
    exact hv
  have hm := effective_eq_one_of_fdo hu hg
  have hout : i.out=j.out := by
    have h := congrArg (fun g : EffectiveModular => g*i.out) hm
    simpa using h.symm
  apply hij
  exact (Quotient.out_eq i).symm.trans ((congrArg (Quotient.mk _) hout).trans (Quotient.out_eq j))

/-- The genuine subgroup fundamental-domain volume scales by its actual finite index. -/
theorem volume_subgroupDomain (H : Subgroup EffectiveModular) [H.FiniteIndex] :
    volume (subgroupDomain H)=(H.index:ℝ≥0∞)*volume ModularGroup.fdo := by
  let : Fintype (EffectiveModular ⧸ H) := Fintype.ofFinite _
  rw [subgroupDomain,measure_iUnion (fun i j hij => translates_disjoint H hij)
    (fun i => ModularGroup.isOpen_fdo.measurableSet.const_smul _)]
  simp [measure_smul,tsum_fintype,Subgroup.index,Nat.card_eq_fintype_card,nsmul_eq_mul]

/-- Removing the central pair leaves the exact Gamma0 index unchanged. -/
lemma effective_index (q : ℕ) : (effectiveGamma0 q).index=(CongruenceSubgroup.Gamma0 q).index := by
  apply Subgroup.index_map_eq _ effectiveProjection_surjective
  intro g hg
  rcases (effectiveProjection_eq_one_iff g).mp hg with rfl | rfl
  · exact (CongruenceSubgroup.Gamma0 q).one_mem
  · apply CongruenceSubgroup.Gamma0_mem.mpr
    simp

/-- Literal covolume of the fixed original quotient in terms of the modular open domain. -/
theorem covolume_eq (q : ℕ) [NeZero q] :
    QuadraticConstantVector.covolume q=((CongruenceSubgroup.Gamma0 q).index:ℝ)*(volume ModularGroup.fdo).toReal := by
  unfold QuadraticConstantVector.covolume gamma0Domain
  rw [volume_subgroupDomain,ENNReal.toReal_mul,ENNReal.toReal_natCast,effective_index]

end DirichletWeylBound.Gamma0CovolumeIndex
