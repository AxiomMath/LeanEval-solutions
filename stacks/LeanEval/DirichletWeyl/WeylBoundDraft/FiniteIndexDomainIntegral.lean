module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RelativePrincipalDomain

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteIndexDomainIntegral
open UpperHalfPlane MeasureTheory Set HyperbolicQuotient
open scoped Pointwise

lemma fundamental_subgroupOf (H L : Subgroup EffectiveModular) (hLH : L≤H) :
    IsFundamentalDomain (L.subgroupOf H) (subgroupDomain L) volume := by
  let e := Subgroup.subgroupOfEquivOfLe hLH
  refine ⟨(measurableSet_subgroupDomain L).nullMeasurableSet,?_,?_⟩
  · filter_upwards [ae_covers_subgroupDomain L] with z hz
    obtain ⟨g,hg⟩ := hz
    refine ⟨e.symm g,?_⟩
    change e (e.symm g) • z∈subgroupDomain L
    simpa using hg
  · intro g k hgk
    have hne : e g≠e k := fun he => hgk (e.injective he)
    change AEDisjoint (volume:Measure ℍ) ((e g) • subgroupDomain L) ((e k) • subgroupDomain L)
    exact (subgroupDomain_fundamental L).aedisjoint hne

/-- Exact integral scaling between actual subgroup domains for a finite-index inclusion. -/
lemma integral_subgroup (H L : Subgroup EffectiveModular) (hLH : L≤H)
    [(L.subgroupOf H).FiniteIndex] (f : ℍ→ℂ)
    (hf : ∀g : H,∀z : ℍ,f (g • z)=f z) (hi : IntegrableOn f (subgroupDomain H)) :
    (∫z in subgroupDomain L,f z)=(L.relIndex H:ℂ)*∫z in subgroupDomain H,f z := by
  let : Fintype (H⧸L.subgroupOf H) := Fintype.ofFinite _
  have h := RelativePrincipalDomain.unfold_integral H (L.subgroupOf H) f
    (by intro i;simpa only [hf] using hi)
    (by simp only [hf]; exact (hasSum_fintype _).summable)
  have he := (fundamental_subgroupOf H L hLH).setIntegral_eq
    (RelativePrincipalDomain.fundamental H (L.subgroupOf H))
    (fun g z => hf g.val z)
  rw [he,h.2]
  simp only [hf,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  congr 1
  exact_mod_cast (Nat.card_eq_fintype_card (α:=H⧸L.subgroupOf H)).symm

end DirichletWeylBound.FiniteIndexDomainIntegral
