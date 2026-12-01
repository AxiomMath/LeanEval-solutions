module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RelativePrincipalDomain

set_option maxSynthPendingDepth 3

/-!
# POS-Ξ X5 (measure-theoretic part of `integral_thetaU`)

For subgroups `K ≤ G` of the effective modular group with `[G : K] < ∞`, the integral of a `K`-invariant function over
the fundamental domain `subgroupDomain K` is the sum over `G/K` of the integrals over `subgroupDomain G` of the
translates `f ((out i)⁻¹ z)` (`setIntegral_subgroupDomain_eq`); for `G`-invariant `f` this is `[G:K] ∫_{FD G} f`.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open UpperHalfPlane MeasureTheory HyperbolicQuotient Set
open scoped Pointwise

variable {G K : Subgroup EffectiveModular}

/-- A fundamental domain for `K.subgroupOf G` is one for `K` (same action on `ℍ`). -/
theorem isFundamentalDomain_of_subgroupOf (hK : K ≤ G) {s : Set ℍ}
    (hs : IsFundamentalDomain (K.subgroupOf G) s volume) : IsFundamentalDomain K s volume := by
  refine IsFundamentalDomain.mk'' hs.nullMeasurableSet ?_ ?_ ?_
  · filter_upwards [hs.ae_covers] with x hx
    obtain ⟨g, hg⟩ := hx
    exact ⟨⟨g.1.1, g.2⟩, hg⟩
  · intro k hk
    let k' : K.subgroupOf G := ⟨⟨k.1, hK k.2⟩, k.2⟩
    have hne : k' ≠ 1 := fun h => hk (Subtype.ext (congrArg (fun x : K.subgroupOf G => x.1.1) h))
    have := hs.aedisjoint (i := k') (j := 1) hne
    simp only [Function.onFun, one_smul] at this
    exact this
  · intro k
    exact (measurePreserving_smul k volume).quasiMeasurePreserving

theorem integrableOn_comp_out (hK : K ≤ G) {f : ℍ → ℂ}
    (hfK : ∀ (k : K) (z : ℍ), f (k • z) = f z) (hf : IntegrableOn f (subgroupDomain K))
    (i : G ⧸ K.subgroupOf G) :
    IntegrableOn (fun z => f ((Quotient.out i : G)⁻¹ • z)) (subgroupDomain G) := by
  have hFD1 := subgroupDomain_fundamental K
  have hFD2 : IsFundamentalDomain K (DirichletWeylBound.RelativePrincipalDomain.domain G (K.subgroupOf G))
      volume :=
    isFundamentalDomain_of_subgroupOf hK (DirichletWeylBound.RelativePrincipalDomain.fundamental G _)
  have hI := (hFD1.integrableOn_iff hFD2 hfK).mp hf
  have h1 : IntegrableOn f (DirichletWeylBound.RelativePrincipalDomain.tile G (K.subgroupOf G) i) :=
    hI.mono_set (Set.subset_iUnion (DirichletWeylBound.RelativePrincipalDomain.tile G (K.subgroupOf G)) i)
  change IntegrableOn f ((fun z : ℍ => (Quotient.out i : G)⁻¹ • z) '' subgroupDomain G) at h1
  exact ((measurePreserving_smul (Quotient.out i : G)⁻¹ volume).integrableOn_image
    (measurableEmbedding_const_smul _)).mp h1

/-- A `G`-invariant function integrable on `FD G` is integrable on `FD K`, `K ≤ G` of finite relative index. -/
theorem integrableOn_subgroupDomain_of_le (hK : K ≤ G) [Finite (G ⧸ K.subgroupOf G)] {f : ℍ → ℂ}
    (hfG : ∀ (g : G) (z : ℍ), f (g • z) = f z) (hf : IntegrableOn f (subgroupDomain G)) :
    IntegrableOn f (subgroupDomain K) := by
  have hFD1 := subgroupDomain_fundamental K
  have hFD2 : IsFundamentalDomain K (DirichletWeylBound.RelativePrincipalDomain.domain G (K.subgroupOf G))
      volume :=
    isFundamentalDomain_of_subgroupOf hK (DirichletWeylBound.RelativePrincipalDomain.fundamental G _)
  rw [hFD1.integrableOn_iff hFD2 (fun k z => hfG ⟨k.1, hK k.2⟩ z)]
  unfold DirichletWeylBound.RelativePrincipalDomain.domain
  rw [integrableOn_finite_iUnion]
  intro i
  change IntegrableOn f ((fun z : ℍ => (Quotient.out i : G)⁻¹ • z) '' subgroupDomain G)
  rw [(measurePreserving_smul (Quotient.out i : G)⁻¹ volume).integrableOn_image
    (measurableEmbedding_const_smul _)]
  exact hf.congr_fun (fun z _ => (hfG _ z).symm) (measurableSet_subgroupDomain G)

/-- **Unfolding along `K ≤ G`.**  For `K`-invariant `f` integrable on `subgroupDomain K`:
`∫_{FD K} f = Σ_{i ∈ G/K} ∫_{FD G} f ((out i)⁻¹ z)`. -/
theorem setIntegral_subgroupDomain_eq (hK : K ≤ G) [Finite (G ⧸ K.subgroupOf G)] {f : ℍ → ℂ}
    (hfK : ∀ (k : K) (z : ℍ), f (k • z) = f z) (hf : IntegrableOn f (subgroupDomain K)) :
    ∫ z in subgroupDomain K, f z =
      ∑' i : G ⧸ K.subgroupOf G, ∫ z in subgroupDomain G, f ((Quotient.out i : G)⁻¹ • z) := by
  have hFD1 := subgroupDomain_fundamental K
  have hFD2 : IsFundamentalDomain K (DirichletWeylBound.RelativePrincipalDomain.domain G (K.subgroupOf G))
      volume :=
    isFundamentalDomain_of_subgroupOf hK (DirichletWeylBound.RelativePrincipalDomain.fundamental G _)
  rw [hFD1.setIntegral_eq hFD2 hfK]
  have hi := integrableOn_comp_out hK hfK hf
  exact (DirichletWeylBound.RelativePrincipalDomain.unfold_integral G (K.subgroupOf G) f hi
    (Summable.of_finite)).2

/-- For `G`-invariant `f`: `∫_{FD K} f = [G:K] ∫_{FD G} f`. -/
theorem setIntegral_subgroupDomain_eq_relIndex (hK : K ≤ G) [Finite (G ⧸ K.subgroupOf G)] {f : ℍ → ℂ}
    (hfG : ∀ (g : G) (z : ℍ), f (g • z) = f z) (hf : IntegrableOn f (subgroupDomain K)) :
    ∫ z in subgroupDomain K, f z = (K.relIndex G : ℂ) * ∫ z in subgroupDomain G, f z := by
  rw [setIntegral_subgroupDomain_eq hK (fun k z => hfG ⟨k.1, hK k.2⟩ z) hf]
  have : ∀ i : G ⧸ K.subgroupOf G, ∫ z in subgroupDomain G, f ((Quotient.out i : G)⁻¹ • z) =
      ∫ z in subgroupDomain G, f z := fun i => by simp only [hfG]
  simp only [this, tsum_const, nsmul_eq_mul]
  rfl

end DirichletWeylBound.POS.Unit.Xi
