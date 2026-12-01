module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.FinQF
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Bridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.Resolution.Divisor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SepAmple.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.Tpow
public import StacksFrontier.AlgebraicGeometry.AmpleFibreNeighbourhood.FibreImmersion
public import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.Canonical

set_option maxSynthPendingDepth 3

/-!
# Ampleness from base point freeness of a power and positivity on curves
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Ample
open Stacks.ProjectiveFromSections Stacks.AmpleProjectiveImmersion

universe u

namespace KLOS.P648.NM

variable {k : Type u} [Field k]

/-- A closed subscheme of dimension `≤ 1` contracted to a closed point has trivial intersection
number with the pullback of `𝒪(1)`. -/
theorem intersectionNumber_pullback_O1_eq_zero {Y : Scheme.{u}} {g : Y ⟶ Spec (.of k)}
    [IsProper g] {r : ℕ} (p : Y ⟶ projectiveSpaceOver r (Spec (.of k)))
    (hp : p ≫ (projectiveSpaceOver r (Spec (.of k)) ↘ Spec (.of k)) = g)
    {C : Scheme.{u}} (j : C ⟶ Y) [IsClosedImmersion j]
    (hdim : topologicalKrullDim C ≤ ((1 : ℕ) : WithBot ℕ∞)) (y : projectiveSpaceOver r (Spec (.of k)))
    (hy : IsClosed ({y} : Set (projectiveSpaceOver r (Spec (.of k)))))
    (hrange : Set.range (j ≫ p).base ⊆ {y}) :
    intersectionNumber k g j 1 hdim
      (fun _ => (Scheme.Modules.pullback p).obj (projectiveSpaceTwistingSheaf r (Spec (.of k)))) = 0 := by
  subst hp
  haveI : IsProper p := IsProper.of_comp p (projectiveSpaceOver r (Spec (.of k)) ↘ Spec (.of k))
  exact KLOS.HodgeRes.intersectionNumber_divisor_pullback_eq_zero (k := k)
    (projectiveSpaceOver r (Spec (.of k)) ↘ Spec (.of k)) p j hdim {y}
    (Set.finite_singleton y) (by simpa using hy) hrange
    (projectiveSpaceTwistingSheaf r (Spec (.of k)))

/-- **Positivity on curves + base point freeness of a positive power gives ampleness.** The sections
of `L^n` define a morphism `φ : Y ⟶ ℙʳ_k` with `φ^*𝒪(1) ≅ L^n`; it contracts no integral curve (its
intersection number with `L^n` would vanish), so it is locally quasi-finite, hence finite, and
`φ^* 𝒪(1)` is ample. -/
theorem isAmple_of_bpf_of_curves {Y : Scheme.{u}} [IsIntegral Y] {g : Y ⟶ Spec (.of k)}
    [IsProper g] (L : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (hcurve : ∀ {C : Scheme.{u}} (j : C ⟶ Y) [IsClosedImmersion j] [IsIntegral C]
      (hC : topologicalKrullDim C = ((1 : ℕ) : WithBot ℕ∞)),
      0 < intersectionNumber k g j 1 hC.le (fun _ => L))
    (n : ℕ) (hn : 1 ≤ n)
    (hbpf : ∀ x : Y, ∃ s : Γ(tensorPowModule Y L (n : ℤ), ⊤), x ∈ nonvanishingLocus _ s) :
    Scheme.Modules.IsAmple Y L := by
  haveI : IsInvertibleModule Y L :=
    inferInstanceAs (SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L)
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  haveI : Nonempty Y := inferInstance
  obtain ⟨r, t, ht⟩ := KLOS.Lsim.exists_generating_family g (tensorPowModule Y L (n : ℤ)) hbpf
  set p := toProjectiveSpaceOver t ht g with hpdef
  have hp : p ≫ (projectiveSpaceOver r (Spec (.of k)) ↘ Spec (.of k)) = g :=
    toProjectiveSpaceOver_fst t ht g
  obtain ⟨θ, -⟩ := exists_iso_projectiveSpaceTwistingSheaf_toProjectiveSpaceOver t ht g
  have hqf : LocallyQuasiFinite p := by
    refine locallyQuasiFinite_of_no_contracted_curve g
      (projectiveSpaceOver r (Spec (.of k)) ↘ Spec (.of k)) p hp ?_
    intro C j _ _ hdim y hy hrange
    have hz := intersectionNumber_pullback_O1_eq_zero (k := k) p hp j hdim.le y hy hrange
    have hI := intersectionNumber_tensorPowers (k := k) (f := g) j 1 hdim.le L (fun _ => n)
      (fun _ => (Scheme.Modules.pullback p).obj (projectiveSpaceTwistingSheaf r (Spec (.of k))))
      (fun _ => ⟨θ ≪≫ (KLOS.Gen.tpowIso L n).symm⟩)
    rw [hz] at hI
    have hpos := hcurve j hdim
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at hI
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    nlinarith
  have hM := KLOS.Lsim.isAmple_of_quasiFinite g p hp (tensorPowModule Y L (n : ℤ)) θ hqf
  exact (Stacks.AmpleBridge.isAmple_iff_isAmple Y L).1
    ((Stacks.AmplePowers.isAmple_tensorPowModule_iff L n hn).2
      ((Stacks.AmpleBridge.isAmple_iff_isAmple Y _).2 hM))

end KLOS.P648.NM

end
