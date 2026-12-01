module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.GenCurve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.QuotientAlgClosed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.BaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Product

set_option maxSynthPendingDepth 3

/-!
# A complete intersection of ample divisors generates the abelian variety

Core argument over an algebraically closed field (`core_algClosed`), then reduction from `F` to
`F̄` by base change.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.JacSurj

variable (F : Type u) [Field F]

/-- **The core over an algebraically closed field.**  A complete intersection of `g - 1` ample
divisors in an abelian variety of dimension `g ≥ 1` is not contained in a proper abelian
subvariety. -/
theorem core_algClosed {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    (B : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B] [IsAbelianVariety K B] (g : ℕ)
    (hg : 1 ≤ g) (hdim : topologicalKrullDim B.left = g)
    (B' : Over (Spec (.of K))) [GrpObj B'] [IsAbelianVariety K B'] (i : B' ⟶ B) [IsMonHom i]
    (hi : IsClosedImmersion i.left) (hns : ¬ Function.Surjective i.left)
    (L : Fin (g - 1) → B.left.Modules)
    [∀ j, SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 (L j)]
    (hL : ∀ j, Scheme.Modules.IsAmple B.left (L j)) (s : ∀ j, Γ(L j, ⊤)) :
    ¬ (KLOS.ciSet L s ⊆ Set.range i.left) := by
  haveI : IsCommMonObj B' := isCommMonObj_of_isProper_of_geometricallyIntegral B'
  obtain ⟨Q, _, _, _, q, hq, hQ, hkill⟩ := KLOS.AV.exists_quotient_hom_algClosed B B' i hi hns
  obtain ⟨M, hM, u, hdisj, hd⟩ := divisor_from_quotient K B g hg hdim Q q hq hQ B' i hkill
  haveI : IsProper B.hom := inferInstance
  obtain ⟨x, hx1, hx2⟩ := AmpleCut.cut_nonempty' B.hom (g - 1) L hL s (KLOS.zeroSetOf M u)
    (KLOS.Lsim.Avoid.isClosed_zeroSetOf _ _) hd
  intro hsub
  exact Set.disjoint_left.1 hdisj hx1 (hsub hx2)

theorem ciSet_tpow_eq {X : Scheme.{u}} (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] {c : ℕ} (m : Fin c → ℕ)
    (s : ∀ i, Γ(KLOS.tpow X A (m i), ⊤)) :
    KLOS.ciSet (fun i : Fin c => KLOS.tpow X A (m i)) s =
      KLOS.ciSet (fun i : Fin c => Stacks.Ample.tensorPowModule X A (m i : ℤ))
        (fun i => (KLOS.Gen.tpowIso A (m i)).hom.app ⊤ (s i)) := by
  ext x
  simp only [KLOS.ciSet, Set.mem_iInter]
  refine forall_congr' fun i => ?_
  unfold KLOS.zeroSetOf
  rw [Stacks.Ample.nonvanishingLocus_congr (KLOS.Gen.tpowIso A (m i)) (s i)]

/-- Base change to `F̄`. -/
theorem ciSet_not_subset [CharZero F] (B : Over (Spec (.of F))) [GrpObj B] [IsCommMonObj B]
    [IsAbelianVariety F B] (g : ℕ) (hg : 1 ≤ g) (hdim : topologicalKrullDim B.left = g)
    (B' : Over (Spec (.of F))) [GrpObj B'] [IsAbelianVariety F B'] (i : B' ⟶ B) [IsMonHom i]
    (hi : IsClosedImmersion i.left) (hns : ¬ Function.Surjective i.left)
    (A : B.left.Modules) [SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple B.left A) (m : Fin (g - 1) → ℕ) (hm : ∀ j, 0 < m j)
    (s : ∀ j, Γ(KLOS.tpow B.left A (m j), ⊤)) :
    ¬ (KLOS.ciSet (fun j : Fin (g - 1) => KLOS.tpow B.left A (m j)) s ⊆ Set.range i.left) := by
  let K := AlgebraicClosure F
  let φ : Spec (.of K) ⟶ Spec (.of F) := Spec.map (CommRingCat.ofHom (algebraMap F K))
  let BK := (Over.pullback φ).obj B
  let B'K := (Over.pullback φ).obj B'
  let iK : B'K ⟶ BK := (Over.pullback φ).map i
  haveI : IsAbelianVariety K BK := inferInstance
  haveI : IsAbelianVariety K B'K := inferInstance
  haveI : IsMonHom iK := KLOS.AV.isMonHom_pullback_map φ i
  haveI : IsCommMonObj BK := isCommMonObj_of_isProper_of_geometricallyIntegral BK
  have hsq := KLOS.AV.isPullback_pullback_map φ i
  haveI : IsClosedImmersion iK.left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq hi
  -- dimension
  have hdimK : topologicalKrullDim BK.left = g := by
    rw [← hdim]
    exact topologicalKrullDim_baseChange F K (pullback.fst B.hom φ) BK.hom B.hom
      (IsPullback.of_hasPullback B.hom φ)
  set πB : BK.left ⟶ B.left := pullback.fst B.hom φ with hπB
  have hπsurj : Function.Surjective πB := by
    intro y
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := B.hom) (g := φ) y
      (genericPoint (Spec (.of K))) (Subsingleton.elim _ _)
    exact ⟨z, hz⟩
  have hrange : ∀ x : BK.left, πB x ∈ Set.range i.left → x ∈ Set.range iK.left := by
    intro x hx
    have h1 : Set.range iK.left = Set.range (pullback.snd i.left πB) := by
      have e1 : hsq.isoPullback.hom ≫ pullback.snd i.left πB = iK.left := hsq.isoPullback_hom_snd
      have e2 : hsq.isoPullback.inv ≫ iK.left = pullback.snd i.left πB := by
        rw [Iso.inv_comp_eq]; exact e1.symm
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨a, rfl⟩
        exact ⟨hsq.isoPullback.hom a, by rw [← Scheme.Hom.comp_apply, e1]⟩
      · rintro _ ⟨b, rfl⟩
        exact ⟨hsq.isoPullback.inv b, by rw [← Scheme.Hom.comp_apply, e2]⟩
    rw [h1, Scheme.Pullback.range_snd]
    exact hx
  have hnsK : ¬ Function.Surjective iK.left := by
    intro hsurj
    apply hns
    intro y
    obtain ⟨x, rfl⟩ := hπsurj y
    obtain ⟨z, rfl⟩ := hsurj x
    refine ⟨pullback.fst B'.hom φ z, ?_⟩
    rw [← Scheme.Hom.comp_apply, hsq.w, Scheme.Hom.comp_apply]
  -- the pulled-back data
  haveI : Stacks.Ample.IsInvertibleModule B.left A := inferInstance
  have hLn : ∀ j : Fin (g - 1), Scheme.Modules.IsAmple B.left
      (Stacks.Ample.tensorPowModule B.left A (m j : ℤ)) := fun j =>
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
      (KLOS.Link.Lift.isAmple_tensorPowModule A
        ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).1 hA) (hm j))
  haveI : ∀ j : Fin (g - 1), SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2
      (Stacks.Ample.tensorPowModule B.left A (m j : ℤ)) := fun j => inferInstance
  haveI : CompactSpace BK.left := QuasiCompact.compactSpace_of_compactSpace BK.hom
  haveI : IsAffineHom φ := inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap F K))))
  haveI : IsAffineHom πB := by
    rw [hπB]
    exact isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback B.hom φ).flip ‹_›
  haveI : ∀ j : Fin (g - 1), SheafOfModules.IsInvertible BK.left.presheaf BK.left.ringCatSheaf.2
      ((Scheme.Modules.pullback πB).obj (Stacks.Ample.tensorPowModule B.left A (m j : ℤ))) :=
    fun j => inferInstance
  have hLK : ∀ j : Fin (g - 1), Scheme.Modules.IsAmple BK.left
      ((Scheme.Modules.pullback πB).obj (Stacks.Ample.tensorPowModule B.left A (m j : ℤ))) :=
    fun j => Scheme.Modules.isAmple_pullback_of_isAffineHom πB _ (hLn j)
  have hcore := core_algClosed BK g hg hdimK B'K iK inferInstance hnsK
    (fun j => (Scheme.Modules.pullback πB).obj (Stacks.Ample.tensorPowModule B.left A (m j : ℤ)))
    hLK (fun j => pullbackGlobalSections πB _ ((KLOS.Gen.tpowIso A (m j)).hom.app ⊤ (s j)))
  intro hsub
  apply hcore
  intro x hx
  apply hrange
  apply hsub
  rw [ciSet_tpow_eq]
  simp only [KLOS.ciSet, Set.mem_iInter] at hx ⊢
  intro j
  have := hx j
  rwa [mem_zeroSetOf_pullback] at this

/-- **A smooth complete intersection curve of ample divisors generates the abelian variety.**
Proved: if `C ⊂ B' ⊊ B`, base change to `F̄` (`ciSet_not_subset`): over an algebraically closed
field a quotient `B → Q` killing `B'` (Poincaré complement and quasi-section,
`KLOS.AV.exists_quotient_hom_algClosed`) gives a divisor `Z(q*t)` missing `B'`, while the complete
intersection of `g - 1` ample divisors meets every divisor (`AmpleCut.cut_nonempty'`). -/
theorem lefschetz_ci_generates [CharZero F] [Infinite F] (B : Over (Spec (.of F))) [GrpObj B]
    [IsCommMonObj B] [IsAbelianVariety F B] (g : ℕ) (hg : 2 ≤ g)
    (hdim : topologicalKrullDim B.left = g)
    (C : Scheme.{u}) (f : C ⟶ Spec (.of F)) [IsCurve F f] [IsProper f] [Smooth f]
    [GeometricallyIrreducible f] (emb : C ⟶ B.left) [IsClosedImmersion emb] (hemb : emb ≫ B.hom = f)
    (σ : Spec (.of F) ⟶ C) (hσ : σ ≫ f = 𝟙 _) (h0 : σ ≫ emb = η[B].left)
    (A : B.left.Modules)
    [SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple B.left A) (m : Fin (g - 1) → ℕ) (hm : ∀ i, 0 < m i)
    (s : ∀ i, Γ(KLOS.tpow B.left A (m i), ⊤))
    (hci : Set.range emb = KLOS.ciSet (fun i : Fin (g - 1) => KLOS.tpow B.left A (m i)) s) :
    ∀ (B' : Over (Spec (.of F))) [GrpObj B'] [IsAbelianVariety F B'] (i : B' ⟶ B) [IsMonHom i],
      IsClosedImmersion i.left → ∀ j' : Over.mk f ⟶ B', j' ≫ i = Over.homMk emb hemb →
        Function.Surjective i.left := by
  intro B' _ _ i _ hi j' hj
  by_contra hns
  have hemb' : j'.left ≫ i.left = emb := by simpa using congrArg (fun k => k.left) hj
  have hsub : Set.range emb ⊆ Set.range i.left := by
    rintro _ ⟨y, rfl⟩
    exact ⟨j'.left y, by rw [← hemb']; rfl⟩
  exact ciSet_not_subset F B g (by omega) hdim B' i hi hns A hA m hm s (hci ▸ hsub)

end KLOS.MordellWeil.JacSurj

end
