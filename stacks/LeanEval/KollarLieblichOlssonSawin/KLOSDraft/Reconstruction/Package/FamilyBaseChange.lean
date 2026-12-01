module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.FamilyBaseChangeAffine
public import StacksFrontier.AlgebraicGeometry.InvertibleLocal.AffineBasis
public import StacksFrontier.AlgebraicGeometry.IdealOfClosedSubscheme.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.ChernCap42.DivisorOfSectionCycle

set_option maxSynthPendingDepth 3

/-!
# Base change of independent sections along a field extension

`X` integral over `Spec κ`, `M` invertible, `bᵢ ∈ Γ(X, M)` `κ`-independent. On
`W = X ×_κ Spec K` the section `Σ yᵢ • w^* bᵢ` of `w^* M` is nonzero for every nonzero
`y ∈ Kⁿ` (`secOf_ne_zero_of_isPullback'`). We trivialize `M` on an affine open `V` through the
generic point: restriction to `V` is injective on sections (the zero scheme of a nonzero section
misses the generic point), and on `V` the statement is the affine one,
`sum_appTop_mul_ne_zero_of_isPullback`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Family

variable {X : Scheme.{u}} {κ : Type u} [Field κ] {g : X ⟶ Spec (.of κ)} {M : X.Modules}
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]

/-- On an integral scheme, a section of an invertible module whose pullback to an open containing
the generic point vanishes is zero. -/
theorem eq_zero_of_pullbackGlobalSections_ι_eq_zero [IsIntegral X] {V : X.Opens}
    (hV : genericPoint X ∈ V) {t : Γ(M, ⊤)} (ht : pullbackGlobalSections V.ι M t = 0) :
    t = 0 := by
  by_contra hne
  obtain ⟨φ, hφ⟩ :=
    (Stacks.Divisors.pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X M t V.ι).mp ht
  refine Stacks.ChernCap42.genericPoint_notMem_range_subschemeι_zeroScheme M t hne
    ⟨φ.base ⟨genericPoint X, hV⟩, ?_⟩
  exact congrArg (fun k : V.toScheme ⟶ X => k.base ⟨genericPoint X, hV⟩) hφ

theorem algOf_comp (h : X ⟶ Spec (.of κ)) {V : Scheme.{u}} (i : V ⟶ X) (c : κ) :
    algOf (i ≫ h) c = i.appTop (algOf h c) := by
  simp only [algOf, Scheme.Hom.comp_appTop]
  rfl

/-- A morphism of modules acts on global sections compatibly with the scalar action of global
functions. -/
theorem modules_app_top_smul {Y : Scheme.{u}} {N N' : Y.Modules} (φ : N ⟶ N') (a : Γ(Y, ⊤))
    (x : Γ(N, ⊤)) : φ.app ⊤ (a • x) = a • φ.app ⊤ x :=
  (φ.val.app (Opposite.op ⊤)).hom.map_smul a x

/-- An isomorphism of modules is injective on global sections. -/
theorem modules_iso_app_top_injective {Y : Scheme.{u}} {N N' : Y.Modules} (φ : N ≅ N') :
    Function.Injective (φ.hom.app ⊤) := by
  intro x x' hx
  have key : ∀ z, φ.inv.app ⊤ (φ.hom.app ⊤ z) = z := fun z =>
    congrArg (fun k : N ⟶ N => Scheme.Modules.Hom.app k ⊤ z) φ.hom_inv_id
  rw [← key x, ← key x', hx]

/-- **Base change of independent sections along a field extension stays independent.** -/
theorem secOf_ne_zero_of_isPullback' [IsIntegral X] {n : ℕ} {b : Fin n → Γ(M, ⊤)}
    (hb : IndepSections g M b) {K : Type u} [Field K] (j : Spec (.of K) ⟶ Spec (.of κ))
    {W : Scheme.{u}} (w : W ⟶ X) (r : W ⟶ Spec (.of K)) (hw : IsPullback w r g j)
    (y : Fin n → K) (hy : y ≠ 0) :
    secOf M w b (fun i => r.appTop ((Scheme.ΓSpecIso (.of K)).inv (y i))) ≠ 0 := by
  obtain ⟨V, hVaff, hηV, -, ⟨e⟩⟩ :=
    Stacks.Modules.exists_affineOpen_restrict_iso_unit_of_isInvertible M
      (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  haveI : IsAffine V := hVaff
  let e' : (Scheme.Modules.pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf :=
    ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app M).symm ≪≫ e
  let f : Fin n → Γ(V, ⊤) := fun i => e'.hom.app ⊤ (pullbackGlobalSections V.ι M (b i))
  have hf : ∀ c : Fin n → κ, ∑ i, algOf (V.ι ≫ g) (c i) * f i = 0 → c = 0 := by
    intro c hc
    refine hb c (eq_zero_of_pullbackGlobalSections_ι_eq_zero hηV ?_)
    refine modules_iso_app_top_injective e' ?_
    rw [map_sum, map_sum, map_zero]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hc
    rw [SectionsEqualizer.pullbackGlobalSections_smul]
    erw [modules_app_top_smul]
    rw [algOf_comp]
    rfl
  let p := pullback.fst w V.ι
  let q := pullback.snd w V.ι
  have hP : IsPullback q (p ≫ r) (V.ι ≫ g) j :=
    (IsPullback.of_hasPullback w V.ι).flip.paste_vert hw
  have hA := sum_appTop_mul_ne_zero_of_isPullback hf j q (p ≫ r) hP y hy
  intro hs
  apply hA
  set c' : Fin n → Γ(pullback w V.ι, ⊤) :=
    fun i => p.appTop (r.appTop ((Scheme.ΓSpecIso (.of K)).inv (y i))) with hc'
  have h1 : secOf M (p ≫ w) b c' = 0 := by
    rw [← pullbackComp_pullbackGlobalSections_secOf, hs, map_zero, map_zero]
  have key : ∀ (φ : pullback w V.ι ⟶ X) (_ : φ = q ≫ V.ι), secOf M φ b c' = 0 →
      ∑ i, (p ≫ r).appTop ((Scheme.ΓSpecIso (.of K)).inv (y i)) * q.appTop (f i) = 0 := by
    rintro φ rfl h
    let Φ : (Scheme.Modules.pullback (q ≫ V.ι)).obj M ⟶
        SheafOfModules.unit (pullback w V.ι).ringCatSheaf :=
      (Scheme.Modules.pullbackComp q V.ι).inv.app M ≫ (Scheme.Modules.pullback q).map e'.hom ≫
        (Scheme.Modules.pullbackUnitIso q).hom
    have h2 := congrArg (fun z => Φ.app ⊤ z) h
    simp only [map_zero] at h2
    refine Eq.trans ?_ h2
    unfold secOf
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [modules_app_top_smul]
    have hΦ : Φ.app ⊤ (pullbackGlobalSections (q ≫ V.ι) M (b i)) = q.appTop (f i) := by
      rw [← SectionsEqualizer.pullbackGlobalSections_comp]
      have hinv : ∀ z, ((Scheme.Modules.pullbackComp q V.ι).inv.app M).app ⊤
          (((Scheme.Modules.pullbackComp q V.ι).hom.app M).app ⊤ z) = z := fun z =>
        congrArg (fun k => Scheme.Modules.Hom.app k ⊤ z)
          ((Scheme.Modules.pullbackComp q V.ι).hom_inv_id_app M)
      change ((Scheme.Modules.pullbackUnitIso q).hom.app ⊤)
        (((Scheme.Modules.pullback q).map e'.hom).app ⊤
          (((Scheme.Modules.pullbackComp q V.ι).inv.app M).app ⊤
            (((Scheme.Modules.pullbackComp q V.ι).hom.app M).app ⊤
              (pullbackGlobalSections q ((Scheme.Modules.pullback V.ι).obj M)
                (pullbackGlobalSections V.ι M (b i)))))) = _
      rw [hinv]
      have hn := Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality
        q e'.hom (pullbackGlobalSections V.ι M (b i))
      exact (congrArg (fun z => ((Scheme.Modules.pullbackUnitIso q).hom.app ⊤) z) hn.symm).trans
        (SectionsEqualizer.pullbackUnitIso_unit q (f i))
    erw [hΦ]
    rw [hc', Scheme.Hom.comp_appTop]
    rfl
  exact key _ pullback.condition h1

end KLOS.Family

end
