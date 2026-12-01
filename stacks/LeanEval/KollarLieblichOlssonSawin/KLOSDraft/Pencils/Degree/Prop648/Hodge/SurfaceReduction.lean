module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Curves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.BertiniBase.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.NormSurface
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeBasics.LiftDegree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeBasics.Pullback
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ClosedImmersionTransport

set_option maxSynthPendingDepth 3

/-!
# Surface reduction (book 6.4.3.2, `d ≥ 2`): the five lemmas

`surface_reduction` (stated in `NumTrivial.lean`) is assembled from five independent lemmas:

1. `bertini_base_curve` — Bertini with base curve `z`: `d-1` general sections of `H^m` vanishing on
   `z` cut out a unique surface `closure {y}` (`Tj ⊆ closure {y}`), generically
   reduced, with `k` algebraically closed in `K(y)`; and the cut-intersection numbers.
2. (removed: `z ∈ closure {y}` is now part of 1, as `closure {z} ⊆ Tj ⊆ closure {y}`.)
3. `normalisation_surface` — the normalisation `S̃ → closure {y}` is an `NPVar` surface.
4. `intersection_formula` — `(π*P·π*Q·S̃) = (P·Q·closure {y})`.
5. `lift_curve` — a curve `w ↦ z` with `deg_{π*P}(w) = μ deg_P(z)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.Hodge

attribute [local instance] Inv.isInvertible

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))

/-- Pullback of an invertible sheaf along a morphism. -/
def pullInv {S : Scheme.{u}} (π : S ⟶ X) (P : Inv X) : Inv S :=
  ⟨(Scheme.Modules.pullback π).obj P.1,
    Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback π P.1⟩

variable [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

open Stacks.SheafOfModules.Invertible in
/-- **Lemma 1 (Bertini with base curve; EXTERNAL).**  `X` normal projective of dimension
`d + 1 ≥ 3`, `H` ample, `z` a curve.  For `m ≫ 0` there are `d-1` sections of `L ≅ H^m` vanishing
on `z` whose common zero locus is contained in `closure {y}` with `y` the generic point of a surface,
the cut generically reduced along `y`, and `k` algebraically closed in `K(y)`.
`cutNum f P Q y 1 = (P·Q·closure {y})`, and `N (H^{d-1}·P·Q) = (P·Q·closure {y})` for some `N > 0`
(`N = m^{d-1}·mult`; Stacks 0BEU/0BES cutting induction `cut_induction`). -/
theorem bertini_base_curve (d : ℕ) (hd2 : 2 ≤ d)
    (hdX : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞)) (hX : NPVar X k f)
    (H : Inv X) (hH : Scheme.Modules.IsAmple X H.1) (z : X) (hz : height z = 1) :
    ∃ (m : ℕ) (L : Inv X) (_ : Nonempty (L.1 ≅ tensorPower X.presheaf X.ringCatSheaf.2 H.1 (m : ℤ)))
      (s : Fin (d - 1) → Γ(L.1, ⊤)) (y : X) (N : ℤ),
      1 ≤ m ∧ closure {z} ⊆ Tj s (d - 1) ∧ height y = 2 ∧
      Tj s (d - 1) ⊆ closure {y} ∧ KAlgClosedAt f y ∧ 0 < N ∧
      ∀ P Q : Inv X, cutNum f P.1 Q.1 y 1 = N * inum f (d + 1) hdX.le (fam3 H P Q (d + 1)) :=
  bertini_base_curve_aux f d hd2 hdX hX H hH z hz

/-- **Lemma 3 (normalisation; proved in NormSurface.lean).**  The normalisation `S` of the integral surface
`closure {y}` (with `k` algebraically closed in its function field) is a normal projective surface
over `k` in the sense of `NPVar`, finite over `X` with image `closure {y}`, and birational onto
`closure {y}` (`ρ` is an iso on generic stalks). -/
theorem normalisation_surface (hX : NPVar X k f) (y : X) (hy : height y = 2)
    (hk : KAlgClosedAt f y) :
    ∃ (S : Scheme.{u}) (g : S ⟶ Spec (.of k)) (hS : NPVar S k g) (π : S ⟶ X)
      (ρ : S ⟶ (Stacks.Chow.integralComponentAt y).subscheme),
      π ≫ f = g ∧ ρ ≫ (Stacks.Chow.integralComponentAt y).subschemeι = π ∧
      topologicalKrullDim S = 2 ∧ IsFinite π ∧ Set.range π.base = closure {y} ∧
      IsBirational ρ := by
  set C := Stacks.Chow.integralComponentAt y with hC
  haveI hI : IsIntegral C.subscheme := Stacks.Chow.isIntegral_integralComponentAt y
  haveI : IsProper f := hX.isProper
  have hpr : IsProper (C.subschemeι ≫ f) := inferInstance
  haveI : IsVariety k (C.subschemeι ≫ f) := {}
  haveI : CharZero k := hX.charZero
  have hproj : KLOS.LeanEvalDefs.IsProjectiveHom (C.subschemeι ≫ f) := by
    obtain ⟨n, i, hi, hfi⟩ := hX.proj
    haveI : IsClosedImmersion i := hi
    exact ⟨n, C.subschemeι ≫ i, inferInstance, by rw [Category.assoc, ← hfi]⟩
  obtain ⟨S, g, hS, ρ, hρ, hdim, hfin, hsurj, hst, hbir⟩ :=
    Norm.normalisation_general (C.subschemeι ≫ f) hproj hk
  have hrange : Set.range C.subschemeι.base = closure {y} := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact Stacks.Chow.coe_support_integralComponentAt y
  refine ⟨S, g, hS, ρ ≫ C.subschemeι, ρ, by rw [Category.assoc, hρ], rfl, ?_, ?_, ?_, hbir⟩
  · rw [hdim]; exact dim_integralComponentAt_eq hy
  · haveI := hfin
    infer_instance
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hsurj.range_eq, Set.image_univ]
    exact hrange

/-- **Lemma 4 (intersection formula; proved).**  For `π : S → X` finite and birational onto
`closure {y}`: `(π*P · π*Q · S) = (P · Q · closure {y})` (projection formula,
`intersectionNumber_pullback_eq_degreeOver_mul` with degree one). -/
theorem intersection_formula {S : Scheme.{u}} {g : S ⟶ Spec (.of k)} (hS : NPVar S k g)
    (hdS : topologicalKrullDim S = 2) (π : S ⟶ X) (y : X)
    (ρ : S ⟶ (Stacks.Chow.integralComponentAt y).subscheme) (hπ : π ≫ f = g)
    (hρ : ρ ≫ (Stacks.Chow.integralComponentAt y).subschemeι = π) (hfin : IsFinite π)
    (hbir : IsBirational ρ) (hy : height y = 2) :
    haveI := hS.isProper
    ∀ P Q : Inv X, inum g 2 hdS.le ![pullInv π P, pullInv π Q] = cutNum f P.1 Q.1 y 1 := by
  haveI := hS.isProper
  haveI := hS.isIntegral
  subst hρ
  haveI hI : IsIntegral (Stacks.Chow.integralComponentAt y).subscheme := Stacks.Chow.isIntegral_integralComponentAt y
  have hdY : topologicalKrullDim (Stacks.Chow.integralComponentAt y).subscheme = 2 := dim_integralComponentAt_eq hy
  intro P Q
  haveI : IsProper ρ := by
    haveI : IsProper (ρ ≫ (Stacks.Chow.integralComponentAt y).subschemeι) := by haveI := hfin; infer_instance
    exact IsProper.of_comp ρ (Stacks.Chow.integralComponentAt y).subschemeι
  have hρg : ρ ≫ ((Stacks.Chow.integralComponentAt y).subschemeι ≫ f) = g := by rw [← Category.assoc, hπ]
  have hPQ : ∀ j : Fin 2, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (![P.1, Q.1] j) := by
    intro j; fin_cases j
    exacts [P.2, Q.2]
  haveI := hPQ
  haveI hι : ∀ j : Fin 2, SheafOfModules.IsInvertible (Stacks.Chow.integralComponentAt y).subscheme.presheaf
      (Stacks.Chow.integralComponentAt y).subscheme.ringCatSheaf.2 ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt y).subschemeι).obj (![P.1, Q.1] j)) :=
    fun j => Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback _ _
  have e1 : inum g 2 hdS.le ![pullInv (ρ ≫ (Stacks.Chow.integralComponentAt y).subschemeι) P, pullInv (ρ ≫ (Stacks.Chow.integralComponentAt y).subschemeι) Q] =
      intersectionNumber k g (𝟙 S) 2 hdS.le
        (fun j => (Scheme.Modules.pullback ρ).obj
          ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt y).subschemeι).obj (![P.1, Q.1] j))) := by
    unfold inum
    refine intersectionNumber_eq_of_forall_iso k g _ _ _ _ _ (fun q => ?_)
    fin_cases q
    · exact ⟨((Scheme.Modules.pullbackComp ρ (Stacks.Chow.integralComponentAt y).subschemeι).app P.1).symm⟩
    · exact ⟨((Scheme.Modules.pullbackComp ρ (Stacks.Chow.integralComponentAt y).subschemeι).app Q.1).symm⟩
  have e2 := KLOS.intersectionNumber_pullback_birational (k := k)
    (f := (Stacks.Chow.integralComponentAt y).subschemeι ≫ f) (ft := g) hdY.le hdS.le ρ hρg hbir
    (fun j => (Scheme.Modules.pullback (Stacks.Chow.integralComponentAt y).subschemeι).obj
      (![P.1, Q.1] j))
  have hker : (Stacks.Chow.integralComponentAt y).subschemeι.ker = Stacks.Chow.integralComponentAt y :=
    Scheme.IdealSheafData.ker_subschemeι _
  have hkd : topologicalKrullDim (Stacks.Chow.integralComponentAt y).subschemeι.ker.subscheme ≤
      ((2 : ℕ) : WithBot ℕ∞) := by rw [hker]; exact hdY.le
  have e3 := AlgebraicGeometry.intersectionNumber_subschemeι_ker_eq k f (Stacks.Chow.integralComponentAt y).subschemeι 2
    hdY hkd ![P.1, Q.1]
  have e4 := intersectionNumber_congr_ideal k f hker 2 hkd hdY.le ![P.1, Q.1]
  have hh : height y = ((1 + 1 : ℕ) : ℕ∞) := hy
  have e5 : cutNum f P.1 Q.1 y 1 = intersectionNumber k f
      (Stacks.Chow.integralComponentAt y).subschemeι 2 hdY.le ![P.1, Q.1] := by
    unfold cutNum
    rw [dif_pos hh]
    refine intersectionNumber_eq_of_forall_iso k f _ _ _ _ _ (fun q => ?_)
    fin_cases q
    · exact ⟨Iso.refl _⟩
    · exact ⟨Iso.refl _⟩
  rw [e5, e1, e2, e3, e4]


/-- **Lemma 5 (lifting a curve; proved).**  For `π : S → X` finite, every curve `z ∈ range π`
has a curve `w ↦ z` with `deg_{π*P}(w) = [κ(w):κ(z)] deg_P(z)`
(`intersectionNumber_pullback_eq_degreeOver_mul`). -/
theorem lift_curve {S : Scheme.{u}} {g : S ⟶ Spec (.of k)} (hS : NPVar S k g) (π : S ⟶ X)
    (hπ : π ≫ f = g) (hfin : IsFinite π) (z : X) (hz : height z = 1) (hzr : z ∈ Set.range π.base) :
    haveI := hS.isProper
    ∃ w : S, π.base w = z ∧ height w = 1 ∧ ∃ μ : ℤ, 0 < μ ∧
      ∀ P : Inv X, cdeg g (pullInv π P) w = μ * cdeg f P z := by
  haveI := hS.isProper
  haveI := hfin
  obtain ⟨w, hwz, hw⟩ := KLOS.exists_lift_height' (f := f) (ft := g) π hπ z hzr hz
  obtain ⟨μ, hμ, hP⟩ := KLOS.cycleDegree_pullback_lift (f := f) (ft := g) π hπ z hz w hwz hw
  refine ⟨w, hwz, hw, μ, hμ, fun P => ?_⟩
  haveI : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P.1 := P.2
  exact hP P.1

/-- **Surface reduction** (assembled from Lemmas 1–5). -/
theorem surface_reduction (d : ℕ) (hd2 : 2 ≤ d) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (hX : NPVar X k f) (H : Inv X) (hH : Scheme.Modules.IsAmple X H.1) (z : X)
    (hz : height z = 1) :
    ∃ (S : Scheme.{u}) (g : S ⟶ Spec (.of k)) (hS : NPVar S k g) (π : S ⟶ X)
      (_ : π ≫ f = g) (pull : Inv X → Inv S) (hdS : topologicalKrullDim S = 2),
      Scheme.Modules.IsAmple S (pull H).1 ∧
      ∃ N μ : ℤ, 0 < N ∧ 0 < μ ∧
        (haveI := hS.isProper
          ∀ P Q : Inv X, inum g 2 hdS.le ![pull P, pull Q] =
            N * inum f (d + 1) hdX.le (fam3 H P Q (d + 1))) ∧
        ∃ w : S, height w = 1 ∧
          (haveI := hS.isProper; ∀ P : Inv X, cdeg g (pull P) w = μ * cdeg f P z) := by
  obtain ⟨m, L, hL, s, y, N, hm, hzT, hy, hT, hk, hN, hcut⟩ :=
    bertini_base_curve f d hd2 hdX hX H hH z hz
  haveI : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L.1 := L.2
  have hzy : z ∈ closure {y} := hT (hzT (subset_closure rfl))
  obtain ⟨S, g, hS, π, ρ, hπ, hρ, hdS, hfin, hrange, hbir⟩ := normalisation_surface f hX y hy hk
  have hzr : z ∈ Set.range π.base := by rw [hrange]; exact hzy
  obtain ⟨w, -, hw, μ, hμ, hwd⟩ := lift_curve f hS π hπ hfin z hz hzr
  refine ⟨S, g, hS, π, hπ, pullInv π, hdS, ?_, N, μ, hN, hμ, ?_, w, hw, hwd⟩
  · haveI := hfin
    have h1 : Stacks.Ample.IsAmple X H.1 :=
      (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H.1).1 hH
    have h2 := Stacks.AmplePullback.isAmple_modulePullback_of_isAffineHom π H.1 h1
    exact (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2 h2
  · haveI := hS.isProper
    intro P Q
    rw [intersection_formula f hS hdS π y ρ hπ hρ hfin hbir hy, hcut]

end KLOS.P648.Hodge

end
