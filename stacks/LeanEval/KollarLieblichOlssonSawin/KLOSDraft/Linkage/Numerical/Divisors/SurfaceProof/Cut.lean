module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.TensorPow
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorIntersectionProper
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ClosedImmersionTransport
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeRegularSection
public import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.SupComapSubscheme
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.CurveFacts

set_option maxSynthPendingDepth 3

/-!
# Cutting an integral closed subscheme successively by sections (Stacks 0BEU iterated)

`cutUpTo W M t j = W ∩ Z(t_0) ∩ ⋯ ∩ Z(t_{j-1})` as ideal sheaves.  If all `cutUpTo W M t j`
(`j ≤ e`) are integral of dimension `e + 1 - j`, then
`(M_0 ⋯ M_{e-1} L · W) = (L · cutUpTo W M t e)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}}

/-- `W ∩ Z(t_0) ∩ ⋯ ∩ Z(t_{j-1})` as an ideal sheaf. -/
def cutUpTo (W : X.IdealSheafData) {e : ℕ} (M : Fin e → X.Modules) (t : ∀ j, Γ(M j, ⊤))
    (j : ℕ) : X.IdealSheafData :=
  W ⊔ ⨆ (l : Fin e) (_ : (l : ℕ) < j), Stacks.Chow.zeroSchemeOfSection X (M l) (t l)

theorem cutUpTo_zero (W : X.IdealSheafData) {e : ℕ} (M : Fin e → X.Modules)
    (t : ∀ j, Γ(M j, ⊤)) : cutUpTo W M t 0 = W := by
  simp [cutUpTo]

theorem cutUpTo_succ (W : X.IdealSheafData) {e : ℕ} (M : Fin (e + 1) → X.Modules)
    (t : ∀ j, Γ(M j, ⊤)) (j : ℕ) :
    cutUpTo W M t (j + 1) =
      cutUpTo (W ⊔ Stacks.Chow.zeroSchemeOfSection X (M 0) (t 0)) (fun l => M l.succ)
        (fun l => t l.succ) j := by
  unfold cutUpTo
  apply le_antisymm
  · refine sup_le (le_sup_left.trans le_sup_left) (iSup₂_le fun l hl => ?_)
    induction l using Fin.cases with
    | zero => exact le_sup_right.trans le_sup_left
    | succ l' =>
      exact le_sup_of_le_right (le_iSup₂ (f := fun (l : Fin e) (_ : (l : ℕ) < j) =>
        Stacks.Chow.zeroSchemeOfSection X (M l.succ) (t l.succ)) l' (by simpa using hl))
  · refine sup_le (sup_le le_sup_left ?_) (iSup₂_le fun l hl => ?_)
    · exact le_sup_of_le_right (le_iSup₂ (f := fun (l : Fin (e + 1)) (_ : (l : ℕ) < j + 1) =>
        Stacks.Chow.zeroSchemeOfSection X (M l) (t l)) 0 (by simp))
    · exact le_sup_of_le_right (le_iSup₂ (f := fun (l : Fin (e + 1)) (_ : (l : ℕ) < j + 1) =>
        Stacks.Chow.zeroSchemeOfSection X (M l) (t l)) l.succ (by simpa using hl))

theorem cutUpTo_full (W : X.IdealSheafData) {e : ℕ} (M : Fin e → X.Modules)
    (t : ∀ j, Γ(M j, ⊤)) :
    cutUpTo W M t e = W ⊔ Finset.univ.sup fun l => Stacks.Chow.zeroSchemeOfSection X (M l) (t l) := by
  unfold cutUpTo
  congr 1
  apply le_antisymm
  · exact iSup₂_le fun l _ => Finset.le_sup (f := fun l => Stacks.Chow.zeroSchemeOfSection X (M l) (t l))
      (Finset.mem_univ l)
  · exact Finset.sup_le fun l _ => le_iSup₂_of_le l l.isLt le_rfl

variable {k : Type u} [Field k] [IsIntegral X] [IsLocallyNoetherian X]

/-- A closed immersion is an isomorphism onto its scheme-theoretic image. -/
theorem isIso_toImage_of_isClosedImmersion' {T M : Scheme.{u}} (i : T ⟶ M) [IsClosedImmersion i] :
    IsIso i.toImage :=
  IsClosedImmersion.isIso_of_ker_eq i i.imageι i.toImage i.toImage_imageι
    (Scheme.IdealSheafData.ker_subschemeι _).symm

/-- If the kernel of a closed immersion `j : Y ⟶ X` has integral subscheme of dimension `m`, so does
`Y`. -/
theorem integral_dim_of_ker_eq {Y : Scheme.{u}} (j : Y ⟶ X) [IsClosedImmersion j]
    (K : X.IdealSheafData) (hK : j.ker = K) (hint : IsIntegral K.subscheme) (m : ℕ)
    (hdim : topologicalKrullDim K.subscheme = (m : WithBot ℕ∞)) :
    IsIntegral Y ∧ topologicalKrullDim Y = (m : WithBot ℕ∞) := by
  subst hK
  haveI := isIso_toImage_of_isClosedImmersion' j
  haveI : IsIntegral j.image := hint
  refine ⟨IsIntegral.of_isIso (inv j.toImage), ?_⟩
  exact (IsHomeomorph.topologicalKrullDim_eq j.toImage j.toImage.homeomorph.isHomeomorph).trans hdim

/-- **One step of Stacks 0BEU, on an integral scheme.** -/
theorem cut_stepN {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (g : Y ⟶ Spec (.of k)) [IsProper g] (m : ℕ)
    (hdim : topologicalKrullDim Y = ((m + 1 : ℕ) : WithBot ℕ∞)) (fam : Fin (m + 1) → Y.Modules)
    [∀ q, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (fam q)]
    (s : Γ(fam 0, ⊤)) (hs : s ≠ 0) (Dv : Y.IdealSheafData)
    (hDv : Dv = Stacks.Divisors.zeroScheme Y (fam 0) s) (hDint : IsIntegral Dv.subscheme)
    (hDdim : topologicalKrullDim Dv.subscheme = (m : WithBot ℕ∞)) :
    intersectionNumber k g (𝟙 Y) (m + 1) hdim.le fam =
      intersectionNumber k (Dv.subschemeι ≫ g) (𝟙 Dv.subscheme) m hDdim.le
        (fun q => (Scheme.Modules.pullback Dv.subschemeι).obj (fam q.succ)) := by
  set sec := Stacks.Divisors.sectionsOfTop (fam 0) s with hsec
  have hev : sec.eval (Opposite.op ⊤) = s := by
    rw [hsec, Stacks.Divisors.sectionsOfTop_eval]
    simp
    rfl
  have hne : sec.eval (Opposite.op ⊤) ≠ 0 := by rw [hev]; exact hs
  have hreg := isRegularSection_of_eval_top_ne_zero (fam 0) sec hne
  have hcart : Stacks.Divisors.IsEffectiveCartierDivisor
      (Stacks.Divisors.zeroScheme Y (fam 0) (sec.eval (Opposite.op ⊤))) :=
    Stacks.Divisors.isEffectiveCartierDivisor_zeroScheme_of_eval_top_ne_zero Y (fam 0) sec hne
  have eiso := invertibleSheafIsoZeroSchemeOfIsRegularSection (fam 0) sec hreg
  rw [hev] at hcart eiso
  subst hDv
  have hL : (Scheme.Modules.pullback (𝟙 Y)).obj (fam 0) ≅
      (Stacks.Divisors.invertibleSheaf (Stacks.Divisors.zeroScheme Y (fam 0) s) : Y.Modules) :=
    (Scheme.Modules.pullbackId Y).app (fam 0) ≪≫ eiso
  have h0 := AlgebraicGeometry.intersectionNumber_eq_of_isEffectiveCartierDivisor' k g (𝟙 Y) m
    hdim.le fam _ hL
  rw [h0]
  haveI : IsIntegral (Stacks.Divisors.zeroScheme Y (fam 0) s).subscheme := hDint
  set Dv := Stacks.Divisors.zeroScheme Y (fam 0) s with hDvdef
  have hker : topologicalKrullDim Dv.subschemeι.ker.subscheme ≤ (m : WithBot ℕ∞) := by
    rw [Scheme.IdealSheafData.ker_subschemeι]; exact hDdim.le
  have h1 := intersectionNumber_subschemeι_ker_eq k g Dv.subschemeι m hDdim hker
    (fun t => fam t.succ)
  rw [h1, intersectionNumber_congr_immersion k g (Category.comp_id Dv.subschemeι)]
  exact intersectionNumber_congr_ideal k g (Scheme.IdealSheafData.ker_subschemeι Dv).symm m _ _ _

/-- The ideal of `Z(t|_W)` inside `W`, pushed to `X`, is `W ⊔ Z`. -/
theorem ker_comap_comp_eq (W Z : X.IdealSheafData) :
    ((Z.comap W.subschemeι).subschemeι ≫ W.subschemeι).ker = W ⊔ Z := by
  exact Scheme.IdealSheafData.map_comap_subschemeι W Z

/-- **One step of Stacks 0BEU.**  `W` and `W' = W ∩ Z(t)` integral closed subschemes of dimensions
`m + 1` and `m`: `(M, L_1, …, L_m · W) = (L_1, …, L_m · W')`. -/
theorem cut_step (f : X ⟶ Spec (.of k)) [IsProper f] (m : ℕ) (W : X.IdealSheafData)
    (hW : IsIntegral W.subscheme) (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (t : Γ(M, ⊤))
    (hW' : IsIntegral (W ⊔ Stacks.Chow.zeroSchemeOfSection X M t).subscheme)
    (hdim : topologicalKrullDim W.subscheme = ((m + 1 : ℕ) : WithBot ℕ∞))
    (hdim' : topologicalKrullDim (W ⊔ Stacks.Chow.zeroSchemeOfSection X M t).subscheme =
      (m : WithBot ℕ∞))
    (F : Fin (m + 1) → X.Modules)
    [∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (F q)] (hF0 : F 0 = M) :
    intersectionNumber k f W.subschemeι (m + 1) hdim.le F =
      intersectionNumber k f (W ⊔ Stacks.Chow.zeroSchemeOfSection X M t).subschemeι m hdim'.le
        (fun q => F q.succ) := by
  subst hF0
  set Z := Stacks.Chow.zeroSchemeOfSection X (F 0) t with hZ
  haveI : IsIntegral W.subscheme := hW
  haveI : IsLocallyNoetherian W.subscheme := isLocallyNoetherian_of_isClosedImmersion W.subschemeι
  have hle : ¬ Z ≤ W := by
    intro h
    rw [sup_eq_left.2 h, hdim] at hdim'
    have := WithBot.coe_injective hdim'
    have h2 : m + 1 = m := by exact_mod_cast this
    omega
  set Y := W.subscheme with hY
  set N := (Scheme.Modules.pullback W.subschemeι).obj (F 0) with hNdef
  haveI hN : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 N := inferInstance
  set s0 : Γ(N, ⊤) := resSec W.subschemeι (F 0) t with hs0def
  have hDv : Stacks.Chow.zeroSchemeOfSection Y N s0 = Z.comap W.subschemeι :=
    GProofs.zeroScheme_resSec W.subschemeι (F 0) t
  have hs0 : s0 ≠ 0 := by
    intro h0
    rw [h0] at hDv
    have h1 : Stacks.Chow.zeroSchemeOfSection Y N 0 = ⊥ := Stacks.Divisors.zeroScheme_zero_eq_bot N
    rw [h1] at hDv
    exact hle ((Stacks.Divisors.comap_eq_bot_iff_le Z W).1 hDv.symm)
  have hDv' : Z.comap W.subschemeι = Stacks.Divisors.zeroScheme Y N s0 := hDv.symm
  obtain ⟨hDint, hDdim⟩ := integral_dim_of_ker_eq ((Z.comap W.subschemeι).subschemeι ≫
    W.subschemeι) (W ⊔ Z) (ker_comap_comp_eq W Z) hW' m hdim'
  have hStepA : intersectionNumber k f W.subschemeι (m + 1) hdim.le F =
      intersectionNumber k (W.subschemeι ≫ f) (𝟙 Y) (m + 1) hdim.le
        (fun q => (Scheme.Modules.pullback W.subschemeι).obj (F q)) := by
    have hker : topologicalKrullDim W.subschemeι.ker.subscheme ≤ ((m + 1 : ℕ) : WithBot ℕ∞) := by
      rw [Scheme.IdealSheafData.ker_subschemeι]; exact hdim.le
    rw [intersectionNumber_subschemeι_ker_eq k f W.subschemeι (m + 1) hdim hker F]
    exact intersectionNumber_congr_ideal k f (Scheme.IdealSheafData.ker_subschemeι W).symm
      (m + 1) _ _ _
  rw [hStepA]
  rw [cut_stepN (k := k) (W.subschemeι ≫ f) m hdim
    (fun q => (Scheme.Modules.pullback W.subschemeι).obj (F q)) s0 hs0 (Z.comap W.subschemeι) hDv'
    hDint hDdim]
  have hker : topologicalKrullDim ((Z.comap W.subschemeι).subschemeι ≫ W.subschemeι).ker.subscheme ≤
      (m : WithBot ℕ∞) := by
    rw [ker_comap_comp_eq]; exact hdim'.le
  have hStepD := intersectionNumber_subschemeι_ker_eq k f
    ((Z.comap W.subschemeι).subschemeι ≫ W.subschemeι) m hDdim hker (fun q => F q.succ)
  have hC : intersectionNumber k ((Z.comap W.subschemeι).subschemeι ≫ W.subschemeι ≫ f)
      (𝟙 (Z.comap W.subschemeι).subscheme) m hDdim.le (fun q =>
        (Scheme.Modules.pullback (Z.comap W.subschemeι).subschemeι).obj
          ((Scheme.Modules.pullback W.subschemeι).obj (F q.succ))) =
      intersectionNumber k (((Z.comap W.subschemeι).subschemeι ≫ W.subschemeι) ≫ f)
      (𝟙 (Z.comap W.subschemeι).subscheme) m hDdim.le (fun q =>
        (Scheme.Modules.pullback ((Z.comap W.subschemeι).subschemeι ≫ W.subschemeι)).obj
          (F q.succ)) := by
    rw [intersectionNumber_congr_structure k (Category.assoc _ _ _).symm]
    exact intersectionNumber_eq_of_forall_iso k _ _ m _ _ _ fun q =>
      ⟨(Scheme.Modules.pullbackComp _ _).app _⟩
  refine hC.trans (hStepD.trans ?_)
  exact intersectionNumber_congr_ideal k f (ker_comap_comp_eq W Z) m _ _ _

/-- **Iterated Stacks 0BEU.** -/
theorem cut_chain (f : X ⟶ Spec (.of k)) [IsProper f] : ∀ (e : ℕ) (W : X.IdealSheafData)
    (M : Fin e → X.Modules) (t : ∀ j, Γ(M j, ⊤)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (F : Fin (e + 1) → X.Modules)
    [∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (F q)]
    (hF : ∀ q : Fin e, F q.castSucc = M q) (hFl : F (Fin.last e) = L)
    (hint : ∀ j, j ≤ e → IsIntegral (cutUpTo W M t j).subscheme)
    (hdim : ∀ j, j ≤ e → topologicalKrullDim (cutUpTo W M t j).subscheme =
      ((e + 1 - j : ℕ) : WithBot ℕ∞))
    (hd0 : topologicalKrullDim W.subscheme ≤ ((e + 1 : ℕ) : WithBot ℕ∞))
    (hde : topologicalKrullDim (cutUpTo W M t e).subscheme ≤ ((1 : ℕ) : WithBot ℕ∞)),
    intersectionNumber k f W.subschemeι (e + 1) hd0 F =
      intersectionNumber k f (cutUpTo W M t e).subschemeι 1 hde (fun _ => L) := by
  intro e
  induction e with
  | zero =>
    intro W M t L _ F _ hF hFl hint hdim hd0 hde
    have hFe : F = fun _ => L := by
      funext q
      have : q = Fin.last 0 := Fin.ext (by have := q.isLt; simp only [Fin.val_last]; omega)
      subst this; exact hFl
    subst hFe
    exact intersectionNumber_congr_ideal k f (cutUpTo_zero W M t).symm 1 hd0 hde _
  | succ e ih =>
    intro W M t L _ F _ hF hFl hint hdim hd0 hde
    have h1 : cutUpTo W M t 1 = W ⊔ Stacks.Chow.zeroSchemeOfSection X (M 0) (t 0) := by
      rw [cutUpTo_succ, cutUpTo_zero]
    have hshift : ∀ j, cutUpTo (W ⊔ Stacks.Chow.zeroSchemeOfSection X (M 0) (t 0))
        (fun l => M l.succ) (fun l => t l.succ) j = cutUpTo W M t (j + 1) := fun j =>
      (cutUpTo_succ W M t j).symm
    have hW'int : IsIntegral (W ⊔ Stacks.Chow.zeroSchemeOfSection X (M 0) (t 0)).subscheme := by
      have := hint 1 (by omega)
      rwa [h1] at this
    have hdimW : topologicalKrullDim W.subscheme = ((e + 1 + 1 : ℕ) : WithBot ℕ∞) := by
      have := hdim 0 (by omega)
      rwa [cutUpTo_zero] at this
    have hdimW' : topologicalKrullDim
        (W ⊔ Stacks.Chow.zeroSchemeOfSection X (M 0) (t 0)).subscheme =
        ((e + 1 : ℕ) : WithBot ℕ∞) := by
      have := hdim 1 (by omega)
      rwa [h1] at this
    have hF0 : F 0 = M 0 := by
      have := hF 0
      simpa using this
    haveI : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M 0) := hF0 ▸ inferInstance
    have step := cut_step f (e + 1) W (by simpa [cutUpTo_zero] using hint 0 (by omega)) (M 0)
      (t 0) hW'int hdimW hdimW' F hF0
    rw [step]
    have := ih (W ⊔ Stacks.Chow.zeroSchemeOfSection X (M 0) (t 0)) (fun l => M l.succ)
      (fun l => t l.succ) L (fun q => F q.succ)
      (fun q => by
        show F q.castSucc.succ = _
        rw [Fin.succ_castSucc]; exact hF q.succ)
      (by show F (Fin.last e).succ = L; rw [Fin.succ_last]; exact hFl)
      (fun j hj => by rw [hshift]; exact hint (j + 1) (by omega))
      (fun j hj => by
        rw [hshift, hdim (j + 1) (by omega)]
        exact congrArg (fun n : ℕ => (n : WithBot ℕ∞)) (by omega))
      hdimW'.le
      (by rw [hshift]; exact hde)
    rw [this]
    exact intersectionNumber_congr_ideal k f (hshift e) 1 _ hde _

end KLOS

end
