module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.Lift
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.Cut
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.IrredLiftExternal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.PackageGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.Chain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Smooth

set_option maxSynthPendingDepth 3

/-!
# The Bertini package for a general complete-intersection surface (book 10.1.2, 10.1.15, 10.1.16)

EXTERNAL (Bertini cluster).  `bertini_ci_package`: for `X` an `NPVar` of dimension `e + 2`, `L`
ample, two integral closed subschemes `Z i` of dimension `e + 1` and a closed `B` of codimension
`≥ 2`, a general `e`-tuple `s = (s_1, …, s_e)` of sections of `L^{⊗ n}` (`n ≫ 0`) satisfies:

1. every `Z(s_j)` is irreducible (so, by Hauptidealsatz, the closure of a prime divisor);
2. the complete intersection `S = Z(s_1) ∩ ⋯ ∩ Z(s_e)` is again an `NPVar` of dimension `2`
   (Bertini: normality `bertini_normal_ci`, geometric irreducibility `bertini_tuple_irreducible`);
3. `Z i ∩ Z(s_1) ∩ ⋯ ∩ Z(s_j)` is integral of dimension `e + 1 - j` for `j ≤ e` (Bertini 10.1.15
   irreducibility for the integral — not necessarily geometrically irreducible — `Z i`, 10.1.16
   reducedness; `dim ≥ 2` before each cut);
4. `B ∩ S` is finite (a general section drops the dimension of every component of the closed set
   `B ∩ Z(s_1) ∩ ⋯ ∩ Z(s_{j-1})` by one).

Pieces (1), (2) follow from `Bertini/Tuple.lean` and `Bertini/Smooth.lean` (`bertini_normal_ci`);
(3), (4) need the (non-geometrically-irreducible) iterated Bertini and are the remaining input.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- Local instances: `L^{⊗ n}` is invertible and its sections are finite dimensional. -/
instance instIsInvertibleModuleNt (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (n : ℕ) :
    Stacks.Ample.IsInvertibleModule X (Nt L n) :=
  Stacks.SheafOfModules.Invertible.tensorPower_isInvertible _ _ _ _

instance instFiniteDimensionalNt (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (n : ℕ) :
    FiniteDimensional k (Stacks.Bertini.globalSections k f (Nt L n)) :=
  GProofs.IrredLift.finiteDimensional_globalSections (f := f) (Nt L n)

/-- The conclusions (1)–(3) of the Bertini package about a tuple `s` (see below). -/
def CIPredA (e : ℕ) (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (n : ℕ) (s : Fin e → Γ(Nt L n, ⊤)) : Prop :=
  (∀ j, ∃ D : CodimOne X, zeroSetOf (Nt L n) (s j) = closure {D.1}) ∧
  NPVar (cutUpTo ⊥ (fun _ : Fin e => Nt L n) s e).subscheme k
    ((cutUpTo ⊥ (fun _ : Fin e => Nt L n) s e).subschemeι ≫ f) ∧
  topologicalKrullDim (cutUpTo ⊥ (fun _ : Fin e => Nt L n) s e).subscheme =
    ((2 : ℕ) : WithBot ℕ∞)

/-- The conclusions (4)–(5): integral successive intersections of the `Z i`, finiteness of `B ∩ S`. -/
def CIPredB (e : ℕ) (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (n : ℕ) (Z : Fin 2 → X.IdealSheafData) (B : Set X)
    (s : Fin e → Γ(Nt L n, ⊤)) : Prop :=
  (∀ i, ∀ j : ℕ, j ≤ e →
    IsIntegral (cutUpTo (Z i) (fun _ : Fin e => Nt L n) s j).subscheme ∧
    topologicalKrullDim (cutUpTo (Z i) (fun _ : Fin e => Nt L n) s j).subscheme =
      ((e + 1 - j : ℕ) : WithBot ℕ∞)) ∧
  (B ∩ ((cutUpTo ⊥ (fun _ : Fin e => Nt L n) s e).support : Set X)).Finite

/-- **Bertini, generic part**: a general `e`-tuple of sections of `L^{⊗ n}` (`n ≫ 0`, `e = dim X - 2`)
has irreducible zero divisors and cuts out an `NPVar` surface.  Follows from
`Bertini/Tuple.lean` (`bertini_tuple_irreducible`, `Tuple.exists_isGeneral_good`: geometric
irreducibility and dimension) and `Bertini/Smooth.lean` (`bertini_normal_ci`), after the
identification of `Nt L n` with `Stacks.Ample.tensorPowModule`.  EXTERNAL (Bertini cluster). -/
theorem bertini_ci_A (hX : NPVar X k f) (e : ℕ) (he : 1 ≤ e)
    (hdX : topologicalKrullDim X = ((e + 2 : ℕ) : WithBot ℕ∞)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hLa : Scheme.Modules.IsAmple X L) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      KLOS.Bertini.IsGeneral (k := k) (V := Fin e → Stacks.Bertini.globalSections k f (Nt L n))
        (fun s => CIPredA (k := k) (f := f) e L n (fun j => (s j : Γ(Nt L n, ⊤)))) := by
  haveI : CharZero k := hX.charZero
  haveI : IsProper f := hX.isProper
  haveI : Stacks.Ample.IsInvertibleModule X L := inferInstance
  have hA : Stacks.Ample.IsAmple X L := (Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hLa
  obtain ⟨m₀, hm₀⟩ := Bertini.Tuple.exists_isGeneral_good hX hdX hLa ∅ Set.finite_empty
    (by simp)
  obtain ⟨m₁, hm₁⟩ := Bertini.bertini_tuple_irreducible f L hX hdX hLa ∅ Set.finite_empty
    (by simp) e (by omega)
  obtain ⟨Mg, hMg⟩ := GProofs.IrredLift.exists_vanishing_generated_pow (f := f) L hA ⊤
  refine ⟨(max (max m₀ m₁) (Mg : ℤ)).toNat, fun n hn => ?_⟩
  have hnm : max (max m₀ m₁) (Mg : ℤ) ≤ (n : ℤ) := by
    have := Int.self_le_toNat (max (max m₀ m₁) (Mg : ℤ))
    omega
  have hn0 : m₀ ≤ (n : ℤ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnm
  have hn1 : m₁ ≤ (n : ℤ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnm
  have hng : Mg ≤ n := by
    have := le_trans (le_max_right _ _) hnm
    exact_mod_cast this
  let T := Stacks.Ample.tensorPowModule X L (n : ℤ)
  haveI : Stacks.Ample.IsInvertibleModule X T := inferInstance
  haveI hFDT : FiniteDimensional k (Stacks.Bertini.globalSections k f T) :=
    GProofs.IrredLift.finiteDimensional_globalSections (f := f) T
  have hVS : Bertini.Tuple.VS f L ∅ (n : ℤ) = ⊤ := vanishingSections_vanishingIdeal_empty L _
  haveI hFDV : FiniteDimensional k (Bertini.Tuple.VS f L ∅ (n : ℤ)) := by
    rw [hVS]; infer_instance
  have hG1 := hm₀ (n : ℤ) hn0 e (by omega)
  have hG2 := hm₁ (n : ℤ) hn1
  have hbf : ∀ i : Fin e, Bertini.IsBaseFree (⊤ : Bertini.LinSys f T) := by
    intro _ x
    obtain ⟨s, hs, hsx⟩ := hMg n hng x (by simp)
    exact ⟨(s : Stacks.Bertini.globalSections k f T), Submodule.mem_top, hsx⟩
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : IsIso (⊥ : X.IdealSheafData).subschemeι := (Scheme.isIso_subschemeι_iff_eq_bot _).2 rfl
  haveI hnormbot : IsNormal (⊥ : X.IdealSheafData).subscheme :=
    isNormal_of_isIso' (⊥ : X.IdealSheafData).subschemeι
  haveI : ∀ i : Fin e, FiniteDimensional k (⊤ : Bertini.LinSys f T) := fun _ => inferInstance
  have hG3 := Bertini.bertini_normal_ci f (fun _ : Fin e => T) (fun _ => (⊤ : Bertini.LinSys f T))
    hbf ⊥ hnormbot
  let θ : Nt L n ≅ T := Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X L (n : ℤ)
  let ψ := sectionsEquiv (k := k) (f := f) θ
  let E1 : (Fin e → Stacks.Bertini.globalSections k f (Nt L n)) ≃ₗ[k]
      (Fin e → Bertini.Tuple.VS f L ∅ (n : ℤ)) :=
    LinearEquiv.piCongrRight fun _ =>
      ψ ≪≫ₗ Submodule.topEquiv.symm ≪≫ₗ LinearEquiv.ofEq _ _ hVS.symm
  let E3 : (Fin e → Stacks.Bertini.globalSections k f (Nt L n)) ≃ₗ[k]
      (∀ i : Fin e, (⊤ : Bertini.LinSys f T)) :=
    LinearEquiv.piCongrRight fun _ => ψ ≪≫ₗ Submodule.topEquiv.symm
  have hc := ((Bertini.IsGeneral.of_linearEquiv E1 hG1).and
    (Bertini.IsGeneral.of_linearEquiv E1 hG2)).and (Bertini.IsGeneral.of_linearEquiv E3 hG3)
  refine hc.mono fun v hv => ?_
  obtain ⟨⟨⟨hGI, hdim⟩, ⟨hH, -⟩⟩, hNorm⟩ := hv
  set sv : Fin e → Γ(Nt L n, ⊤) := fun j => (v j : Γ(Nt L n, ⊤)) with hsv
  have hE : Bertini.Tuple.tupleIdeal T (fun i => Bertini.sec (E1 v i)) =
      cutUpTo ⊥ (fun _ : Fin e => Nt L n) sv e := tupleIdeal_iso θ sv
  have hE3 : Bertini.cut ⊥ (fun _ : Fin e => T) (fun i => Bertini.sec (E3 v i)) =
      cutUpTo ⊥ (fun _ : Fin e => Nt L n) sv e := cut_iso θ sv
  have hzl : ∀ j, Bertini.zeroLocus T (Bertini.sec (E1 v j)) = zeroSetOf (Nt L n) (sv j) := by
    intro j
    have h1 : Bertini.zeroLocus T (θ.hom.app ⊤ (sv j)) = Bertini.zeroLocus (Nt L n) (sv j) :=
      congrArg (fun I : X.IdealSheafData => (I.support : Set X))
        (GProofs.zeroSchemeOfSection_iso θ (sv j))
    exact h1.trans (Link.Lift.compl_nonvanishingLocus_eq (Nt L n) (sv j)).symm
  have hdim' : topologicalKrullDim (cutUpTo ⊥ (fun _ : Fin e => Nt L n) sv e).subscheme =
      ((2 : ℕ) : WithBot ℕ∞) := by
    rw [← hE, Bertini.Tuple.topologicalKrullDim_support_subscheme,
      Bertini.Tuple.support_tupleIdeal]
    have : e + 2 - e = 2 := by omega
    rw [hdim, this]
  refine ⟨?_, ?_, hdim'⟩
  · intro j
    obtain ⟨Hs, hHs⟩ := hH
    exact ⟨Hs j, by rw [← hzl j]; exact (hHs j).symm⟩
  · rw [hE] at hGI
    rw [hE3] at hNorm
    exact npvar_of_good hX _ hGI hNorm

theorem support_cutN_of_mem (M : X.Modules) (W : X.IdealSheafData) (σ : ℕ → Γ(M, ⊤)) (j : ℕ)
    (x : X) (hW : x ∈ (W.support : Set X))
    (hl : ∀ l, l < j → x ∈ KLOS.Bertini.zeroLocus M (σ l)) :
    x ∈ ((Chain.cutN M W σ j).support : Set X) := by
  unfold Chain.cutN
  rw [Scheme.IdealSheafData.support_sup, Scheme.IdealSheafData.support_iSup]
  refine ⟨hW, ?_⟩
  simp only [Scheme.IdealSheafData.support_iSup, TopologicalSpace.Closeds.coe_iInf,
    Set.mem_iInter]
  intro l hlj
  exact hl l hlj

theorem extSec_iso {M N : X.Modules} (θ : M ≅ N) {e : ℕ} (s : Fin e → Γ(M, ⊤)) (l : ℕ) :
    Chain.extSec N (fun i => θ.hom.app ⊤ (s i)) l = θ.hom.app ⊤ (Chain.extSec M s l) := by
  unfold Chain.extSec
  split_ifs
  · rfl
  · exact (map_zero (ConcreteCategory.hom (θ.hom.app ⊤))).symm

/-- **Bertini, iterated part, in density form.**  Uniformity of the one-step Bertini statement in
the integral variety (`Chain.step_uniform`) makes the induction work with Zariski density only. -/
theorem bertini_ci_B_dense (hX : NPVar X k f) (e : ℕ) (he : 1 ≤ e)
    (hdX : topologicalKrullDim X = ((e + 2 : ℕ) : WithBot ℕ∞)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hLa : Scheme.Modules.IsAmple X L) (Z : Fin 2 → X.IdealSheafData)
    (hZint : ∀ i, IsIntegral (Z i).subscheme)
    (hZdim : ∀ i, topologicalKrullDim (Z i).subscheme = ((e + 1 : ℕ) : WithBot ℕ∞))
    (B : Set X) (hB : IsCodimTwo B) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      Chain.IsDense (k := k) (V := Fin e → Stacks.Bertini.globalSections k f (Nt L n))
        (fun s => CIPredB e L n Z B (fun j => (s j : Γ(Nt L n, ⊤)))) := by
  haveI : CharZero k := hX.charZero
  haveI : Infinite k := CharZero.infinite k
  haveI : IsProper f := hX.isProper
  haveI : IsNoetherian X := isNoetherian_of_isProper_of_locallyOfFiniteType k f
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  haveI := hX.irreducible
  haveI : Stacks.Ample.IsInvertibleModule X L := inferInstance
  obtain ⟨nC, hnC1, hC⟩ := Chain.chain_dense f hLa
  obtain ⟨S, hSf, hScl, hSirr, hBS⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hB.1
  have hex : ∀ t ∈ S, ∃ g : X, closure ({g} : Set X) = t ∧ g ∈ B := by
    intro t ht
    have hg := (hSirr t ht).genericPoint_closure_eq
    rw [(hScl t ht).closure_eq] at hg
    obtain ⟨g, hg⟩ : ∃ g, closure ({g} : Set X) = t := ⟨_, hg⟩
    exact ⟨g, hg, by rw [hBS]; exact ⟨t, ht, hg ▸ subset_closure rfl⟩⟩
  choose! g hgcl hgB using hex
  have hh : ∀ t ∈ S, height (g t) ≤ e := by
    intro t ht
    have h2 := hB.2 (g t) (hgB t ht)
    have h3 := height_add_coheight_eq (f := f) (g t)
    rw [hdX] at h3
    have h4 : ((e + 2 : ℕ) : ℕ∞) = height (g t) + coheight (g t) := by
      have := WithBot.coe_injective (h3.trans (WithBot.coe_add _ _).symm)
      exact_mod_cast this
    generalize height (g t) = a at *
    generalize coheight (g t) = c at *
    induction a using ENat.recTopCoe with
    | top => simp at h4
    | coe a =>
      induction c using ENat.recTopCoe with
      | top => simp at h4
      | coe c =>
        have h'' : e + 2 = a + c := by exact_mod_cast h4
        have : 2 ≤ c := by exact_mod_cast h2
        exact_mod_cast (by omega : a ≤ e)
  let ι : Type u := ULift.{u} (Fin 2) ⊕ ↥S
  haveI : Finite ↥S := hSf.to_subtype
  haveI : Finite ι := inferInstance
  let Zf : ι → X.IdealSheafData := Sum.elim (fun i => Z i.down) (fun t => Stacks.Chow.integralComponentAt (g t.1))
  let df : ι → ℕ := Sum.elim (fun _ => e + 1) (fun t => (height (g t.1)).toNat)
  have hint : ∀ a, IsIntegral (Zf a).subscheme := by
    rintro (i | t)
    · exact hZint i.down
    · exact Stacks.Chow.isIntegral_integralComponentAt _
  have hdim : ∀ a, topologicalKrullDim (Zf a).subscheme = (df a : WithBot ℕ∞) := by
    rintro (i | t)
    · exact hZdim i.down
    · show topologicalKrullDim (Stacks.Chow.integralComponentAt (g t.1)).subscheme = _
      rw [dim_integralComponentAt_eq]
      have hne : height (g t.1) ≠ ⊤ := ne_top_of_le_ne_top (by simp) (hh t.1 t.2)
      show (((height (g t.1) : ℕ∞)) : WithBot ℕ∞) = (((height (g t.1)).toNat : ℕ) : WithBot ℕ∞)
      rw [← ENat.coe_toNat hne]; rfl
  refine ⟨nC.toNat, fun n hn => ?_⟩
  have hnC : nC ≤ (n : ℤ) := le_trans (Int.self_le_toNat nC) (by exact_mod_cast hn)
  let T := Stacks.Ample.tensorPowModule X L (n : ℤ)
  haveI : Stacks.Ample.IsInvertibleModule X T := inferInstance
  haveI hFDT : FiniteDimensional k (Stacks.Bertini.globalSections k f T) :=
    GProofs.IrredLift.finiteDimensional_globalSections (f := f) T
  haveI : FiniteDimensional k (Stacks.SectionsVanishingOnSubscheme.vanishingSections k f (Chain.W0 (X := X)) L (n : ℤ)) :=
    Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective
  have D := hC (n : ℤ) hnC Zf df hint hdim e
  have hVS : Stacks.SectionsVanishingOnSubscheme.vanishingSections k f (Chain.W0 (X := X)) L (n : ℤ) = ⊤ :=
    vanishingSections_vanishingIdeal_empty L _
  let θ : Nt L n ≅ T := Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X L (n : ℤ)
  let ψ := sectionsEquiv (k := k) (f := f) θ
  let E1 : (Fin e → Stacks.Bertini.globalSections k f (Nt L n)) ≃ₗ[k]
      (Fin e → Stacks.SectionsVanishingOnSubscheme.vanishingSections k f (Chain.W0 (X := X)) L (n : ℤ)) :=
    LinearEquiv.piCongrRight fun _ =>
      ψ ≪≫ₗ Submodule.topEquiv.symm ≪≫ₗ LinearEquiv.ofEq _ _ hVS.symm
  have D' := Chain.isDense_of_linearEquiv E1 D
  intro φ hφ hne
  obtain ⟨s, hsφ, hs⟩ := D' φ hφ hne
  refine ⟨s, hsφ, ?_⟩
  set σ : Fin e → Γ(Nt L n, ⊤) := fun j => (s j : Γ(Nt L n, ⊤)) with hσ
  have hsec : (fun i => Bertini.sec (E1 s i)) = fun i => θ.hom.app ⊤ (σ i) := funext fun i => rfl
  have hext : Chain.extSec T (fun i => Bertini.sec (E1 s i)) =
      fun l => θ.hom.app ⊤ (Chain.extSec (Nt L n) σ l) := by
    funext l; rw [hsec]; exact extSec_iso θ σ l
  have hcut : ∀ a j, j ≤ e → cutUpTo (Zf a) (fun _ : Fin e => Nt L n) σ j =
      Chain.cutN T (Zf a) (Chain.extSec T (fun i => Bertini.sec (E1 s i))) j := by
    intro a j hj
    rw [Chain.cutUpTo_eq_cutN _ _ σ j hj, hext, Chain.cutN_iso]
  refine ⟨fun i j hj => ?_, ?_⟩
  · have h := hs (Sum.inl ⟨i⟩) j hj (by show j ≤ e + 1; omega)
    have e1 : cutUpTo (Z i) (fun _ : Fin e => Nt L n) (fun j => (s j : Γ(Nt L n, ⊤))) j =
        Chain.cutN T (Zf (Sum.inl ⟨i⟩)) (Chain.extSec T (fun i => Bertini.sec (E1 s i))) j :=
      hcut (Sum.inl ⟨i⟩) j hj
    rw [e1]
    exact ⟨h.2 (by show j < e + 1; omega), h.1⟩
  · -- finiteness
    have hsup := support_cutUpTo_full (⊥ : X.IdealSheafData) (Nt L n) σ
    have hbot : ((⊥ : X.IdealSheafData).support : Set X) = Set.univ := by simp
    rw [hbot, Set.univ_inter] at hsup
    have hsub : (B ∩ ((cutUpTo ⊥ (fun _ : Fin e => Nt L n) σ e).support : Set X)) ⊆
        ⋃ t : ↥S, ((Chain.cutN T (Zf (Sum.inr t))
          (Chain.extSec T (fun i => Bertini.sec (E1 s i))) (df (Sum.inr t))).support : Set X) := by
      rintro x ⟨hxB, hxS⟩
      rw [hsup] at hxS
      rw [hBS] at hxB
      obtain ⟨t, ht, hxt⟩ := hxB
      refine Set.mem_iUnion.2 ⟨⟨t, ht⟩, ?_⟩
      have hd : df (Sum.inr ⟨t, ht⟩) ≤ e := by
        show (height (g t)).toNat ≤ e
        have := hh t ht
        have hne : height (g t) ≠ ⊤ := ne_top_of_le_ne_top (by simp) this
        have h2 : ((height (g t)).toNat : ℕ∞) ≤ e := by rw [ENat.coe_toNat hne]; exact this
        exact_mod_cast h2
      refine support_cutN_of_mem T _ _ _ x ?_ fun l hl => ?_
      · show x ∈ ((Stacks.Chow.integralComponentAt (g t)).support : Set X)
        rw [Stacks.Chow.coe_support_integralComponentAt, hgcl t ht]; exact hxt
      · have hle : l < e := lt_of_lt_of_le hl hd
        rw [hext]
        have h1 : x ∈ KLOS.Bertini.zeroLocus (Nt L n) (Chain.extSec (Nt L n) σ l) := by
          have := Set.mem_iInter.1 hxS ⟨l, hle⟩
          simpa [Chain.extSec, hle] using this
        have h2 := congrArg (fun I : X.IdealSheafData => (I.support : Set X))
          (GProofs.zeroSchemeOfSection_iso θ (Chain.extSec (Nt L n) σ l))
        show x ∈ ((Stacks.Chow.zeroSchemeOfSection X T _).support : Set X)
        exact (Set.ext_iff.1 h2 x).2 h1
    refine Set.Finite.subset (Set.finite_iUnion fun t : ↥S => ?_) hsub
    have hd0 := hs (Sum.inr t) (df (Sum.inr t)) (by
      show (height (g t.1)).toNat ≤ e
      have := hh t.1 t.2
      have hne : height (g t.1) ≠ ⊤ := ne_top_of_le_ne_top (by simp) this
      have h2 : ((height (g t.1)).toNat : ℕ∞) ≤ e := by rw [ENat.coe_toNat hne]; exact this
      exact_mod_cast h2) le_rfl
    refine finite_of_dim_le_zero _ (Scheme.IdealSheafData.support _).isClosed ?_
    rw [← Bertini.Tuple.topologicalKrullDim_support_subscheme]
    rw [hd0.1, Nat.sub_self]; simp


theorem bertini_ci_package (hX : NPVar X k f) (e : ℕ) (he : 1 ≤ e)
    (hdX : topologicalKrullDim X = ((e + 2 : ℕ) : WithBot ℕ∞)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hLa : Scheme.Modules.IsAmple X L) (Z : Fin 2 → X.IdealSheafData)
    (hZint : ∀ i, IsIntegral (Z i).subscheme)
    (hZdim : ∀ i, topologicalKrullDim (Z i).subscheme = ((e + 1 : ℕ) : WithBot ℕ∞))
    (B : Set X) (hB : IsCodimTwo B) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin e → Γ(Nt L n, ⊤),
      (∀ j, ∃ D : CodimOne X, zeroSetOf (Nt L n) (s j) = closure {D.1}) ∧
      NPVar (cutUpTo ⊥ (fun _ : Fin e => Nt L n) s e).subscheme k
        ((cutUpTo ⊥ (fun _ : Fin e => Nt L n) s e).subschemeι ≫ f) ∧
      topologicalKrullDim (cutUpTo ⊥ (fun _ : Fin e => Nt L n) s e).subscheme =
        ((2 : ℕ) : WithBot ℕ∞) ∧
      (∀ i, ∀ j : ℕ, j ≤ e →
        IsIntegral (cutUpTo (Z i) (fun _ : Fin e => Nt L n) s j).subscheme ∧
        topologicalKrullDim (cutUpTo (Z i) (fun _ : Fin e => Nt L n) s j).subscheme =
          ((e + 1 - j : ℕ) : WithBot ℕ∞)) ∧
      (B ∩ ((cutUpTo ⊥ (fun _ : Fin e => Nt L n) s e).support : Set X)).Finite := by
  haveI : CharZero k := hX.charZero
  haveI : Infinite k := CharZero.infinite k
  obtain ⟨nA, hA⟩ := bertini_ci_A hX e he hdX L hLa
  obtain ⟨nB, hB'⟩ := bertini_ci_B_dense hX e he hdX L hLa Z hZint hZdim B hB
  refine ⟨max (max nA nB) 1, le_max_right _ _, ?_⟩
  have hnA : nA ≤ max (max nA nB) 1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hnB : nB ≤ max (max nA nB) 1 := le_trans (le_max_right _ _) (le_max_left _ _)
  -- a general condition meets a dense set
  obtain ⟨F, hF, hFP⟩ := hA _ hnA
  have hgF : Bertini.IsGeneral (k := k) (fun s => MvPolynomial.eval (Bertini.coords s) F ≠ 0) :=
    ⟨F, hF, fun _ h => h⟩
  obtain ⟨s₀, hs₀⟩ := hgF.exists
  obtain ⟨s, hsF, hsB⟩ := hB' _ hnB _ (Bertini.Tuple.isPolyFn_eval F) ⟨s₀, hs₀⟩
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := And.intro (hFP s hsF) hsB
  exact ⟨fun j => (s j : Γ(Nt L (max (max nA nB) 1), ⊤)), h1, h2, h3, h4, h5⟩

end KLOS

end
