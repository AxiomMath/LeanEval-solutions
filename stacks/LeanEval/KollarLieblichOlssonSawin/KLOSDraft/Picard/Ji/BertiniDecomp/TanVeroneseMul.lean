module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.TanStalkMul
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.TanSep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Veronese
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.VeroneseNv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIMonomial
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Gen.PullbackSecMul
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Tangent

set_option maxSynthPendingDepth 3

/-!
# Products of sections and the Veronese systems

Bilinearity of `mulSec`, its agreement with `Tan.secMul`, and
`Veronese e · Veronese 1 ⊆ Veronese (e+1)` (helpers for `exists_tanV_not_mem_zeroLocus`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample

universe u

namespace KLOS.Ji.Tan

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]

open Stacks.AlgebraicGeometry.ProjChartFromRatios (mulSections)

theorem mulSec_add_right (n m : ℕ) (u : Γ(tensorPowModule X L (n : ℤ), ⊤))
    (v w : Γ(tensorPowModule X L (m : ℤ), ⊤)) :
    KLOS.Ji.mulSec (L₀ := L) (a := (n : ℤ)) (b := (m : ℤ)) (c := ((n + m : ℕ) : ℤ))
      (by push_cast; rfl) u (v + w) =
    KLOS.Ji.mulSec (L₀ := L) (a := (n : ℤ)) (b := (m : ℤ)) (c := ((n + m : ℕ) : ℤ))
      (by push_cast; rfl) u v +
    KLOS.Ji.mulSec (L₀ := L) (a := (n : ℤ)) (b := (m : ℤ)) (c := ((n + m : ℕ) : ℤ))
      (by push_cast; rfl) u w := by
  rw [KLOS.Ji.CIA.mulSec_eq_mulSections, KLOS.Ji.CIA.mulSec_eq_mulSections,
    KLOS.Ji.CIA.mulSec_eq_mulSections]
  unfold mulSections
  exact map_add _ _ _

open Stacks.TensorPowers (natTensorPow) in
theorem mulSections_add_left {n m : ℕ} (s s' : Γ(natTensorPow L n, ⊤)) (t : Γ(natTensorPow L m, ⊤)) :
    mulSections L (s + s') t = mulSections L s t + mulSections L s' t := by
  unfold mulSections
  have : Stacks.AlgebraicGeometry.ProjChartFromRatios.secOf L (s + s') =
      Stacks.AlgebraicGeometry.ProjChartFromRatios.secOf L s +
        Stacks.AlgebraicGeometry.ProjChartFromRatios.secOf L s' :=
    map_add (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X (natTensorPow L n)).symm s s'
  rw [this, Stacks.GradedSections.mulMap_add]
  first | rfl | (simp [Scheme.Modules.Hom.app]; done) | (simp [Scheme.Modules.Hom.app, SheafOfModules.add_val, PresheafOfModules.add_app])

theorem mulSec_add_left (n m : ℕ) (u u' : Γ(tensorPowModule X L (n : ℤ), ⊤))
    (v : Γ(tensorPowModule X L (m : ℤ), ⊤)) :
    KLOS.Ji.mulSec (L₀ := L) (a := (n : ℤ)) (b := (m : ℤ)) (c := ((n + m : ℕ) : ℤ))
      (by push_cast; rfl) (u + u') v =
    KLOS.Ji.mulSec (L₀ := L) (a := (n : ℤ)) (b := (m : ℤ)) (c := ((n + m : ℕ) : ℤ))
      (by push_cast; rfl) u v +
    KLOS.Ji.mulSec (L₀ := L) (a := (n : ℤ)) (b := (m : ℤ)) (c := ((n + m : ℕ) : ℤ))
      (by push_cast; rfl) u' v := by
  rw [KLOS.Ji.CIA.mulSec_eq_mulSections, KLOS.Ji.CIA.mulSec_eq_mulSections,
    KLOS.Ji.CIA.mulSec_eq_mulSections]
  exact mulSections_add_left L u u' v

theorem mulSec_smul_right (n m : ℕ) (u : Γ(tensorPowModule X L (n : ℤ), ⊤))
    (c : Γ(X, ⊤)) (v : Γ(tensorPowModule X L (m : ℤ), ⊤)) :
    KLOS.Ji.mulSec (L₀ := L) (a := (n : ℤ)) (b := (m : ℤ)) (c := ((n + m : ℕ) : ℤ))
      (by push_cast; rfl) u (c • v) =
    c • KLOS.Ji.mulSec (L₀ := L) (a := (n : ℤ)) (b := (m : ℤ)) (c := ((n + m : ℕ) : ℤ))
      (by push_cast; rfl) u v := by
  rw [KLOS.Ji.CIA.mulSec_eq_mulSections, KLOS.Ji.CIA.mulSec_eq_mulSections]
  exact KLOS.Gen.mulSections_smul_right L c u v

theorem mulSec_smul_left (n m : ℕ) (u : Γ(tensorPowModule X L (n : ℤ), ⊤))
    (c : Γ(X, ⊤)) (v : Γ(tensorPowModule X L (m : ℤ), ⊤)) :
    KLOS.Ji.mulSec (L₀ := L) (a := (n : ℤ)) (b := (m : ℤ)) (c := ((n + m : ℕ) : ℤ))
      (by push_cast; rfl) (c • u) v =
    c • KLOS.Ji.mulSec (L₀ := L) (a := (n : ℤ)) (b := (m : ℤ)) (c := ((n + m : ℕ) : ℤ))
      (by push_cast; rfl) u v := by
  rw [KLOS.Ji.CIA.mulSec_eq_mulSections, KLOS.Ji.CIA.mulSec_eq_mulSections]
  exact KLOS.Gen.mulSections_smul_left L c u v

theorem mulSec_eq_secMul (n m : ℕ) (u : Γ(tensorPowModule X L (n : ℤ), ⊤))
    (v : Γ(tensorPowModule X L (m : ℤ), ⊤)) :
    KLOS.Ji.mulSec (L₀ := L) (a := (n : ℤ)) (b := (m : ℤ)) (c := ((n + m : ℕ) : ℤ))
      (by push_cast; rfl) u v = secMul L u v := by
  obtain ⟨u', rfl⟩ := toSec_surjective L n u
  obtain ⟨v', rfl⟩ := toSec_surjective L m v
  rw [secMul_toSec, KLOS.Ji.CIA.mulSec_eq_mulSections]
  unfold toSec
  rw [← Stacks.AlgebraicGeometry.ProjChartFromRatios.mulSections_globalSection]
  rfl

theorem mulSec_zero_left (n m : ℕ) (v : Γ(tensorPowModule X L (m : ℤ), ⊤)) :
    KLOS.Ji.mulSec (L₀ := L) (a := (n : ℤ)) (b := (m : ℤ)) (c := ((n + m : ℕ) : ℤ))
      (by push_cast; rfl) (0 : Γ(tensorPowModule X L (n : ℤ), ⊤)) v = 0 := by
  have := mulSec_add_left L n m 0 0 v
  rw [add_zero] at this
  simpa using this

theorem mulSec_zero_right (n m : ℕ) (u : Γ(tensorPowModule X L (n : ℤ), ⊤)) :
    KLOS.Ji.mulSec (L₀ := L) (a := (n : ℤ)) (b := (m : ℤ)) (c := ((n + m : ℕ) : ℤ))
      (by push_cast; rfl) u (0 : Γ(tensorPowModule X L (m : ℤ), ⊤)) = 0 := by
  have := mulSec_add_right L n m u 0 0
  rw [add_zero] at this
  simpa using this

variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {N : ℕ}

/-- `Veronese(e+1) · s_i ⊆ Veronese(e+2)`. -/
theorem mulSec_baseMonomial_mem_veronese (s : Fin (N + 1) → Γ(L, ⊤)) (e : ℕ) (i : Fin (N + 1))
    (t : Stacks.Bertini.globalSections k f (tensorPowModule X L ((e + 1 : ℕ) : ℤ)))
    (ht : t ∈ KLOS.Ji.Veronese f s (e + 1)) :
    (show Stacks.Bertini.globalSections k f (tensorPowModule X L ((e + 1 + 1 : ℕ) : ℤ)) from
      KLOS.Ji.mulSec (L₀ := L) (a := ((e + 1 : ℕ) : ℤ)) (b := ((1 : ℕ) : ℤ))
        (c := ((e + 1 + 1 : ℕ) : ℤ)) (by push_cast; rfl) (t : Γ(tensorPowModule X L ((e + 1 : ℕ) : ℤ), ⊤))
        ((tensorPowModuleOneIso X L).inv.app ⊤ (s i))) ∈ KLOS.Ji.Veronese f s (e + 1 + 1) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨u, hu, rfl⟩ := ht
    exact Submodule.subset_span ⟨_, KLOS.Ji.IsMonomial.mul hu i, rfl⟩
  | zero =>
    have := mulSec_zero_left L (e + 1) 1 ((tensorPowModuleOneIso X L).inv.app ⊤ (s i))
    exact this ▸ Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    have := mulSec_add_left L (e + 1) 1 x y ((tensorPowModuleOneIso X L).inv.app ⊤ (s i))
    exact this ▸ Submodule.add_mem _ ihx ihy
  | smul c x hx ihx =>
    have := mulSec_smul_left L (e + 1) 1 x (Stacks.Bertini.baseRingHom k f c)
      ((tensorPowModuleOneIso X L).inv.app ⊤ (s i))
    exact this ▸ Submodule.smul_mem _ c ihx

/-- `Veronese(e+1) · Veronese(1) ⊆ Veronese(e+2)`. -/
theorem mulSec_mem_veronese (s : Fin (N + 1) → Γ(L, ⊤)) (e : ℕ)
    (t : Stacks.Bertini.globalSections k f (tensorPowModule X L ((e + 1 : ℕ) : ℤ)))
    (ht : t ∈ KLOS.Ji.Veronese f s (e + 1))
    (a : Stacks.Bertini.globalSections k f (tensorPowModule X L ((1 : ℕ) : ℤ)))
    (ha : a ∈ KLOS.Ji.Veronese f s 1) :
    (show Stacks.Bertini.globalSections k f (tensorPowModule X L ((e + 1 + 1 : ℕ) : ℤ)) from
      KLOS.Ji.mulSec (L₀ := L) (a := ((e + 1 : ℕ) : ℤ)) (b := ((1 : ℕ) : ℤ))
        (c := ((e + 1 + 1 : ℕ) : ℤ)) (by push_cast; rfl)
        (t : Γ(tensorPowModule X L ((e + 1 : ℕ) : ℤ), ⊤))
        (a : Γ(tensorPowModule X L ((1 : ℕ) : ℤ), ⊤))) ∈ KLOS.Ji.Veronese f s (e + 1 + 1) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, hu, rfl⟩ := ha
    cases hu with
    | base i => exact mulSec_baseMonomial_mem_veronese L s e i t ht
    | mul h₀ _ => cases h₀
  | zero =>
    have := mulSec_zero_right L (e + 1) 1 (t : Γ(tensorPowModule X L ((e + 1 : ℕ) : ℤ), ⊤))
    exact this ▸ Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    have := mulSec_add_right L (e + 1) 1 (t : Γ(tensorPowModule X L ((e + 1 : ℕ) : ℤ), ⊤)) x y
    exact this ▸ Submodule.add_mem _ ihx ihy
  | smul c x hx ihx =>
    have := mulSec_smul_right L (e + 1) 1 (t : Γ(tensorPowModule X L ((e + 1 : ℕ) : ℤ), ⊤))
      (Stacks.Bertini.baseRingHom k f c) x
    exact this ▸ Submodule.smul_mem _ c ihx


theorem bilin_mem_smul_top {R M₁ M₂ M₃ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃] (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (I J : Ideal R) {p : M₁} {q : M₂} (hp : p ∈ I • (⊤ : Submodule R M₁))
    (hq : q ∈ J • (⊤ : Submodule R M₂)) : μ p q ∈ (I * J) • (⊤ : Submodule R M₃) := by
  refine Submodule.smul_induction_on hp (fun r hr n _ => ?_) (fun x y hx hy => ?_)
  · refine Submodule.smul_induction_on hq (fun r' hr' n' _ => ?_) (fun x y hx hy => ?_)
    · have : μ (r • n) (r' • n') = (r * r') • μ n n' := by
        simp [smul_smul, mul_comm]
      rw [this]
      exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hr hr') trivial
    · rw [map_add]; exact add_mem hx hy
  · rw [map_add, LinearMap.add_apply]; exact add_mem hx hy

/-- Germs of products: `𝔪^i L^a_x · 𝔪^j L^b_x ⊆ 𝔪^{i+j} L^{a+b}_x`. -/
theorem tgerm_secMul_mem (x : X) (a b i j : ℕ) (s : Γ(tensorPowModule X L (a : ℤ), ⊤))
    (t : Γ(tensorPowModule X L (b : ℤ), ⊤))
    (hs : tgerm L a x s ∈ maxPowSmul (tensorPowModule X L (a : ℤ)) x i)
    (ht : tgerm L b x t ∈ maxPowSmul (tensorPowModule X L (b : ℤ)) x j) :
    tgerm L (a + b) x (secMul L s t) ∈ maxPowSmul (tensorPowModule X L ((a + b : ℕ) : ℤ)) x (i + j) := by
  obtain ⟨μ, hμ⟩ := exists_stalkMul (L := L) x a b
  rw [← hμ, maxPowSmul, pow_add]
  exact bilin_mem_smul_top μ _ _ hs ht

theorem maxPowSmul_zero (M : X.Modules) (x : X) : maxPowSmul M x 0 = ⊤ := by
  rw [maxPowSmul, pow_zero, Ideal.one_eq_top, Submodule.top_smul]

theorem nonvanishing_mulSec (n m : ℕ) (u : Γ(tensorPowModule X L (n : ℤ), ⊤))
    (v : Γ(tensorPowModule X L (m : ℤ), ⊤)) {y : X}
    (hu : y ∈ nonvanishingLocus (tensorPowModule X L (n : ℤ)) u)
    (hv : y ∈ nonvanishingLocus (tensorPowModule X L (m : ℤ)) v) :
    y ∈ nonvanishingLocus (tensorPowModule X L ((n + m : ℕ) : ℤ))
      (KLOS.Ji.mulSec (L₀ := L) (a := (n : ℤ)) (b := (m : ℤ)) (c := ((n + m : ℕ) : ℤ))
        (by push_cast; rfl) u v) := by
  have e := KLOS.Ji.CIA.mulSec_eq_mulSections L n m u v
  have hn := Stacks.AlgebraicGeometry.ProjChartFromRatios.nonvanishingOpen_mulSections
    (L := L) (n := n) (m := m) u v
  rw [e]
  have h2 : y ∈ Stacks.NonvanishingOpen.nonvanishingOpen X
      (Stacks.TensorPowers.natTensorPow L (n + m))
      (Stacks.AlgebraicGeometry.ProjChartFromRatios.mulSections L u v) := by
    rw [hn]; exact ⟨hu, hv⟩
  exact h2


open Stacks.ProjectiveFromSections KLOS.Bertini.Jouanolou.PencilProofs in
/-- **Tangent system has base locus `{x}`** (core of Ji, Lemma 2.13, step C2a): if `V` contains
the degree-`d` Veronese system of `s`, `d ≥ 2`, `x` is a closed point and `y ≠ x`, some member of
`V` with germ in `𝔪ₓ² L^d_x` does not vanish at `y`. -/
theorem exists_tan_mem_of_veronese [IsAlgClosed k] [LocallyOfFiniteType f] {N : ℕ}
    (s : Fin (N + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s)
    (him : IsClosedImmersion (toProjectiveSpaceOver s hs f))
    (d : ℕ) (hd : 2 ≤ d) (V : KLOS.Bertini.LinSys f (tensorPowModule X L (d : ℤ)))
    (hV : KLOS.Ji.Veronese f s d ≤ V)
    {x : X} (hx : IsClosed ({x} : Set X)) {y : X} (hy : y ≠ x) :
    ∃ w ∈ V ⊓ KLOS.Ji.tanSub f (tensorPowModule X L (d : ℤ)) x,
      y ∉ KLOS.Bertini.zeroLocus (tensorPowModule X L (d : ℤ)) (w : Γ(tensorPowModule X L (d : ℤ), ⊤)) := by
  obtain ⟨i, j, c, -, h1, h2⟩ := exists_jetOne_sections s hs him hx hy
  obtain ⟨r, hr⟩ : ∃ r : Γ(X, ⊤), r = Stacks.Bertini.baseRingHom k f c := ⟨_, rfl⟩
  obtain ⟨a0, h1', h2', ha0⟩ : ∃ a0 : Γ(L, ⊤),
      (L.presheaf.Γgerm x).hom a0 ∈ maxPowSmul L x 1 ∧
      y ∉ KLOS.Bertini.zeroLocus L a0 ∧
      a0 = s j - r • s i := by
    subst hr
    exact ⟨_, h1, h2, rfl⟩
  let e := tensorPowModuleOneIso X L
  let a1 : Γ(tensorPowModule X L ((1 : ℕ) : ℤ), ⊤) := e.inv.app ⊤ a0
  have ha1V : (show Stacks.Bertini.globalSections k f (tensorPowModule X L ((1 : ℕ) : ℤ)) from a1) ∈
      KLOS.Ji.Veronese f s 1 := by
    have e1 : a1 = e.inv.app ⊤ (s j) - r • e.inv.app ⊤ (s i) := by
      simp only [a1, ha0]
      rw [← Scheme.Modules.Hom.app_smul, ← map_sub]
    have e2 : (show Stacks.Bertini.globalSections k f (tensorPowModule X L ((1 : ℕ) : ℤ)) from a1) =
      (show Stacks.Bertini.globalSections k f (tensorPowModule X L ((1 : ℕ) : ℤ)) from e.inv.app ⊤ (s j))
        - c • (show Stacks.Bertini.globalSections k f (tensorPowModule X L ((1 : ℕ) : ℤ)) from e.inv.app ⊤ (s i)) := by
      subst hr; exact e1
    rw [e2]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, KLOS.Ji.IsMonomial.base j, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, KLOS.Ji.IsMonomial.base i, rfl⟩))
  have ha1g : tgerm L 1 x a1 ∈ maxPowSmul (tensorPowModule X L ((1 : ℕ) : ℤ)) x 1 := by
    rw [maxPowSmul_one_eq]
    have h := Stacks.ModuleStalk.mapFun_Γgerm e.hom x a1
    have h' : e.hom.app ⊤ a1 = a0 := by
      have : e.inv.app ⊤ ≫ e.hom.app ⊤ = 𝟙 _ := by
        rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id]; rfl
      simp only [a1]
      rw [← ConcreteCategory.comp_apply, this, ConcreteCategory.id_apply]
    have key : Stacks.ModuleStalk.mapFun e.hom x (tgerm L 1 x a1) =
        (L.presheaf.Γgerm x).hom a0 := h.trans (by rw [h'])
    refine (Stacks.ModuleStalk.mem_maximalSmul_mapFun_iff e x _).1 ?_
    rw [key, ← maxPowSmul_one_eq]
    exact h1'
  have ha1nv : y ∈ nonvanishingLocus (tensorPowModule X L ((1 : ℕ) : ℤ)) a1 := by
    have h3 : y ∈ nonvanishingLocus L a0 := by
      rw [zeroLocus_eq_compl, Set.mem_compl_iff, not_not] at h2'
      exact h2'
    have := AlgebraicGeometry.Cube.nonvanishingLocus_hom_app_top_of_iso e.symm a0
    rw [Set.ext_iff] at this
    exact (this y).2 h3
  obtain ⟨e', rfl⟩ : ∃ e', d = e' + 1 + 1 := ⟨d - 2, by omega⟩
  rcases e' with _ | e'
  · -- `d = 2`: `w = a²`
    have hw := mulSec_mem_veronese L s 0 _ ha1V _ ha1V
    refine ⟨_, ⟨hV hw, ?_⟩, ?_⟩
    · show tgerm L (0 + 1 + 1) x _ ∈ maxPowSmul (tensorPowModule X L ((0 + 1 + 1 : ℕ) : ℤ)) x 2
      rw [mulSec_eq_secMul]
      exact tgerm_secMul_mem L x (0 + 1) 1 1 1 _ _ ha1g ha1g
    · rw [zeroLocus_eq_compl]
      exact fun hc => hc (nonvanishing_mulSec L (0 + 1) 1 _ _ ha1nv ha1nv)
  · -- `d ≥ 3`: `w = (m a) a` with `m` a monomial of degree `d - 2` not vanishing at `y`
    obtain ⟨i', hi'⟩ := exists_mem_nvCover_of_generatesStalks s hs y
    obtain ⟨m, hm, hym⟩ := KLOS.Ji.exists_monomial_nonvanishing s i' y hi' (e' + 1) (by omega)
    have hmV : (show Stacks.Bertini.globalSections k f (tensorPowModule X L ((e' + 1 : ℕ) : ℤ)) from m) ∈
        KLOS.Ji.Veronese f s (e' + 1) := Submodule.subset_span ⟨m, hm, rfl⟩
    have hp := mulSec_mem_veronese L s e' _ hmV _ ha1V
    have hw := mulSec_mem_veronese L s (e' + 1) _ hp _ ha1V
    refine ⟨_, ⟨hV hw, ?_⟩, ?_⟩
    · show tgerm L (e' + 1 + 1 + 1) x _ ∈
        maxPowSmul (tensorPowModule X L ((e' + 1 + 1 + 1 : ℕ) : ℤ)) x 2
      rw [mulSec_eq_secMul]
      refine tgerm_secMul_mem L x (e' + 1 + 1) 1 1 1 _ _ ?_ ha1g
      rw [mulSec_eq_secMul]
      have := tgerm_secMul_mem L x (e' + 1) 1 0 1 m a1 (by rw [maxPowSmul_zero]; trivial) ha1g
      exact this
    · rw [zeroLocus_eq_compl]
      exact fun hc => hc (nonvanishing_mulSec L (e' + 1 + 1) 1 _ _
        (nonvanishing_mulSec L (e' + 1) 1 _ _ hym ha1nv) ha1nv)

end KLOS.Ji.Tan

end
