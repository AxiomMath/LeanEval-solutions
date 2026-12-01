module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceSmoothSing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceSmoothBertini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceSmoothOffPoly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilCiXKerNormal

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf B2(3): at base points, general `τ` gives smooth members for all but finitely many `u`

Let `S` be a good normal projective surface, `L = A^{m₁}|_S`, `m₁ ≫ 0` (so `L` is very ample, in
particular generates the `1`-jets `L → L ⊗ 𝒪/𝔪_p²` at every point `p`, uniformly on general
surfaces).  Fix `σ`.  The pairs `(p, [τ])` with `p ∈ Z(σ)` (a curve if `σ ≠ 0`, the surface if
`σ = 0`) and `τ ∈ 𝔪_p² L_p` form a family of dimension `≤ dim Z(σ) + (N − 1) − 3 < N − 1`, so a
general `τ` has, at every base point `p`, a local equation outside `𝔪_p²` (and `p` is regular, by
the first leaf).  For such `τ` and every base point `p ∈ Z(σ) ∩ Z(τ)`, the germ of `σ + uτ` lies
in `𝔪_p ∖ 𝔪_p²` except for at most one value of `u`; and for a regular local ring of dimension `2`
(resp. of dimension `1` at a non-closed base point), `O/(s)` with `s ∈ 𝔪 ∖ 𝔪²` is regular, hence
the member is smooth over `K` (characteristic `0`) at `p`.  A base point which is not closed only
occurs when `σ = 0` and then the only exceptional member is `u = 0`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

/-- The members are smooth at all base points, for all but finitely many `u`. -/
def BaseSmoothP {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] {K : Type u} [Field K]
    (gS : S ⟶ Spec (.of K)) (L : S.Modules)
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] (σ τ : Γ(L, ⊤)) : Prop :=
  ∃ F : Set K, F.Finite ∧ ∀ u ∉ F, ∀ z : pencilMember L σ τ u gS,
    IsBasePt gS L σ τ u z → SmAt gS L σ τ u z

section PerSurface

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]
  {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X) [IsClosedImmersion ι]
  (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]

/-- Per-surface wiring of leaf B2(3).  For general `τ` (Bertini smoothness of the complete system
`|L|` applied to `σ + uτ`, which is general in `u` and `τ`), all but finitely many members are
smooth at all points over regular points; the base points are regular by `NoSingP`. -/
theorem genQ_baseSmooth (hX : NPVar X k f) (hZ : NPVar Zs k (ι ≫ f))
    (hdim : topologicalKrullDim Zs = 2) (m₁ : ℕ) (hgg : KLOS.Ji.CIA.GG A m₁) :
    GenQ f ι A m₁ (fun σ τ => BaseSmoothP (ι ≫ f) (resMod ι A m₁) σ τ) := by
  classical
  haveI := hX.charZero
  haveI : Infinite k := CharZero.infinite k
  haveI := hZ.isProper
  haveI := finiteDimensional_Γ_res' ι A hX m₁
  haveI : PerfectField k := PerfectField.ofCharZero
  haveI : LocallyOfFiniteType (ι ≫ f) := inferInstance
  haveI : Stacks.Ample.IsInvertibleModule Zs (resMod ι A m₁) := inferInstance
  have hbpf := bpf_res_of_gg ι A m₁ hgg
  intro σ
  obtain ⟨G₁, hG₁, hnosing⟩ := genQ_noSing ι A hX hZ hdim m₁ hgg σ
  let M := resMod ι A m₁
  let V : KLOS.Bertini.LinSys (ι ≫ f) M := ⊤
  have hbf : ∀ x : Zs, x ∉ ((⊤ : Zs.IdealSheafData).support : Set Zs) →
      ∃ s ∈ V, x ∉ KLOS.Bertini.zeroLocus M s := by
    intro x _
    obtain ⟨s, hs⟩ := hbpf x
    refine ⟨s, trivial, ?_⟩
    rw [KLOS.Lsim.Avoid.zeroLocus_eq_zeroSetOf']
    exact hs
  obtain ⟨F0, hF0, hF⟩ := KLOS.Bertini.S16.smooth_general_off (ι ≫ f) (⊤ : Zs.IdealSheafData) ⊥ V hbf
  let σ' : V := ⟨(σ : Stacks.Bertini.globalSections k (ι ≫ f) M), trivial⟩
  obtain ⟨H, hH0, hH⟩ := exists_translate_poly σ' F0 hF0
  let Pb : Γ(M, ⊤) → Prop := fun s =>
    ∀ p : (⊥ ⊔ Stacks.Chow.zeroSchemeOfSection Zs M s).subscheme,
      (⊥ ⊔ Stacks.Chow.zeroSchemeOfSection Zs M s).subschemeι p ∉
          ((⊤ : Zs.IdealSheafData).support : Set Zs) →
        ∀ q : (⊥ : Zs.IdealSheafData).subscheme,
          (⊥ : Zs.IdealSheafData).subschemeι q =
            (⊥ ⊔ Stacks.Chow.zeroSchemeOfSection Zs M s).subschemeι p →
          KLOS.Bertini.SmoothAt ((⊥ : Zs.IdealSheafData).subschemeι ≫ (ι ≫ f)) q →
          KLOS.Bertini.SmoothAt ((⊥ ⊔ Stacks.Chow.zeroSchemeOfSection Zs M s).subschemeι ≫ (ι ≫ f)) p
  have hF' : ∀ v : V, MvPolynomial.eval (KLOS.Bertini.coords v) F0 ≠ 0 →
      Pb (KLOS.Bertini.sec v) := fun v hv => hF v hv
  have hgen : KLOS.Bertini.IsGeneral (k := k) (V := V) (fun v =>
      ∃ R : Set k, R.Finite ∧ ∀ u ∉ R, Pb (pencilSec M σ (KLOS.Bertini.sec v) u (ι ≫ f))) := by
    refine ⟨H, hH0, fun v hv => ?_⟩
    obtain ⟨R, hR, h⟩ := hH v hv
    exact ⟨R, hR, fun u hu => hF' (σ' + u • v) (h u hu)⟩
  have hprod := KLOS.Bertini.IsGeneral.of_linearEquiv (LinearEquiv.funUnique (Fin 1) k V) hgen
  have hG₂ := KerNormal.isGeneric_of_isGeneral (f := ι ≫ f) (fun _ : Fin 1 => M)
    (fun t => ∃ R : Set k, R.Finite ∧ ∀ u ∉ R, Pb (pencilSec M σ (t 0) u (ι ≫ f))) hprod
  refine ⟨_, hG₁.inter hG₂, fun τ' hτ' => ?_⟩
  obtain ⟨R, hR, hRu⟩ := hτ'.2
  have hns := hnosing τ' hτ'.1
  refine ⟨R, hR, fun u hu z hz => ?_⟩
  refine smoothAt_of_general M (⊤ : Zs.IdealSheafData) (pencilSec M σ (τ' 0) u (ι ≫ f))
    (hRu u hu) z (by simp) ?_
  by_contra hnr
  exact hns.1 _ hnr hz.2

end PerSurface

section Leaf

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

/-- **Leaf B2(3).**  Smoothness at the base points for general `τ`, uniformly on general surfaces. -/
theorem surface_base_smooth
(hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (hn3 : 3 ≤ n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : c + 2 = n) (xs : Finset (CodimOne X))
    : SurfUniform (c := c) f A xs
      (fun Zs _ _ ι _ m₁ => GenQ f ι A m₁ (fun σ τ => BaseSmoothP (ι ≫ f) (resMod ι A m₁) σ τ)) := by
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  obtain ⟨M₀, hM₀⟩ := KLOS.Ji.CIA.exists_gg hX A hA
  refine ⟨1, one_pos, 0, fun m' _ => ⟨M₀, Set.univ, ?_, ?_⟩⟩
  · exact isGeneric_univ' f _ (fun j => finiteDimensional_Γ_tpow hX A (m' j))
  · intro s' _ Zs _ _ ι _ hw m₁ hm _
    exact genQ_baseSmooth ι A hX hw.npvar hw.dim2 m₁ (hM₀ m₁ hm)

end Leaf

end KLOS.Lsim.Dense

end
