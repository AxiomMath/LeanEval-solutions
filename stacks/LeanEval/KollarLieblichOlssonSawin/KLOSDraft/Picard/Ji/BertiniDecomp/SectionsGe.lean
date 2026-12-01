module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Setup
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.OverField
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.OverBase
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingSystemFiniteness

set_option maxSynthPendingDepth 3

/-!
# `h⁰(L₀) ≥ n + 1` for a very ample `L₀` on an `n`-dimensional projective variety
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow Stacks.Ample KLOS.Bertini

universe u

namespace KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- The space of global sections of an invertible module on a proper `k`-scheme is finite
dimensional. -/
theorem finite_linSys_top [IsProper f] (L₀ : X.Modules) [IsInvertibleModule X L₀] :
    Module.Finite k (⊤ : KLOS.Bertini.LinSys f L₀) := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L₀ :=
    (inferInstance : IsInvertibleModule X L₀)
  haveI : L₀.IsCoherent := inferInstance
  haveI := Stacks.Bertini.finiteDimensional_globalSections k f L₀
  exact Module.Finite.of_injective (Submodule.subtype (⊤ : KLOS.Bertini.LinSys f L₀))
    (Submodule.injective_subtype _)

/-- A closed immersion of `X` into `ℙʳ_k` forces `dim X ≤ r`. -/
theorem dim_le_of_closedImmersion {r : ℕ}
    (g : X ⟶ projectiveSpaceOver r (Spec (.of k))) [IsClosedImmersion g] {n : ℕ}
    (hdim : topologicalKrullDim X = (n : WithBot ℕ∞)) : n ≤ r := by
  have h1 : topologicalKrullDim (Set.range g.base) = topologicalKrullDim X :=
    (g.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq _).symm
  have h2 : topologicalKrullDim (Set.range g.base) ≤
      topologicalKrullDim (projectiveSpaceOver r (Spec (.of k))) :=
    Topology.IsEmbedding.subtypeVal.isInducing.topologicalKrullDim_le
  have h3 : topologicalKrullDim (projectiveSpaceOver r (Spec (.of k))) = (r : WithBot ℕ∞) :=
    topologicalKrullDim_projectiveSpaceOverRing k r
  rw [h1, hdim, h3] at h2
  exact_mod_cast h2

section Generates

open Stacks.ProjectiveFromSections

/-- If a generating family `t` lies in the `Γ(X, 𝒪)`-span of a family `u`, then `u` generates. -/
theorem generatesStalks_of_eq_sum {Z : Scheme.{u}} {M : Z.Modules} {ι ι' : Type*} [Fintype ι']
    {t : ι → Γ(M, ⊤)} {u : ι' → Γ(M, ⊤)} (c : ι → ι' → Γ(Z, ⊤))
    (hc : ∀ i, t i = ∑ j, c i j • u j) (ht : GeneratesStalks t) : GeneratesStalks u := by
  intro x w
  obtain ⟨T, r, hw⟩ := ht x w
  refine ⟨Finset.univ, fun j => ∑ i ∈ T, r i * Z.presheaf.germ ⊤ x trivial (c i j), ?_⟩
  have hg : ∀ i, (M.presheaf.Γgerm x).hom (t i) =
      ∑ j, Z.presheaf.germ ⊤ x trivial (c i j) • (M.presheaf.Γgerm x).hom (u j) := by
    intro i
    rw [hc i, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Scheme.Modules.germ_smul (L := M) (U := ⊤) (y := x) (hy := trivial) (r := c i j) (t := u j)
  rw [hw]
  simp only [hg, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

end Generates

section Comp

open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceModuli Stacks.AmpleProjectiveImmersion
  AlgebraicGeometry.SectionsEqualizer

/-- The ring map `k → Γ(Y, 𝒪_Y)` of a scheme over `Spec k`. -/
def baseHom {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) : k →+* Γ(Y, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom

theorem appTop_baseHom {Y Y' : Scheme.{u}} (h : Y' ⟶ Y) (g : Y ⟶ Spec (.of k)) (a : k) :
    h.appTop (baseHom g a) = baseHom (h ≫ g) a := by
  simp only [baseHom, Scheme.Hom.comp_appTop, Category.assoc]
  rfl

/-- **Linear change of sections.**  If `s = A b` for a matrix `A` over `k`, then `φ_s` factors as
`φ_b` followed by the linear map `ℙʳ → ℙᴺ` given by `A`. -/
theorem toProjectiveSpaceOver_eq_comp {r N : ℕ} {L : X.Modules} [IsInvertibleModule X L]
    (b : Fin (r + 1) → Γ(L, ⊤)) (hb : GeneratesStalks b) (s : Fin (N + 1) → Γ(L, ⊤))
    (hs : GeneratesStalks s) (A : Fin (N + 1) → Fin (r + 1) → k)
    (hsA : ∀ i, s i = ∑ j, baseHom f (A i j) • b j)
    (hAT : GeneratesStalks (fun i => ∑ j, baseHom (Stacks.Tag01VT.projectiveSpaceHom r
      (Spec (.of k))) (A i j) • projectiveSpaceCoordSection r (Spec (.of k)) j)) :
    toProjectiveSpaceOver s hs f = toProjectiveSpaceOver b hb f ≫
      toProjectiveSpaceOver _ hAT (Stacks.Tag01VT.projectiveSpaceHom r (Spec (.of k))) := by
  set pf := Stacks.Tag01VT.projectiveSpaceHom r (Spec (.of k)) with hpf
  set φ := toProjectiveSpaceOver b hb f with hφ
  set ι := toProjectiveSpaceOver _ hAT pf with hι
  obtain ⟨αb, hαb⟩ := exists_iso_pullback_toProjectiveSpaceOver b hb f
  obtain ⟨β, hβ⟩ := exists_iso_pullback_toProjectiveSpaceOver _ hAT pf
  have hφf : φ ≫ pf = f := toProjectiveSpaceOver_fst b hb f
  symm
  rw [eq_toProjectiveSpaceOver_iff]
  refine ⟨?_, ?_⟩
  · calc (φ ≫ ι) ≫ _ = φ ≫ pf := by
          rw [Category.assoc]
          exact congrArg (φ ≫ ·) (toProjectiveSpaceOver_fst _ hAT pf)
      _ = f := hφf
  · refine ⟨((Scheme.Modules.pullbackComp φ ι).app (projectiveSpaceTwistingSheaf N (Spec (.of k)))).symm
      ≪≫ (Scheme.Modules.pullback φ).mapIso β ≪≫ αb, fun i => ?_⟩
    have h1 : ((Scheme.Modules.pullbackComp φ ι).app
        (projectiveSpaceTwistingSheaf N (Spec (.of k)))).symm.hom.app ⊤
        (pullbackGlobalSections (φ ≫ ι) (projectiveSpaceTwistingSheaf N (Spec (.of k)))
          (projectiveSpaceCoordSection N (Spec (.of k)) i)) =
        pullbackGlobalSections φ ((Scheme.Modules.pullback ι).obj
          (projectiveSpaceTwistingSheaf N (Spec (.of k))))
          (pullbackGlobalSections ι (projectiveSpaceTwistingSheaf N (Spec (.of k)))
            (projectiveSpaceCoordSection N (Spec (.of k)) i)) := by
      rw [← pullbackGlobalSections_comp]
      exact moduleIso_hom_inv_app
        ((Scheme.Modules.pullbackComp φ ι).app
          (projectiveSpaceTwistingSheaf N (Spec (.of k)))).symm _
    have h2 : (Scheme.Modules.Hom.app ((Scheme.Modules.pullback φ).map β.hom) ⊤)
        (pullbackGlobalSections φ ((Scheme.Modules.pullback ι).obj
          (projectiveSpaceTwistingSheaf N (Spec (.of k))))
          (pullbackGlobalSections ι (projectiveSpaceTwistingSheaf N (Spec (.of k)))
            (projectiveSpaceCoordSection N (Spec (.of k)) i))) =
        pullbackGlobalSections φ (projectiveSpaceTwistingSheaf r (Spec (.of k)))
          (∑ j, baseHom pf (A i j) • projectiveSpaceCoordSection r (Spec (.of k)) j) := by
      have hnat := CategoryTheory.ConcreteCategory.congr_hom
        (Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality_app
          φ β.hom) (pullbackGlobalSections ι (projectiveSpaceTwistingSheaf N (Spec (.of k)))
            (projectiveSpaceCoordSection N (Spec (.of k)) i))
      rw [CategoryTheory.ConcreteCategory.comp_apply,
        CategoryTheory.ConcreteCategory.comp_apply, hβ i] at hnat
      exact hnat
    have h3 : pullbackGlobalSections φ (projectiveSpaceTwistingSheaf r (Spec (.of k)))
          (∑ j, baseHom pf (A i j) • projectiveSpaceCoordSection r (Spec (.of k)) j) =
        ∑ j, baseHom f (A i j) • pullbackGlobalSections φ
          (projectiveSpaceTwistingSheaf r (Spec (.of k)))
          (projectiveSpaceCoordSection r (Spec (.of k)) j) := by
      simp only [map_sum, pullbackGlobalSections_smul, appTop_baseHom, hφf]
    refine Eq.trans (b := αb.hom.app ⊤ (Scheme.Modules.Hom.app
      ((Scheme.Modules.pullback φ).map β.hom) ⊤ (((Scheme.Modules.pullbackComp φ ι).app
          (projectiveSpaceTwistingSheaf N (Spec (.of k)))).symm.hom.app ⊤
        (pullbackGlobalSections (φ ≫ ι) (projectiveSpaceTwistingSheaf N (Spec (.of k)))
          (projectiveSpaceCoordSection N (Spec (.of k)) i))))) rfl ?_
    rw [h1, h2, h3, hsA i]
    simp only [map_sum, Scheme.Modules.Hom.app_smul]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (hαb j)

end Comp


open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceModuli in
/-- **Reduction to linearly independent sections.**  If `L₀` is very ample, then it is the
pullback of `𝒪(1)` along a closed immersion `X ↪ ℙʳ_k` by `r + 1` sections which are
(automatically) linearly independent, so `r + 1 ≤ h⁰(L₀)`.

Proof sketch: given `s₀,…,s_N` with `φ_s` a closed immersion, let `b₀,…,b_r` be a basis of
`W = span (sᵢ) ⊆ Γ(L₀)` and `sᵢ = Σⱼ Aᵢⱼ bⱼ`.  The `bⱼ` generate (as the `sᵢ` do).  `A` is
injective, so the sections `Σⱼ Aᵢⱼ Tⱼ` of `𝒪(1)` on `ℙʳ` generate and define a linear embedding
`ι : ℙʳ → ℙᴺ`.  By the characterisation `eq_toProjectiveSpaceOver_iff` of Tag 01ND,
`φ_s = φ_b ≫ ι`; since `ι` is separated (a morphism of separated `k`-schemes) and `φ_s` is a
closed immersion, so is `φ_b` (`IsClosedImmersion.of_comp`).

`X` must be nonempty (for `X = ∅` the space of sections is `0`). -/
theorem exists_basis_closedImmersion_of_sections [IsProper f] [Nonempty X] (L₀ : X.Modules)
    [IsInvertibleModule X L₀] {N : ℕ} (s : Fin (N + 1) → Γ(L₀, ⊤))
    (hs : Stacks.ProjectiveFromSections.GeneratesStalks s)
    (hci : IsClosedImmersion (Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs f)) :
    ∃ (r : ℕ), r + 1 = Module.finrank k (Submodule.span k (Set.range fun j =>
        (show Stacks.Bertini.globalSections k f L₀ from s j))) ∧
      ∃ (b : Fin (r + 1) → Γ(L₀, ⊤))
        (hb : Stacks.ProjectiveFromSections.GeneratesStalks b),
        IsClosedImmersion (Stacks.ProjectiveFromSections.toProjectiveSpaceOver b hb f) := by
  classical
  haveI := finite_linSys_top (f := f) L₀
  let G := Stacks.Bertini.globalSections k f L₀
  haveI : Module.Finite k G := Module.Finite.equiv (Submodule.topEquiv (R := k) (M := G))
  let sG : Fin (N + 1) → G := fun i => s i
  let W : Submodule k G := Submodule.span k (Set.range sG)
  have hW : W ≠ ⊥ := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨i, hi⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks s hs x
    have hne : s i ≠ 0 := fun h0 =>
      Stacks.Ample.Γgerm_ne_zero_of_mem_nonvanishingLocus (M := L₀) hi (by rw [h0, map_zero])
    intro hbot
    have : sG i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    rw [hbot, Submodule.mem_bot] at this
    exact hne this
  obtain ⟨r, hr⟩ : ∃ r, Module.finrank k W = r + 1 :=
    ⟨Module.finrank k W - 1, by
      have := (Submodule.one_le_finrank_iff (R := k) (S := W)).mpr hW
      omega⟩
  let bW : Module.Basis (Fin (r + 1)) k W := Module.finBasisOfFinrankEq k W hr
  let b : Fin (r + 1) → Γ(L₀, ⊤) := fun j => ((bW j : W) : G)
  let wS : Fin (N + 1) → W := fun i => ⟨sG i, Submodule.subset_span ⟨i, rfl⟩⟩
  let A : Fin (N + 1) → Fin (r + 1) → k := fun i j => bW.repr (wS i) j
  have hwS : ∀ i, wS i = ∑ j, A i j • bW j := fun i => (bW.sum_repr (wS i)).symm
  have hsA : ∀ i, s i = ∑ j, baseHom f (A i j) • b j := by
    intro i
    have h := congrArg (fun w : W => (w : G)) (hwS i)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    exact h
  have hbs : ∀ j, ∃ B : Fin (N + 1) → k, bW j = ∑ i, B i • wS i := by
    intro j
    obtain ⟨B, hB⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (bW j).2
    exact ⟨B, Subtype.ext (by simpa using hB.symm)⟩
  choose B hB using hbs
  have hBA : ∀ j l, ∑ i, B j i * A i l = if j = l then 1 else 0 := by
    intro j l
    have h : bW j = ∑ l, (∑ i, B j i * A i l) • bW l := by
      conv_lhs => rw [hB j]
      simp only [hwS, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    have h2 := congrArg (fun w => bW.repr w l) h
    simp only [Module.Basis.repr_self, Module.Basis.repr_sum_self] at h2
    simp [Finsupp.single_apply, eq_comm] at h2
    exact h2.symm
  have hb : GeneratesStalks b :=
    generatesStalks_of_eq_sum (fun i j => baseHom f (A i j)) hsA hs
  set pf := Stacks.Tag01VT.projectiveSpaceHom r (Spec (.of k)) with hpf
  have hAT : GeneratesStalks (fun i => ∑ l, baseHom pf (A i l) •
      projectiveSpaceCoordSection r (Spec (.of k)) l) := by
    refine generatesStalks_of_eq_sum (fun j i => baseHom pf (B j i)) (fun j => ?_)
      (universalTupleOver r (Spec (.of k))).generates
    show projectiveSpaceCoordSection r (Spec (.of k)) j = _
    simp only [Finset.smul_sum, smul_smul, ← map_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← map_sum, hBA]
    simp [ite_smul]
  have heq := toProjectiveSpaceOver_eq_comp (f := f) b hb s hs A hsA hAT
  refine ⟨r, hr.symm, b, hb, ?_⟩
  · haveI : IsClosedImmersion (toProjectiveSpaceOver s hs f) := hci
    rw [heq] at this
    haveI : IsSeparated (toProjectiveSpaceOver _ hAT pf) := by
      haveI : IsSeparated (toProjectiveSpaceOver _ hAT pf ≫ Stacks.Tag01VT.projectiveSpaceHom N
          (Spec (.of k))) := by
        rw [toProjectiveSpaceOver_fst]
        haveI := projectiveSpaceOver_isProper r (Spec (.of k))
        infer_instance
      exact IsSeparated.of_comp _ (Stacks.Tag01VT.projectiveSpaceHom N (Spec (.of k)))
    exact IsClosedImmersion.of_comp _ (toProjectiveSpaceOver _ hAT pf)

/-- **Reduction to linearly independent sections.**  See
`exists_basis_closedImmersion_of_sections`. -/
theorem exists_basis_closedImmersion [IsProper f] [Nonempty X] (L₀ : X.Modules)
    [IsInvertibleModule X L₀] (hv : IsVeryAmpleModule f L₀) :
    ∃ (r : ℕ), r + 1 ≤ Module.finrank k (⊤ : KLOS.Bertini.LinSys f L₀) ∧
      ∃ (b : Fin (r + 1) → Γ(L₀, ⊤))
        (hb : Stacks.ProjectiveFromSections.GeneratesStalks b),
        IsClosedImmersion (Stacks.ProjectiveFromSections.toProjectiveSpaceOver b hb f) := by
  obtain ⟨N, s, hs, hci⟩ := hv
  obtain ⟨r, hr, b, hb, hbci⟩ := exists_basis_closedImmersion_of_sections (f := f) L₀ s hs hci
  haveI := finite_linSys_top (f := f) L₀
  refine ⟨r, ?_, b, hb, hbci⟩
  rw [hr]
  exact Submodule.finrank_mono (le_top : Submodule.span k (Set.range fun j =>
        (show Stacks.Bertini.globalSections k f L₀ from s j)) ≤ ⊤)

/-- A very ample line bundle on an `n`-dimensional projective variety has at least `n + 1`
independent global sections. -/
theorem finrank_top_linSys_ge [IsProper f] (L₀ : X.Modules) [IsInvertibleModule X L₀]
    (hv : IsVeryAmpleModule f L₀) {n : ℕ} (hdim : topologicalKrullDim X = (n : WithBot ℕ∞)) :
    n + 1 ≤ Module.finrank k (⊤ : KLOS.Bertini.LinSys f L₀) := by
  haveI : Nonempty X := by
    obtain ⟨Z⟩ := krullDim_ne_bot_iff.mp (show topologicalKrullDim X ≠ ⊥ by
      rw [hdim]; exact WithBot.coe_ne_bot)
    obtain ⟨x, -⟩ := Z.2.nonempty
    exact ⟨x⟩
  obtain ⟨r, hr, b, hb, hci⟩ := exists_basis_closedImmersion (f := f) L₀ hv
  have := dim_le_of_closedImmersion (Stacks.ProjectiveFromSections.toProjectiveSpaceOver b hb f)
    hdim
  omega

end KLOS.Ji

end
