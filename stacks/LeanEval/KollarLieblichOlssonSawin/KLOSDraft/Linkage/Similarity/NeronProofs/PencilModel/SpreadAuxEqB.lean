module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadProj
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.ZeroLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Geom1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Base

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for `graphToS_eq_B`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

/-- A codimension-one point of a 2-dimensional normal projective variety is not closed. -/
theorem not_isClosed_codimOne {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    (hX : NPVar X k f) (hd : topologicalKrullDim X = 2) (j : CodimOne X) :
    ¬ IsClosed ({j.1} : Set X) := by
  intro h
  have h1 := KLOS.Chow.N2.dim_closure_codimOne hX (d := 1) (by simpa using hd) j
  rw [h.closure_eq] at h1
  have h0 : topologicalKrullDim ({j.1} : Set X) ≤ 0 := by
    haveI : Subsingleton ({j.1} : Set X) := Set.subsingleton_singleton.coe_sort
    haveI : DiscreteTopology ({j.1} : Set X) := Subsingleton.discreteTopology
    exact topologicalKrullDim_zero_of_discreteTopology _
  rw [h1] at h0
  norm_num at h0

/-- The range of the zero scheme of a section is its zero set. -/
theorem range_zeroSchemeOfSection {X : Scheme.{u}} (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (s : Γ(M, ⊤)) :
    Set.range (Stacks.Chow.zeroSchemeOfSection X M s).subschemeι.base = zeroSetOf M s := by
  rw [zeroSetOf, KLOS.Link.Lift.compl_nonvanishingLocus_eq, KLOS.Bertini.zeroLocus,
    Scheme.IdealSheafData.range_subschemeι]

/-- If `b` does not vanish at `z` while `a + f b` and `a + g b` do, then `z ∉ D(f - g)`. -/
theorem notMem_basicOpen_sub_of_zero {X : Scheme.{u}} (M : X.Modules) (a b : Γ(M, ⊤))
    (f g : Γ(X, ⊤)) (z : X) (hb : z ∈ Stacks.Ample.nonvanishingLocus M b)
    (h1 : z ∉ Stacks.Ample.nonvanishingLocus M (a + f • b))
    (h2 : z ∉ Stacks.Ample.nonvanishingLocus M (a + g • b)) :
    z ∉ X.basicOpen (f - g) := by
  intro hz
  have e : (f - g) • b = (a + f • b) + -(a + g • b) := by
    rw [sub_smul]; abel
  have h3 : z ∈ Stacks.Ample.nonvanishingLocus M ((f - g) • b) := by
    rw [Stacks.Ample.nonvanishingLocus_smul]; exact ⟨hz, hb⟩
  rw [e] at h3
  rcases Stacks.Ample.nonvanishingLocus_add_subset M _ _ h3 with h | h
  · exact h1 h
  · rw [Stacks.Ample.nonvanishingLocus_neg] at h; exact h2 h

theorem resSec_add' {W X : Scheme.{u}} (f : W ⟶ X) (N : X.Modules) (s t : Γ(N, ⊤)) :
    resSec f N (s + t) = resSec f N s + resSec f N t :=
  Stacks.RingedSpace.pullbackUnit_add f.toLRSHom.toShHom N (op ⊤) s t

theorem preimage_nv_resSec' {W X : Scheme.{u}} (i : W ⟶ X) (M : X.Modules) (s : Γ(M, ⊤)) :
    i.base ⁻¹' Stacks.Ample.nonvanishingLocus M s =
      Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback i).obj M) (resSec i M s) := by
  have e : pullbackGlobalSections i M s = resSec i M s :=
    Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection i M s
  rw [← e]
  exact Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections i M s

variable {S : Scheme.{u}} {K : Type u} [Field K]
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]

/-- The vanishing of `s₀ + t s₁` and of the pulled back member `s₀ + u s₁` at a point `z` over a
point where `s₁` does not vanish forces `t = u` at `z`. -/
theorem notMem_basicOpen_coord_sub (s₀ s₁ : Γ(L, ⊤)) (gS : S ⟶ Spec (.of K)) (u : K)
    (z : 𝔸(PUnit.{u+1}; S))
    (hz1 : lineToBase S z ∉ zeroSetOf L s₁)
    (hz2 : lineToBase S z ∈ zeroSetOf L (pencilSec L s₀ s₁ u gS))
    (hz3 : z ∈ zeroSetOf ((Scheme.Modules.pullback (lineToBase S)).obj L) (graphSec L s₀ s₁)) :
    z ∉ 𝔸(PUnit.{u+1}; S).basicOpen (AffineSpace.coord S PUnit.unit -
      (lineToBase S).appTop.hom (algebraMapΓ gS u)) := by
  refine notMem_basicOpen_sub_of_zero _ (resSec (lineToBase S) L s₀) (resSec (lineToBase S) L s₁)
    _ _ z ?_ hz3 ?_
  · have := preimage_nv_resSec' (lineToBase S) L s₁
    rw [← this]; simpa [zeroSetOf] using hz1
  · have := preimage_nv_resSec' (lineToBase S) L (pencilSec L s₀ s₁ u gS)
    rw [pencilSec, resSec_add', resSec_smul] at this
    have h2 : lineToBase S z ∉ Stacks.Ample.nonvanishingLocus L (pencilSec L s₀ s₁ u gS) := by
      simpa [zeroSetOf] using hz2
    rw [pencilSec] at h2
    intro h
    rw [← this] at h
    exact h2 h

/-- A section over `Spec E` (`E` a field) which does not vanish at some point is zero. -/
theorem eq_zero_of_evaluation_eq_zero {R : CommRingCat.{u}} (hR : IsField R) (a : Γ(Spec R, ⊤))
    (s : Spec R) (h : (Spec R).Γevaluation s a = 0) : a = 0 := by
  by_contra ha
  have hu : IsUnit a := by
    have e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
    have h0 : e a ≠ 0 := fun h0 => ha (e.injective (by rw [h0, map_zero]))
    obtain ⟨b, hb⟩ := hR.mul_inv_cancel h0
    have h2 : IsUnit (e a) := IsUnit.of_mul_eq_one b hb
    have h3 := h2.map e.symm.toRingHom
    simpa using h3
  have h1 := (Spec R).evaluation_eq_zero_iff_notMem_basicOpen (U := ⊤) s trivial a
  rw [Scheme.basicOpen_of_isUnit _ hu] at h1
  exact (h1.mp h) trivial

theorem exists_ratLine_of_notMem_basicOpen (u : K) (y : Line K)
    (hy : y ∉ (Line K).basicOpen (AffineSpace.coord (Spec (.of K)) PUnit.unit -
      (Line.toSpec K).appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom u))) :
    ∃ x : Spec (.of K), y = (ratLine K u).base x := by
  set c₀ : Γ(Spec (.of K), ⊤) := (Scheme.ΓSpecIso (.of K)).inv.hom u with hc₀
  set F : Γ(Line K, ⊤) := AffineSpace.coord (Spec (.of K)) PUnit.unit -
      (Line.toSpec K).appTop.hom c₀ with hF
  set E := (Line K).residueField y
  set g : Spec E ⟶ Line K := (Line K).fromSpecResidueField y with hg
  obtain ⟨s⟩ : Nonempty (Spec E) := inferInstance
  have hgs : g s = y := Scheme.fromSpecResidueField_apply y s
  have hz : g.appTop.hom F = 0 := by
    apply eq_zero_of_evaluation_eq_zero (Field.toIsField _) _ s
    have h1 := Scheme.Γevaluation_naturality_apply g s F
    have h2 : (Line K).Γevaluation (g s) F = 0 := by
      rw [hgs]
      exact ((Line K).evaluation_eq_zero_iff_notMem_basicOpen (U := ⊤) y trivial F).mpr hy
    rw [h2] at h1
    simpa using h1.symm
  have heq : g = (g ≫ Line.toSpec K) ≫ ratLine K u := by
    apply AffineSpace.hom_ext
    · simp
    · intro i
      cases i
      have h1 : g.appTop.hom (AffineSpace.coord (Spec (.of K)) PUnit.unit) =
          g.appTop.hom ((Line.toSpec K).appTop.hom c₀) := by
        have := hz
        rw [hF, map_sub, sub_eq_zero] at this
        exact this
      rw [h1, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
      have h2 : (ratLine K u).appTop.hom (AffineSpace.coord (Spec (.of K)) PUnit.unit) = c₀ := by
        rw [ratLine_appTop_coord]; simp [algebraMapΓ, hc₀]
      simp [h2]
  refine ⟨(g ≫ Line.toSpec K) s, ?_⟩
  rw [← hgs]
  conv_lhs => rw [heq]
  rfl

/-- If `a + c b` and `b` vanish at `z`, so does `a`. -/
theorem mem_zeroSetOf_of_add_smul {X : Scheme.{u}} (M : X.Modules) (a b : Γ(M, ⊤))
    (c : Γ(X, ⊤)) (z : X) (h : z ∉ Stacks.Ample.nonvanishingLocus M (a + c • b))
    (hb : z ∉ Stacks.Ample.nonvanishingLocus M b) : z ∉ Stacks.Ample.nonvanishingLocus M a := by
  intro ha
  have e : a = (a + c • b) + -(c • b) := by abel
  rw [e] at ha
  rcases Stacks.Ample.nonvanishingLocus_add_subset M _ _ ha with h' | h'
  · exact h h'
  · rw [Stacks.Ample.nonvanishingLocus_neg, Stacks.Ample.nonvanishingLocus_smul] at h'
    exact hb h'.2

theorem map_appTop_coord_sub (gS : S ⟶ Spec (.of K)) (u : K) :
    (AffineSpace.map PUnit.{u+1} gS).appTop.hom (AffineSpace.coord (Spec (.of K)) PUnit.unit -
      (Line.toSpec K).appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom u)) =
    AffineSpace.coord S PUnit.unit - (lineToBase S).appTop.hom (algebraMapΓ gS u) := by
  rw [map_sub, AffineSpace.map_appTop_coord]
  congr 1
  have h : AffineSpace.map PUnit.{u+1} gS ≫ Line.toSpec K = lineToBase S ≫ gS :=
    AffineSpace.map_over (n := PUnit.{u+1}) gS
  have h2 := congrArg (fun f => f.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom u)) h
  simp only [Scheme.Hom.comp_appTop] at h2
  exact h2

end KLOS.Lsim
end
