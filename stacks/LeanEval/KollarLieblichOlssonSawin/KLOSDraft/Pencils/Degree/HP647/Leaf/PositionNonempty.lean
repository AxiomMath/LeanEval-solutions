module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Pairs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PositionTop
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ClosedPtsVanish
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.GoodPairsFamily
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import StacksFrontier.AlgebraicGeometry.Chow.PointClosureStalkDimension
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SpecialFibreDimension
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Ratio

set_option maxSynthPendingDepth 3

/-!
# Nonemptiness for `gen_position_dim`: a good pair exists
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {κ : Type u} [Field κ]
  [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

/-- A very ample model has no base points: every point is off some section. -/
theorem _root_.KLOS.VeryAmpleModel.exists_notMem_vanishAt (Mo : VeryAmpleModel S E) (x : X) :
    ∃ f : L κ E, f ∉ Mo.toSheafModel.vanishAt x := by
  obtain ⟨i, hi⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks _ Mo.generates x
  refine ⟨Mo.b i, ?_⟩
  rw [Mo.toSheafModel.mem_vanishAt_iff, not_not]
  rwa [Stacks.NonvanishingOpen.mem_nonvanishingOpen] at hi

theorem _root_.KLOS.VeryAmpleModel.exists_forall_notMem_vanishAt [Infinite κ] (Mo : VeryAmpleModel S E)
    (T : Finset X) : ∃ f : L κ E, ∀ x ∈ T, f ∉ Mo.toSheafModel.vanishAt x := by
  have hne : ⋃ p ∈ T.image (fun x => Mo.toSheafModel.vanishAt x), (p : Set (L κ E)) ≠ Set.univ := by
    refine Subspace.biUnion_ne_univ_of_top_notMem ?_
    intro htop
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 htop
    obtain ⟨f, hf⟩ := Mo.exists_notMem_vanishAt x
    exact hf (by rw [hx]; trivial)
  obtain ⟨f, hf⟩ := Set.ne_univ_iff_exists_notMem _ |>.1 hne
  refine ⟨f, fun x hx hfx => hf ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨_, Finset.mem_image_of_mem _ hx, hfx⟩

theorem exists_finite_generic {C : Set X} (hC : IsClosed C) [TopologicalSpace.NoetherianSpace X] :
    ∃ G : Finset X, (∀ w ∈ G, w ∈ C) ∧ ∀ b ∈ C, ∃ w ∈ G, b ∈ closure ({w} : Set X) := by
  obtain ⟨T, hTfin, hTcl, hTirr, hCT⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hC
  have hgen : ∀ t ∈ T, ∃ w : X, IsGenericPoint w t := fun t ht =>
    QuasiSober.sober (hTirr t ht) (hTcl t ht)
  choose! g hg using hgen
  refine ⟨hTfin.toFinset.image g, fun w hw => ?_, fun b hb => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw
    have ht' := hTfin.mem_toFinset.1 ht
    rw [hCT]
    exact ⟨t, ht', (hg t ht').mem⟩
  · rw [hCT] at hb
    obtain ⟨t, ht, hbt⟩ := hb
    refine ⟨g t, Finset.mem_image_of_mem _ (hTfin.mem_toFinset.2 ht), ?_⟩
    rw [(hg t ht).def]
    exact hbt

theorem height_ne_top {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} (hX : NPVar X k f) (x : X) :
    height x ≠ ⊤ := by
  letI := functionFieldAlgebra f
  haveI : IsProper f := hX.isProper
  have hdz := Stacks.Chow.topologicalKrullDim_closure_singleton_eq k f x
  rw [topologicalKrullDim_closure_singleton_eq_height] at hdz
  have hz' : height x = ((Stacks.Chow.relativeDimension
      (Stacks.Chow.fieldChowSituation k).dimensionFunction f x).toNat : ℕ∞) :=
    WithBot.coe_injective hdz
  rw [hz']
  exact ENat.coe_ne_top _

/-- Two strict specializations drop the height by at least two. -/
theorem height_add_two_le_of_specializes {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    (hX : NPVar X k f) {z w b : X} (h1 : z ⤳ w) (h2 : w ⤳ b) (hzw : z ≠ w) (hwb : w ≠ b) :
    height b + 2 ≤ height z := by
  have hbw : b < w := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr h2)
    (fun h => hwb ((h2.antisymm (Scheme.le_iff_specializes.mp h)).eq))
  have hwz : w < z := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr h1)
    (fun h => hzw ((h1.antisymm (Scheme.le_iff_specializes.mp h)).eq))
  have a1 := Order.height_strictMono hbw (lt_top_iff_ne_top.2 (height_ne_top hX b))
  have a2 := Order.height_strictMono hwz (lt_top_iff_ne_top.2 (height_ne_top hX w))
  have : height b + 1 < height z := by
    calc height b + 1 ≤ height w := Order.add_one_le_of_lt a1
      _ < height z := a2
  have := Order.add_one_le_of_lt this
  rwa [add_assoc, one_add_one_eq_two] at this

/-- **Nonemptiness**: there is a pair of nonzero sections `(s,t)` of a very ample `𝒪(E)` such that
every point of `closure z ∩ Z(s) ∩ Z(t)` has height at least two below that of `z`. -/
theorem exists_good_pair {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} (hX : NPVar X k f)
    (E : Div X) (z : X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E),
    ∃ s t : L k E, s ≠ 0 ∧ t ≠ 0 ∧
      ∀ b ∈ closure ({z} : Set X) ∩ pairBase E (s : X.functionField) (t : X.functionField),
        height b + 2 ≤ height z := by
  letI := functionFieldAlgebra f
  intro S Mo
  haveI := hX.charZero
  haveI : Infinite k := CharZero.infinite k
  haveI : TopologicalSpace.NoetherianSpace X := by
    have := isNoetherian_of_isProjectiveHom S.isProjective
    infer_instance
  have hvan0 : ∀ x : X, (0 : L k E) ∈ Mo.toSheafModel.vanishAt x := fun x => Submodule.zero_mem _
  -- step 1: a section `s` not vanishing at `z`
  obtain ⟨s, hs⟩ := Mo.exists_forall_notMem_vanishAt ({z} : Finset X)
  have hsz : s ∉ Mo.toSheafModel.vanishAt z := hs z (Finset.mem_singleton_self z)
  have hs0 : s ≠ 0 := fun h => hsz (h ▸ hvan0 z)
  have hsupp : ∀ x, x ∈ (divisorOf (s : X.functionField) + E).supp ↔
      s ∈ Mo.toSheafModel.vanishAt x := fun x =>
    (Mo.toSheafModel.mem_vanishAt_iff_mem_supp x hs0).symm
  have hclosed : IsClosed ((divisorOf (s : X.functionField) + E).supp : Set X) := by
    rw [← Mo.toSheafModel.support_eq _ hs0]
    exact TopologicalSpace.Closeds.isClosed (zeroScheme X Mo.toSheafModel.M (Mo.toSheafModel.e _)).support
  -- step 2: generic points of `closure z ∩ Z(s)`
  obtain ⟨G, hGC, hGcov⟩ := exists_finite_generic
    (isClosed_closure.inter hclosed : IsClosed (closure ({z} : Set X) ∩ (divisorOf (s : X.functionField) + E).supp))
  -- step 3: a section `t` not vanishing at any of them
  obtain ⟨t, ht⟩ := Mo.exists_forall_notMem_vanishAt (insert z G)
  have ht0 : t ≠ 0 := fun h => ht z (Finset.mem_insert_self _ _) (h ▸ hvan0 z)
  refine ⟨s, t, hs0, ht0, fun b ⟨hbz, hbs, hbt⟩ => ?_⟩
  obtain ⟨w, hwG, hbw⟩ := hGcov b ⟨hbz, hbs⟩
  obtain ⟨hwz, hws⟩ := hGC w hwG
  have hwt : t ∉ Mo.toSheafModel.vanishAt w := ht w (Finset.mem_insert_of_mem hwG)
  have hbt' : t ∈ Mo.toSheafModel.vanishAt b := (Mo.toSheafModel.mem_vanishAt_iff_mem_supp b ht0).2 hbt
  refine height_add_two_le_of_specializes hX (specializes_iff_mem_closure.2 hwz)
    (specializes_iff_mem_closure.2 hbw) ?_ ?_
  · intro hzw
    exact hsz ((hsupp z).1 (hzw ▸ hws))
  · intro hwb
    exact hwt (hwb ▸ hbt')

end KLOS.HP647.Leaf

end
