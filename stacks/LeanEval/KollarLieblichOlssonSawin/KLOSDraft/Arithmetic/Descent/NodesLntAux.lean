module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceBridgeMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.RestrictSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxMain

set_option maxSynthPendingDepth 3

/-!
# Auxiliary statements for `exists_maxPair_restrict` (N1 of `NodesLnt`)

Route: over `A = k̄ ⊗ k[X]_f` take the maximal pair over `A_{f₀}` (`exists_chow_trace'`).  Find
`g ∈ k[X]` with `f₀` a unit in `k̄ ⊗ k[X]_{fg}` (`exists_isUnit_resT`).  Then
`ρ : A_{f₀} → k̄ ⊗ k[X]_{fg}` is a localisation at (the image of) `g`
(`resLoc_injective`, `resLoc_surj`), `J̄' ≅ ρ^* (J̄|_{A_{f₀}})` (`nonempty_baseData_resLoc`), and
maximality passes along such a localisation (`isMaxConstantPair'_resPair`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct KLOS.Neron.Spec

universe u

namespace KLOS.Descent

section Norm

variable {k : Type u} [Field k] {f : k[X]} (g : k[X]) (L : Type u) [Field L] [Algebra k L]

/-- `L ⊗ k[X]_f → L ⊗ k[X]_{fg}` as an `L`-algebra map. -/
def resTAlg : L ⊗[k] Localization.Away f →ₐ[L] L ⊗[k] Localization.Away (f * g) :=
  Algebra.TensorProduct.map (AlgHom.id L L) (resAlg (f := f) g)

/-- **Norm descent.** For `L/k` algebraic and `0 ≠ f₀ ∈ L ⊗_k k[X]_f` there is `0 ≠ g ∈ k[X]` such
that `f₀` becomes a unit in `L ⊗_k k[X]_{fg}`.
Route: the coefficients of `f₀` lie in a finite subextension `L₀ ⊆ L`; `L₀ ⊗ k[X]_f` is a domain,
finite free over `k[X]_f`, so the norm `N(f₀) ∈ k[X]_f` is nonzero and `f₀ ∣ N(f₀)`
(`Algebra.dvd_norm`); write `N(f₀) = g / f^m` with `g ∈ k[X]`, `g ≠ 0`; then `f₀` divides the unit
`g` of `L ⊗ k[X]_{fg}`.  (Size: ~1.5 h.) -/
theorem exists_isUnit_resT [Algebra.IsAlgebraic k L] (f₀ : L ⊗[k] Localization.Away f)
    (h0 : f₀ ≠ 0) :
    ∃ (g : k[X]) (_ : g ≠ 0), IsUnit (resTAlg (f := f) g L f₀) := by
  classical
  by_cases hf : f = 0
  · exfalso
    subst hf
    have hu : IsUnit (algebraMap k[X] (Localization.Away (0 : k[X])) 0) :=
      IsLocalization.map_units (Localization.Away (0 : k[X])) (⟨0, 1, by simp⟩ : Submonoid.powers (0 : k[X]))
    have h10 : (1 : Localization.Away (0 : k[X])) = 0 := by
      rw [map_zero] at hu
      exact (isUnit_zero_iff.mp hu).symm
    apply h0
    have : (1 : L ⊗[k] Localization.Away (0 : k[X])) = 0 := by
      rw [← map_one (Algebra.TensorProduct.includeRight (R := k) (A := L)
        (B := Localization.Away (0 : k[X]))), h10, map_zero]
    rw [← mul_one f₀, this, mul_zero]
  letI : Algebra (Localization.Away f) (L ⊗[k] Localization.Away f) :=
    (Algebra.TensorProduct.includeRight (R := k) (A := L)
      (B := Localization.Away f)).toRingHom.toAlgebra
  haveI : IsDomain (L ⊗[k] Localization.Away f) := isDomain_tensor L hf
  haveI : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  have hint : IsIntegral (Localization.Away f) f₀ := by
    have h3 : (Algebra.TensorProduct.comm k (Localization.Away f) L)
        (Algebra.TensorProduct.comm k L (Localization.Away f) f₀) = f₀ := by
      clear h0
      induction f₀ using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    have h1 : IsIntegral (Localization.Away f)
        (Algebra.TensorProduct.comm k L (Localization.Away f) f₀) :=
      (Algebra.IsIntegral.tensorProduct k (Localization.Away f) L).isIntegral _
    have h2 := h1.map_of_comp_eq (RingHom.id (Localization.Away f))
      (Algebra.TensorProduct.comm k (Localization.Away f) L).toAlgHom.toRingHom (by
        ext a
        simp [Algebra.TensorProduct.algebraMap_apply, RingHom.algebraMap_toAlgebra])
    simpa [h3] using h2
  have hne : (Ideal.span {f₀}).comap (algebraMap (Localization.Away f)
      (L ⊗[k] Localization.Away f)) ≠ ⊥ :=
    Ideal.comap_ne_bot_of_integral_mem h0 (Ideal.mem_span_singleton_self f₀) hint
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (Ideal.mem_comap.mp ha)
  obtain ⟨⟨g, ⟨s, hs⟩⟩, hgs⟩ := IsLocalization.surj (Submonoid.powers f) a
  simp only at hgs
  have hsu : IsUnit (algebraMap k[X] (Localization.Away f) s) :=
    IsLocalization.map_units (Localization.Away f) ⟨s, hs⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgs
    exact ha0 ((mul_eq_zero.mp hgs).resolve_right hsu.ne_zero)
  refine ⟨g, hg0, ?_⟩
  have hfg : IsUnit (algebraMap k[X] (Localization.Away (f * g)) (f * g)) :=
    IsLocalization.map_units (Localization.Away (f * g))
      (⟨f * g, 1, by simp⟩ : Submonoid.powers (f * g))
  rw [map_mul] at hfg
  have hfu := isUnit_of_mul_isUnit_left hfg
  have hgu := isUnit_of_mul_isUnit_right hfg
  obtain ⟨n, rfl⟩ := hs
  have hsu' : IsUnit (algebraMap k[X] (Localization.Away (f * g)) (f ^ n)) := by
    rw [map_pow]; exact hfu.pow n
  -- the image of `a`
  have e1 : resAlg (f := f) g a * algebraMap k[X] (Localization.Away (f * g)) (f ^ n)
      = algebraMap k[X] (Localization.Away (f * g)) g := by
    rw [← resMap_algebraMap (f := f) g, ← resMap_algebraMap (f := f) g]
    rw [← hgs]
    exact (map_mul (resMap (f := f) g) a _).symm
  have hau : IsUnit (resAlg (f := f) g a) := by
    refine isUnit_of_mul_isUnit_left (y := algebraMap k[X] (Localization.Away (f * g)) (f ^ n)) ?_
    rw [e1]; exact hgu
  have hay : resTAlg (f := f) g L (algebraMap (Localization.Away f)
      (L ⊗[k] Localization.Away f) a) = Algebra.TensorProduct.includeRight (resAlg (f := f) g a) := by
    simp [resTAlg, RingHom.algebraMap_toAlgebra]
  have : resTAlg (f := f) g L (algebraMap (Localization.Away f)
      (L ⊗[k] Localization.Away f) a) =
      resTAlg (f := f) g L y * resTAlg (f := f) g L f₀ := by
    rw [← map_mul, hy]
  have hu2 : IsUnit (resTAlg (f := f) g L y * resTAlg (f := f) g L f₀) := by
    rw [← this, hay]
    exact hau.map _
  exact isUnit_of_mul_isUnit_right hu2

end Norm

section Paste
open scoped CategoryTheory.MonObj
variable {X Y Y' Z W : Scheme.{u}} (J : Over X) (a : Y ⟶ X) (l : Y' ⟶ Y)
  (ρs : Z ⟶ Y') (b : W ⟶ X) (c : Z ⟶ W) (h : ρs ≫ l ≫ a = c ≫ b)

/-- the composite `J₂ ⟶ J` -/
def pasteW : pullback (pullback.snd J.hom b) c ⟶ J.left :=
  pullback.fst _ _ ≫ pullback.fst J.hom b

theorem pasteW_cond : pasteW J b c ≫ J.hom = (pullback.snd (pullback.snd J.hom b) c) ≫ c ≫ b := by
  unfold pasteW
  rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
    Category.assoc]

/-- `J₂ ⟶ Jbar` -/
def pasteQ : pullback (pullback.snd J.hom b) c ⟶ pullback J.hom a :=
  pullback.lift (pasteW J b c) (pullback.snd _ c ≫ ρs ≫ l) (by
    rw [pasteW_cond, ← h]; simp)

/-- `J₂ ⟶ Jbar` refined: the morphism from the iterated pullback `J₂ = (J ×_b …) ×_… c` to `Jbar ×_… l`, lifting `pasteQ` and `pullback.snd _ c ≫ ρs`. -/
def pasteP : pullback (pullback.snd J.hom b) c ⟶ pullback (pullback.snd J.hom a) l :=
  pullback.lift (pasteQ J a l ρs b c h) (pullback.snd _ c ≫ ρs) (pullback.lift_snd _ _ _)

theorem pasteQ_fst : pasteQ J a l ρs b c h ≫ pullback.fst J.hom a = pasteW J b c :=
  pullback.lift_fst _ _ _

theorem pasteQ_snd : pasteQ J a l ρs b c h ≫ pullback.snd J.hom a =
    pullback.snd (pullback.snd J.hom b) c ≫ ρs ≫ l :=
  pullback.lift_snd _ _ _

theorem pasteP_fst : pasteP J a l ρs b c h ≫ pullback.fst (pullback.snd J.hom a) l =
    pasteQ J a l ρs b c h :=
  pullback.lift_fst _ _ _

theorem pasteP_snd : pasteP J a l ρs b c h ≫ pullback.snd (pullback.snd J.hom a) l =
    pullback.snd (pullback.snd J.hom b) c ≫ ρs :=
  pullback.lift_snd _ _ _

theorem pasteP_isPullback : IsPullback (pasteP J a l ρs b c h) (pullback.snd (pullback.snd J.hom b) c)
    (pullback.snd (pullback.snd J.hom a) l) ρs := by
  have h2 : IsPullback (pasteW J b c) (pullback.snd (pullback.snd J.hom b) c) J.hom (ρs ≫ l ≫ a) := by
    rw [h]
    unfold pasteW
    exact IsPullback.paste_horiz (IsPullback.of_hasPullback _ c) (IsPullback.of_hasPullback J.hom b)
  have h1 : IsPullback (pasteQ J a l ρs b c h) (pullback.snd (pullback.snd J.hom b) c)
      (pullback.snd J.hom a) (ρs ≫ l) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst J.hom a) (h₂₂ := a) ?_ ?_
      (IsPullback.of_hasPullback J.hom a)
    · rw [pasteQ_fst, Category.assoc]; exact h2
    · rw [pasteQ_snd]
  refine IsPullback.of_right (h₁₂ := pullback.fst (pullback.snd J.hom a) l) (h₂₂ := l) ?_ ?_
    (IsPullback.of_hasPullback (pullback.snd J.hom a) l)
  · rw [pasteP_fst]; simpa using h1
  · rw [pasteP_snd]

variable [GrpObj J]

theorem pasteP_mul :
    (μ[(Over.pullback c).obj ((Over.pullback b).obj J)]).left ≫ pasteP J a l ρs b c h =
      pullback.map _ _ _ _ (pasteP J a l ρs b c h) (pasteP J a l ρs b c h) ρs
        (pasteP_isPullback J a l ρs b c h).w.symm (pasteP_isPullback J a l ρs b c h).w.symm ≫
        (μ[(Over.pullback l).obj ((Over.pullback a).obj J)]).left := by
  refine mul_compat_of_fst' l ((Over.pullback a).obj J) ((Over.pullback c).obj ((Over.pullback b).obj J))
    ρs (ρs ≫ l) rfl (pasteP J a l ρs b c h) (pasteP_snd J a l ρs b c h) (pasteQ J a l ρs b c h)
    (pasteP_fst J a l ρs b c h) (pasteQ_snd J a l ρs b c h) ?_
  refine mul_compat_of_fst' a J ((Over.pullback c).obj ((Over.pullback b).obj J))
    (ρs ≫ l) (c ≫ b) h (pasteQ J a l ρs b c h) (pasteQ_snd J a l ρs b c h) (pasteW J b c)
    (pasteQ_fst J a l ρs b c h) (pasteW_cond J b c) ?_
  unfold pasteW
  have e1 : (μ[(Over.pullback c).obj ((Over.pullback b).obj J)]).left ≫
      pullback.fst (pullback.snd J.hom b) c = pullback.map _ _ _ _
        (pullback.fst (pullback.snd J.hom b) c) (pullback.fst (pullback.snd J.hom b) c) c
        pullback.condition.symm pullback.condition.symm ≫ (μ[(Over.pullback b).obj J]).left :=
    pb_mul_fst c ((Over.pullback b).obj J)
  have e2 := pb_mul_fst b J
  show ((μ[(Over.pullback c).obj ((Over.pullback b).obj J)]).left ≫
      pullback.fst (pullback.snd J.hom b) c) ≫ pullback.fst J.hom b = _
  rw [e1, Category.assoc]
  erw [e2]
  refine (Category.assoc _ _ _).symm.trans ?_
  congr 1
  apply pullback.hom_ext <;> simp
end Paste

section Loc

variable {k : Type u} [Field k] {f : k[X]} (g : k[X]) (L : Type u) [Field L] [Algebra k L]

/-- The localisation map `A_{f₀} → L ⊗ k[X]_{fg}` induced by `resTAlg` when `f₀` becomes a unit. -/
def resLoc (f₀ : L ⊗[k] Localization.Away f) (hu : IsUnit (resTAlg (f := f) g L f₀)) :
    Localization.Away f₀ →ₐ[L] L ⊗[k] Localization.Away (f * g) :=
  IsLocalization.liftAlgHom (M := Submonoid.powers f₀) (f := resTAlg (f := f) g L) (by
    rintro ⟨y, n, rfl⟩
    simpa using hu.pow n)

theorem resLoc_algebraMap (f₀ : L ⊗[k] Localization.Away f) (hu : IsUnit (resTAlg (f := f) g L f₀))
    (x : L ⊗[k] Localization.Away f) :
    resLoc g L f₀ hu (algebraMap _ (Localization.Away f₀) x) = resTAlg (f := f) g L x := by
  simp [resLoc]

/-- `resLoc` is injective (`resT` is injective and `A_{f₀}` is a localisation of a domain). -/
theorem resLoc_injective (hf : f ≠ 0) (hg : g ≠ 0) (f₀ : L ⊗[k] Localization.Away f)
    (hu : IsUnit (resTAlg (f := f) g L f₀)) : Function.Injective (resLoc g L f₀ hu) := by
  have hT : Function.Injective (resTAlg (f := f) g L) := by
    have := resT_injective (f := f) g L hf hg
    intro x y hxy
    apply this
    have key : ∀ x, resTAlg (f := f) g L x = resT (f := f) g L x := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [resT, resTAlg]
      | add x y hx hy => rw [map_add, hx, hy, map_add]
    rwa [key, key] at hxy
  refine (IsLocalization.lift_injective_iff (M := Submonoid.powers f₀) _).2 ?_
  intro x y
  haveI := isDomain_tensor (f := f) L hf
  have hf₀ : f₀ ≠ 0 := by
    rintro rfl
    rw [map_zero, isUnit_zero_iff] at hu
    exact one_ne_zero (hT (by rw [map_one, map_zero]; exact hu.symm))
  have hAinj : Function.Injective (algebraMap (L ⊗[k] Localization.Away f)
      (Localization.Away f₀)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hf₀)
  exact ⟨fun h => by rw [hAinj h], fun h => by rw [hT h]⟩

/-- `resLoc` exhibits `L ⊗ k[X]_{fg}` as a localisation of `A_{f₀}` at one element `g₁`
(the image of `g`): `ρ g₁` is a unit and every element is `ρ x / (ρ g₁)^n`. -/
theorem resLoc_surj (f₀ : L ⊗[k] Localization.Away f) (hu : IsUnit (resTAlg (f := f) g L f₀)) :
    ∃ g₁ : Localization.Away f₀, IsUnit (resLoc g L f₀ hu g₁) ∧
      ∀ y : L ⊗[k] Localization.Away (f * g), ∃ (x : Localization.Away f₀) (n : ℕ),
        y * (resLoc g L f₀ hu g₁) ^ n = resLoc g L f₀ hu x := by
  set G : L ⊗[k] Localization.Away (f * g) := 1 ⊗ₜ algebraMap k[X] _ g with hG
  set g₁ : Localization.Away f₀ :=
    algebraMap _ _ ((1 : L) ⊗ₜ[k] algebraMap k[X] (Localization.Away f) g) with hg₁
  have hρ : resLoc g L f₀ hu g₁ = G := by
    rw [hg₁, resLoc_algebraMap]
    simp [resTAlg, hG, resAlg, resMap_algebraMap]
  have hGu : IsUnit G := by
    have h1 : IsUnit (algebraMap k[X] (Localization.Away (f * g)) (f * g)) :=
      IsLocalization.Away.algebraMap_isUnit _
    rw [map_mul] at h1
    have h2 := isUnit_of_mul_isUnit_right h1
    exact h2.map (Algebra.TensorProduct.includeRight (R := k) (A := L)
      (B := Localization.Away (f * g)))
  refine ⟨g₁, hρ ▸ hGu, ?_⟩
  -- every pure tensor
  have key : ∀ z : Localization.Away (f * g), ∃ (a : Localization.Away f) (n : ℕ),
      z * (algebraMap k[X] _ g) ^ n = resAlg (f := f) g a := by
    intro z
    obtain ⟨⟨a, ⟨s, hmem⟩⟩, hz⟩ := IsLocalization.mk'_surjective (S := Localization.Away (f * g)) (Submonoid.powers (f * g)) z
    obtain ⟨n, hs⟩ := hmem
    subst hs
    subst hz
    refine ⟨IsLocalization.mk' (Localization.Away f) a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f),
      n, ?_⟩
    have hfu : IsUnit (algebraMap k[X] (Localization.Away (f * g)) (f ^ n)) :=
      by
        have h1 : IsUnit (algebraMap k[X] (Localization.Away (f * g)) (f * g)) :=
          IsLocalization.Away.algebraMap_isUnit _
        rw [map_mul] at h1
        rw [map_pow]
        exact (isUnit_of_mul_isUnit_left h1).pow n
    apply hfu.mul_left_inj.mp
    have e1 := IsLocalization.mk'_spec (Localization.Away (f * g)) a
      (⟨(f * g) ^ n, n, rfl⟩ : Submonoid.powers (f * g))
    have e2 := IsLocalization.mk'_spec (Localization.Away f) a
      (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)
    have e3 : resAlg (f := f) g (IsLocalization.mk' (Localization.Away f) a
        (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)) *
        algebraMap k[X] (Localization.Away (f * g)) (f ^ n) =
        algebraMap k[X] (Localization.Away (f * g)) a := by
      have := congrArg (resMap (f := f) g) e2
      rwa [map_mul, resMap_algebraMap, resMap_algebraMap] at this
    simp only [] at e1
    calc _ = IsLocalization.mk' (Localization.Away (f * g)) a
          (⟨(f * g) ^ n, n, rfl⟩ : Submonoid.powers (f * g)) *
          algebraMap k[X] (Localization.Away (f * g)) ((f * g) ^ n) := by
            simp only [map_pow, map_mul, mul_pow]; ring
      _ = _ := by rw [e1, ← e3]
  have key2 : ∀ y : L ⊗[k] Localization.Away (f * g), ∃ (a : L ⊗[k] Localization.Away f) (n : ℕ),
      y * G ^ n = resTAlg (f := f) g L a := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul l z =>
      obtain ⟨a, n, h⟩ := key z
      refine ⟨l ⊗ₜ a, n, ?_⟩
      simp only [resTAlg, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hG]
      rw [← h, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul]
      simp
    | add y₁ y₂ h₁ h₂ =>
      obtain ⟨a₁, n₁, h₁⟩ := h₁
      obtain ⟨a₂, n₂, h₂⟩ := h₂
      refine ⟨a₁ * (1 ⊗ₜ algebraMap k[X] _ g) ^ n₂ + a₂ * (1 ⊗ₜ algebraMap k[X] _ g) ^ n₁,
        n₁ + n₂, ?_⟩
      have hGt : resTAlg (f := f) g L (1 ⊗ₜ algebraMap k[X] (Localization.Away f) g) = G := by
        simp [resTAlg, hG, resAlg, resMap_algebraMap]
      simp only [map_add, map_mul, map_pow, hGt, ← h₁, ← h₂]
      ring
  intro y
  obtain ⟨a, n, h⟩ := key2 y
  exact ⟨algebraMap _ _ a, n, by rw [hρ, h, resLoc_algebraMap]⟩

/-- **Base change identification.** For the localisation `ρ = resLoc` the restriction
`J̄' = (J|_{k[X]_{fg}})̄` is identified with `ρ^*(J̄|_{A_{f₀}})` as group schemes, `J̄` being the base
change of `J` to `A = L ⊗ k[X]_f`.
Route: both are the pullback of `J` along `Spec(L ⊗ k[X]_{fg}) → Spec k[X]_f` (the two composites
`k[X]_f → A → A_{f₀} → L ⊗ k[X]_{fg}` and `k[X]_f → k[X]_{fg} → L ⊗ k[X]_{fg}` agree), so
`pullbackComp` / `BaseData.ofLift` (`TraceMaxShrinkAA.lean`) apply. (Size: ~2 h.) -/
theorem nonempty_baseData_resLoc (f₀ : L ⊗[k] Localization.Away f)
    (hu : IsUnit (resTAlg (f := f) g L f₀))
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J] :
    Nonempty (BaseData (k := L) (resLoc g L f₀ hu)
      (Jloc f₀ (Jbar L J)) (Jbar L (baseChangeOver (resMap (f := f) g) J))) := by
  have h : specMap (resLoc g L f₀ hu) ≫ locMap f₀ ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : Localization.Away f →ₐ[k]
        L ⊗[k] Localization.Away f).toRingHom) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : Localization.Away (f * g) →ₐ[k]
        L ⊗[k] Localization.Away (f * g)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (resMap (f := f) g)) := by
    unfold specMap locMap
    simp only [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    simpa [resTAlg, resAlg] using resLoc_algebraMap g L f₀ hu (1 ⊗ₜ x)
  exact ⟨BaseData.ofLift _ _ _ _ (pasteP_isPullback J _ _ _ _ _ h) (pasteP_mul J _ _ _ _ _ h)⟩

end Loc

section BD

open scoped CategoryTheory.MonObj

variable {k : Type u} [Field k] {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]
  [Algebra k R₁] [Algebra k R₂] [Algebra k R₃]

theorem BaseData.isPullback {ρ : R₁ →ₐ[k] R₂} {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂] (D : BaseData ρ J₁ J₂) :
    IsPullback D.proj J₂.hom J₁.hom (specMap ρ) := by
  have hs : D.e.hom.left ≫ pullback.snd J₁.hom (specMap ρ) = J₂.hom := Over.w D.e.hom
  exact IsPullback.of_iso_pullback ⟨D.proj_comp⟩ ((Over.forget _).mapIso D.e) rfl hs

theorem BaseData.proj_mul {ρ : R₁ →ₐ[k] R₂} {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂] (D : BaseData ρ J₁ J₂) :
    (μ[J₂]).left ≫ D.proj = pullback.map J₂.hom J₂.hom J₁.hom J₁.hom D.proj D.proj (specMap ρ)
      D.isPullback.w.symm D.isPullback.w.symm ≫ (μ[J₁]).left := by
  have hm := D.isMonHom.mul_hom
  have h := congrArg (fun t => t.left ≫ pullback.fst J₁.hom (specMap ρ)) hm
  simp only [Over.comp_left, Category.assoc] at h
  rw [pb_mul_fst] at h
  have h2 : ((D.e.hom ⊗ₘ D.e.hom).left ≫
          pullback.map (pullback.snd J₁.hom (specMap ρ)) (pullback.snd J₁.hom (specMap ρ))
            J₁.hom J₁.hom (pullback.fst J₁.hom (specMap ρ)) (pullback.fst J₁.hom (specMap ρ))
            (specMap ρ) pullback.condition.symm pullback.condition.symm) =
          pullback.map J₂.hom J₂.hom J₁.hom J₁.hom D.proj D.proj (specMap ρ)
            D.isPullback.w.symm D.isPullback.w.symm := by
    apply pullback.hom_ext <;> simp [BaseData.proj]
  rw [← Category.assoc _ _ (μ[J₁]).left, h2] at h
  exact h



section Comp

variable [IsDomain R₁] [IsDomain R₂] [IsDomain R₃]

/-- Composition of base data. -/
def BaseData.comp {ρ₁₂ : R₁ →ₐ[k] R₂} {ρ₂₃ : R₂ →ₐ[k] R₃} {J₁ : Over (Spec (CommRingCat.of R₁))}
    [GrpObj J₁] {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂]
    {J₃ : Over (Spec (CommRingCat.of R₃))} [GrpObj J₃] (D₁₂ : BaseData ρ₁₂ J₁ J₂)
    (D₂₃ : BaseData ρ₂₃ J₂ J₃) : BaseData (ρ₂₃.comp ρ₁₂) J₁ J₃ :=
  BaseData.ofLift _ J₁ J₃ (D₂₃.proj ≫ D₁₂.proj)
    (by rw [specMap_comp_alg]; exact D₂₃.isPullback.paste_horiz D₁₂.isPullback)
    (by
      rw [← Category.assoc, D₂₃.proj_mul, Category.assoc, D₁₂.proj_mul, ← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp)

theorem BaseData.comp_proj {ρ₁₂ : R₁ →ₐ[k] R₂} {ρ₂₃ : R₂ →ₐ[k] R₃}
    {J₁ : Over (Spec (CommRingCat.of R₁))}
    [GrpObj J₁] {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂]
    {J₃ : Over (Spec (CommRingCat.of R₃))} [GrpObj J₃] (D₁₂ : BaseData ρ₁₂ J₁ J₂)
    (D₂₃ : BaseData ρ₂₃ J₂ J₃) : (D₁₂.comp D₂₃).proj = D₂₃.proj ≫ D₁₂.proj :=
  BaseData.ofLift_proj _ _ _ _ _ _

/-- Cancelling the first step of a composite of base data. -/
def BaseData.ofTower {σ : R₁ →ₐ[k] R₂} {ε : R₂ →ₐ[k] R₃} {J₁ : Over (Spec (CommRingCat.of R₁))}
    [GrpObj J₁] {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂]
    {J₃ : Over (Spec (CommRingCat.of R₃))} [GrpObj J₃] (D₁₂ : BaseData σ J₁ J₂)
    (D₁₃ : BaseData (ε.comp σ) J₁ J₃) : BaseData ε J₂ J₃ :=
  let q : J₃.left ⟶ J₂.left := D₁₂.isPullback.lift D₁₃.proj (J₃.hom ≫ specMap ε) (by
    rw [D₁₃.proj_comp, Category.assoc, ← specMap_comp_alg])
  have hq1 : q ≫ D₁₂.proj = D₁₃.proj := D₁₂.isPullback.lift_fst _ _ _
  have hq2 : q ≫ J₂.hom = J₃.hom ≫ specMap ε := D₁₂.isPullback.lift_snd _ _ _
  have hpb : IsPullback q J₃.hom J₂.hom (specMap ε) := by
    refine IsPullback.of_right (h₁₂ := D₁₂.proj) (h₂₂ := specMap σ) (v₁₃ := J₁.hom) ?_ hq2.symm.symm
      D₁₂.isPullback
    rw [hq1, ← specMap_comp_alg]
    exact D₁₃.isPullback
  BaseData.ofLift ε J₂ J₃ q hpb (by
    apply D₁₂.isPullback.hom_ext
    · rw [Category.assoc, Category.assoc, D₁₂.proj_mul, hq1, D₁₃.proj_mul,
        ← Category.assoc (pullback.map _ _ _ _ q q _ _ _)]
      congr 1
      apply pullback.hom_ext <;> simp [hq1, specMap_comp_alg]
    · have w3 : (μ[J₃]).left ≫ J₃.hom = pullback.fst _ _ ≫ J₃.hom := Over.w (μ[J₃])
      have w2 : (μ[J₂]).left ≫ J₂.hom = pullback.fst _ _ ≫ J₂.hom := Over.w (μ[J₂])
      rw [Category.assoc, Category.assoc]
      conv_lhs => rw [hq2, ← Category.assoc, w3, Category.assoc]
      erw [w2]
      simp [hq2])


theorem BaseData.ofTower_proj {σ : R₁ →ₐ[k] R₂} {ε : R₂ →ₐ[k] R₃}
    {J₁ : Over (Spec (CommRingCat.of R₁))}
    [GrpObj J₁] {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂]
    {J₃ : Over (Spec (CommRingCat.of R₃))} [GrpObj J₃] (D₁₂ : BaseData σ J₁ J₂)
    (D₁₃ : BaseData (ε.comp σ) J₁ J₃) : (D₁₂.ofTower D₁₃).proj ≫ D₁₂.proj = D₁₃.proj := by
  unfold BaseData.ofTower
  simp only []
  rw [BaseData.ofLift_proj]
  exact D₁₂.isPullback.lift_fst _ _ _

/-- Transport of base data along an equality of the ring maps. -/
theorem BaseData.exists_cast {ρ ρ' : R₁ →ₐ[k] R₂} {J₁ : Over (Spec (CommRingCat.of R₁))}
    [GrpObj J₁] {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂] (h : ρ = ρ')
    (D : BaseData ρ J₁ J₂) : ∃ D' : BaseData ρ' J₁ J₂, D'.proj = D.proj := by
  subst h; exact ⟨D, rfl⟩

end Comp

section Abel

variable {ρ : R₁ →ₐ[k] R₂} {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂]

theorem BaseData.isCommMonObj (D : BaseData ρ J₁ J₂) [IsCommMonObj J₁] : IsCommMonObj J₂ := by
  have hm := D.isMonHom.mul_hom
  refine ⟨?_⟩
  haveI : IsIso D.e.hom := inferInstance
  rw [← cancel_mono D.e.hom, Category.assoc, hm, ← Category.assoc,
    ← BraidedCategory.braiding_naturality, Category.assoc]
  rw [IsCommMonObj.mul_comm]

/-- Abelian schemes are stable under identification with a base change. -/
theorem BaseData.isAbelianScheme (D : BaseData ρ J₁ J₂) [IsAbelianScheme J₁] :
    IsAbelianScheme J₂ := by
  haveI : IsAbelianScheme ((Over.pullback (specMap ρ)).obj J₁) := isAbelianScheme_pullback _ J₁
  haveI : IsCommMonObj J₂ := D.isCommMonObj
  have hw : D.e.hom.left ≫ ((Over.pullback (specMap ρ)).obj J₁).hom = J₂.hom := Over.w D.e.hom
  haveI : IsIso D.e.hom.left := inferInstance
  haveI : Flat J₂.hom := by rw [← hw]; infer_instance
  haveI : IsProper J₂.hom := by rw [← hw]; infer_instance
  haveI : LocallyOfFinitePresentation J₂.hom := by rw [← hw]; infer_instance
  refine { fibre_isAbelianVariety := fun x => ?_ }
  have h := IsAbelianScheme.fibre_isAbelianVariety (G := (Over.pullback (specMap ρ)).obj J₁) x
  haveI : IsAbelianVariety ((Spec (CommRingCat.of R₂)).residueField x)
    ((Over.pullback ((Spec (CommRingCat.of R₂)).fromSpecResidueField x)).obj
      ((Over.pullback (specMap ρ)).obj J₁)) := h
  exact isAbelianVariety_of_iso (K := (Spec (CommRingCat.of R₂)).residueField x)
    (A := (Over.pullback ((Spec (CommRingCat.of R₂)).fromSpecResidueField x)).obj J₂)
    (A' := (Over.pullback ((Spec (CommRingCat.of R₂)).fromSpecResidueField x)).obj
      ((Over.pullback (specMap ρ)).obj J₁))
    ((Over.pullback ((Spec (CommRingCat.of R₂)).fromSpecResidueField x)).mapIso D.e)

end Abel

section Ring

variable [IsDomain R₁] [IsDomain R₂]

/-- A basic open of a localisation is a basic open of the original ring. -/
theorem exists_away_equiv (ρ : R₁ →ₐ[k] R₂) (hρ : Function.Injective ρ) (g₁ : R₁)
    (hunit : IsUnit (ρ g₁)) (hsurj : ∀ y : R₂, ∃ (x : R₁) (n : ℕ), y * (ρ g₁) ^ n = ρ x)
    (h : R₂) (hh : h ≠ 0) :
    ∃ (f : R₁) (_ : f ≠ 0) (ε : Localization.Away f ≃ₐ[k] Localization.Away h),
      ε.toAlgHom.comp (IsScalarTower.toAlgHom k R₁ (Localization.Away f)) =
        (IsScalarTower.toAlgHom k R₂ (Localization.Away h)).comp ρ := by
  obtain ⟨x, n, hx⟩ := hsurj h
  have hρ0 : ∀ y : R₁, ρ y = 0 → y = 0 := fun y hy => hρ (by rw [hy, map_zero])
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact mul_ne_zero hh (hunit.pow n).ne_zero hx
  have hg0 : g₁ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hunit
    exact not_isUnit_zero hunit
  refine ⟨x * g₁, mul_ne_zero hx0 hg0, ?_⟩
  letI : Algebra R₁ (Localization.Away h) :=
    ((algebraMap R₂ (Localization.Away h)).comp ρ.toRingHom).toAlgebra
  have halg : ∀ r : R₁, algebraMap R₁ (Localization.Away h) r =
      algebraMap R₂ (Localization.Away h) (ρ r) := fun r => rfl
  have hhu : IsUnit (algebraMap R₂ (Localization.Away h) h) :=
    IsLocalization.Away.algebraMap_isUnit h
  have hgu : IsUnit (algebraMap R₂ (Localization.Away h) (ρ g₁)) := hunit.map _
  have hxe : algebraMap R₂ (Localization.Away h) (ρ x) =
      algebraMap R₂ (Localization.Away h) h * algebraMap R₂ (Localization.Away h) (ρ g₁) ^ n := by
    rw [← hx, map_mul, map_pow]
  haveI : IsLocalization (Submonoid.powers (x * g₁)) (Localization.Away h) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, m, rfl⟩
      simp only [halg, map_pow, map_mul]
      rw [hxe]
      exact ((hhu.mul (hgu.pow n)).mul hgu).pow m
    · intro z
      obtain ⟨⟨y, s⟩, hz⟩ := IsLocalization.surj (Submonoid.powers h) z
      obtain ⟨m, hm⟩ := s.2
      obtain ⟨a, N, ha⟩ := hsurj y
      simp only at hz
      refine ⟨⟨a * x ^ N * g₁ ^ (n * m + m), ⟨(x * g₁) ^ (m + N), m + N, rfl⟩⟩, ?_⟩
      have hzA : z * algebraMap R₂ (Localization.Away h) h ^ m =
          algebraMap R₂ (Localization.Away h) y := by
        rw [← hz, ← hm, map_pow]
      have hya : algebraMap R₂ (Localization.Away h) y *
          algebraMap R₂ (Localization.Away h) (ρ g₁) ^ N =
          algebraMap R₂ (Localization.Away h) (ρ a) := by
        rw [← ha, map_mul, map_pow]
      show z * algebraMap R₁ _ ((x * g₁) ^ (m + N)) = algebraMap R₁ _ (a * x ^ N * g₁ ^ (n * m + m))
      simp only [halg, map_mul, map_pow]
      rw [← hya, ← hzA, hxe]
      ring
    · intro a b hab
      refine ⟨1, ?_⟩
      have : ρ a = ρ b := IsLocalization.injective (Localization.Away h)
        (powers_le_nonZeroDivisors_of_noZeroDivisors hh) hab
      simp [hρ this]
  let ε := IsLocalization.algEquiv (Submonoid.powers (x * g₁)) (Localization.Away (x * g₁))
    (Localization.Away h)
  let ε' : Localization.Away (x * g₁) ≃ₐ[k] Localization.Away h :=
    AlgEquiv.ofRingEquiv (f := ε.toRingEquiv) (fun a => by
      have e1 : algebraMap k (Localization.Away (x * g₁)) a =
          algebraMap R₁ (Localization.Away (x * g₁)) (algebraMap k R₁ a) :=
        (IsScalarTower.algebraMap_apply k R₁ _ a)
      have e2 : algebraMap k (Localization.Away h) a =
          algebraMap R₂ (Localization.Away h) (ρ (algebraMap k R₁ a)) := by
        rw [ρ.commutes]; exact IsScalarTower.algebraMap_apply k R₂ _ a
      show ε (algebraMap k _ a) = _
      rw [e1, e2]
      exact ε.commutes (algebraMap k R₁ a))
  refine ⟨ε', ?_⟩
  ext r
  exact ε.commutes r

end Ring

theorem locBaseData_proj {R : Type u} [CommRing R] [Algebra k R] (f : R)
    (J : Over (Spec (CommRingCat.of R))) [GrpObj J] :
    (locBaseData (k := k) f J).proj = pullback.fst J.hom (locMap f) := by
  simp only [BaseData.proj, locBaseData, Iso.refl_hom, Over.id_left, Category.id_comp]
  rfl

theorem le_resPair_loc [IsDomain R₁] (f : R₁) (hf : f ≠ 0) [IsDomain (Localization.Away f)]
    {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁]
    [IsAbelianScheme J₁] (p : CPair (Over.mk (specStruct k R₁)) J₁) :
    letI := Jloc.grp f J₁
    ∀ (p3 : CPair (Over.mk (specStruct k (Localization.Away f))) (Jloc f J₁)) (n : ℕ)
    (hB : p3.B ⟶ p.B) (hn : 0 < n) (hmon : IsMonHom hB)
    (e : (p3.τ ^ n).left ≫ pullback.fst J₁.hom (locMap f) =
      ((baseChangeFun k (Localization.Away f)).map hB).left ≫ qMap f p.B ≫ p.τ.left),
    p3.Le (resPair (IsScalarTower.toAlgHom k R₁ (Localization.Away f))
      (injective_algebraMap_away hf) (locBaseData f J₁) p) := by
  intro p3 n hB hn hmon e
  letI := Jloc.grp f J₁
  refine ⟨n, hB, hn, hmon, ?_⟩
  apply (locBaseData (k := k) f J₁).hom_ext
  have hr := resτ_proj (IsScalarTower.toAlgHom k R₁ (Localization.Away f))
    (locBaseData (k := k) f J₁) p.τ
  have h1 : (p3.τ ^ n).left ≫ (locBaseData (k := k) f J₁).proj =
      ((baseChangeFun k (Localization.Away f)).map hB).left ≫ qMap f p.B ≫ p.τ.left := by
    rw [locBaseData_proj]; exact e
  have hr' : (resPair (IsScalarTower.toAlgHom k R₁ (Localization.Away f)) (injective_algebraMap_away hf)
        (locBaseData f J₁) p).τ.left ≫ (locBaseData (k := k) f J₁).proj = qMap f p.B ≫ p.τ.left :=
    hr
  calc (p3.τ ^ n).left ≫ (locBaseData (k := k) f J₁).proj
      = ((baseChangeFun k (Localization.Away f)).map hB).left ≫ qMap f p.B ≫ p.τ.left := h1
    _ = ((baseChangeFun k (Localization.Away f)).map hB).left ≫
        (resPair (IsScalarTower.toAlgHom k R₁ (Localization.Away f)) (injective_algebraMap_away hf)
        (locBaseData f J₁) p).τ.left ≫ (locBaseData (k := k) f J₁).proj := congrArg (CategoryStruct.comp _) hr'.symm
    _ = _ := (Category.assoc _ _ _).symm

section Max

variable [IsDomain R₁] [IsDomain R₂]

theorem isMaxConstantPair'_resPair (ρ : R₁ →ₐ[k] R₂) (hρ : Function.Injective ρ) (g₁ : R₁)
    (hunit : IsUnit (ρ g₁)) (hsurj : ∀ y : R₂, ∃ (x : R₁) (n : ℕ), y * (ρ g₁) ^ n = ρ x)
    {J₁ : Over (Spec (CommRingCat.of R₁))} [GrpObj J₁] [IsAbelianScheme J₁]
    {J₂ : Over (Spec (CommRingCat.of R₂))} [GrpObj J₂] (D : BaseData ρ J₁ J₂)
    (p : CPair (Over.mk (specStruct k R₁)) J₁) (hp : IsMaxConstantPair' J₁ p.B p.τ) :
    IsMaxConstantPair' J₂ p.B (resPair ρ hρ D p).τ := by
  haveI : IsAbelianScheme J₂ := D.isAbelianScheme
  refine ⟨(resPair ρ hρ D p).isConst, ?_⟩
  intro h hh B' _ τ' hc
  obtain ⟨f, hf, ε, hε⟩ := exists_away_equiv ρ hρ g₁ hunit hsurj h hh
  haveI := isDomain_away (R := R₁) hf
  haveI := isDomain_away (R := R₂) hh
  haveI := isAbelianScheme_Jloc f J₁
  haveI := isAbelianScheme_Jloc h J₂
  letI := Jloc.grp f J₁
  letI := Jloc.grp h J₂
  let σ := IsScalarTower.toAlgHom k R₁ (Localization.Away f)
  let ρ₂ := IsScalarTower.toAlgHom k R₂ (Localization.Away h)
  have hσ : Function.Injective σ := injective_algebraMap_away hf
  have hρ₂ : Function.Injective ρ₂ := injective_algebraMap_away hh
  have hρ₃ : Function.Injective (ρ₂.comp ρ) := hρ₂.comp hρ
  let Dσ : BaseData σ J₁ (Jloc f J₁) := locBaseData f J₁
  let D2 : BaseData ρ₂ J₂ (Jloc h J₂) := locBaseData h J₂
  let D13 := D.comp D2
  obtain ⟨D13', hD13'⟩ := BaseData.exists_cast hε.symm D13
  let Dε : BaseData ε.toAlgHom (Jloc f J₁) (Jloc h J₂) := Dσ.ofTower D13'
  have hcompat : D13.proj = Dε.proj ≫ Dσ.proj := by
    rw [← hD13']; exact (Dσ.ofTower_proj D13').symm
  let p' : CPair (Over.mk (specStruct k (Localization.Away h))) (Jloc h J₂) := ⟨B', τ', hc⟩
  obtain ⟨p3, h3a, h3b⟩ := resPair_iso_surj ε Dε p'
  obtain ⟨n, hB, hn, hmon, e⟩ := hp.factors f hf p3.B p3.τ p3.isConst
  have hLe : p3.Le (resPair σ hσ Dσ p) := le_resPair_loc f hf p p3 n hB hn hmon e
  have h4 := resPair_le ε.toAlgHom ε.injective Dε hLe
  have h5 := (resPair_comp σ hσ ε.toAlgHom ε.injective (ρ₂.comp ρ) hρ₃ hε Dσ Dε D13 hcompat p).2
  have h6 := (resPair_comp ρ hρ ρ₂ hρ₂ (ρ₂.comp ρ) hρ₃ rfl D D2 D13 (D.comp_proj D2) p).1
  have hfin := h3b.trans (h4.trans (h5.trans h6))
  obtain ⟨n', hB', hn', hmon', e'⟩ := hfin
  refine ⟨n', hB', hn', hmon', ?_⟩
  have hfst := resPair_τ_fst ρ₂ hρ₂ D2 (resPair ρ hρ D p)
  have e'' := congrArg (fun t => t.left ≫ pullback.fst J₂.hom (locMap h)) e'
  simp only [Over.comp_left, Category.assoc] at e''
  have hfst2 : (resPair ρ₂ hρ₂ D2 (resPair ρ hρ D p)).τ.left ≫ pullback.fst J₂.hom (locMap h) =
      qMap h p.B ≫ (resPair ρ hρ D p).τ.left := by
    erw [Category.id_comp] at hfst
    exact hfst
  erw [Category.assoc, hfst2] at e''
  exact e''

end Max

end BD

end KLOS.Descent

end
