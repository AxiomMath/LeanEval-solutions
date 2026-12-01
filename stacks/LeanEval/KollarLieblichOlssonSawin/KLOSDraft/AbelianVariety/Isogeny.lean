module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Hom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Rigidity
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeProper

set_option maxSynthPendingDepth 3

/-!
# AV-A2/A3: isogenies, `[n]`, rigidity
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

/-- An isogeny: a surjective homomorphism with finite kernel. -/
class IsIsogeny {A B : Over (Spec (.of L))} [GrpObj A] [GrpObj B] (φ : A ⟶ B) : Prop
    extends IsMonHom φ where
  surjective : Function.Surjective φ.left
  finite_ker : IsFinite (KLOS.Descent.kerHom φ)

variable {A B : Over (Spec (.of L))} [GrpObj A] [GrpObj B]

/-- **Rigidity**: a morphism of abelian varieties preserving the unit is a homomorphism. -/
theorem isMonHom_of_unit_comp [IsCommMonObj A] [IsCommMonObj B] [IsAbelianVariety L A]
    [IsAbelianVariety L B] (f : A ⟶ B) (h : η[A] ≫ f = η[B]) : IsMonHom f := by
  open CartesianMonoidalCategory in
  let φ : A ⊗ A ⟶ B := (μ[A] ≫ f) * (fst A A ≫ f)⁻¹ * (snd A A ≫ f)⁻¹
  open CartesianMonoidalCategory in
  have h1 : lift (𝟙 A) (toUnit A ≫ η[A]) ≫ φ = toUnit A ≫ η[B] := by
    have e1 : lift (𝟙 A) (toUnit A ≫ η[A]) ≫ μ[A] ≫ f = f := by simp
    have e2 : lift (𝟙 A) (toUnit A ≫ η[A]) ≫ fst A A ≫ f = f := by simp
    have e3 : lift (𝟙 A) (toUnit A ≫ η[A]) ≫ snd A A ≫ f = toUnit A ≫ η[B] := by
      simp [h]
    have hone : (toUnit A ≫ η[B] : A ⟶ B) = 1 := (CategoryTheory.Hom.one_def).symm
    simp only [φ, MonObj.comp_mul, GrpObj.comp_inv, e1, e2, e3, hone]
    simp
  have h2 := KLOS.AV.Rigidity.rigidity_over (X := A) (Y := A) (Z := B) η[A] η[A] η[B] φ h1
  have hone : (toUnit A ≫ η[B] : A ⟶ B) = 1 := (CategoryTheory.Hom.one_def).symm
  have hk : lift (toUnit A ≫ η[A]) (𝟙 A) ≫ φ = 1 := by
    have e1 : lift (toUnit A ≫ η[A]) (𝟙 A) ≫ μ[A] ≫ f = f := by simp
    have e2 : lift (toUnit A ≫ η[A]) (𝟙 A) ≫ fst A A ≫ f = toUnit A ≫ η[B] := by
      simp [h]
    have e3 : lift (toUnit A ≫ η[A]) (𝟙 A) ≫ snd A A ≫ f = f := by simp
    simp only [φ, MonObj.comp_mul, GrpObj.comp_inv, e1, e2, e3, hone]
    simp
  rw [hk, MonObj.comp_one] at h2
  have h3 : μ[A] ≫ f = (fst A A ≫ f) * (snd A A ≫ f) := by
    have := h2
    simp only [φ] at this
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
    rw [this, mul_comm]
  refine ⟨h, ?_⟩
  have hten : (f ⊗ₘ f) = lift (fst A A ≫ f) (snd A A ≫ f) := by ext <;> simp
  rw [hten]
  exact h3

instance isMonHom_mulN [IsCommMonObj A] (n : ℤ) : IsMonHom (mulN A n) := by
  have := (mulHom A n).isMonHom
  rwa [toHom_mulHom] at this

/-- The kernel of `τ : 𝒜 ⟶ 𝒥` over `Spec L` is the base change of `τ.left` along the unit
section, so `kerHom τ` is its second projection. -/
theorem kerHom_eq_snd {A B : Over (Spec (.of L))} [GrpObj B] (τ : A ⟶ B) :
    KLOS.Descent.kerHom τ = pullback.snd τ.left η[B].left := by
  have h1 : pullback.fst τ.left η[B].left ≫ τ.left ≫ B.hom = pullback.fst τ.left η[B].left ≫ A.hom := by
    rw [Over.w τ]
  have h2 : η[B].left ≫ B.hom = 𝟙 _ := by simpa using Over.w η[B]
  have := pullback.condition (f := τ.left) (g := η[B].left)
  calc KLOS.Descent.kerHom τ = pullback.fst τ.left η[B].left ≫ A.hom := rfl
    _ = pullback.fst τ.left η[B].left ≫ τ.left ≫ B.hom := h1.symm
    _ = pullback.snd τ.left η[B].left ≫ η[B].left ≫ B.hom := by
        rw [← Category.assoc, this, Category.assoc]
    _ = _ := by rw [h2, Category.comp_id]

/-- `[n]` is an isogeny for `n ≠ 0`. -/
instance isIsogeny_mulN [IsCommMonObj A] [IsAbelianVariety L A] (n : ℤ) [NeZero n] :
    IsIsogeny (mulN A n) where
  surjective := Stacks.Groupoids.surjective_zpow_id L A n (NeZero.ne n) |>.surj
  finite_ker := by
    have hfl := Stacks.Groupoids.isFiniteLocallyFreeOfRank_zpow_id L A n (NeZero.ne n)
    have : IsFinite (mulN A n).left :=
      @Stacks.Morphisms.isFinite_of_isFiniteLocallyFreeOfRank _ _ _ _ hfl
    rw [kerHom_eq_snd]
    infer_instance

/-- `Hom(A, B)` is torsion free. -/
theorem AbHom.torsionFree [IsCommMonObj A] [IsCommMonObj B] [IsAbelianVariety L A]
    [IsAbelianVariety L B] (n : ℤ) (hn : n ≠ 0) (f : AbHom A B) (h : n • f = 0) : f = 0 := by
  have hfl := Stacks.Groupoids.isFiniteLocallyFreeOfRank_zpow_id L A n hn
  haveI : Stacks.Morphisms.IsFiniteLocallyFree (mulN A n).left :=
    @Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ _ _ _ hfl
  haveI : Flat (mulN A n).left := Stacks.Morphisms.IsFiniteLocallyFree.flat _
  haveI : Surjective (mulN A n).left := Stacks.Groupoids.surjective_zpow_id L A n hn
  haveI : Epi (mulN A n).left := Flat.epi_of_flat_of_surjective _
  have h1 : mulN A n ≫ f.toHom = mulN A n ≫ (1 : A ⟶ B) := by
    have := congrArg AbHom.toHom (AbHom.mulHom_comp n f)
    rw [h] at this
    rw [MonObj.comp_one]
    simpa [toHom_comp, toHom_mulHom] using this
  have h2 : f.toHom.left = (1 : A ⟶ B).left := by
    apply (cancel_epi (mulN A n).left).1
    have := congrArg Over.Hom.left h1
    rwa [Over.comp_left, Over.comp_left] at this
  apply AbHom.ext
  exact Over.OverMorphism.ext h2

section Torsion

/-- **Bound on `ℓ^m`-torsion points** (Mumford §19 / Milne AV I.7): over an algebraically closed
field `k`, an abelian variety `A` of dimension `g` has at most `ℓ^(2gm)` points of order
dividing `ℓ^m`, for every prime `ℓ`. -/
theorem natCard_torsionBy_pow_le (k : Type u) [Field k] [IsAlgClosed k]
    (A : Over (Spec (.of k))) [GrpObj A] [AlgebraicGeometry.IsAbelianVariety k A]
    (ℓ m : ℕ) (hℓ : ℓ.Prime) :
    Nat.card (AddSubgroup.torsionBy (Additive (𝟙_ (Over (Spec (.of k))) ⟶ A))
        ((ℓ ^ m : ℕ) : ℤ)) ≤
      ℓ ^ (2 * Stacks.Groupoids.abelianVarietyDimension A * m) := by
  by_cases hu : IsUnit (ℓ : k)
  · have hu' : IsUnit ((ℓ ^ m : ℕ) : k) := by simpa using hu.pow m
    obtain ⟨e⟩ := Stacks.Groupoids.nonempty_torsionBy_addEquiv_of_isUnit k A (ℓ ^ m) hu'
    have hne : NeZero (ℓ ^ m) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
    rw [Nat.card_congr e.toEquiv]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← pow_mul]
    exact le_of_eq (congrArg _ (by ring))
  · have h0 : (ℓ : k) = 0 := by
      by_contra h
      exact hu (Ne.isUnit h)
    haveI : CharP k ℓ := (CharP.charP_iff_prime_eq_zero hℓ).2 h0
    obtain ⟨f, hf, h⟩ :=
      Stacks.Groupoids.exists_torsionBy_char_pow_addEquiv k A ℓ hℓ.pos
    obtain ⟨e⟩ := h m
    have hne : NeZero (ℓ ^ m) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
    rw [Nat.card_congr e.toEquiv]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hℓ.pos (by nlinarith)

end Torsion


/-- **Descent along `[n]`.** A homomorphism `f : A ⟶ B` of abelian varieties killing `A[n]`
scheme-theoretically (every `T`-point `t` of `A` with `n t = 0` has `f t = 0`) factors as
`f = g ∘ [n]` with `g` a homomorphism: `[n]` is finite flat surjective, hence an effective
epimorphism, and `A ×_{[n],[n]} A → A` is `(a, a + k)` with `k ∈ A[n]`. -/
theorem AbHom.exists_eq_zsmul_of_ker_killed [IsCommMonObj A] [IsCommMonObj B]
    [IsAbelianVariety L A] [IsAbelianVariety L B] (n : ℤ) (hn : n ≠ 0) (f : AbHom A B)
    (hf : ∀ (T : Over (Spec (.of L))) (t : T ⟶ A), t ≫ mulN A n = 1 → t ≫ f.toHom = 1) :
    ∃ g : AbHom A B, f = n • g := by
  haveI := f.isMonHom
  have hfl := Stacks.Groupoids.isFiniteLocallyFreeOfRank_zpow_id L A n hn
  haveI : Stacks.Morphisms.IsFiniteLocallyFree (mulN A n).left :=
    @Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ _ _ _ hfl
  haveI : Flat (mulN A n).left := Stacks.Morphisms.IsFiniteLocallyFree.flat _
  haveI : Surjective (mulN A n).left := Stacks.Groupoids.surjective_zpow_id L A n hn
  haveI : IsFinite (mulN A n).left :=
    @Stacks.Morphisms.isFinite_of_isFiniteLocallyFreeOfRank _ _ _ _ hfl
  haveI : QuasiCompact (mulN A n).left := inferInstance
  haveI : EffectiveEpi (mulN A n).left := inferInstance
  set π := (mulN A n).left with hπ
  -- the kernel pair, as an object over `Spec L`
  have hw : pullback.snd π π ≫ A.hom = pullback.fst π π ≫ A.hom := by
    have h1 : π ≫ A.hom = A.hom := Over.w (mulN A n)
    rw [← h1, ← Category.assoc, ← pullback.condition, Category.assoc]
  let P : Over (Spec (.of L)) := Over.mk (pullback.fst π π ≫ A.hom)
  let p1 : P ⟶ A := Over.homMk (pullback.fst π π)
  let p2 : P ⟶ A := Over.homMk (pullback.snd π π) hw
  have hp : p1 ≫ mulN A n = p2 ≫ mulN A n := by
    ext1
    exact pullback.condition
  let d : P ⟶ A := p2 * p1⁻¹
  have hd : d ≫ mulN A n = 1 := by
    have h1 : p1⁻¹ ≫ mulN A n = (p2 ≫ mulN A n)⁻¹ := by
      rw [← hp, eq_inv_iff_mul_eq_one, ← MonObj.mul_comp, inv_mul_cancel, MonObj.one_comp]
    simp only [d, MonObj.mul_comp, h1]
    simp
  have hd2 := hf P d hd
  have hp2 : p2 = d * p1 := by
    simp only [d]; simp
  have hpf : p1 ≫ f.toHom = p2 ≫ f.toHom := by
    rw [hp2, MonObj.mul_comp, hd2]; simp
  have hleft : pullback.fst π π ≫ f.toHom.left = pullback.snd π π ≫ f.toHom.left := by
    have := congrArg Over.Hom.left hpf
    simpa [p1, p2] using this
  let g0 : A.left ⟶ B.left := EffectiveEpi.desc π f.toHom.left fun {Z} g₁ g₂ h => by
    obtain ⟨u, rfl, rfl⟩ : ∃ u : Z ⟶ pullback π π, u ≫ pullback.fst π π = g₁ ∧
        u ≫ pullback.snd π π = g₂ := ⟨pullback.lift g₁ g₂ h, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    simp only [Category.assoc, hleft]
  have hg0 : π ≫ g0 = f.toHom.left := EffectiveEpi.fac π _ _
  have hw0 : g0 ≫ B.hom = A.hom := by
    have e : Epi π := inferInstance
    rw [← cancel_epi π, ← Category.assoc, hg0, Over.w f.toHom, Over.w (mulN A n)]
  let g : A ⟶ B := Over.homMk g0 hw0
  have hgπ : mulN A n ≫ g = f.toHom := by
    ext1
    exact hg0
  have hunit : η[A] ≫ g = η[B] := by
    have h1 : η[A] ≫ mulN A n = η[A] := AlgebraicGeometry.unit_comp_zpow_id A n
    calc η[A] ≫ g = η[A] ≫ mulN A n ≫ g := by rw [← Category.assoc, h1]
      _ = η[A] ≫ f.toHom := by rw [hgπ]
      _ = η[B] := (f.isMonHom).one_hom
  haveI := isMonHom_of_unit_comp g hunit
  refine ⟨AbHom.mk' g, ?_⟩
  rw [← AbHom.mulHom_comp]
  apply AbHom.ext
  rw [AbHom.toHom_comp, toHom_mulHom]
  exact hgπ.symm

end KLOS.AV

end
