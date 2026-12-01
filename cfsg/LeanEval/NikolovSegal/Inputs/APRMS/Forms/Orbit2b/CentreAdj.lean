module

public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.Orbit2b.CentreField
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.Orbit2b.TwistedAll
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.OrbitDefs

/-!
# O2b: the adjoint involution on a centre

For a quadratic form `Q` with nondegenerate polar form `B` and `H ≤ isomQ Q`, the `B`-adjoint of an
element of `commCenter H` lies in `commCenter H`; transported to an abstract field `E ≅ commCenter H`
it is an involutive `K`-automorphism `τ` with `B (ψ x u) v = B u (ψ (τ x) v)`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

section Adj

variable (Q : QuadraticForm K (ι → K))

/-- `Y` is the `B`-adjoint of `X` for `B = polarBilin Q`: `B (Y u) v = B u (X v)`. -/
def IsPolarAdj (X Y : Matrix ι ι K) : Prop :=
  ∀ u v, QuadraticMap.polarBilin Q (Y *ᵥ u) v = QuadraticMap.polarBilin Q u (X *ᵥ v)

variable {Q}

theorem polar_symm' (u v : ι → K) :
    QuadraticMap.polarBilin Q u v = QuadraticMap.polarBilin Q v u :=
  (Twisted.polarBilin_isSymm Q).eq u v

theorem IsPolarAdj.flip {X Y : Matrix ι ι K} (h : IsPolarAdj Q X Y) : IsPolarAdj Q Y X := fun u v => by
  rw [polar_symm' (X *ᵥ u) v, ← h v u, polar_symm']

theorem exists_polarAdj (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) (X : Matrix ι ι K) :
    ∃ Y, IsPolarAdj Q X Y := by
  have := LinearMap.BilinForm.isAdjointPairLeftAdjointOfNondegenerate
    (QuadraticMap.polarBilin Q) hnd (Matrix.toLin' X)
  refine ⟨LinearMap.toMatrix' (LinearMap.BilinForm.leftAdjointOfNondegenerate
    (QuadraticMap.polarBilin Q) hnd (Matrix.toLin' X)), fun u v => ?_⟩
  simpa using this u v

theorem IsPolarAdj.unique (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) {X Y Y' : Matrix ι ι K}
    (h : IsPolarAdj Q X Y) (h' : IsPolarAdj Q X Y') : Y = Y' := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro u
  have : Y *ᵥ u - Y' *ᵥ u = 0 := hnd.1 _ fun v => by
    rw [map_sub, LinearMap.sub_apply, h, h', sub_self]
  simpa [sub_eq_zero] using this

theorem IsPolarAdj.add {X X' Y Y' : Matrix ι ι K} (h : IsPolarAdj Q X Y) (h' : IsPolarAdj Q X' Y') :
    IsPolarAdj Q (X + X') (Y + Y') := fun u v => by
  simp only [Matrix.add_mulVec, map_add, LinearMap.add_apply, h u v, h' u v]

theorem IsPolarAdj.mul {X X' Y Y' : Matrix ι ι K} (h : IsPolarAdj Q X Y) (h' : IsPolarAdj Q X' Y') :
    IsPolarAdj Q (X * X') (Y' * Y) := fun u v => by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h', h]

theorem IsPolarAdj.smul {X Y : Matrix ι ι K} (h : IsPolarAdj Q X Y) (c : K) : IsPolarAdj Q (c • X) (c • Y) :=
  fun u v => by
  simp only [Matrix.smul_mulVec, map_smul, LinearMap.smul_apply, h u v]

theorem isPolarAdj_one : IsPolarAdj Q (1 : Matrix ι ι K) 1 := fun u v => by simp

variable (H : Subgroup (GL ι K))

theorem polar_gl_left (hH : H ≤ isomQ Q) {g : GL ι K} (hg : g ∈ H) (u w : ι → K) :
    QuadraticMap.polarBilin Q ((g : Matrix ι ι K) *ᵥ u) w =
      QuadraticMap.polarBilin Q u (((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ w) := by
  have hg' := hH hg
  have key : ∀ x y, QuadraticMap.polarBilin Q ((g : Matrix ι ι K) *ᵥ x) ((g : Matrix ι ι K) *ᵥ y)
      = QuadraticMap.polarBilin Q x y := by
    intro x y
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← Matrix.mulVec_add]
    have hq : ∀ v, Q ((g : Matrix ι ι K) *ᵥ v) = Q v := hg'
    rw [hq, hq, hq]
  have := key u (((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ w)
  rwa [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.one_mulVec] at this

/-- The adjoint of an element of the commutant lies in the commutant. -/
theorem IsPolarAdj.mem_commutant (hH : H ≤ isomQ Q) (hnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {X Y : Matrix ι ι K} (hX : X ∈ commutant H) (h : IsPolarAdj Q X Y) : Y ∈ commutant H := by
  intro g hg
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro u
  have hc : X * (((g⁻¹ : GL ι K)) : Matrix ι ι K) = ((g⁻¹ : GL ι K) : Matrix ι ι K) * X :=
    hX _ (H.inv_mem hg)
  have : (Y * (g : Matrix ι ι K)) *ᵥ u - ((g : Matrix ι ι K) * Y) *ᵥ u = 0 := hnd.1 _ fun v => by
    have e1 : QuadraticMap.polarBilin Q ((Y * (g : Matrix ι ι K)) *ᵥ u) v =
        QuadraticMap.polarBilin Q u (((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ (X *ᵥ v)) := by
      rw [← Matrix.mulVec_mulVec, h, polar_gl_left H hH hg]
    have e2 : QuadraticMap.polarBilin Q (((g : Matrix ι ι K) * Y) *ᵥ u) v =
        QuadraticMap.polarBilin Q u (X *ᵥ (((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ v)) := by
      rw [← Matrix.mulVec_mulVec, polar_gl_left H hH hg, h]
    have e3 : ((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ (X *ᵥ v) =
        X *ᵥ (((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc]
    rw [map_sub, LinearMap.sub_apply, e1, e2, e3, sub_self]
  simpa [sub_eq_zero] using this

/-- The adjoint of an element of `commCenter H` lies in `commCenter H`. -/
theorem IsPolarAdj.mem_commCenter (hH : H ≤ isomQ Q) (hnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {X Y : Matrix ι ι K} (hX : X ∈ commCenter H) (h : IsPolarAdj Q X Y) : Y ∈ commCenter H := by
  refine ⟨IsPolarAdj.mem_commutant H hH hnd hX.1 h, fun Z hZ => ?_⟩
  obtain ⟨Z', hZ'⟩ := exists_polarAdj hnd Z
  have hZ'c : Z' ∈ commutant H := IsPolarAdj.mem_commutant H hH hnd hZ hZ'
  have hXZ : X * Z' = Z' * X := hX.2 Z' hZ'c
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro u
  have : (Y * Z) *ᵥ u - (Z * Y) *ᵥ u = 0 := hnd.1 _ fun v => by
    have e1 : QuadraticMap.polarBilin Q ((Y * Z) *ᵥ u) v =
        QuadraticMap.polarBilin Q u (Z' *ᵥ (X *ᵥ v)) := by
      rw [← Matrix.mulVec_mulVec, h, hZ'.flip]
    have e2 : QuadraticMap.polarBilin Q ((Z * Y) *ᵥ u) v =
        QuadraticMap.polarBilin Q u (X *ᵥ (Z' *ᵥ v)) := by
      rw [← Matrix.mulVec_mulVec, hZ'.flip, h]
    have e3 : Z' *ᵥ (X *ᵥ v) = X *ᵥ (Z' *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hXZ]
    rw [map_sub, LinearMap.sub_apply, e1, e2, e3, sub_self]
  simpa [sub_eq_zero] using this

/-- The adjoint involution of a centre, transported to an abstract field `E ≅ commCenter H`. -/
theorem exists_tau (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) {H : Subgroup (GL ι K)}
    (hH : H ≤ isomQ Q) {E : Type*} [Field E] [Algebra K E] (ψ : E ≃ₐ[K] commCenter H) :
    ∃ τ : E ≃ₐ[K] E, (∀ x, τ (τ x) = x) ∧ ∀ x u v,
      QuadraticMap.polarBilin Q (((ψ x : commCenter H) : Matrix ι ι K) *ᵥ u) v =
        QuadraticMap.polarBilin Q u (((ψ (τ x) : commCenter H) : Matrix ι ι K) *ᵥ v) := by
  have hex : ∀ x : E, ∃ y : E, IsPolarAdj Q ((ψ x : commCenter H) : Matrix ι ι K)
      ((ψ y : commCenter H) : Matrix ι ι K) := by
    intro x
    obtain ⟨Y, hY⟩ := exists_polarAdj hnd ((ψ x : commCenter H) : Matrix ι ι K)
    have hm : Y ∈ commCenter H := hY.mem_commCenter H hH hnd (ψ x).2
    exact ⟨ψ.symm ⟨Y, hm⟩, by simpa using hY⟩
  choose f hf using hex
  have inj : ∀ {x y : E}, ((ψ x : commCenter H) : Matrix ι ι K) = ((ψ y : commCenter H) : Matrix ι ι K) →
      x = y := fun h => ψ.injective (Subtype.ext h)
  have hff : ∀ x, f (f x) = x := fun x => inj ((hf (f x)).unique hnd (hf x).flip)
  refine ⟨{ toFun := f, invFun := f, left_inv := hff, right_inv := hff,
            map_mul' := fun x y => ?_, map_add' := fun x y => ?_, commutes' := fun c => ?_ },
    hff, fun x u v => (hf x).flip u v⟩
  · show f (x * y) = f x * f y
    apply inj
    have h2 : IsPolarAdj Q ((ψ (x * y) : commCenter H) : Matrix ι ι K)
        (((ψ (f y) : commCenter H) : Matrix ι ι K) * ((ψ (f x) : commCenter H) : Matrix ι ι K)) := by
      simpa using (hf x).mul (hf y)
    have h4 := (hf (x * y)).unique hnd h2
    rw [h4, mul_comm (f x) (f y)]
    simp
  · show f (x + y) = f x + f y
    apply inj
    have h2 : IsPolarAdj Q ((ψ (x + y) : commCenter H) : Matrix ι ι K)
        (((ψ (f x) : commCenter H) : Matrix ι ι K) + ((ψ (f y) : commCenter H) : Matrix ι ι K)) := by
      simpa using (hf x).add (hf y)
    rw [(hf (x + y)).unique hnd h2]
    simp
  · show f (algebraMap K E c) = algebraMap K E c
    apply inj
    have h2 : IsPolarAdj Q ((ψ (algebraMap K E c) : commCenter H) : Matrix ι ι K)
        ((ψ (algebraMap K E c) : commCenter H) : Matrix ι ι K) := by
      rw [AlgEquiv.commutes]
      simpa [Algebra.algebraMap_eq_smul_one] using (isPolarAdj_one (Q := Q)).smul c
    exact (hf _).unique hnd h2

end Adj

end NikolovSegal.MS.Forms
