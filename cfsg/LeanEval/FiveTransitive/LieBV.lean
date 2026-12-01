module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.BV

open QuadraticMap Matrix

variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

/-- The model space `V = K² × W × K²` (coordinates `e_a`, `W`, `f_a`). -/
abbrev V2 (K : Type) [Field K] (W : Type) [AddCommGroup W] [Module K W] :=
  (Fin 2 → K) × W × (Fin 2 → K)

/-- The quadratic form `p·r + Q_W(w)`. -/
@[expose] def Qv (QW : QuadraticForm K W) (x : V2 K W) : K :=
  x.1 0 * x.2.2 0 + x.1 1 * x.2.2 1 + QW x.2.1

/-- `J r = (r₁, -r₀)`. -/
@[expose] def Jv (r : Fin 2 → K) : Fin 2 → K := ![r 1, -r 0]

variable (QW : QuadraticForm K W)

/-- The Heisenberg-type map `g_{u,s} = exp(N)`, `N x = Σ r_a u_a - Σ B(x,u_a) e_a + s (r₁ e₀ - r₀ e₁)`. -/
@[expose] noncomputable def gMap (u : Fin 2 → W) (s : K) : V2 K W →ₗ[K] V2 K W where
  toFun x := (fun a => x.1 a - polar QW x.2.1 (u a) + s * Jv x.2.2 a -
      (2 : K)⁻¹ * (x.2.2 0 * polar QW (u 0) (u a) + x.2.2 1 * polar QW (u 1) (u a)),
    x.2.1 + x.2.2 0 • u 0 + x.2.2 1 • u 1, x.2.2)
  map_add' x y := by
    refine Prod.ext (funext fun a => ?_) (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Pi.add_apply, Prod.snd_add, Jv, QuadraticMap.polar_add_left]
      fin_cases a <;> simp <;> ring
    · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, add_smul]; abel
    · rfl
  map_smul' c x := by
    refine Prod.ext (funext fun a => ?_) (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Jv,
        QuadraticMap.polar_smul_left, RingHom.id_apply]
      fin_cases a <;> simp <;> ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul,
        RingHom.id_apply]
    · rfl

/-- The symplectic-type cocycle. -/
@[expose] def kap (u u' : Fin 2 → W) : K := polar QW (u 1) (u' 0) - polar QW (u' 1) (u 0)

theorem gMap_apply (u : Fin 2 → W) (s : K) (x : V2 K W) :
    gMap QW u s x = (fun a => x.1 a - polar QW x.2.1 (u a) + s * Jv x.2.2 a -
      (2 : K)⁻¹ * (x.2.2 0 * polar QW (u 0) (u a) + x.2.2 1 * polar QW (u 1) (u a)),
    x.2.1 + x.2.2 0 • u 0 + x.2.2 1 • u 1, x.2.2) := rfl

theorem gMap_mul (hK : (2 : K) ≠ 0) (u u' : Fin 2 → W) (s s' : K) :
    (gMap QW u s).comp (gMap QW u' s') = gMap QW (u + u') (s + s' + (2 : K)⁻¹ * kap QW u u') := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply]
  refine Prod.ext (funext fun a => ?_) (Prod.ext ?_ ?_)
  · simp only [gMap_apply, Jv, kap, Pi.add_apply, QuadraticMap.polar_add_left,
      QuadraticMap.polar_add_right, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      smul_eq_mul]
    fin_cases a <;> simp [QuadraticMap.polar_comm QW (u' 0) (u 0), QuadraticMap.polar_comm QW (u' 1) (u 1),
      QuadraticMap.polar_comm QW (u' 0) (u 1), QuadraticMap.polar_comm QW (u' 1) (u 0)] <;> field_simp <;> ring
  · simp only [gMap_apply, Pi.add_apply, smul_add, add_smul]; abel
  · rfl

theorem gMap_zero : gMap QW (0 : Fin 2 → W) (0 : K) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  refine Prod.ext (funext fun a => ?_) (Prod.ext ?_ ?_)
  · simp [gMap_apply]
  · simp [gMap_apply]
  · rfl

theorem kap_neg (u : Fin 2 → W) : kap QW u (-u) = 0 := by
  simp [kap, QuadraticMap.polar_neg_right, QuadraticMap.polar_neg_left]

theorem gMap_inv (hK : (2 : K) ≠ 0) (u : Fin 2 → W) (s : K) :
    (gMap QW u s).comp (gMap QW (-u) (-s)) = LinearMap.id := by
  rw [gMap_mul QW hK, kap_neg]
  have : s + -s + (2 : K)⁻¹ * 0 = 0 := by ring
  rw [this, add_neg_cancel, gMap_zero]

theorem Qv_gMap (hK : (2 : K) ≠ 0) (u : Fin 2 → W) (s : K) (x : V2 K W) :
    Qv QW (gMap QW u s x) = Qv QW x := by
  simp only [Qv, gMap_apply, Jv]
  have h1 := QuadraticMap.map_add QW (x.2.1 + x.2.2 0 • u 0) (x.2.2 1 • u 1)
  have h2 := QuadraticMap.map_add QW x.2.1 (x.2.2 0 • u 0)
  rw [h1, h2]
  simp only [QuadraticMap.map_smul, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, QuadraticMap.polar_self, nsmul_eq_mul]
  simp [QuadraticMap.polar_comm QW (u 1) (u 0), QuadraticMap.polar_comm QW (u 0) x.2.1,
    QuadraticMap.polar_comm QW (u 1) x.2.1]
  field_simp
  ring

variable (hK : (2 : K) ≠ 0)

/-- `g_{u,s}` as a linear automorphism. -/
@[expose] noncomputable def gEquiv (u : Fin 2 → W) (s : K) : V2 K W ≃ₗ[K] V2 K W :=
  LinearEquiv.ofLinear (gMap QW u s) (gMap QW (-u) (-s)) (gMap_inv QW hK u s) (by
    have := gMap_inv QW hK (-u) (-s)
    simpa using this)

theorem gEquiv_apply (u : Fin 2 → W) (s : K) (x : V2 K W) :
    gEquiv QW hK u s x = gMap QW u s x := rfl

theorem gEquiv_mul (u u' : Fin 2 → W) (s s' : K) :
    gEquiv QW hK u s * gEquiv QW hK u' s' =
      gEquiv QW hK (u + u') (s + s' + (2 : K)⁻¹ * kap QW u u') := by
  apply LinearEquiv.toLinearMap_injective
  exact gMap_mul QW hK u u' s s'

theorem gEquiv_zero : gEquiv QW hK (0 : Fin 2 → W) (0 : K) = 1 := by
  apply LinearEquiv.toLinearMap_injective
  exact gMap_zero QW

theorem gEquiv_inv (u : Fin 2 → W) (s : K) : (gEquiv QW hK u s)⁻¹ = gEquiv QW hK (-u) (-s) := by
  rw [inv_eq_iff_mul_eq_one, gEquiv_mul, kap_neg]
  have : s + -s + (2 : K)⁻¹ * 0 = 0 := by ring
  rw [this, add_neg_cancel, gEquiv_zero]

theorem kap_self (u : Fin 2 → W) : kap QW u u = 0 := by
  simp [kap, QuadraticMap.polar_comm QW (u 1) (u 0)]

theorem kap_antisymm (u u' : Fin 2 → W) : kap QW u' u = - kap QW u u' := by
  simp only [kap]
  rw [QuadraticMap.polar_comm QW (u' 1) (u 0)]
  ring

/-- The commutator of two elements of the Heisenberg group is central. -/
theorem gEquiv_comm (u u' : Fin 2 → W) (s s' : K) :
    gEquiv QW hK u s * gEquiv QW hK u' s' * (gEquiv QW hK u s)⁻¹ * (gEquiv QW hK u' s')⁻¹ =
      gEquiv QW hK 0 (kap QW u u') := by
  rw [gEquiv_inv, gEquiv_inv, gEquiv_mul, gEquiv_mul, gEquiv_mul]
  congr 1
  · ext a; simp
  · simp only [kap, Pi.add_apply, Pi.neg_apply, QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
      QuadraticMap.polar_neg_left, QuadraticMap.polar_neg_right]
    simp [QuadraticMap.polar_comm QW (u' 0) (u 0), QuadraticMap.polar_comm QW (u' 1) (u 1),
      QuadraticMap.polar_comm QW (u' 0) (u 1), QuadraticMap.polar_comm QW (u' 1) (u 0)]
    field_simp
    ring

theorem gEquiv_injective {u u' : Fin 2 → W} {s s' : K}
    (h : gEquiv QW hK u s = gEquiv QW hK u' s') : u = u' ∧ s = s' := by
  have hx : ∀ x, gMap QW u s x = gMap QW u' s' x := fun x => by
    have := congrArg (fun g : V2 K W ≃ₗ[K] V2 K W => g x) h
    exact this
  have hu : u = u' := by
    funext a
    have := congrArg (fun y : V2 K W => y.2.1) (hx (0, 0, Pi.single a 1))
    fin_cases a <;> simpa [gMap_apply] using this
  subst hu
  refine ⟨rfl, ?_⟩
  have := congrArg (fun y : V2 K W => y.1 1) (hx (0, 0, Pi.single 0 1))
  simpa [gMap_apply, Jv] using this

theorem kap_zero_left (u : Fin 2 → W) : kap QW 0 u = 0 := by
  simp [kap]

theorem kap_zero_right (u : Fin 2 → W) : kap QW u 0 = 0 := by
  simp [kap]

/-- The Heisenberg group `E`. -/
@[expose] noncomputable def Eg : Subgroup (V2 K W ≃ₗ[K] V2 K W) where
  carrier := {g | ∃ u s, g = gEquiv QW hK u s}
  one_mem' := ⟨0, 0, (gEquiv_zero QW hK).symm⟩
  mul_mem' := by
    rintro _ _ ⟨u, s, rfl⟩ ⟨u', s', rfl⟩
    exact ⟨_, _, gEquiv_mul QW hK u u' s s'⟩
  inv_mem' := by
    rintro _ ⟨u, s, rfl⟩
    exact ⟨-u, -s, gEquiv_inv QW hK u s⟩

/-- Its centre `Z`. -/
@[expose] noncomputable def Zg : Subgroup (V2 K W ≃ₗ[K] V2 K W) where
  carrier := {g | ∃ s, g = gEquiv QW hK 0 s}
  one_mem' := ⟨0, (gEquiv_zero QW hK).symm⟩
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨s', rfl⟩
    refine ⟨s + s', ?_⟩
    rw [gEquiv_mul, add_zero, kap_zero_left]; simp
  inv_mem' := by
    rintro _ ⟨s, rfl⟩
    exact ⟨-s, by rw [gEquiv_inv]; simp⟩

theorem Zg_le_Eg : Zg QW hK ≤ Eg QW hK := by
  rintro _ ⟨s, rfl⟩
  exact ⟨0, s, rfl⟩

theorem mem_Eg {g : V2 K W ≃ₗ[K] V2 K W} : g ∈ Eg QW hK ↔ ∃ u s, g = gEquiv QW hK u s := Iff.rfl

theorem mem_Zg {g : V2 K W ≃ₗ[K] V2 K W} : g ∈ Zg QW hK ↔ ∃ s, g = gEquiv QW hK 0 s := Iff.rfl

theorem comm_mem_Zg {a b : V2 K W ≃ₗ[K] V2 K W} (ha : a ∈ Eg QW hK) (hb : b ∈ Eg QW hK) :
    a * b * a⁻¹ * b⁻¹ ∈ Zg QW hK := by
  obtain ⟨u, s, rfl⟩ := ha
  obtain ⟨u', s', rfl⟩ := hb
  rw [gEquiv_comm]
  exact ⟨_, rfl⟩

theorem Eg_comm_Zg {a z : V2 K W ≃ₗ[K] V2 K W} (ha : a ∈ Eg QW hK) (hz : z ∈ Zg QW hK) :
    a * z * a⁻¹ = z := by
  obtain ⟨u, s, rfl⟩ := ha
  obtain ⟨t, rfl⟩ := hz
  have := gEquiv_comm QW hK u 0 s t
  rw [kap_zero_right, gEquiv_zero] at this
  exact mul_inv_eq_one.mp this

theorem card_Eg [Finite K] [Finite W] : Nat.card (Eg QW hK) = Nat.card W ^ 2 * Nat.card K := by
  have hb : Function.Bijective (fun p : (Fin 2 → W) × K => (⟨gEquiv QW hK p.1 p.2, ⟨p.1, p.2, rfl⟩⟩ : Eg QW hK)) := by
    constructor
    · intro p q h
      have := gEquiv_injective QW hK (congrArg Subtype.val h)
      exact Prod.ext this.1 this.2
    · rintro ⟨g, u, s, rfl⟩
      exact ⟨(u, s), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_prod, Nat.card_fun]
  simp [pow_two]

theorem card_Zg [Finite K] : Nat.card (Zg QW hK) = Nat.card K := by
  have hb : Function.Bijective (fun s : K => (⟨gEquiv QW hK 0 s, ⟨s, rfl⟩⟩ : Zg QW hK)) := by
    constructor
    · intro p q h
      exact (gEquiv_injective QW hK (congrArg Subtype.val h)).2
    · rintro ⟨g, s, rfl⟩
      exact ⟨s, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hb)).symm

section Levi

/-- The matrix acting on `r` (inverse transpose of `γ`, for `γ ∈ SL₂`). -/
@[expose] def rmat (γ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of ![![(γ : Matrix (Fin 2) (Fin 2) K) 1 1, -(γ : Matrix (Fin 2) (Fin 2) K) 1 0],
     ![-(γ : Matrix (Fin 2) (Fin 2) K) 0 1, (γ : Matrix (Fin 2) (Fin 2) K) 0 0]]

/-- The Levi element `(γ, ℓ)`. -/
@[expose] noncomputable def Lmap (γ : Matrix.SpecialLinearGroup (Fin 2) K) (ℓ : W ≃ₗ[K] W) :
    V2 K W →ₗ[K] V2 K W :=
  LinearMap.prodMap (Matrix.mulVecLin (γ : Matrix (Fin 2) (Fin 2) K))
    (LinearMap.prodMap ℓ.toLinearMap (Matrix.mulVecLin (rmat γ)))

/-- The transformed vector pair. -/
@[expose] noncomputable def uLevi (γ : Matrix.SpecialLinearGroup (Fin 2) K) (ℓ : W ≃ₗ[K] W)
    (u : Fin 2 → W) : Fin 2 → W :=
  fun b => (γ : Matrix (Fin 2) (Fin 2) K) b 0 • ℓ (u 0) + (γ : Matrix (Fin 2) (Fin 2) K) b 1 • ℓ (u 1)

theorem Lmap_apply (γ : Matrix.SpecialLinearGroup (Fin 2) K) (ℓ : W ≃ₗ[K] W) (x : V2 K W) :
    Lmap γ ℓ x = ((γ : Matrix (Fin 2) (Fin 2) K) *ᵥ x.1, ℓ x.2.1, rmat γ *ᵥ x.2.2) := rfl

theorem Lmap_gMap (γ : Matrix.SpecialLinearGroup (Fin 2) K) (ℓ : W ≃ₗ[K] W)
    (hℓ : ∀ w, QW (ℓ w) = QW w) (u : Fin 2 → W) (s : K) (x : V2 K W) :
    Lmap γ ℓ (gMap QW u s x) = gMap QW (uLevi γ ℓ u) s (Lmap γ ℓ x) := by
  have hdet : (γ : Matrix (Fin 2) (Fin 2) K) 0 0 * (γ : Matrix (Fin 2) (Fin 2) K) 1 1 -
      (γ : Matrix (Fin 2) (Fin 2) K) 0 1 * (γ : Matrix (Fin 2) (Fin 2) K) 1 0 = 1 := by
    have := γ.2
    rw [Matrix.det_fin_two] at this
    exact this
  have hpol : ∀ x y, polar QW (ℓ x) (ℓ y) = polar QW x y := fun x y => by
    simp only [QuadraticMap.polar, ← map_add, hℓ]
  have hc := QuadraticMap.polar_comm QW (u 1) (u 0)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp [Lmap_apply, gMap_apply, uLevi, rmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Jv, hpol, hc,
        QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_add_left,
        QuadraticMap.polar_smul_left]
      linear_combination (2⁻¹ * (x.2.2 0 * (2 * QW (u 0) * (γ : Matrix (Fin 2) (Fin 2) K) 0 0 +
          polar QW (u 0) (u 1) * (γ : Matrix (Fin 2) (Fin 2) K) 0 1) +
          x.2.2 1 * ((γ : Matrix (Fin 2) (Fin 2) K) 0 0 * polar QW (u 0) (u 1) +
          2 * QW (u 1) * (γ : Matrix (Fin 2) (Fin 2) K) 0 1))) * hdet
    · simp [Lmap_apply, gMap_apply, uLevi, rmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Jv, hpol, hc,
        QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_add_left,
        QuadraticMap.polar_smul_left]
      linear_combination (2⁻¹ * (x.2.2 0 * (2 * QW (u 0) * (γ : Matrix (Fin 2) (Fin 2) K) 1 0 +
          polar QW (u 0) (u 1) * (γ : Matrix (Fin 2) (Fin 2) K) 1 1) +
          x.2.2 1 * ((γ : Matrix (Fin 2) (Fin 2) K) 1 0 * polar QW (u 0) (u 1) +
          2 * QW (u 1) * (γ : Matrix (Fin 2) (Fin 2) K) 1 1))) * hdet
  · have k0 : ((γ : Matrix (Fin 2) (Fin 2) K) 0 0 * (γ : Matrix (Fin 2) (Fin 2) K) 1 1 -
        (γ : Matrix (Fin 2) (Fin 2) K) 0 1 * (γ : Matrix (Fin 2) (Fin 2) K) 1 0) • (x.2.2 0 • ℓ (u 0)) =
        x.2.2 0 • ℓ (u 0) := by rw [hdet, one_smul]
    have k1 : ((γ : Matrix (Fin 2) (Fin 2) K) 0 0 * (γ : Matrix (Fin 2) (Fin 2) K) 1 1 -
        (γ : Matrix (Fin 2) (Fin 2) K) 0 1 * (γ : Matrix (Fin 2) (Fin 2) K) 1 0) • (x.2.2 1 • ℓ (u 1)) =
        x.2.2 1 • ℓ (u 1) := by rw [hdet, one_smul]
    simp only [Lmap_apply, gMap_apply, uLevi, rmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul]
    linear_combination (norm := module) (-1 : K) • k0 + (-1 : K) • k1
  · rfl

theorem rmat_mul (γ γ' : Matrix.SpecialLinearGroup (Fin 2) K) :
    rmat (γ * γ') = rmat γ * rmat γ' := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_mul] <;> ring

theorem rmat_one : rmat (1 : Matrix.SpecialLinearGroup (Fin 2) K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rmat, Matrix.one_apply]

theorem Lmap_mul (γ γ' : Matrix.SpecialLinearGroup (Fin 2) K) (ℓ ℓ' : W ≃ₗ[K] W) :
    (Lmap γ ℓ).comp (Lmap γ' ℓ') = Lmap (γ * γ') (ℓ * ℓ') := by
  apply LinearMap.ext
  intro x
  simp [Lmap_apply, rmat_mul, Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]

theorem Lmap_one : Lmap (1 : Matrix.SpecialLinearGroup (Fin 2) K) (1 : W ≃ₗ[K] W) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp [Lmap_apply, rmat_one]

/-- The Levi element as an automorphism. -/
@[expose] noncomputable def Lequiv (γ : Matrix.SpecialLinearGroup (Fin 2) K) (ℓ : W ≃ₗ[K] W) :
    V2 K W ≃ₗ[K] V2 K W :=
  LinearEquiv.ofLinear (Lmap γ ℓ) (Lmap γ⁻¹ ℓ⁻¹)
    (by rw [Lmap_mul]; simpa using Lmap_one)
    (by rw [Lmap_mul]; simpa using Lmap_one)

theorem Lequiv_apply (γ : Matrix.SpecialLinearGroup (Fin 2) K) (ℓ : W ≃ₗ[K] W) (x : V2 K W) :
    Lequiv γ ℓ x = Lmap γ ℓ x := rfl

theorem Lequiv_mul (γ γ' : Matrix.SpecialLinearGroup (Fin 2) K) (ℓ ℓ' : W ≃ₗ[K] W) :
    Lequiv γ ℓ * Lequiv γ' ℓ' = Lequiv (γ * γ') (ℓ * ℓ') := by
  apply LinearEquiv.toLinearMap_injective
  exact Lmap_mul γ γ' ℓ ℓ'

theorem Lequiv_one : Lequiv (1 : Matrix.SpecialLinearGroup (Fin 2) K) (1 : W ≃ₗ[K] W) = 1 := by
  apply LinearEquiv.toLinearMap_injective
  exact Lmap_one

theorem Qv_Lmap (γ : Matrix.SpecialLinearGroup (Fin 2) K) (ℓ : W ≃ₗ[K] W)
    (hℓ : ∀ w, QW (ℓ w) = QW w) (x : V2 K W) : Qv QW (Lmap γ ℓ x) = Qv QW x := by
  have hdet : (γ : Matrix (Fin 2) (Fin 2) K) 0 0 * (γ : Matrix (Fin 2) (Fin 2) K) 1 1 -
      (γ : Matrix (Fin 2) (Fin 2) K) 0 1 * (γ : Matrix (Fin 2) (Fin 2) K) 1 0 = 1 := by
    have := γ.2
    rw [Matrix.det_fin_two] at this
    exact this
  simp only [Qv, Lmap_apply, hℓ, rmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (x.1 0 * x.2.2 0 + x.1 1 * x.2.2 1) * hdet

theorem Lequiv_conj (γ : Matrix.SpecialLinearGroup (Fin 2) K) (ℓ : W ≃ₗ[K] W)
    (hℓ : ∀ w, QW (ℓ w) = QW w) (u : Fin 2 → W) (s : K) :
    Lequiv γ ℓ * gEquiv QW hK u s * (Lequiv γ ℓ)⁻¹ = gEquiv QW hK (uLevi γ ℓ u) s := by
  rw [mul_inv_eq_iff_eq_mul]
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext
  intro x
  exact Lmap_gMap QW γ ℓ hℓ u s x

end Levi

theorem kap_add_right (u u' u'' : Fin 2 → W) : kap QW u (u' + u'') = kap QW u u' + kap QW u u'' := by
  simp only [kap, Pi.add_apply, QuadraticMap.polar_add_right, QuadraticMap.polar_add_left]; ring

theorem kap_add_left (u u' u'' : Fin 2 → W) : kap QW (u + u') u'' = kap QW u u'' + kap QW u' u'' := by
  simp only [kap, Pi.add_apply, QuadraticMap.polar_add_right, QuadraticMap.polar_add_left]; ring

theorem kap_smul_right (c : K) (u u' : Fin 2 → W) : kap QW u (c • u') = c * kap QW u u' := by
  simp only [kap, Pi.smul_apply, QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_left]; ring

theorem kap_neg_right (u u' : Fin 2 → W) : kap QW u (-u') = - kap QW u u' := by
  simp only [kap, Pi.neg_apply, QuadraticMap.polar_neg_right, QuadraticMap.polar_neg_left]; ring

end CFSG.Applications.LeanEval.FiveTransitive.BV
