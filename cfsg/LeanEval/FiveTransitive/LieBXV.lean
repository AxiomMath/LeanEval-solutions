module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

/-! Characteristic-free version of the Heisenberg model `V = K² × W × K²` (no division by 2): the
parametrisation of the group `E` uses the non-symmetric cocycle `β(u₁, u'₀)`. -/

namespace CFSG.Applications.LeanEval.FiveTransitive.BX

open QuadraticMap Matrix

variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

/-- The model space `V = K² × W × K²` (coordinates `e_a`, `W`, `f_a`). -/
abbrev V2 (K : Type) [Field K] (W : Type) [AddCommGroup W] [Module K W] :=
  (Fin 2 → K) × W × (Fin 2 → K)

/-- The quadratic form `p·r + Q_W(w)`. -/
@[expose] def Qv (QW : QuadraticForm K W) (x : V2 K W) : K :=
  x.1 0 * x.2.2 0 + x.1 1 * x.2.2 1 + QW x.2.1

variable (QW : QuadraticForm K W)

/-- `g_{u,s}` (char-free): `w ↦ w + r₀u₀ + r₁u₁`,
`p₀ ↦ p₀ - β(w,u₀) - Q(u₀) r₀ + (s - β(u₀,u₁)) r₁`, `p₁ ↦ p₁ - β(w,u₁) - Q(u₁) r₁ - s r₀`. -/
@[expose] noncomputable def gMap (u : Fin 2 → W) (s : K) : V2 K W →ₗ[K] V2 K W where
  toFun x := (![x.1 0 - polar QW x.2.1 (u 0) - QW (u 0) * x.2.2 0 + (s - polar QW (u 0) (u 1)) * x.2.2 1,
      x.1 1 - polar QW x.2.1 (u 1) - QW (u 1) * x.2.2 1 - s * x.2.2 0],
    x.2.1 + x.2.2 0 • u 0 + x.2.2 1 • u 1, x.2.2)
  map_add' x y := by
    refine Prod.ext (funext fun a => ?_) (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Pi.add_apply, Prod.snd_add, QuadraticMap.polar_add_left]
      fin_cases a <;> simp <;> ring
    · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, add_smul]; abel
    · rfl
  map_smul' c x := by
    refine Prod.ext (funext fun a => ?_) (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        QuadraticMap.polar_smul_left, RingHom.id_apply]
      fin_cases a <;> simp <;> ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul,
        RingHom.id_apply]
    · rfl

theorem gMap_apply (u : Fin 2 → W) (s : K) (x : V2 K W) :
    gMap QW u s x = (![x.1 0 - polar QW x.2.1 (u 0) - QW (u 0) * x.2.2 0 + (s - polar QW (u 0) (u 1)) * x.2.2 1,
      x.1 1 - polar QW x.2.1 (u 1) - QW (u 1) * x.2.2 1 - s * x.2.2 0],
    x.2.1 + x.2.2 0 • u 0 + x.2.2 1 • u 1, x.2.2) := rfl

/-- The cocycle `β(u₁, u'₀)`. -/
@[expose] def cc (u u' : Fin 2 → W) : K := polar QW (u 1) (u' 0)

/-- The symplectic commutator pairing. -/
@[expose] def kap (u u' : Fin 2 → W) : K := polar QW (u 1) (u' 0) - polar QW (u' 1) (u 0)

theorem gMap_mul (u u' : Fin 2 → W) (s s' : K) :
    (gMap QW u s).comp (gMap QW u' s') = gMap QW (u + u') (s + s' + cc QW u u') := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply]
  have hq0 := QuadraticMap.map_add QW (u 0) (u' 0)
  have hq1 := QuadraticMap.map_add QW (u 1) (u' 1)
  refine Prod.ext (funext fun a => ?_) (Prod.ext ?_ ?_)
  · simp only [gMap_apply, cc, Pi.add_apply, QuadraticMap.polar_add_left,
      QuadraticMap.polar_add_right, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      smul_eq_mul]
    fin_cases a <;> simp [hq0, hq1, QuadraticMap.polar_comm QW (u' 0) (u 0),
      QuadraticMap.polar_comm QW (u' 1) (u 1),
      QuadraticMap.polar_comm QW (u' 0) (u 1), QuadraticMap.polar_comm QW (u' 1) (u 0)] <;> ring
  · simp only [gMap_apply, Pi.add_apply, smul_add, add_smul]; abel
  · rfl

theorem gMap_zero : gMap QW (0 : Fin 2 → W) (0 : K) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  refine Prod.ext (funext fun a => ?_) (Prod.ext ?_ ?_)
  · fin_cases a <;> simp [gMap_apply]
  · simp [gMap_apply]
  · rfl

/-- The parameter of the inverse. -/
@[expose] def sinv (u : Fin 2 → W) (s : K) : K := -s + polar QW (u 1) (u 0)

theorem cc_neg_right (u : Fin 2 → W) : cc QW u (-u) = - polar QW (u 1) (u 0) := by
  simp [cc, QuadraticMap.polar_neg_right]

theorem cc_neg_left (u : Fin 2 → W) : cc QW (-u) u = - polar QW (u 1) (u 0) := by
  simp [cc, QuadraticMap.polar_neg_left]

theorem gMap_inv_right (u : Fin 2 → W) (s : K) :
    (gMap QW u s).comp (gMap QW (-u) (sinv QW u s)) = LinearMap.id := by
  rw [gMap_mul, cc_neg_right]
  have : s + sinv QW u s + -polar QW (u 1) (u 0) = 0 := by simp [sinv]
  rw [this, add_neg_cancel, gMap_zero]

theorem gMap_inv_left (u : Fin 2 → W) (s : K) :
    (gMap QW (-u) (sinv QW u s)).comp (gMap QW u s) = LinearMap.id := by
  rw [gMap_mul, cc_neg_left]
  have : sinv QW u s + s + -polar QW (u 1) (u 0) = 0 := by simp [sinv]
  rw [this, neg_add_cancel, gMap_zero]

theorem Qv_gMap (u : Fin 2 → W) (s : K) (x : V2 K W) :
    Qv QW (gMap QW u s x) = Qv QW x := by
  simp only [Qv, gMap_apply]
  have h1 := QuadraticMap.map_add QW (x.2.1 + x.2.2 0 • u 0) (x.2.2 1 • u 1)
  have h2 := QuadraticMap.map_add QW x.2.1 (x.2.2 0 • u 0)
  rw [h1, h2]
  simp only [QuadraticMap.map_smul, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, smul_eq_mul]
  simp [QuadraticMap.polar_comm QW (u 1) (u 0), QuadraticMap.polar_comm QW (u 0) x.2.1,
    QuadraticMap.polar_comm QW (u 1) x.2.1]
  ring

/-- `g_{u,s}` as a linear automorphism. -/
@[expose] noncomputable def gEquiv (u : Fin 2 → W) (s : K) : V2 K W ≃ₗ[K] V2 K W :=
  LinearEquiv.ofLinear (gMap QW u s) (gMap QW (-u) (sinv QW u s)) (gMap_inv_right QW u s)
    (gMap_inv_left QW u s)

theorem gEquiv_apply (u : Fin 2 → W) (s : K) (x : V2 K W) :
    gEquiv QW u s x = gMap QW u s x := rfl

theorem gEquiv_mul (u u' : Fin 2 → W) (s s' : K) :
    gEquiv QW u s * gEquiv QW u' s' = gEquiv QW (u + u') (s + s' + cc QW u u') := by
  apply LinearEquiv.toLinearMap_injective
  exact gMap_mul QW u u' s s'

theorem gEquiv_zero : gEquiv QW (0 : Fin 2 → W) (0 : K) = 1 := by
  apply LinearEquiv.toLinearMap_injective
  exact gMap_zero QW

theorem gEquiv_inv (u : Fin 2 → W) (s : K) :
    (gEquiv QW u s)⁻¹ = gEquiv QW (-u) (sinv QW u s) := by
  rw [inv_eq_iff_mul_eq_one]
  apply LinearEquiv.toLinearMap_injective
  exact gMap_inv_right QW u s

theorem kap_self (u : Fin 2 → W) : kap QW u u = 0 := by
  simp [kap, QuadraticMap.polar_comm QW (u 1) (u 0)]

theorem kap_antisymm (u u' : Fin 2 → W) : kap QW u' u = - kap QW u u' := by
  simp only [kap]
  rw [QuadraticMap.polar_comm QW (u' 1) (u 0)]
  ring

theorem kap_zero_left (u : Fin 2 → W) : kap QW 0 u = 0 := by
  simp [kap]

theorem kap_zero_right (u : Fin 2 → W) : kap QW u 0 = 0 := by
  simp [kap]

theorem kap_add_right (u u' u'' : Fin 2 → W) : kap QW u (u' + u'') = kap QW u u' + kap QW u u'' := by
  simp only [kap, Pi.add_apply, QuadraticMap.polar_add_right, QuadraticMap.polar_add_left]; ring

theorem kap_add_left (u u' u'' : Fin 2 → W) : kap QW (u + u') u'' = kap QW u u'' + kap QW u' u'' := by
  simp only [kap, Pi.add_apply, QuadraticMap.polar_add_right, QuadraticMap.polar_add_left]; ring

theorem kap_smul_right (c : K) (u u' : Fin 2 → W) : kap QW u (c • u') = c * kap QW u u' := by
  simp only [kap, Pi.smul_apply, QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_left]; ring

theorem kap_neg_right (u u' : Fin 2 → W) : kap QW u (-u') = - kap QW u u' := by
  simp only [kap, Pi.neg_apply, QuadraticMap.polar_neg_right, QuadraticMap.polar_neg_left]; ring

theorem gEquiv_comm (u u' : Fin 2 → W) (s s' : K) :
    gEquiv QW u s * gEquiv QW u' s' * (gEquiv QW u s)⁻¹ * (gEquiv QW u' s')⁻¹ =
      gEquiv QW 0 (kap QW u u') := by
  have e : gEquiv QW u s * gEquiv QW u' s' * (gEquiv QW u s)⁻¹ * (gEquiv QW u' s')⁻¹ =
      (gEquiv QW u s * gEquiv QW u' s') * (gEquiv QW u' s' * gEquiv QW u s)⁻¹ := by group
  rw [e, gEquiv_mul, gEquiv_mul, gEquiv_inv, gEquiv_mul]
  congr 1
  · ext a; simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]; abel
  · simp only [sinv, cc, kap, Pi.add_apply, Pi.neg_apply, QuadraticMap.polar_add_left,
      QuadraticMap.polar_add_right, QuadraticMap.polar_neg_left, QuadraticMap.polar_neg_right]
    simp [QuadraticMap.polar_comm QW (u' 0) (u 0), QuadraticMap.polar_comm QW (u' 1) (u 1),
      QuadraticMap.polar_comm QW (u' 0) (u 1), QuadraticMap.polar_comm QW (u' 1) (u 0)]
    ring

theorem gEquiv_injective {u u' : Fin 2 → W} {s s' : K}
    (h : gEquiv QW u s = gEquiv QW u' s') : u = u' ∧ s = s' := by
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
  simpa [gMap_apply] using this

/-- The Heisenberg group `E`. -/
@[expose] noncomputable def Eg : Subgroup (V2 K W ≃ₗ[K] V2 K W) where
  carrier := {g | ∃ u s, g = gEquiv QW u s}
  one_mem' := ⟨0, 0, (gEquiv_zero QW).symm⟩
  mul_mem' := by
    rintro _ _ ⟨u, s, rfl⟩ ⟨u', s', rfl⟩
    exact ⟨_, _, gEquiv_mul QW u u' s s'⟩
  inv_mem' := by
    rintro _ ⟨u, s, rfl⟩
    exact ⟨-u, _, gEquiv_inv QW u s⟩

theorem cc_zero_left (u : Fin 2 → W) : cc QW 0 u = 0 := by simp [cc]
theorem cc_zero_right (u : Fin 2 → W) : cc QW u 0 = 0 := by simp [cc]

/-- Its centre `Z`. -/
@[expose] noncomputable def Zg : Subgroup (V2 K W ≃ₗ[K] V2 K W) where
  carrier := {g | ∃ s, g = gEquiv QW 0 s}
  one_mem' := ⟨0, (gEquiv_zero QW).symm⟩
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨s', rfl⟩
    refine ⟨s + s', ?_⟩
    rw [gEquiv_mul, add_zero, cc_zero_left]; simp
  inv_mem' := by
    rintro _ ⟨s, rfl⟩
    refine ⟨-s, ?_⟩
    rw [gEquiv_inv]
    simp [sinv]

theorem Zg_le_Eg : Zg QW ≤ Eg QW := by
  rintro _ ⟨s, rfl⟩
  exact ⟨0, s, rfl⟩

theorem mem_Eg {g : V2 K W ≃ₗ[K] V2 K W} : g ∈ Eg QW ↔ ∃ u s, g = gEquiv QW u s := Iff.rfl

theorem mem_Zg {g : V2 K W ≃ₗ[K] V2 K W} : g ∈ Zg QW ↔ ∃ s, g = gEquiv QW 0 s := Iff.rfl

theorem comm_mem_Zg {a b : V2 K W ≃ₗ[K] V2 K W} (ha : a ∈ Eg QW) (hb : b ∈ Eg QW) :
    a * b * a⁻¹ * b⁻¹ ∈ Zg QW := by
  obtain ⟨u, s, rfl⟩ := ha
  obtain ⟨u', s', rfl⟩ := hb
  rw [gEquiv_comm]
  exact ⟨_, rfl⟩

theorem Eg_comm_Zg {a z : V2 K W ≃ₗ[K] V2 K W} (ha : a ∈ Eg QW) (hz : z ∈ Zg QW) :
    a * z * a⁻¹ = z := by
  obtain ⟨u, s, rfl⟩ := ha
  obtain ⟨t, rfl⟩ := hz
  have := gEquiv_comm QW u 0 s t
  rw [kap_zero_right, gEquiv_zero] at this
  exact mul_inv_eq_one.mp this

theorem card_Eg [Finite K] [Finite W] : Nat.card (Eg QW) = Nat.card W ^ 2 * Nat.card K := by
  have hb : Function.Bijective (fun p : (Fin 2 → W) × K => (⟨gEquiv QW p.1 p.2, ⟨p.1, p.2, rfl⟩⟩ : Eg QW)) := by
    constructor
    · intro p q h
      have := gEquiv_injective QW (congrArg Subtype.val h)
      exact Prod.ext this.1 this.2
    · rintro ⟨g, u, s, rfl⟩
      exact ⟨(u, s), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_prod, Nat.card_fun]
  simp [pow_two]

theorem card_Zg [Finite K] : Nat.card (Zg QW) = Nat.card K := by
  have hb : Function.Bijective (fun s : K => (⟨gEquiv QW 0 s, ⟨s, rfl⟩⟩ : Zg QW)) := by
    constructor
    · intro p q h
      exact (gEquiv_injective QW (congrArg Subtype.val h)).2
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

/-- The new central parameter after the Levi twist. -/
@[expose] def sLevi (γ : Matrix.SpecialLinearGroup (Fin 2) K) (u : Fin 2 → W) (s : K) : K :=
  s + (γ : Matrix (Fin 2) (Fin 2) K) 0 0 * (γ : Matrix (Fin 2) (Fin 2) K) 1 0 * QW (u 0) +
    (γ : Matrix (Fin 2) (Fin 2) K) 0 1 * (γ : Matrix (Fin 2) (Fin 2) K) 1 1 * QW (u 1) +
    (γ : Matrix (Fin 2) (Fin 2) K) 0 1 * (γ : Matrix (Fin 2) (Fin 2) K) 1 0 * polar QW (u 0) (u 1)

theorem QW_uLevi (γ : Matrix.SpecialLinearGroup (Fin 2) K) (ℓ : W ≃ₗ[K] W)
    (hℓ : ∀ w, QW (ℓ w) = QW w) (u : Fin 2 → W) (b : Fin 2) :
    QW (uLevi γ ℓ u b) = (γ : Matrix (Fin 2) (Fin 2) K) b 0 ^ 2 * QW (u 0) +
      (γ : Matrix (Fin 2) (Fin 2) K) b 1 ^ 2 * QW (u 1) +
      (γ : Matrix (Fin 2) (Fin 2) K) b 0 * (γ : Matrix (Fin 2) (Fin 2) K) b 1 * polar QW (u 0) (u 1) := by
  have hpol : ∀ x y, polar QW (ℓ x) (ℓ y) = polar QW x y := fun x y => by
    simp only [QuadraticMap.polar, ← map_add, hℓ]
  simp only [uLevi, QuadraticMap.map_add, QuadraticMap.map_smul, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, hℓ, hpol, smul_eq_mul]
  ring

theorem polar_uLevi (γ : Matrix.SpecialLinearGroup (Fin 2) K) (ℓ : W ≃ₗ[K] W)
    (hℓ : ∀ w, QW (ℓ w) = QW w) (u : Fin 2 → W) :
    polar QW (uLevi γ ℓ u 0) (uLevi γ ℓ u 1) =
      2 * ((γ : Matrix (Fin 2) (Fin 2) K) 0 0 * (γ : Matrix (Fin 2) (Fin 2) K) 1 0 * QW (u 0)) +
      2 * ((γ : Matrix (Fin 2) (Fin 2) K) 0 1 * (γ : Matrix (Fin 2) (Fin 2) K) 1 1 * QW (u 1)) +
      ((γ : Matrix (Fin 2) (Fin 2) K) 0 0 * (γ : Matrix (Fin 2) (Fin 2) K) 1 1 +
        (γ : Matrix (Fin 2) (Fin 2) K) 0 1 * (γ : Matrix (Fin 2) (Fin 2) K) 1 0) * polar QW (u 0) (u 1) := by
  have hpol : ∀ x y, polar QW (ℓ x) (ℓ y) = polar QW x y := fun x y => by
    simp only [QuadraticMap.polar, ← map_add, hℓ]
  have hc := QuadraticMap.polar_comm QW (u 1) (u 0)
  have h2 : ∀ x, polar QW x x = 2 * QW x := fun x => by
    rw [QuadraticMap.polar_self]; simp [two_mul]
  simp only [uLevi, QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hpol, smul_eq_mul, h2, hc]
  ring

theorem polar_w_uLevi (γ : Matrix.SpecialLinearGroup (Fin 2) K) (ℓ : W ≃ₗ[K] W)
    (hℓ : ∀ w, QW (ℓ w) = QW w) (u : Fin 2 → W) (w : W) (b : Fin 2) :
    polar QW (ℓ w) (uLevi γ ℓ u b) = (γ : Matrix (Fin 2) (Fin 2) K) b 0 * polar QW w (u 0) +
      (γ : Matrix (Fin 2) (Fin 2) K) b 1 * polar QW w (u 1) := by
  have hpol : ∀ x y, polar QW (ℓ x) (ℓ y) = polar QW x y := fun x y => by
    simp only [QuadraticMap.polar, ← map_add, hℓ]
  simp only [uLevi, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, hpol, smul_eq_mul]

theorem Lmap_gMap (γ : Matrix.SpecialLinearGroup (Fin 2) K) (ℓ : W ≃ₗ[K] W)
    (hℓ : ∀ w, QW (ℓ w) = QW w) (u : Fin 2 → W) (s : K) (x : V2 K W) :
    Lmap γ ℓ (gMap QW u s x) = gMap QW (uLevi γ ℓ u) (sLevi QW γ u s) (Lmap γ ℓ x) := by
  have hdet : (γ : Matrix (Fin 2) (Fin 2) K) 0 0 * (γ : Matrix (Fin 2) (Fin 2) K) 1 1 -
      (γ : Matrix (Fin 2) (Fin 2) K) 0 1 * (γ : Matrix (Fin 2) (Fin 2) K) 1 0 = 1 := by
    have := γ.2
    rw [Matrix.det_fin_two] at this
    exact this
  have hQ0 := QW_uLevi QW γ ℓ hℓ u 0
  have hQ1 := QW_uLevi QW γ ℓ hℓ u 1
  have hP := polar_uLevi QW γ ℓ hℓ u
  have hw0 := polar_w_uLevi QW γ ℓ hℓ u x.2.1 0
  have hw1 := polar_w_uLevi QW γ ℓ hℓ u x.2.1 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [Lmap_apply, gMap_apply, rmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, sLevi]
      rw [hw0, hQ0, hP]
      linear_combination ((γ : Matrix (Fin 2) (Fin 2) K) 0 0 * (polar QW (u 0) (u 1) * x.2.2 1 + QW (u 0) * x.2.2 0) +
        (γ : Matrix (Fin 2) (Fin 2) K) 0 1 * QW (u 1) * x.2.2 1) * hdet
    · simp only [Lmap_apply, gMap_apply, rmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, sLevi]
      rw [hw1, hQ1]
      linear_combination ((γ : Matrix (Fin 2) (Fin 2) K) 1 0 * (polar QW (u 0) (u 1) * x.2.2 1 + QW (u 0) * x.2.2 0) +
        (γ : Matrix (Fin 2) (Fin 2) K) 1 1 * QW (u 1) * x.2.2 1) * hdet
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
    Lequiv γ ℓ * gEquiv QW u s * (Lequiv γ ℓ)⁻¹ = gEquiv QW (uLevi γ ℓ u) (sLevi QW γ u s) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext
  intro x
  exact Lmap_gMap QW γ ℓ hℓ u s x

end Levi
end CFSG.Applications.LeanEval.FiveTransitive.BX
