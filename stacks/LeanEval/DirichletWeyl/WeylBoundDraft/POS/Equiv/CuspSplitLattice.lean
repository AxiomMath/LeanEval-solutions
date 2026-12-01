module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.LinearAlgebra.Dimension.Localization

set_option maxSynthPendingDepth 3

/-!
# Lattice algebra for the cusp parametrisation (CuspSplit II)

A primitive vector `w ∈ ℤ³` (gcd of coordinates `1`) is the third vector of a `ℤ`-basis of `ℤ³`
(`exists_linearEquiv_of_gcd_eq_one`).
-/

@[expose] public section

namespace DirichletWeylBound.POS.CuspLattice

open Module

/-- A primitive vector of `ℤ³` is the image of the third standard basis vector under a
`ℤ`-linear automorphism of `ℤ³`. -/
theorem exists_linearEquiv_of_gcd_eq_one (w : Fin 3 → ℤ) (hw : Finset.univ.gcd w = 1) :
    ∃ F : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ), F (Pi.single 2 1) = w := by
  obtain ⟨a, ha⟩ := Finset.gcd_eq_sum_mul Finset.univ w
  rw [hw] at ha
  let ℓ : (Fin 3 → ℤ) →ₗ[ℤ] ℤ := ∑ i, a i • LinearMap.proj i
  have hℓ : ∀ x, ℓ x = ∑ i, a i * x i := by
    intro x; simp [ℓ]
  have hℓw : ℓ w = 1 := by
    rw [hℓ, ha]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hsurj : Function.Surjective ℓ := fun k => ⟨k • w, by simp only [map_smul, hℓw, smul_eq_mul, mul_one]⟩
  have hrank : finrank ℤ (LinearMap.ker ℓ) = 2 := by
    have h := LinearMap.rank_eq_of_surjective hsurj
    rw [rank_fin_fun, rank_self, ← Module.finrank_eq_rank ℤ (LinearMap.ker ℓ)] at h
    norm_cast at h
    omega
  let bK : Basis (Fin 2) ℤ (LinearMap.ker ℓ) := Module.finBasisOfFinrankEq ℤ _ hrank
  let v : Fin 3 → (Fin 3 → ℤ) := ![(bK 0 : Fin 3 → ℤ), (bK 1 : Fin 3 → ℤ), w]
  let E : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 3 → ℤ) := Fintype.linearCombination ℤ v
  have hE : ∀ n, E n = n 0 • (bK 0 : Fin 3 → ℤ) + n 1 • (bK 1 : Fin 3 → ℤ) + n 2 • w := by
    intro n
    simp [E, Fintype.linearCombination_apply, Fin.sum_univ_three, v]
  have hb : ∀ i, ℓ (bK i : Fin 3 → ℤ) = 0 := fun i => (bK i).2
  have hℓE : ∀ n, ℓ (E n) = n 2 := by
    intro n; rw [hE]; simp only [map_add, map_smul, hb, hℓw, smul_zero, smul_eq_mul, mul_one, zero_add, mul_zero, add_zero]
  have hbij : Function.Bijective E := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro n hn
      have h2 : n 2 = 0 := by rw [← hℓE n, hn]; simp
      rw [hE, h2] at hn
      have hn' : n 0 • bK 0 + n 1 • bK 1 = 0 := by
        apply Subtype.ext
        simpa using hn
      have hli := bK.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      have := hli ![n 0, n 1] (by simpa [Fin.sum_univ_two] using hn')
      funext i
      fin_cases i
      · exact this 0
      · exact this 1
      · exact h2
    · intro x
      have hy : ℓ (x - ℓ x • w) = 0 := by simp only [map_sub, map_smul, hℓw, smul_eq_mul, mul_one, sub_self]
      let y : LinearMap.ker ℓ := ⟨x - ℓ x • w, hy⟩
      have hsum := bK.sum_repr y
      refine ⟨![bK.repr y 0, bK.repr y 1, ℓ x], ?_⟩
      rw [hE]
      have := congrArg Subtype.val hsum
      simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [this]
      simp [y]
  refine ⟨LinearEquiv.ofBijective E hbij, ?_⟩
  rw [LinearEquiv.ofBijective_apply, hE]
  simp

open Matrix

/-- The isotropic direction `e = (0,1,0)`. -/
abbrev e1 : Fin 3 → ℚ := ![0, 1, 0]

theorem exists_primitive_rat (A : Matrix (Fin 3) (Fin 3) ℚ) (hA : A.det ≠ 0) :
    ∃ (w : Fin 3 → ℤ) (q : ℚ), Finset.univ.gcd w = 1 ∧ q ≠ 0 ∧
      A *ᵥ (fun i => (w i : ℚ)) = q • e1 := by
  have hU : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  set u : Fin 3 → ℚ := A⁻¹ *ᵥ e1 with hu
  have hAu : A *ᵥ u = e1 := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, Matrix.mulVec_zero] at hAu
    have := congrFun hAu 1
    simp [e1] at this
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) (Finset.univ : Finset (Fin 3)) u
  have hb' : ∀ i, ∃ z : ℤ, (z : ℚ) = (b : ℤ) * u i := by
    intro i
    obtain ⟨z, hz⟩ := hb i (Finset.mem_univ i)
    exact ⟨z, by simpa [zsmul_eq_mul] using hz⟩
  choose v hv using hb'
  have hb0 : ((b : ℤ) : ℚ) ≠ 0 := by
    have : (b : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero b
    exact_mod_cast this
  have hv0 : v ≠ 0 := by
    intro h
    apply hu0
    funext i
    have := hv i
    rw [h] at this
    simp only [Pi.zero_apply, Int.cast_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hb0
  have hne : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty
  obtain ⟨w, hw1, hw2⟩ := Finset.extract_gcd v hne
  set g := Finset.univ.gcd v with hg
  have hg0 : g ≠ 0 := by
    intro h0
    apply hv0
    funext i
    rw [hw1 i (Finset.mem_univ i), h0]; simp
  have hg0' : (g : ℚ) ≠ 0 := by exact_mod_cast hg0
  refine ⟨w, (b : ℤ) / g, hw2, div_ne_zero hb0 hg0', ?_⟩
  have hgw : (fun i => (w i : ℚ)) = ((g : ℚ))⁻¹ • ((b : ℤ) : ℚ) • u := by
    funext i
    have h1 : (v i : ℚ) = g * w i := by exact_mod_cast hw1 i (Finset.mem_univ i)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← hv i, h1]
    field_simp
  rw [hgw, Matrix.mulVec_smul, Matrix.mulVec_smul, hAu, smul_smul]
  congr 1
  field_simp

/-- Sign change of the last coordinate. -/
def flip3 : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) :=
  Function.Involutive.toPerm (fun n => Function.update n 2 (-n 2)) (by
    intro n; funext i; by_cases h : i = 2
    · subst h; simp
    · simp [h])

theorem exists_param (A : Matrix (Fin 3) (Fin 3) ℚ) (hA : A.det ≠ 0) :
    ∃ (f1 f2 : Fin 3 → ℚ) (m : ℚ) (F : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ)), 0 < m ∧
      f1 0 * f2 2 - f1 2 * f2 0 ≠ 0 ∧
      ∀ n : Fin 3 → ℤ, A *ᵥ (fun j => (F n j : ℚ)) =
        (n 0 : ℚ) • f1 + (n 1 : ℚ) • f2 + ((n 2 : ℚ) * m) • e1 := by
  obtain ⟨w, q, hw, hq, hAw⟩ := exists_primitive_rat A hA
  obtain ⟨F0, hF0⟩ := exists_linearEquiv_of_gcd_eq_one w hw
  let B : Matrix (Fin 3) (Fin 3) ℤ := LinearMap.toMatrix' F0.toLinearMap
  let B' : Matrix (Fin 3) (Fin 3) ℤ := LinearMap.toMatrix' F0.symm.toLinearMap
  have hBB : B * B' = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have : F0.toLinearMap ∘ₗ F0.symm.toLinearMap = LinearMap.id := by ext; simp
    rw [this, LinearMap.toMatrix'_id]
  have hBv : ∀ n, F0 n = B *ᵥ n := fun n => (LinearMap.toMatrix'_mulVec _ _).symm
  have hdetB : IsUnit B.det := Matrix.isUnit_det_of_right_inverse hBB
  let Bq : Matrix (Fin 3) (Fin 3) ℚ := B.map (Int.castRingHom ℚ)
  have hdetBq : Bq.det ≠ 0 := by
    have : Bq.det = ((B.det : ℤ) : ℚ) := by
      simp only [Bq]; exact ((Int.castRingHom ℚ).map_det B).symm
    rw [this]
    exact_mod_cast hdetB.ne_zero
  have hBq : ∀ n : Fin 3 → ℤ, (fun j => (F0 n j : ℚ)) = Bq *ᵥ (fun j => (n j : ℚ)) := by
    intro n
    rw [hBv]
    funext i
    simp [Bq, Matrix.mulVec, dotProduct]
  let M : Matrix (Fin 3) (Fin 3) ℚ := A * Bq
  have hdetM : M.det ≠ 0 := by
    simp only [M, Matrix.det_mul]; exact mul_ne_zero hA hdetBq
  have hcol2 : ∀ i, M i 2 = q * e1 i := by
    intro i
    have h1 : (fun k => (w k : ℚ)) = fun k => Bq k 2 := by
      funext k
      rw [← hF0]
      simp only [Bq, B, Matrix.map_apply, LinearMap.toMatrix'_apply]
      simp [Pi.single_apply]
    have := congrFun hAw i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [← this, h1]
    simp [M, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have core : ∀ n : Fin 3 → ℤ, A *ᵥ (fun j => (F0 n j : ℚ)) =
      (n 0 : ℚ) • (fun i => M i 0) + (n 1 : ℚ) • (fun i => M i 1) + ((n 2 : ℚ) * q) • e1 := by
    intro n
    rw [hBq, Matrix.mulVec_mulVec]
    show M *ᵥ _ = _
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [hcol2 i]
    ring
  have hminor : (M 0 0) * (M 2 1) - (M 2 0) * (M 0 1) ≠ 0 := by
    intro h
    apply hdetM
    rw [Matrix.det_fin_three, hcol2 0, hcol2 1, hcol2 2]
    simp only [e1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (-q) * h
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · refine ⟨fun i => M i 0, fun i => M i 1, -q, flip3.trans F0.toEquiv, by linarith, hminor, ?_⟩
    intro n
    have := core (flip3 n)
    have hf : flip3 n = Function.update n 2 (-n 2) := rfl
    have e0 : (Function.update n 2 (-n 2)) 0 = n 0 := Function.update_of_ne (by decide) _ _
    have e1' : (Function.update n 2 (-n 2)) 1 = n 1 := Function.update_of_ne (by decide) _ _
    have e2 : (Function.update n 2 (-n 2)) 2 = -n 2 := Function.update_self _ _ _
    rw [hf, e0, e1', e2] at this
    simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, hf]
    rw [this]
    push_cast
    rw [show -(n 2 : ℚ) * q = n 2 * -q by ring]
  · refine ⟨fun i => M i 0, fun i => M i 1, q, F0.toEquiv, hpos, hminor, ?_⟩
    exact core

/-- The rational values `c + n₀ a + n₁ b` are either `0` or bounded away from `0`. -/
theorem exists_discrete (a b c : ℚ) : ∃ δ : ℚ, 0 < δ ∧ ∀ n0 n1 : ℤ,
    c + n0 * a + n1 * b = 0 ∨ δ ≤ |c + n0 * a + n1 * b| := by
  set D : ℚ := (c.den : ℚ) * a.den * b.den with hD
  have hDpos : 0 < D := by positivity
  refine ⟨1 / D, by positivity, fun n0 n1 => ?_⟩
  have hc : c * c.den = c.num := Rat.mul_den_eq_num c
  have ha : a * a.den = a.num := Rat.mul_den_eq_num a
  have hb : b * b.den = b.num := Rat.mul_den_eq_num b
  have hz : D * (c + n0 * a + n1 * b) =
      ((c.num * a.den * b.den + n0 * a.num * c.den * b.den + n1 * b.num * c.den * a.den : ℤ) : ℚ) := by
    push_cast
    rw [← hc, ← ha, ← hb, hD]
    ring
  by_cases h0 : c + n0 * a + n1 * b = 0
  · exact Or.inl h0
  · right
    set z : ℤ := c.num * a.den * b.den + n0 * a.num * c.den * b.den + n1 * b.num * c.den * a.den
    have hzne : z ≠ 0 := by
      intro hz0
      rw [hz0] at hz
      simp only [Int.cast_zero] at hz
      exact h0 ((mul_eq_zero.mp hz).resolve_left hDpos.ne')
    have h1 : (1 : ℚ) ≤ |(z : ℚ)| := by
      have : (1 : ℤ) ≤ |z| := Int.one_le_abs hzne
      exact_mod_cast this
    rw [← hz, abs_mul, abs_of_pos hDpos] at h1
    rw [div_le_iff₀ hDpos]
    linarith

end DirichletWeylBound.POS.CuspLattice
