module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Finish
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Move
public import LeanEval.Ore.Lie.GLFactor.Statements

/-!
# Siegel-regular step: `low(C) · Lev(D E⁻¹) · up(B)` is a commutator in `Sp_{2n}(K)`

If `E = P D P⁻¹` and both `b ↦ D b Dᵀ - b` and `c ↦ c - D⁻ᵀ c D⁻¹` are bijective on symmetric matrices,
then with `X = Lev D`, `Z = Lev E⁻¹`, `y = low c₀`, `w = up b₀`, `p = Lev P`:
`low(C) X Z up(B) = [y X y⁻¹, w p y⁻¹]`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

lemma levM_up {X : Matrix (Fin n) (Fin n) K} (hX : IsUnit X.det) (b : Matrix (Fin n) (Fin n) K) :
    levM X * spUp b = spUp (X * b * Xᵀ) * levM X := by
  have h1 : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hX
  have h2 : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hX
  have h3 : Xᵀ * (X⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
  simp only [levM, spUp, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Matrix.mul_one, Matrix.one_mul]
  congr 1
  rw [Matrix.mul_assoc (X * b), h3, Matrix.mul_one]

lemma levM_low {X : Matrix (Fin n) (Fin n) K} (hX : IsUnit X.det) (c : Matrix (Fin n) (Fin n) K) :
    levM X * spLow c = spLow ((X⁻¹)ᵀ * c * X⁻¹) * levM X := by
  have h1 : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hX
  have h2 : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hX
  have h3 : Xᵀ * (X⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
  have h4 : (X⁻¹)ᵀ * Xᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  simp only [levM, spLow, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Matrix.mul_one, Matrix.one_mul]
  congr 1
  rw [Matrix.mul_assoc _ X⁻¹ X, h2, Matrix.mul_one]

lemma sym_surj [Finite K] {s : Matrix (Fin n) (Fin n) K}
    (hreg : ∀ B : Matrix (Fin n) (Fin n) K, Bᵀ = B → s * B * sᵀ = B → B = 0)
    (B : Matrix (Fin n) (Fin n) K) (hB : Bᵀ = B) :
    ∃ b : Matrix (Fin n) (Fin n) K, bᵀ = b ∧ s * b * sᵀ - b = B := by
  let S := {b : Matrix (Fin n) (Fin n) K // bᵀ = b}
  haveI : Finite S := Subtype.finite
  let f : S → S := fun b => ⟨s * b.1 * sᵀ - b.1, by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      b.2, Matrix.mul_assoc]⟩
  have hinj : Function.Injective f := by
    intro b b' h
    have h' : s * b.1 * sᵀ - b.1 = s * b'.1 * sᵀ - b'.1 := congrArg Subtype.val h
    have h0 : s * (b.1 - b'.1) * sᵀ = b.1 - b'.1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      exact sub_eq_sub_iff_sub_eq_sub.1 h'
    have hsym : (b.1 - b'.1)ᵀ = b.1 - b'.1 := by rw [Matrix.transpose_sub, b.2, b'.2]
    exact Subtype.ext (sub_eq_zero.1 (hreg _ hsym h0))
  obtain ⟨b, hb⟩ := Finite.injective_iff_surjective.1 hinj ⟨B, hB⟩
  exact ⟨b.1, b.2, congrArg Subtype.val hb⟩

lemma reg_conj {D E P Pi : Matrix (Fin n) (Fin n) K} (h1 : P * Pi = 1) (h2 : Pi * P = 1)
    (hPD : P * D = E * P)
    (hreg : ∀ B : Matrix (Fin n) (Fin n) K, Bᵀ = B → D * B * Dᵀ = B → B = 0) :
    ∀ B : Matrix (Fin n) (Fin n) K, Bᵀ = B → E * B * Eᵀ = B → B = 0 := by
  intro B hB hE
  have hD : D = Pi * E * P := by
    calc D = (Pi * P) * D := by rw [h2, Matrix.one_mul]
      _ = Pi * (P * D) := by rw [Matrix.mul_assoc]
      _ = Pi * E * P := by rw [hPD, Matrix.mul_assoc]
  have hl : ∀ X : Matrix (Fin n) (Fin n) K, P * (Pi * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have h1t : Pi ᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  have hr : ∀ X : Matrix (Fin n) (Fin n) K, Piᵀ * (Pᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h1t, Matrix.one_mul]
  have hb : D * (Pi * B * Piᵀ) * Dᵀ = Pi * B * Piᵀ := by
    rw [hD]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, hl, hr]
    have : E * (B * (Eᵀ * Piᵀ)) = B * Piᵀ := by
      rw [← Matrix.mul_assoc B, ← Matrix.mul_assoc E, ← Matrix.mul_assoc, hE]
    rw [this]
  have hbs : (Pi * B * Piᵀ)ᵀ = Pi * B * Piᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB, Matrix.mul_assoc]
  have h0 := hreg _ hbs hb
  calc B = P * (Pi * B * Piᵀ) * Pᵀ := by
        simp only [Matrix.mul_assoc, hl]
        rw [h1t, Matrix.mul_one]
    _ = 0 := by rw [h0]; simp

lemma comm_aux {G : Type*} [Group G] (L X Z U y w p : G) (h1 : y * X = L * X * y)
    (h2 : w * Z = Z * U * w) (h3 : Z * p = p * X⁻¹) :
    ∃ a b : G, a * b * a⁻¹ * b⁻¹ = L * X * Z * U := by
  have e1 : L * X = y * X * y⁻¹ := by rw [h1]; group
  have e2 : Z * U = w * Z * w⁻¹ := by rw [h2]; group
  have e3 : Z = p * X⁻¹ * p⁻¹ := by rw [← h3]; group
  refine ⟨y * X * y⁻¹, w * p * y⁻¹, ?_⟩
  have : L * X * Z * U = (L * X) * (Z * U) := by group
  rw [this, e1, e2, e3]
  group

lemma spLow_eq (C : Matrix (Fin n) (Fin n) K) : spLow C = uL C := rfl
lemma spUp_eq (B : Matrix (Fin n) (Fin n) K) : spUp B = uU B := rfl

lemma isUnit_det_of_gl (D : GL (Fin n) K) : IsUnit (D : Matrix (Fin n) (Fin n) K).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit D)

open GLF in
/-- the Siegel-regular step: `low(C) · Lev(D E⁻¹) · up(B)` is a commutator in `Sp_{2n}(K)` -/
theorem siegel_comm [Finite K] (C B : Matrix (Fin n) (Fin n) K) (hC : Cᵀ = C) (hB : Bᵀ = B)
    (D E P : GL (Fin n) K) (hPD : P * D = E * P)
    (hD : SiegelRegular (D : Matrix (Fin n) (Fin n) K))
    (hDt : SiegelRegular (D : Matrix (Fin n) (Fin n) K)ᵀ) :
    ∃ x y : StatedSp n K,
      (((x * y * x⁻¹ * y⁻¹ : StatedSp n K) : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = spLow C * spLev (D * E⁻¹) * spUp B := by
  have hDu := isUnit_det_of_gl D
  have hEu := isUnit_det_of_gl E
  have hPu := isUnit_det_of_gl P
  have hEiu := isUnit_det_of_gl E⁻¹
  have hDiu := isUnit_det_of_gl D⁻¹
  have hDi : ((D⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = (D : Matrix (Fin n) (Fin n) K)⁻¹ :=
    spLev_inv_coe D
  have hEi : ((E⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = (E : Matrix (Fin n) (Fin n) K)⁻¹ :=
    spLev_inv_coe E
  -- regularity of `E` and of `(D⁻¹)ᵀ`
  have hE : SiegelRegular (E : Matrix (Fin n) (Fin n) K) :=
    reg_conj (P := (P : Matrix (Fin n) (Fin n) K)) (Pi := ((P⁻¹ : GL (Fin n) K) : Matrix _ _ K))
      (Units.mul_inv P) (Units.inv_mul P)
      (by have := congrArg Units.val hPD; simpa using this) hD
  have hDit : SiegelRegular (((D⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ) := by
    intro Bm hBm h
    apply hDt Bm hBm
    have h2 : (D : Matrix (Fin n) (Fin n) K)⁻¹ * D = 1 := Matrix.nonsing_inv_mul _ hDu
    have h1t : (D : Matrix (Fin n) (Fin n) K)ᵀ * ((D : Matrix (Fin n) (Fin n) K)⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
    rw [hDi, Matrix.transpose_transpose] at h
    calc (D : Matrix (Fin n) (Fin n) K)ᵀ * Bm * (D : Matrix (Fin n) (Fin n) K)ᵀᵀ
        = (D : Matrix (Fin n) (Fin n) K)ᵀ * (((D : Matrix (Fin n) (Fin n) K)⁻¹)ᵀ * Bm *
            (D : Matrix (Fin n) (Fin n) K)⁻¹) * (D : Matrix (Fin n) (Fin n) K) := by
          rw [h, Matrix.transpose_transpose]
      _ = Bm := by
          simp only [Matrix.mul_assoc]
          rw [h2, Matrix.mul_one, ← Matrix.mul_assoc, h1t, Matrix.one_mul]
  obtain ⟨c0, hc0, hc0e⟩ := sym_surj hDit (-C) (by rw [Matrix.transpose_neg, hC])
  obtain ⟨b0, hb0, hb0e⟩ := sym_surj hE B hB
  rw [hDi, Matrix.transpose_transpose, sub_eq_iff_eq_add] at hc0e
  have hc0e' : C + ((D : Matrix (Fin n) (Fin n) K)⁻¹ᵀ * c0 * (D : Matrix (Fin n) (Fin n) K)⁻¹) = c0 := by
    rw [hc0e]; abel
  have hb0e' : (E : Matrix (Fin n) (Fin n) K) * b0 * (E : Matrix (Fin n) (Fin n) K)ᵀ = B + b0 := by
    rw [← hb0e]; abel
  set Dm : Matrix (Fin n) (Fin n) K := (D : Matrix (Fin n) (Fin n) K) with hDm
  set Em : Matrix (Fin n) (Fin n) K := (E : Matrix (Fin n) (Fin n) K) with hEm
  set Pm : Matrix (Fin n) (Fin n) K := (P : Matrix (Fin n) (Fin n) K) with hPm
  have hEmi : IsUnit (Em⁻¹).det := Matrix.isUnit_nonsing_inv_det _ hEu
  have hDmi : IsUnit (Dm⁻¹).det := Matrix.isUnit_nonsing_inv_det _ hDu
  have hEE : Em * Em⁻¹ = 1 := Matrix.mul_nonsing_inv _ hEu
  have hEE' : Em⁻¹ * Em = 1 := Matrix.nonsing_inv_mul _ hEu
  have hDD : Dm * Dm⁻¹ = 1 := Matrix.mul_nonsing_inv _ hDu
  have hPDm : Pm * Dm = Em * Pm := by have := congrArg Units.val hPD; simpa using this
  let X : StatedSp n K := spGL (levM Dm) (isSp_levM hDu)
  let Z : StatedSp n K := spGL (levM Em⁻¹) (isSp_levM hEmi)
  let p : StatedSp n K := spGL (levM Pm) (isSp_levM hPu)
  let y : StatedSp n K := spGL (uL c0) (isSp_uL hc0)
  let w : StatedSp n K := spGL (uU b0) (isSp_uU hb0)
  let L : StatedSp n K := spGL (uL C) (isSp_uL hC)
  let U : StatedSp n K := spGL (uU B) (isSp_uU hB)
  have hXi : X⁻¹ = spGL (levM Dm⁻¹) (isSp_levM hDmi) :=
    spGL_inv _ _ (by rw [levM_mul, hDD, levM_one])
  have h1 : y * X = L * X * y := by
    simp only [y, X, L, spGL_mul]
    apply spGL_ext
    rw [Matrix.mul_assoc, show levM Dm * uL c0 = uL (Dm⁻¹ᵀ * c0 * Dm⁻¹) * levM Dm from
      levM_low hDu c0, ← Matrix.mul_assoc, uL_mul, hc0e']
  have h2 : w * Z = Z * U * w := by
    simp only [w, Z, U, spGL_mul]
    apply spGL_ext
    have e1 : levM Em * uU b0 = uU (Em * b0 * Emᵀ) * levM Em := levM_up hEu b0
    have e2 : levM Em * levM Em⁻¹ = 1 := by rw [levM_mul, hEE, levM_one]
    have e3 : levM Em⁻¹ * levM Em = 1 := by rw [levM_mul, hEE', levM_one]
    rw [Matrix.mul_assoc, uU_mul, ← hb0e']
    calc uU b0 * levM Em⁻¹ = levM Em⁻¹ * (levM Em * uU b0) * levM Em⁻¹ := by
          rw [← Matrix.mul_assoc, e3, Matrix.one_mul]
      _ = levM Em⁻¹ * uU (Em * b0 * Emᵀ) := by
          rw [e1]
          simp only [Matrix.mul_assoc]
          rw [e2, Matrix.mul_one]
  have h3 : Z * p = p * X⁻¹ := by
    rw [hXi]
    simp only [Z, p, spGL_mul]
    apply spGL_ext
    rw [levM_mul, levM_mul]
    congr 1
    calc Em⁻¹ * Pm = Em⁻¹ * (Pm * (Dm * Dm⁻¹)) := by rw [hDD, Matrix.mul_one]
      _ = Em⁻¹ * (Pm * Dm) * Dm⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Em⁻¹ * (Em * Pm) * Dm⁻¹ := by rw [hPDm]
      _ = Pm * Dm⁻¹ := by rw [← Matrix.mul_assoc Em⁻¹ Em, hEE', Matrix.one_mul]
  obtain ⟨a, b, hab⟩ := comm_aux L X Z U y w p h1 h2 h3
  refine ⟨a, b, ?_⟩
  rw [hab]
  have hlev : spLev (D * E⁻¹) = levM Dm * levM Em⁻¹ := by
    rw [coe_spLev_eq, Units.val_mul, levM_mul, hEi]
  rw [hlev]
  simp only [L, X, Z, U, spGL_mul]
  show uL C * levM Dm * levM Em⁻¹ * uU B = _
  rw [Matrix.mul_assoc (uL C)]
  rfl

end CFSG.LeanEval.Ore
