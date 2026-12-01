module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Sp.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Sp.Rank2
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeBC.Singer

/-! # `Sp_{2m}(K)`: the group-theoretic part of node `pw-lie-c`

Plan (Recipe L): `g = d(a₀) · (8 radical elements)` (`sp_decomp`, from the Bruhat decomposition and the
torus formula); then
* `char K ∤ q`: radical elements are `p`-elements (width 1);
* `m ≥ 3`: radical element `= [d(ℓ), u(S)]` with `ℓ ∈ SL_m` Singer-type (`exists_singer_sl`), so it is a
  product of two conjugates of elements of `d(SL_m)` (width `2·32`);
* `m = 2`, `char K ∣ q`, `K` large: `ℓ = λ·1` of order prime to `q` (width 2).
-/

public section

namespace NikolovSegal.PowerWidth

open NikolovSegal.Quasisimple.Width.Sp CFSG.Open Matrix

variable {m : ℕ} {K : Type} [Field K]

/-- Elements of the two unipotent radicals. -/
@[expose] def IsRad (g : StatedSp m K) : Prop :=
  (∃ (S : Matrix (Fin m) (Fin m) K) (h : Sᵀ = S), g = uSp S h) ∨
    (∃ (S : Matrix (Fin m) (Fin m) K) (h : Sᵀ = S), g = lSp S h)

theorem isRad_uSp (S : Matrix (Fin m) (Fin m) K) (h : Sᵀ = S) : IsRad (uSp S h) := Or.inl ⟨S, h, rfl⟩

theorem isRad_lSp (S : Matrix (Fin m) (Fin m) K) (h : Sᵀ = S) : IsRad (lSp S h) := Or.inr ⟨S, h, rfl⟩

/-- Bruhat + torus: `g = d(a₀) r₁ ⋯ r₈` with `a₀ ∈ SL_m` and radical `rᵢ`. -/
theorem sp_decomp [Finite K] (hm : 1 ≤ m) (g : StatedSp m K) :
    ∃ (a : Matrix.SpecialLinearGroup (Fin m) K) (r : Fin 8 → StatedSp m K),
      (∀ i, IsRad (r i)) ∧ g = dSp (Matrix.SpecialLinearGroup.toGL a) * (List.ofFn r).prod := by
  obtain ⟨a, S₁, S₂, S₃, h₁, h₂, h₃, rfl⟩ := sp_bruhat g
  let i0 : Fin m := ⟨0, hm⟩
  let δ : Kˣ := Matrix.GeneralLinearGroup.det a
  let t : GL (Fin m) K := diagGL i0 δ
  have hdett : ((t : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).det = δ := det_diagGL i0 δ
  let a0 : GL (Fin m) K := a * t⁻¹
  have hdeta : ((a : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).det = δ :=
    Matrix.GeneralLinearGroup.val_det_apply a
  have hdet0 : ((a0 : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).det = 1 := by
    have h1 : ((a0 * t : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).det =
        ((a : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).det := by simp [a0]
    rw [Units.val_mul, det_mul, hdett, hdeta] at h1
    exact mul_right_cancel₀ δ.ne_zero (by rw [h1, one_mul])
  let s : Matrix.SpecialLinearGroup (Fin m) K := ⟨(a0 : Matrix (Fin m) (Fin m) K), hdet0⟩
  have hs : Matrix.SpecialLinearGroup.toGL s = a0 := Units.ext rfl
  have ha : dSp a = dSp (Matrix.SpecialLinearGroup.toGL s) * dSp t := by
    rw [← map_mul, hs]; congr 1; simp [a0]
  refine ⟨s, ![uSp ((δ : K) • Eii i0) (smul_Eii_transpose i0 (δ : K)),
    lSp (-((δ⁻¹ : Kˣ) : K) • Eii i0) (smul_Eii_transpose i0 (-((δ⁻¹ : Kˣ) : K))),
    uSp (((δ : K) - 1) • Eii i0) (smul_Eii_transpose i0 ((δ : K) - 1)),
    lSp ((1 : K) • Eii i0) (smul_Eii_transpose i0 (1 : K)),
    uSp ((-1 : K) • Eii i0) (smul_Eii_transpose i0 (-1 : K)), uSp S₁ h₁, lSp S₂ h₂, uSp S₃ h₃], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> first | exact isRad_uSp _ _ | exact isRad_lSp _ _
  · rw [ha, torus_formula]
    simp [List.ofFn_succ, mul_assoc]

/-- Width of `Sp` from the width of `SL_m` and of the radical elements. -/
theorem sp_powWidth_of_rad {q w : ℕ} [Finite K] (hm : 1 ≤ m)
    (hsl : PowWidthLE (Matrix.SpecialLinearGroup (Fin m) K) q 32)
    (hrad : ∀ r : StatedSp m K, IsRad r → IsPowProd q w r) :
    PowWidthLE (StatedSp m K) q (32 + 8 * w) := by
  intro g
  obtain ⟨a, r, hr, rfl⟩ := sp_decomp hm g
  have h1 : IsPowProd q 32 (dSp (Matrix.SpecialLinearGroup.toGL a)) :=
    (hsl a).map (dSp.comp Matrix.SpecialLinearGroup.toGL)
  have h2 : IsPowProd q (8 * w) (List.ofFn r).prod :=
    IsProdOf.isPowProd (X := {r : StatedSp m K | IsRad r}) (fun x hx => hrad x hx)
      ⟨r, hr, rfl⟩
  exact h1.mul h2

/-- `char K ∤ q`: radical elements are `q`-th powers. -/
theorem uSp_pow (S : Matrix (Fin m) (Fin m) K) (h : Sᵀ = S) (n : ℕ) :
    uSp S h ^ n = uSp (n • S) (by rw [← Nat.cast_smul_eq_nsmul K, Matrix.transpose_smul, h]) := by
  induction n with
  | zero => simp [uSp_zero]
  | succ n ih => rw [pow_succ, ih, uSp_mul]; congr 1; rw [succ_nsmul]

theorem lSp_pow (S : Matrix (Fin m) (Fin m) K) (h : Sᵀ = S) (n : ℕ) :
    lSp S h ^ n = lSp (n • S) (by rw [← Nat.cast_smul_eq_nsmul K, Matrix.transpose_smul, h]) := by
  induction n with
  | zero => simp [lSp_zero]
  | succ n ih => rw [pow_succ, ih, lSp_mul]; congr 1; rw [succ_nsmul]

theorem isPowProd_one_of_isRad {q : ℕ} [Finite K] (hp : ¬ ringChar K ∣ q) {r : StatedSp m K}
    (hr : IsRad r) : IsPowProd q 1 r := by
  have hprime : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
  have hz : ∀ S : Matrix (Fin m) (Fin m) K, (ringChar K) • S = 0 := fun S => by
    ext i j; simp
  refine isPowProd_one_of_pow_prime_pow (a := 1) hprime hp ?_
  rcases hr with ⟨S, h, rfl⟩ | ⟨S, h, rfl⟩
  · rw [pow_one, uSp_pow]; simp only [hz]; exact uSp_zero
  · rw [pow_one, lSp_pow]; simp only [hz]; exact lSp_zero

/-- A Singer-type element of `SL_m` (`m ≥ 3`) with `S ↦ ℓ S ℓᵀ - S` onto the symmetric matrices. -/
theorem exists_singer_sl_surj [Finite K] (hm : 3 ≤ m) :
    ∃ ℓ : Matrix.SpecialLinearGroup (Fin m) K, ∀ T : Matrix (Fin m) (Fin m) K, Tᵀ = T →
      ∃ S : Matrix (Fin m) (Fin m) K, Sᵀ = S ∧
        (ℓ : Matrix (Fin m) (Fin m) K) * S * (ℓ : Matrix (Fin m) (Fin m) K)ᵀ - S = T := by
  obtain ⟨ℓ₀, hdet, hℓ⟩ := exists_singer_det_one (K := K) hm
  refine ⟨⟨(ℓ₀ : Matrix (Fin m) (Fin m) K), hdet⟩, fun T hT => ?_⟩
  show ∃ S : Matrix (Fin m) (Fin m) K, Sᵀ = S ∧
    (ℓ₀ : Matrix (Fin m) (Fin m) K) * S * (ℓ₀ : Matrix (Fin m) (Fin m) K)ᵀ - S = T
  let Φ : {S : Matrix (Fin m) (Fin m) K // Sᵀ = S} → {S : Matrix (Fin m) (Fin m) K // Sᵀ = S} :=
    fun S => ⟨(ℓ₀ : Matrix (Fin m) (Fin m) K) * S.1 * (ℓ₀ : Matrix (Fin m) (Fin m) K)ᵀ - S.1, by
      rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, S.2, Matrix.mul_assoc]⟩
  have hinj : Function.Injective Φ := by
    intro S1 S2 h
    have h' := congrArg Subtype.val h
    apply Subtype.ext
    have : (ℓ₀ : Matrix (Fin m) (Fin m) K) * (S1.1 - S2.1) * (ℓ₀ : Matrix (Fin m) (Fin m) K)ᵀ =
        S1.1 - S2.1 := by
      have h'' : (ℓ₀ : Matrix (Fin m) (Fin m) K) * S1.1 * (ℓ₀ : Matrix (Fin m) (Fin m) K)ᵀ - S1.1 =
          (ℓ₀ : Matrix (Fin m) (Fin m) K) * S2.1 * (ℓ₀ : Matrix (Fin m) (Fin m) K)ᵀ - S2.1 := h'
      rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [sub_eq_sub_iff_sub_eq_sub] at h''
      exact h''
    exact sub_eq_zero.mp (hℓ _ this)
  obtain ⟨S, hS⟩ := Finite.injective_iff_surjective.mp hinj ⟨T, hT⟩
  exact ⟨S.1, S.2, congrArg Subtype.val hS⟩

/-- `m ≥ 3`: a radical element is a product of two `q`-th-power-products from `SL_m`. -/
theorem isPowProd_of_isRad_singer {q : ℕ} [Finite K] (hm : 3 ≤ m)
    (hsl : PowWidthLE (Matrix.SpecialLinearGroup (Fin m) K) q 32) {r : StatedSp m K}
    (hr : IsRad r) : IsPowProd q 64 r := by
  obtain ⟨ℓ, hℓ⟩ := exists_singer_sl_surj (K := K) hm
  have hd : ∀ b : Matrix.SpecialLinearGroup (Fin m) K,
      IsPowProd q 32 (dSp (Matrix.SpecialLinearGroup.toGL b)) := fun b =>
    (hsl b).map (dSp.comp Matrix.SpecialLinearGroup.toGL)
  rcases hr with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
  · obtain ⟨S, hS, hST⟩ := hℓ T hT
    set a : GL (Fin m) K := Matrix.SpecialLinearGroup.toGL ℓ with ha
    have h := dSp_mul_uSp S a hS
    have e := comm_of_conj h
    have key : uSp T hT = dSp a * (uSp S hS * (dSp a)⁻¹ * (uSp S hS)⁻¹) := by
      rw [← mul_assoc, ← mul_assoc, e, uSp_inv, uSp_mul]
      congr 1
      rw [← sub_eq_add_neg]
      have : (a : Matrix (Fin m) (Fin m) K) = (ℓ : Matrix (Fin m) (Fin m) K) := rfl
      rw [this, hST]
    have hinv : (dSp a)⁻¹ = dSp (Matrix.SpecialLinearGroup.toGL ℓ⁻¹) := by
      rw [ha, ← map_inv, ← map_inv]
    rw [key]
    exact (hd ℓ).mul ((hinv ▸ (hd ℓ⁻¹)).conj (uSp S hS))
  · obtain ⟨S, hS, hST⟩ := hℓ T hT
    -- `b = (ℓ⁻¹)ᵀ ∈ SL`
    have hdetb : (((ℓ⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ).det
        = 1 := by
      rw [det_transpose]; exact (ℓ⁻¹).2
    set b : Matrix.SpecialLinearGroup (Fin m) K :=
      ⟨((ℓ⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ, hdetb⟩ with hb
    set a : GL (Fin m) K := Matrix.SpecialLinearGroup.toGL b with ha
    have hai : ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
        (ℓ : Matrix (Fin m) (Fin m) K)ᵀ := by
      have h1 : ((a : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (ℓ : Matrix (Fin m) (Fin m) K)ᵀ
          = 1 := by
        have : (a : Matrix (Fin m) (Fin m) K) = ((ℓ⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) :
            Matrix (Fin m) (Fin m) K)ᵀ := rfl
        rw [this, ← transpose_mul]
        have : (ℓ : Matrix (Fin m) (Fin m) K) *
            ((ℓ⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul]; simp
        rw [this, transpose_one]
      calc ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
          = ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
            ((a : GL (Fin m) K) * (ℓ : Matrix (Fin m) (Fin m) K)ᵀ) := by rw [h1, Matrix.mul_one]
        _ = (ℓ : Matrix (Fin m) (Fin m) K)ᵀ := by
          rw [← Matrix.mul_assoc, GL_inv_mul, Matrix.one_mul]
    have h := dSp_mul_lSp S a hS
    have e := comm_of_conj h
    have key : lSp T hT = dSp a * (lSp S hS * (dSp a)⁻¹ * (lSp S hS)⁻¹) := by
      rw [← mul_assoc, ← mul_assoc, e, lSp_inv, lSp_mul]
      congr 1
      rw [hai, transpose_transpose, ← sub_eq_add_neg, hST]
    have hinv : (dSp a)⁻¹ = dSp (Matrix.SpecialLinearGroup.toGL b⁻¹) := by
      rw [ha, ← map_inv, ← map_inv]
    rw [key]
    exact (hd b).mul ((hinv ▸ (hd b⁻¹)).conj (lSp S hS))

/-- The scalar matrix `λ·1` as an element of `GL`. -/
@[expose] def sclGL (m : ℕ) (l : Kˣ) : GL (Fin m) K :=
  Units.map (Matrix.scalar (Fin m) : K →+* Matrix (Fin m) (Fin m) K).toMonoidHom l

theorem sclGL_coe (l : Kˣ) : ((sclGL m l : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
    diagonal fun _ => (l : K) := rfl

theorem sclGL_inv_coe (l : Kˣ) :
    (((sclGL m l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = diagonal fun _ => ((l⁻¹ : Kˣ) : K) := by
  have : (sclGL m l)⁻¹ = sclGL m l⁻¹ := by
    rw [inv_eq_iff_mul_eq_one]
    apply Units.ext
    simp [sclGL_coe]
  rw [this]; rfl

theorem sclGL_pow (l : Kˣ) (n : ℕ) : sclGL m l ^ n = sclGL m (l ^ n) := by
  simp [sclGL]

theorem uSp_congr {S S' : Matrix (Fin m) (Fin m) K} (h : Sᵀ = S) (h' : S'ᵀ = S') (e : S = S') :
    uSp S h = uSp S' h' := by subst e; rfl

theorem lSp_congr {S S' : Matrix (Fin m) (Fin m) K} (h : Sᵀ = S) (h' : S'ᵀ = S') (e : S = S') :
    lSp S h = lSp S' h' := by subst e; rfl

theorem isPowProd_two_of_isRad_scalar {q : ℕ} [Finite K] (l : Kˣ)
    (hl : Nat.Coprime (orderOf l) q) (hl2 : (l : K) ^ 2 ≠ 1) {r : StatedSp m K}
    (hr : IsRad r) : IsPowProd q 2 r := by
  set t : StatedSp m K := dSp (sclGL m l) with ht
  have hord : Nat.Coprime (orderOf t) q := by
    refine Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one (n := orderOf l) ?_) hl
    rw [ht, ← map_pow, sclGL_pow, pow_orderOf_eq_one]
    have : sclGL m (1 : Kˣ) = 1 := by simp [sclGL]
    rw [this, map_one]
  have hl2' : ((l⁻¹ : Kˣ) : K) ^ 2 ≠ 1 := by
    intro h
    apply hl2
    have : ((l⁻¹ : Kˣ) : K) ^ 2 * (l : K) ^ 2 = 1 := by
      rw [← mul_pow]; simp
    rw [h, one_mul] at this
    exact this
  have hscal : ∀ (d : K) (S : Matrix (Fin m) (Fin m) K),
      (diagonal fun _ : Fin m => d) * S * (diagonal fun _ : Fin m => d)ᵀ = (d ^ 2) • S := by
    intro d S
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
    ring
  rcases hr with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
  · set c : K := 1 - (l : K) ^ 2 with hc
    have hc0 : c ≠ 0 := sub_ne_zero.2 (Ne.symm hl2)
    set S : Matrix (Fin m) (Fin m) K := c⁻¹ • T with hSdef
    have hS : Sᵀ = S := by rw [hSdef, Matrix.transpose_smul, hT]
    have hS2 : (((l : K) ^ 2) • S)ᵀ = ((l : K) ^ 2) • S := by rw [Matrix.transpose_smul, hS]
    have hconj : t * uSp S hS * t⁻¹ = uSp (((l : K) ^ 2) • S) hS2 := by
      rw [mul_inv_eq_iff_eq_mul, ht]
      exact dSp_mul_uSp' (sclGL m l) hS hS2 (by rw [sclGL_coe, hscal])
    have key : uSp T hT = uSp S hS * t * (uSp S hS)⁻¹ * t⁻¹ := by
      have e1 : uSp S hS * t * (uSp S hS)⁻¹ * t⁻¹ = uSp S hS * (t * uSp S hS * t⁻¹)⁻¹ := by
        group
      rw [e1, hconj, uSp_inv, uSp_mul]
      apply uSp_congr
      rw [hSdef, smul_smul, ← sub_eq_add_neg, ← sub_smul,
        show c⁻¹ - (l : K) ^ 2 * c⁻¹ = c * c⁻¹ by rw [hc]; ring, mul_inv_cancel₀ hc0, one_smul]
    rw [key]; exact isPowProd_two_conj_mul_inv hord _
  · set c : K := 1 - ((l⁻¹ : Kˣ) : K) ^ 2 with hc
    have hc0 : c ≠ 0 := sub_ne_zero.2 (Ne.symm hl2')
    set S : Matrix (Fin m) (Fin m) K := c⁻¹ • T with hSdef
    have hS : Sᵀ = S := by rw [hSdef, Matrix.transpose_smul, hT]
    have hS2 : ((((l⁻¹ : Kˣ) : K) ^ 2) • S)ᵀ = (((l⁻¹ : Kˣ) : K) ^ 2) • S := by
      rw [Matrix.transpose_smul, hS]
    have hconj : t * lSp S hS * t⁻¹ = lSp ((((l⁻¹ : Kˣ) : K) ^ 2) • S) hS2 := by
      rw [mul_inv_eq_iff_eq_mul, ht]
      refine (dSp_mul_lSp S (sclGL m l) hS).trans ?_
      congr 2
      rw [sclGL_inv_coe]
      have := hscal ((l⁻¹ : Kˣ) : K) S
      rw [Matrix.diagonal_transpose] at this
      rw [Matrix.diagonal_transpose]
      exact this
    have key : lSp T hT = lSp S hS * t * (lSp S hS)⁻¹ * t⁻¹ := by
      have e1 : lSp S hS * t * (lSp S hS)⁻¹ * t⁻¹ = lSp S hS * (t * lSp S hS * t⁻¹)⁻¹ := by
        group
      rw [e1, hconj, lSp_inv, lSp_mul]
      apply lSp_congr
      rw [hSdef, smul_smul, ← sub_eq_add_neg, ← sub_smul,
        show c⁻¹ - ((l⁻¹ : Kˣ) : K) ^ 2 * c⁻¹ = c * c⁻¹ by rw [hc]; ring, mul_inv_cancel₀ hc0,
        one_smul]
    rw [key]; exact isPowProd_two_conj_mul_inv hord _

theorem exists_scalar_unit {q Ksc : ℕ} (hq : 0 < q)
    (H : ∀ p f : ℕ, p.Prime → p ∣ q → Ksc < p ^ f → ∃ e : ℕ, e ∣ p ^ f - 1 ∧ Nat.Coprime e q ∧ 2 < e)
    (K : Type) [Field K] [Fintype K] (hc : ringChar K ∣ q) (hK : Ksc < Fintype.card K) :
    ∃ l : Kˣ, Nat.Coprime (orderOf l) q ∧ (l : K) ^ 2 ≠ 1 := by
  obtain ⟨n, hp, hn⟩ := FiniteField.card K (ringChar K)
  obtain ⟨e, he, hecop, he2⟩ := H (ringChar K) n hp hc (by rw [← hn]; exact hK)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card]
  have hdvd : e ∣ orderOf g := by rw [hord, hn]; exact he
  obtain ⟨k, hk⟩ := hdvd
  have hepos : 0 < e := by omega
  refine ⟨g ^ k, ?_, ?_⟩
  · have : orderOf (g ^ k) = e := by
      have hk0 : k ≠ 0 := by
        rintro rfl
        have : orderOf g = 0 := by simpa using hk
        have := Nat.card_pos (α := Kˣ)
        rw [orderOf_eq_card_of_forall_mem_zpowers hg] at *
        omega
      rw [orderOf_pow_of_dvd hk0 ⟨e, by rw [hk]; ring⟩, hk, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)]
    rw [this]; exact hecop
  · intro h
    have h1 : (g ^ k) ^ 2 = 1 := Units.ext (by simpa using h)
    have h2 : orderOf (g ^ k) ∣ 2 := orderOf_dvd_of_pow_eq_one h1
    have : orderOf (g ^ k) = e := by
      have hk0 : k ≠ 0 := by
        rintro rfl
        have : orderOf g = 0 := by simpa using hk
        have := Nat.card_pos (α := Kˣ)
        rw [orderOf_eq_card_of_forall_mem_zpowers hg] at *
        omega
      rw [orderOf_pow_of_dvd hk0 ⟨e, by rw [hk]; ring⟩, hk, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)]
    rw [this] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega

theorem sp_powWidth (q : ℕ) (hq : 0 < q) : ∃ (m₀ : ℕ) (K₀ : ℕ → ℕ) (h : ℕ),
    ∀ (m : ℕ) (K : Type) [Field K] [Fintype K], 2 ≤ m →
      (m₀ ≤ m ∨ ¬ ringChar K ∣ q ∨ K₀ m < Fintype.card K) → PowWidthLE (StatedSp m K) q h := by
  obtain ⟨m₁, K₁, hsl⟩ := sl_powWidth q hq
  obtain ⟨Ksc, hsc⟩ := exists_coprime_dvd_large q 2 hq
  refine ⟨max m₁ 3, fun m => max (K₁ m) Ksc, 544, fun m K _ _ hm hcond => ?_⟩
  haveI : Finite K := inferInstance
  by_cases hp : ringChar K ∣ q
  · have hcond' : max m₁ 3 ≤ m ∨ max (K₁ m) Ksc < Fintype.card K := by
      rcases hcond with h | h | h
      · exact Or.inl h
      · exact absurd hp h
      · exact Or.inr h
    by_cases hm3 : 3 ≤ m
    · have hs : PowWidthLE (Matrix.SpecialLinearGroup (Fin m) K) q 32 := by
        apply hsl
        rcases hcond' with h | h
        · exact Or.inl ((le_max_left _ _).trans h)
        · exact Or.inr (Or.inr ((le_max_left _ _).trans_lt h))
      exact (sp_powWidth_of_rad (w := 64) (by omega) hs
        (fun r hr => isPowProd_of_isRad_singer hm3 hs hr))
    · have hm2 : m = 2 := by omega
      have hK : max (K₁ m) Ksc < Fintype.card K := by
        rcases hcond' with h | h
        · exfalso; have := (le_max_right m₁ 3).trans h; omega
        · exact h
      have hs : PowWidthLE (Matrix.SpecialLinearGroup (Fin m) K) q 32 :=
        hsl m K (Or.inr (Or.inr ((le_max_left _ _).trans_lt hK)))
      obtain ⟨l, hl1, hl2⟩ := exists_scalar_unit hq hsc K hp ((le_max_right _ _).trans_lt hK)
      exact (sp_powWidth_of_rad (w := 2) (by omega) hs
        (fun r hr => isPowProd_two_of_isRad_scalar l hl1 hl2 hr)).mono (by norm_num)
  · have hs : PowWidthLE (Matrix.SpecialLinearGroup (Fin m) K) q 32 :=
      hsl m K (Or.inr (Or.inl hp))
    exact (sp_powWidth_of_rad (w := 1) (by omega) hs
      (fun r hr => isPowProd_one_of_isRad hp hr)).mono (by norm_num)

end NikolovSegal.PowerWidth
