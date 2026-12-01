module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.Sp.Singer

/-!
# The unipotent radicals are single commutators (node `wSp-radical`)

`u(T) = [d(ℓ), u(S)]` and `l(T) = [d(ℓ⁻ᵀ), l(S)]` where `ℓ S ℓᵀ - S = T`.
-/

public section

namespace NikolovSegal.Quasisimple.Width.Sp

open Matrix CFSG.Open

variable {n : ℕ} {K : Type} [Field K]

theorem comm_of_conj {G : Type*} [Group G] {x y z : G} (h : x * y = z * x) :
    x * y * x⁻¹ * y⁻¹ = z * y⁻¹ := by
  rw [h, mul_inv_cancel_right]

theorem isCommProd_uSp [Finite K] (hn : SingerOK n K) (T : Matrix (Fin n) (Fin n) K) (hT : Tᵀ = T) :
    IsCommProd 1 (uSp T hT) := by
  obtain ⟨ℓ, hℓ⟩ := exists_singer_surj (K := K) hn
  obtain ⟨S, hS, hST⟩ := hℓ T hT
  have h := dSp_mul_uSp S ℓ hS
  have e := comm_of_conj h
  have : uSp T hT = dSp ℓ * uSp S hS * (dSp ℓ)⁻¹ * (uSp S hS)⁻¹ := by
    rw [e, uSp_inv, uSp_mul]
    congr 1
    rw [← sub_eq_add_neg, hST]
  rw [this]
  exact isCommProd_one _ _

theorem isCommProd_lSp [Finite K] (hn : SingerOK n K) (T : Matrix (Fin n) (Fin n) K) (hT : Tᵀ = T) :
    IsCommProd 1 (lSp T hT) := by
  obtain ⟨ℓ, hℓ⟩ := exists_singer_surj (K := K) hn
  obtain ⟨S, hS, hST⟩ := hℓ T hT
  let ℓ' : GL (Fin n) K := ⟨(ℓ : Matrix (Fin n) (Fin n) K)ᵀ,
    ((ℓ⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ,
    by rw [← transpose_mul, GL_inv_mul, transpose_one],
         by rw [← transpose_mul, GL_mul_inv, transpose_one]⟩
  set a : GL (Fin n) K := ℓ'⁻¹ with ha
  have hai : ((a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = (ℓ : Matrix (Fin n) (Fin n) K)ᵀ :=
    by
    rw [ha, inv_inv]
  have h := dSp_mul_lSp S a hS
  have e := comm_of_conj h
  have : lSp T hT = dSp a * lSp S hS * (dSp a)⁻¹ * (lSp S hS)⁻¹ := by
    rw [e, lSp_inv, lSp_mul]
    congr 1
    rw [hai, transpose_transpose, ← sub_eq_add_neg, hST]
  rw [this]
  exact isCommProd_one _ _

end NikolovSegal.Quasisimple.Width.Sp
