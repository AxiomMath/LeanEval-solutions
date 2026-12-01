module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.AutDescent
public import CFSG.LieType.Universal.Unitary.Clause0

/-!
# Automorphisms of the corpus `SU σ n` (anti-diagonal Gram matrix) (node `lfU-autsu`)

`SU σ n = gramSU h antidiag` (prime-field Gram matrix), so `su_aut_form` applies:
every automorphism of `SU σ n` is `g ↦ A φ(g) A⁻¹` with `A` in the full unitary group.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.U

open Matrix CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
  CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher CFSG.LieType.Universal.Unitary
  CFSG.LieType.BorelTits CFSG.Assembly.LowTwoRank

variable {K : Type} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime] [CharP K p]

/-- The data `h` attached to `Nat.card K = (p^f)^2`. -/
theorem su_fieldData (hK : Nat.card K = (p ^ f) ^ 2) : UnitaryFieldData p f K := by
  refine ⟨Fact.out, ?_, ?_⟩
  · by_contra h0
    have hf : f = 0 := by omega
    subst hf
    have h1 : Nat.card K = 1 := by simpa using hK
    have : Nontrivial K := inferInstance
    have := Finite.one_lt_card_iff_nontrivial.mpr this
    omega
  · rw [hK, ← pow_mul, mul_comm]

theorem su_bar (hK : Nat.card K = (p ^ f) ^ 2) :
    ((su_fieldData hK).bar : K →+* K) = (unitaryInvolution K p f : K →+* K) := by
  ext x
  rw [UnitaryFieldData.bar_apply]
  exact (unitaryInvolution_apply K p f x).symm

/-- the anti-diagonal Gram matrix as an element of `GL` -/
@[expose] noncomputable def adC (K : Type) [Field K] (n : ℕ) : GL (Fin n) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (antidiag n) (det_antidiag_ne_zero n)

theorem adC_coe (n : ℕ) : ((adC K n : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = antidiag n := rfl

theorem adC_prime (n : ℕ) : IsPrimeFormGram (adC K n) := by
  refine ⟨?_, fun i j => ?_⟩
  · rw [adC_coe]
    ext i j
    simp only [antidiag, transpose_apply, of_apply]
    by_cases h : j = Fin.rev i
    · subst h
      simp
    · have : ¬ i = Fin.rev j := fun h' => h (by rw [h']; simp)
      simp [h, this]
  · rw [adC_coe]
    simp only [antidiag, of_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _

theorem su_eq_gramSU (hK : Nat.card K = (p ^ f) ^ 2) (n : ℕ) :
    SU (unitaryInvolution K p f) n =
      gramSU (su_fieldData hK) ((adC K n : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  ext g
  rw [mem_SU]
  change _ ↔ (_ ∧ _)
  rw [adC_coe, su_bar hK]
  simp only [conjTr]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩


theorem su_center_le (hK : Nat.card K = (p ^ f) ^ 2) {n : ℕ} (hn : 3 ≤ n)
    (hnq : (n, p ^ f) ≠ (3, 2)) :
    Subgroup.center (gramSU (su_fieldData hK) ((adC K n : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
        ≤
      normOneScalars (su_fieldData hK)
        (gramSU (su_fieldData hK) ((adC K n : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) n := by
  rw [← su_eq_gramSU hK n]
  intro z hz
  obtain ⟨P, hP⟩ := exists_wittMatrix hK n
  let e' : SU (unitaryInvolution K p f) n ≃* StatedSU n (p ^ f) K :=
    (conjEquiv P hP).trans (MulEquiv.subgroupCongr (SUid_eq_statedSU hK n))
  have hz' : e' z ∈ Subgroup.center (StatedSU n (p ^ f) K) := by
    rw [← map_center_mulEquiv e']
    exact ⟨z, hz, rfl⟩
  rw [(isQuasisimple_statedSU_of_card hK hn hnq).2] at hz'
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp hz'
  have hz1 : (P * (z : GL (Fin n) K) * P⁻¹ : GL (Fin n) K) = Matrix.GeneralLinearGroup.scalar
      (Fin n) c := by
    rw [← coe_conjEquiv P hP z]
    exact hc.symm
  have hz2 : (z : GL (Fin n) K) = Matrix.GeneralLinearGroup.scalar (Fin n) c := by
    have hcen := commute_scalar (ι := Fin n) c P
    calc (z : GL (Fin n) K) = P⁻¹ * (P * z * P⁻¹) * P := by group
      _ = _ := by rw [hz1, mul_assoc, ← hcen.eq]; group
  have hzSU := z.2
  have hm : ((z : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = Matrix.scalar (Fin n) (c : K) := by
    rw [hz2, Matrix.GeneralLinearGroup.coe_scalar]
  refine ⟨c, ?_, ?_, hz2⟩
  · have h2 := hzSU.2
    have hn0 : 0 < n := by omega
    have h3 := congrFun (congrFun h2 ⟨0, hn0⟩) (Fin.rev ⟨0, hn0⟩)
    change conjTr (unitaryInvolution K p f) ((z : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        antidiag n *
      ((z : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = antidiag n at h2
    rw [hm] at h2
    have h4 : conjTr (unitaryInvolution K p f) (Matrix.scalar (Fin n) (c : K)) * antidiag n *
        Matrix.scalar (Fin n) (c : K) = (unitaryInvolution K p f (c : K) * c) • antidiag n := by
      ext i j
      simp [conjTr, Matrix.scalar_apply, Matrix.diagonal_map, mul_comm, mul_left_comm]
    rw [h4] at h2
    have h5 := congrFun (congrFun h2 ⟨0, hn0⟩) (Fin.rev ⟨0, hn0⟩)
    simp [antidiag] at h5
    change (su_fieldData hK).norm (c : K) = 1
    rw [UnitaryFieldData.norm, show (su_fieldData hK).bar (c : K) = unitaryInvolution K p f (c : K)
        from
      congrArg (fun r : K →+* K => r (c : K)) (su_bar hK), mul_comm]
    exact h5
  · have h1 := hzSU.1
    rw [hz2] at h1
    rw [Matrix.GeneralLinearGroup.coe_scalar] at h1
    have h6 : (c : K) ^ n = 1 := by simpa [Matrix.scalar_apply, Matrix.det_diagonal] using h1
    exact Units.ext (by simpa using h6)


theorem su_aut_antidiag (hK : Nat.card K = (p ^ f) ^ 2) {n : ℕ} (hn : 3 ≤ n)
    (hnq : (n, p ^ f) ≠ (3, 2)) (β : MulAut (SU (unitaryInvolution K p f) n)) :
    ∃ (A : GL (Fin n) K) (φ : K ≃+* K),
      conjTr (unitaryInvolution K p f) (A : Matrix (Fin n) (Fin n) K) * antidiag n *
        (A : Matrix (Fin n) (Fin n) K) = antidiag n ∧
      ∀ g : SU (unitaryInvolution K p f) n,
        ((β g : SU (unitaryInvolution K p f) n) : GL (Fin n) K) =
          A * glAut φ (g : GL (Fin n) K) * A⁻¹ := by
  let eE : SU (unitaryInvolution K p f) n ≃* gramSU (su_fieldData hK)
      ((adC K n : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) :=
    MulEquiv.subgroupCongr (su_eq_gramSU hK n)
  have hperf : commutator (gramSU (su_fieldData hK)
      ((adC K n : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) = ⊤ := by
    have h1 : Group.IsPerfect (SU (unitaryInvolution K p f) n) :=
      (isQuasisimple_SU hK hn hnq).1
    exact (Group.IsPerfect.ofSurjective (f := eE.toMonoidHom) eE.surjective).commutator_eq_top
  obtain ⟨A, φ, hA⟩ := su_aut_form (su_fieldData hK) (adC_prime n) hn
    (by rintro ⟨h1, h2⟩; exact hnq (by rw [h1, h2])) hperf (su_center_le hK hn hnq)
    (eE.symm.trans (β.trans eE))
  refine ⟨A, φ, ?_, fun g => ?_⟩
  · have h1 := A.2
    rw [mem_primeFormUnitary] at h1
    have hm : ((A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (su_fieldData hK).bar =
        ((A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (unitaryInvolution K p f) := by
      ext i j
      exact congrArg (fun r : K →+* K => r _) (su_bar hK)
    unfold conjTr
    rw [← hm]
    exact h1
  · exact hA (eE g)

end NikolovSegal.Quasisimple.LargeField.U
