module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.Sp4
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Layers
public import CFSG.RankThree.PartTwo.KFacts.AutPSp4Even
public import CFSG.LocalAnalysis.ComponentInitial.SymplecticPerfectCoverOuterPrime

/-!
# `Sp_4(2^f)`: standard automorphisms (field × exceptional graph) and their forms
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.C

open NikolovSegal.Quasisimple.LargeField (twComm_mul)

open Matrix CFSG.Open NikolovSegal.Quasisimple.Width.Sp
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag
open CFSG.QuasithinUnique.Lin2.Five (tauSp tauEquiv tauAut tauAut_proj tauSp_tauSp frobAut)
open CFSG.RankThree.PartTwo.KFacts (exists_eq_conjAut_mul_fieldAut_mul_tauAut_pow tauSp_fieldSp
  tauAut_mul_fieldAut)

variable {K : Type} [Field K] [Finite K] [CharP K 2]

/-- The standard automorphisms `fieldSp σ * τ^ε` of `Sp_4(2^f)`. -/
@[expose] noncomputable def stdE (σ : K ≃+* K) (ε : ℕ) : MulAut (StatedSp 2 K) :=
  fieldSp 2 K σ * (tauEquiv : MulAut (StatedSp 2 K)) ^ ε

theorem tauEquiv_fieldSp (σ : K ≃+* K) :
    (tauEquiv : MulAut (StatedSp 2 K)) * fieldSp 2 K σ = fieldSp 2 K σ * tauEquiv := by
  apply MulEquiv.ext
  intro g
  exact tauSp_fieldSp σ g

theorem tauEquiv_sq : (tauEquiv : MulAut (StatedSp 2 K)) * tauEquiv = fieldSp 2 K (frobAut K) := by
  apply MulEquiv.ext
  intro g
  exact tauSp_tauSp g

theorem spDescent_tauEquiv : spDescent 2 K (tauEquiv : MulAut (StatedSp 2 K)) = tauAut := by
  ext x
  obtain ⟨h, rfl⟩ := proj_surjective x
  rw [spDescent_proj, tauAut_proj]
  rfl

theorem spDescent_fieldSp (σ : K ≃+* K) : spDescent 2 K (fieldSp 2 K σ) = fieldAut 2 K σ := by
  ext x
  obtain ⟨h, rfl⟩ := proj_surjective x
  rfl

theorem spDescent_stdE (σ : K ≃+* K) (ε : ℕ) :
    spDescent 2 K (stdE σ ε) = fieldAut 2 K σ * tauAut ^ ε := by
  simp only [stdE, map_mul, map_pow, spDescent_tauEquiv, spDescent_fieldSp]

theorem psp4e_std_form (β : MulAut (StatedProj (StatedSp 2 K))) :
    ∃ (g : StatedProj (StatedSp 2 K)) (σ : K ≃+* K) (ε : ℕ), ε ≤ 1 ∧
      β = MulAut.conj g * (fieldAut 2 K σ * tauAut ^ ε) := by
  obtain ⟨A, σ, ε, hε, h⟩ := exists_eq_conjAut_mul_fieldAut_mul_tauAut_pow β
  have : Fintype K := Fintype.ofFinite K
  have hin : conjAut 2 K A ∈ CFSG.ComponentClassification.OuterAutomorphisms.inner
      (StatedProj (StatedSp 2 K)) :=
    conjAut_mem_inner_of_isSquare (FiniteField.isSquare_of_char_two (ringChar.eq K 2) _)
  obtain ⟨g, hg⟩ := hin
  exact ⟨g, σ, ε, hε, by rw [h, ← hg]; simp only [mul_assoc]⟩

theorem sp4e_std_form (hK : 4 ≤ Nat.card K) (β : MulAut (StatedSp 2 K)) :
    ∃ (g : StatedSp 2 K) (σ : K ≃+* K) (ε : ℕ), ε ≤ 1 ∧ β = MulAut.conj g * stdE σ ε := by
  obtain ⟨g, σ, ε, hε, h⟩ := psp4e_std_form (spDescent 2 K β)
  obtain ⟨g, rfl⟩ := proj_surjective g
  refine ⟨g, σ, ε, hε, ?_⟩
  have hd : spDescent 2 K (MulAut.conj g * stdE σ ε) = spDescent 2 K β := by
    rw [map_mul, spDescent_conj, spDescent_stdE, ← h]
  have h1 : spDescent 2 K ((MulAut.conj g * stdE σ ε)⁻¹ * β) = 1 := by
    rw [map_mul, map_inv, hd, inv_mul_cancel]
  have := sp_aut_trivial_of_descent (n := 2) (by norm_num) hK _ h1
  exact (inv_mul_eq_one.mp this).symm

theorem stdE_zero (σ : K ≃+* K) : stdE σ 0 = fieldSp 2 K σ := by simp [stdE]

theorem stdE_one (σ : K ≃+* K) : stdE σ 1 = fieldSp 2 K σ * tauEquiv := by simp [stdE]

theorem stdE_mul_stdE (σ τ : K ≃+* K) :
    stdE σ 1 * stdE τ 1 = fieldSp 2 K (σ * τ * frobAut K) := by
  rw [stdE_one, stdE_one, map_mul, map_mul]
  calc fieldSp 2 K σ * tauEquiv * (fieldSp 2 K τ * tauEquiv)
      = fieldSp 2 K σ * (tauEquiv * fieldSp 2 K τ) * tauEquiv := by simp only [mul_assoc]
    _ = fieldSp 2 K σ * (fieldSp 2 K τ * tauEquiv) * tauEquiv := by rw [tauEquiv_fieldSp]
    _ = fieldSp 2 K σ * fieldSp 2 K τ * (tauEquiv * tauEquiv) := by simp only [mul_assoc]
    _ = _ := by rw [tauEquiv_sq]

theorem dMu_one : dMu 2 K 1 = 1 := by
  apply Subtype.ext
  apply Units.ext
  simp [dMu, dMuGL, dmMat, fromBlocks_one]

theorem spStd_one (σ : K ≃+* K) : spStd 2 K 1 σ = fieldSp 2 K σ := by
  have : conjSp 2 K (dMu 2 K 1) = 1 := by rw [dMu_one, map_one]
  simp [spStd, this]

theorem pair_modeA {G : Type*} [Group G] (γa γb : MulAut G) (c x : G) :
    twComm (MulAut.conj c * γa) x * twComm (MulAut.conj (1 : G) * γb) 1 =
      twComm (MulAut.conj c * γa) x := by
  simp [twComm]

theorem pair_modeB {G : Type*} [Group G] (γa γb : MulAut G) (c x : G) :
    twComm (MulAut.conj (1 : G) * γa) 1 * twComm (MulAut.conj c * γb) x =
      twComm (MulAut.conj c * γb) x := by
  simp [twComm]

theorem pair_modeAB {G : Type*} [Group G] (γa γb : MulAut G) (c x : G) :
    twComm (MulAut.conj (1 : G) * γa) x *
        twComm (MulAut.conj c * γb) ((MulAut.conj (1 : G) * γa) x) =
      twComm (MulAut.conj c * (γb * γa)) x := by
  have := twComm_mul (MulAut.conj c * γb) (MulAut.conj (1 : G) * γa) x
  rw [← this]
  congr 1
  simp [mul_assoc]

/-- One pair of slots yields one effective slot of type `ε = 0`. -/
theorem pair_exists (σa σb : K ≃+* K) (εa εb : ℕ) (ha : εa ≤ 1) (hb : εb ≤ 1) :
    ∃ σ' : K ≃+* K, ∀ c' : StatedSp 2 K, ∃ ca cb : StatedSp 2 K, ∀ x' : StatedSp 2 K,
      ∃ xa xb : StatedSp 2 K,
        twComm (MulAut.conj ca * stdE σa εa) xa * twComm (MulAut.conj cb * stdE σb εb) xb =
          twComm (MulAut.conj c' * spStd 2 K 1 σ') x' := by
  interval_cases εa
  · refine ⟨σa, fun c' => ⟨c', 1, fun x' => ⟨x', 1, ?_⟩⟩⟩
    rw [stdE_zero, spStd_one, ← stdE_zero σa]
    exact pair_modeA _ (stdE σb εb) c' x'
  · interval_cases εb
    · refine ⟨σb, fun c' => ⟨1, c', fun x' => ⟨1, x', ?_⟩⟩⟩
      rw [spStd_one, ← stdE_zero σb]
      exact pair_modeB (stdE σa 1) _ c' x'
    · refine ⟨σb * σa * frobAut K, fun c' => ⟨1, c', fun x' => ⟨x', ((MulAut.conj (1 : StatedSp 2 K) * stdE σa 1 : MulAut (StatedSp 2 K))) x', ?_⟩⟩⟩
      rw [spStd_one, ← stdE_mul_stdE]
      exact pair_modeAB (stdE σa 1) (stdE σb 1) c' x'

end NikolovSegal.Quasisimple.LargeField.C
