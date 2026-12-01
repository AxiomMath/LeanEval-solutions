module

public import LeanEval.Ore.Lie.GLCore.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.AnnihilatingPolynomial

/-!
# Polynomials of block-triangular matrices; cyclicity of block-triangular gluings

For `M = fromBlocks P 0 C Q` (block lower triangular), `f(M) = fromBlocks f(P) 0 (llBlock f P Q C) f(Q)`
with `llBlock f P Q C = ∑ⱼ fⱼ ∑_{i<j} Qⁱ C P^{j-1-i}`; symmetrically for block upper triangular.

Cyclicity criterion (`P` with irreducible charpoly `φ`, `Q` cyclic of charpoly `f'`): the minimal
polynomial `μ` of `M` is divisible by `minpoly P = φ` and by `f'`, and divides `φ f'`.
* `φ`, `f'` coprime: `μ = φ f'`.
* `φ ∣ f'`: `μ ∈ {f', φ f'}`, so `M` is cyclic iff `f'(M) ≠ 0` iff `llBlock f' P Q C ≠ 0`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Lower-left block of `f (fromBlocks P 0 C Q)`. -/
@[expose] noncomputable def llBlock (f : K[X]) (P : Matrix m m K) (Q : Matrix n n K)
    (C : Matrix n m K) : Matrix n m K :=
  ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff j • ∑ i ∈ Finset.range j, Q ^ i * C * P ^ (j - 1 - i)

/-- Upper-right block of `f (fromBlocks P R 0 Q)`. -/
@[expose] noncomputable def urBlock (f : K[X]) (P : Matrix m m K) (Q : Matrix n n K)
    (R : Matrix m n K) : Matrix m n K :=
  ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff j • ∑ i ∈ Finset.range j, P ^ i * R * Q ^ (j - 1 - i)

private theorem fromBlocks_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix m m K) (B : ι → Matrix m n K)
    (C : ι → Matrix n m K) (D : ι → Matrix n n K) :
    ∑ i ∈ s, fromBlocks (A i) (B i) (C i) (D i) =
      fromBlocks (∑ i ∈ s, A i) (∑ i ∈ s, B i) (∑ i ∈ s, C i) (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fromBlocks_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, fromBlocks_add]

private theorem fromBlocks_lower_pow (P : Matrix m m K) (Q : Matrix n n K) (C : Matrix n m K)
    (j : ℕ) : (fromBlocks P 0 C Q) ^ j =
      fromBlocks (P ^ j) 0 (∑ i ∈ Finset.range j, Q ^ i * C * P ^ (j - 1 - i)) (Q ^ j) := by
  induction j with
  | zero => simp [fromBlocks_one]
  | succ j ih =>
    rw [pow_succ, ih, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [← pow_succ]
    congr 1
    rw [Finset.sum_range_succ (fun i => Q ^ i * C * P ^ (j + 1 - 1 - i)), Matrix.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      rw [Matrix.mul_assoc, ← pow_succ]
      congr 2
      omega
    · simp

private theorem fromBlocks_upper_pow (P : Matrix m m K) (Q : Matrix n n K) (R : Matrix m n K)
    (j : ℕ) : (fromBlocks P R 0 Q) ^ j =
      fromBlocks (P ^ j) (∑ i ∈ Finset.range j, P ^ i * R * Q ^ (j - 1 - i)) 0 (Q ^ j) := by
  induction j with
  | zero => simp [fromBlocks_one]
  | succ j ih =>
    rw [pow_succ, ih, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [← pow_succ, ← pow_succ]
    congr 1
    rw [Finset.sum_range_succ (fun i => P ^ i * R * Q ^ (j + 1 - 1 - i)), Matrix.sum_mul,
      add_comm (P ^ j * R)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      rw [Matrix.mul_assoc, ← pow_succ]
      congr 2
      omega
    · simp

theorem aeval_fromBlocks_lower (f : K[X]) (P : Matrix m m K) (Q : Matrix n n K) (C : Matrix n m K) :
    aeval (fromBlocks P 0 C Q) f = fromBlocks (aeval P f) 0 (llBlock f P Q C) (aeval Q f) := by
  simp only [aeval_eq_sum_range, fromBlocks_lower_pow, llBlock, fromBlocks_smul,
    fromBlocks_sum, smul_zero, Finset.sum_const_zero]

theorem aeval_fromBlocks_upper (f : K[X]) (P : Matrix m m K) (Q : Matrix n n K) (R : Matrix m n K) :
    aeval (fromBlocks P R 0 Q) f = fromBlocks (aeval P f) (urBlock f P Q R) 0 (aeval Q f) := by
  simp only [aeval_eq_sum_range, fromBlocks_upper_pow, urBlock, fromBlocks_smul,
    fromBlocks_sum, smul_zero, Finset.sum_const_zero]

/-- Leibniz rule for the lower-left block. -/
theorem llBlock_mul (f g : K[X]) (P : Matrix m m K) (Q : Matrix n n K) (C : Matrix n m K) :
    llBlock (f * g) P Q C = llBlock f P Q C * aeval P g + aeval Q f * llBlock g P Q C := by
  have h := congrArg (fun M => M) (aeval_fromBlocks_lower (f * g) P Q C)
  rw [map_mul, aeval_fromBlocks_lower, aeval_fromBlocks_lower, fromBlocks_multiply] at h
  have := (fromBlocks_inj.1 h).2.2.1
  simpa using this.symm

theorem urBlock_mul (f g : K[X]) (P : Matrix m m K) (Q : Matrix n n K) (R : Matrix m n K) :
    urBlock (f * g) P Q R = aeval P f * urBlock g P Q R + urBlock f P Q R * aeval Q g := by
  have h := aeval_fromBlocks_upper (f * g) P Q R
  rw [map_mul, aeval_fromBlocks_upper, aeval_fromBlocks_upper, fromBlocks_multiply] at h
  have := (fromBlocks_inj.1 h).2.1
  simpa using this.symm

private theorem minpoly_of_irreducible {φ : K[X]} (hφ : Irreducible φ) (P : Matrix m m K)
    (hP : P.charpoly = φ) : minpoly K P = φ := by
  have hd : minpoly K P ∣ φ := hP ▸ minpoly.dvd K P (Matrix.aeval_self_charpoly P)
  have hm : (minpoly K P).Monic := minpoly.monic (Matrix.isIntegral P)
  have hφm : φ.Monic := hP ▸ Matrix.charpoly_monic P
  obtain ⟨c, hc⟩ := hd
  rcases hφ.isUnit_or_isUnit hc with hu | hu
  · exfalso
    have h1 := hm.eq_one_of_isUnit hu
    by_cases hne : Nonempty m
    · exact minpoly.ne_one K P h1
    · rw [not_nonempty_iff] at hne
      have : P.charpoly = 1 := by simp [Matrix.charpoly]
      rw [hP] at this
      exact hφ.not_isUnit (this ▸ isUnit_one)
  · exact eq_of_monic_of_associated hm hφm ⟨hu.unit, by rw [hu.unit_spec]; exact hc.symm⟩

/-- A matrix whose characteristic polynomial is irreducible is cyclic. -/
theorem isCyc_of_irreducible {φ : K[X]} (hφ : Irreducible φ) (P : Matrix m m K)
    (hP : P.charpoly = φ) : IsCyc P φ :=
  ⟨hP, minpoly_of_irreducible hφ P hP⟩

private theorem minpoly_glue {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι K}
    {φ f' : K[X]} (hφm : φ.Monic) (hf'm : f'.Monic) (hχ : M.charpoly = φ * f')
    (hφ : φ ∣ minpoly K M) (hf' : f' ∣ minpoly K M)
    (h : IsCoprime φ f' ∨ (Irreducible φ ∧ aeval M f' ≠ 0)) : minpoly K M = φ * f' := by
  have hm : (minpoly K M).Monic := minpoly.monic (Matrix.isIntegral M)
  have hd : minpoly K M ∣ φ * f' := hχ ▸ minpoly.dvd K M (Matrix.aeval_self_charpoly M)
  rcases h with hcop | ⟨hirr, hne⟩
  · exact eq_of_monic_of_associated hm (hφm.mul hf'm)
      (associated_of_dvd_dvd (hcop.mul_dvd hφ hf') hd).symm
  · obtain ⟨a, ha⟩ := hf'
    obtain ⟨b, hb⟩ := hd
    have hf0 : f' ≠ 0 := hf'm.ne_zero
    have hab : φ = a * b := by
      refine mul_left_cancel₀ hf0 ?_
      calc f' * φ = φ * f' := mul_comm _ _
        _ = minpoly K M * b := hb
        _ = f' * (a * b) := by rw [ha]; ring
    rcases hirr.isUnit_or_isUnit hab with hu | hu
    · exfalso
      have : f' = minpoly K M :=
        eq_of_monic_of_associated hf'm hm ⟨hu.unit, by rw [hu.unit_spec]; exact ha.symm⟩
      exact hne (this ▸ minpoly.aeval K M)
    · exact eq_of_monic_of_associated hm (hφm.mul hf'm)
        ⟨hu.unit, by rw [hu.unit_spec]; exact hb.symm⟩

private theorem glue_lower_aux {φ f' : K[X]} (hφ : Irreducible φ)
    (P : Matrix m m K) (hP : P.charpoly = φ) (Q : Matrix n n K) (hQ : IsCyc Q f')
    (C : Matrix n m K) :
    (fromBlocks P 0 C Q).charpoly = φ * f' ∧ φ ∣ minpoly K (fromBlocks P 0 C Q) ∧
      f' ∣ minpoly K (fromBlocks P 0 C Q) := by
  have h := minpoly.aeval K (fromBlocks P 0 C Q)
  rw [aeval_fromBlocks_lower, ← fromBlocks_zero] at h
  have h' := fromBlocks_inj.1 h
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.charpoly_fromBlocks_zero₁₂, hP, hQ.1]
  · rw [← minpoly_of_irreducible hφ P hP]; exact minpoly.dvd K P h'.1
  · rw [← hQ.2]; exact minpoly.dvd K Q h'.2.2.2

private theorem glue_upper_aux {φ f' : K[X]} (hφ : Irreducible φ)
    (P : Matrix m m K) (hP : P.charpoly = φ) (Q : Matrix n n K) (hQ : IsCyc Q f')
    (R : Matrix m n K) :
    (fromBlocks P R 0 Q).charpoly = φ * f' ∧ φ ∣ minpoly K (fromBlocks P R 0 Q) ∧
      f' ∣ minpoly K (fromBlocks P R 0 Q) := by
  have h := minpoly.aeval K (fromBlocks P R 0 Q)
  rw [aeval_fromBlocks_upper, ← fromBlocks_zero] at h
  have h' := fromBlocks_inj.1 h
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.charpoly_fromBlocks_zero₂₁, hP, hQ.1]
  · rw [← minpoly_of_irreducible hφ P hP]; exact minpoly.dvd K P h'.1
  · rw [← hQ.2]; exact minpoly.dvd K Q h'.2.2.2

private theorem monics {φ f' : K[X]} (P : Matrix m m K) (hP : P.charpoly = φ)
    (Q : Matrix n n K) (hQ : IsCyc Q f') : φ.Monic ∧ f'.Monic :=
  ⟨hP ▸ Matrix.charpoly_monic P, hQ.1 ▸ Matrix.charpoly_monic Q⟩

theorem isCyc_lower_of_coprime {φ f' : K[X]} (hφ : Irreducible φ) (hcop : IsCoprime φ f')
    (P : Matrix m m K) (hP : P.charpoly = φ) (Q : Matrix n n K) (hQ : IsCyc Q f') (C : Matrix n m K) :
    IsCyc (fromBlocks P 0 C Q) (φ * f') := by
  obtain ⟨h1, h2, h3⟩ := glue_lower_aux hφ P hP Q hQ C
  obtain ⟨hm1, hm2⟩ := monics P hP Q hQ
  exact ⟨h1, minpoly_glue hm1 hm2 h1 h2 h3 (Or.inl hcop)⟩

theorem isCyc_upper_of_coprime {φ f' : K[X]} (hφ : Irreducible φ) (hcop : IsCoprime φ f')
    (P : Matrix m m K) (hP : P.charpoly = φ) (Q : Matrix n n K) (hQ : IsCyc Q f') (R : Matrix m n K) :
    IsCyc (fromBlocks P R 0 Q) (φ * f') := by
  obtain ⟨h1, h2, h3⟩ := glue_upper_aux hφ P hP Q hQ R
  obtain ⟨hm1, hm2⟩ := monics P hP Q hQ
  exact ⟨h1, minpoly_glue hm1 hm2 h1 h2 h3 (Or.inl hcop)⟩

theorem isCyc_lower_of_llBlock {φ f' : K[X]} (hφ : Irreducible φ) (hdvd : φ ∣ f')
    (P : Matrix m m K) (hP : P.charpoly = φ) (Q : Matrix n n K) (hQ : IsCyc Q f') (C : Matrix n m K)
    (hll : llBlock f' P Q C ≠ 0) : IsCyc (fromBlocks P 0 C Q) (φ * f') := by
  obtain ⟨h1, h2, h3⟩ := glue_lower_aux hφ P hP Q hQ C
  obtain ⟨hm1, hm2⟩ := monics P hP Q hQ
  refine ⟨h1, minpoly_glue hm1 hm2 h1 h2 h3 (Or.inr ⟨hφ, fun h0 => hll ?_⟩)⟩
  rw [aeval_fromBlocks_lower, ← fromBlocks_zero] at h0
  exact (fromBlocks_inj.1 h0).2.2.1

theorem isCyc_upper_of_urBlock {φ f' : K[X]} (hφ : Irreducible φ) (hdvd : φ ∣ f')
    (P : Matrix m m K) (hP : P.charpoly = φ) (Q : Matrix n n K) (hQ : IsCyc Q f') (R : Matrix m n K)
    (hur : urBlock f' P Q R ≠ 0) : IsCyc (fromBlocks P R 0 Q) (φ * f') := by
  obtain ⟨h1, h2, h3⟩ := glue_upper_aux hφ P hP Q hQ R
  obtain ⟨hm1, hm2⟩ := monics P hP Q hQ
  refine ⟨h1, minpoly_glue hm1 hm2 h1 h2 h3 (Or.inr ⟨hφ, fun h0 => hur ?_⟩)⟩
  rw [aeval_fromBlocks_upper, ← fromBlocks_zero] at h0
  exact (fromBlocks_inj.1 h0).2.1

/-- vector whose annihilator is generated by the minimal polynomial -/
private theorem exists_vec (Q : Matrix n n K) :
    ∃ u : n → K, ∀ p : K[X], aeval Q p *ᵥ u = 0 ↔ minpoly K Q ∣ p := by
  let L : Module.End K (n → K) := Matrix.toLinAlgEquiv' Q
  obtain ⟨x, hx⟩ := Module.exists_ker_toSpanSingleton_eq_annihilator K[X] (Module.AEval' L)
  refine ⟨(Module.AEval'.of L).symm x, fun p => ?_⟩
  have h1 : p ∈ (LinearMap.toSpanSingleton K[X] (Module.AEval' L) x).ker ↔ minpoly K Q ∣ p := by
    rw [hx, ← Polynomial.span_minpoly_eq_annihilator K L, Ideal.mem_span_singleton,
      ← Matrix.minpoly_toLin' Q]; rfl
  have hL : ∀ p : K[X], aeval L p = Matrix.toLinAlgEquiv' (aeval Q p) := fun p =>
    Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' : Matrix n n K ≃ₐ[K] _).toAlgHom Q p
  rw [← h1, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
  have : p • x = Module.AEval'.of L (aeval L p ((Module.AEval'.of L).symm x)) := by
    have e := Module.AEval.of_aeval_smul L p ((Module.AEval'.of L).symm x)
    rw [LinearEquiv.apply_symm_apply] at e
    exact e.symm
  rw [this, LinearEquiv.map_eq_zero_iff, hL]
  rfl

private theorem exists_vec_surj (Q : Matrix n n K) (u : n → K)
    (hu : ∀ p : K[X], aeval Q p *ᵥ u = 0 ↔ Q.charpoly ∣ p) (v : n → K) :
    ∃ p : K[X], aeval Q p *ᵥ u = v := by
  let T0 : K[X] →ₗ[K] (n → K) :=
    { toFun := fun p => aeval Q p *ᵥ u
      map_add' := fun p q => by simp [add_mulVec]
      map_smul' := fun c p => by simp [smul_mulVec] }
  let T := T0.domRestrict (degreeLT K (Fintype.card n))
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have h1 : aeval Q (p : K[X]) *ᵥ u = 0 := hp
    have h2 := (hu _).1 h1
    have h3 : (p : K[X]) ∈ degreeLT K (Fintype.card n) := p.2
    rw [mem_degreeLT] at h3
    exact Subtype.ext (eq_zero_of_dvd_of_degree_lt h2 (by
      rw [Matrix.charpoly_degree_eq_dim]; exact h3))
  have hrank : Module.finrank K (degreeLT K (Fintype.card n)) = Module.finrank K (n → K) := by
    rw [LinearEquiv.finrank_eq (degreeLTEquiv K (Fintype.card n))]
    simp
  haveI : FiniteDimensional K (degreeLT K (Fintype.card n)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv K (Fintype.card n)).symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj
  obtain ⟨p, hp⟩ := hsurj v
  exact ⟨p, hp⟩

/-- For `Q` cyclic with characteristic polynomial `φ * h`: `ker h(Q) = range φ(Q)`. -/
theorem ker_aeval_eq_range {φ h : K[X]} (Q : Matrix n n K) (hQ : IsCyc Q (φ * h)) (v : n → K) :
    aeval Q h *ᵥ v = 0 ↔ ∃ w, aeval Q φ *ᵥ w = v := by
  have hcp : Q.charpoly = φ * h := hQ.1
  have hmp : minpoly K Q = φ * h := hQ.2
  constructor
  · intro hv
    obtain ⟨u, hu⟩ := exists_vec Q
    have hu' : ∀ p : K[X], aeval Q p *ᵥ u = 0 ↔ Q.charpoly ∣ p := by
      intro p; rw [hu, hmp, hcp]
    obtain ⟨p, rfl⟩ := exists_vec_surj Q u hu' v
    rw [Matrix.mulVec_mulVec, ← map_mul] at hv
    have h1 : φ * h ∣ h * p := by rw [← hmp]; exact (hu _).1 hv
    have hh : h ≠ 0 := by
      rintro rfl
      have : (φ * 0 : K[X]) = 0 := mul_zero φ
      rw [this] at hcp
      exact (Matrix.charpoly_monic Q).ne_zero hcp
    rw [mul_comm φ h] at h1
    obtain ⟨q, rfl⟩ := (mul_dvd_mul_iff_left hh).1 h1
    exact ⟨aeval Q q *ᵥ u, by rw [Matrix.mulVec_mulVec, ← map_mul]⟩
  · rintro ⟨w, rfl⟩
    rw [Matrix.mulVec_mulVec, ← map_mul, mul_comm, ← hcp, Matrix.aeval_self_charpoly]
    simp

end CFSG.LeanEval.Ore.GLCore
