module

public import LeanEval.Ore.Lie.TrialityD4.HCover.Table
public import LeanEval.Ore.Lie.TrialityD4.HCover.Conj
public import LeanEval.Ore.Lie.TrialityD4.HCover.Cyclic
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Covering `SL₂(𝔽₂₇)` by commutator-type triples

Over any field `F` with 27 elements, every `ℓ ∈ SL₂(F)` other than `-1` and the elements of trace `2`
other than `1` is `M n M⁻¹ n⁻¹` with `det M = -1`, `det n = ±1` and `M ⊗ M^(3) ⊗ M^(9) - 1` invertible
(`hcover`), from the `𝔽₂₇` witness table and the cyclic normal form. `h_cover` restates this for
`SL₂(K)` with a Frobenius-cube endomorphism `σ` (the `Q3Fpf` form used in the `q = 3` twisted route).
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.HCover

open Matrix Kronecker

theorem V.ofNat_surj : ∀ v : V, ∃ i : Fin 27, V.ofNat i = v := by decide +kernel
theorem V.ofNat_two : V.ofNat 2 = 2 := by decide +kernel
theorem V.zero_ne_two : (0 : V) ≠ 2 := by decide +kernel
theorem V.three_eq : (3 : V) = 0 := by decide +kernel

theorem table_good (v : V) (hv : v ≠ 2) : ∃ M n : Matrix (Fin 2) (Fin 2) V, Good (comp v) M n := by
  obtain ⟨i, rfl⟩ := V.ofNat_surj v
  have hi : i.val ≠ 2 := fun h => hv (by rw [h, V.ofNat_two])
  obtain ⟨h1, h2, h3, h4⟩ := table_ok i hi
  refine ⟨tM i, tN i, ?_, ?_, ?_, h4⟩
  · simpa [Matrix.det_fin_two, tM] using h1
  · simpa [Matrix.det_fin_two, tN] using h2
  · exact IsUnit.of_mul_eq_one (tB i).det (by rw [← Matrix.det_mul, h3, Matrix.det_one])

section
variable {R S : Type*} [CommRing R] [CommRing S]

theorem tens_map (e : R →+* S) (M : Matrix (Fin 2) (Fin 2) R) :
    tens (M.map e) = (tens M).map e := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  simp [tens, frobM, Matrix.kroneckerMap_apply]

theorem det_map' {m : Type} [Fintype m] [DecidableEq m] (e : R →+* S) (A : Matrix m m R) : (A.map e).det = e A.det :=
  (RingHom.map_det e A).symm

theorem Good.map (e : R →+* S) {ℓ M n : Matrix (Fin 2) (Fin 2) R} (h : Good ℓ M n) :
    Good (ℓ.map e) (M.map e) (n.map e) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [det_map', h1, map_neg, map_one]
  · rcases h2 with h | h
    · left; rw [det_map', h, map_one]
    · right; rw [det_map', h, map_neg, map_one]
  · have : tens (M.map e) - 1 = (tens M - 1).map e := by
      rw [tens_map]
      simpa using (map_sub e.mapMatrix (tens M) 1).symm
    rw [this, det_map']
    exact h3.map e
  · rw [← Matrix.map_mul, ← Matrix.map_mul, h4, Matrix.map_mul]

theorem comp_map (e : R →+* S) (t : R) : (comp t).map e = comp (e t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [comp]

end

variable {F : Type*} [Field F] [Fintype F]

/-- **H-cover certificate** for `F = F₂₇`: every `ℓ ∈ SL₂(F₂₇)` other than `-1` and the non-trivial
transvections is `M n M⁻¹ n⁻¹` with `det M = -1`, `det n = ±1`, and `M ⊗ M^(3) ⊗ M^(9) - 1`
invertible. -/
theorem hcover (hF : Fintype.card F = 27) (ℓ : Matrix (Fin 2) (Fin 2) F) (hdet : ℓ.det = 1)
    (hm1 : ℓ ≠ -1) (htr : ℓ = 1 ∨ ℓ.trace ≠ 2) :
    ∃ M n : Matrix (Fin 2) (Fin 2) F, M.det = -1 ∧ (n.det = 1 ∨ n.det = -1) ∧
      IsUnit (tens M - 1).det ∧ ℓ = M * (n * M⁻¹ * n⁻¹) := by
  obtain ⟨e⟩ : Nonempty (V ≃+* F) :=
    ⟨FiniteField.ringEquivOfCardEq (by rw [V.card, hF])⟩
  have h3 : (3 : F) = 0 := by rw [← map_ofNat e 3, V.three_eq, map_zero]
  haveI : CharP F 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).2 h3
  have key : ∀ t : F, t ≠ 2 → ∃ M n, Good (comp t) M n := by
    intro t ht
    obtain ⟨M, n, h⟩ := table_good (e.symm t) (fun h => ht (by rw [← e.apply_symm_apply t, h]; exact map_ofNat e 2))
    refine ⟨M.map (e : V →+* F), n.map (e : V →+* F), ?_⟩
    have := h.map (e : V →+* F)
    rw [comp_map] at this
    simpa using this
  have fin : ∀ M n : Matrix (Fin 2) (Fin 2) F, ∀ ℓ' : Matrix (Fin 2) (Fin 2) F,
      Good ℓ' M n → ℓ' = M * (n * M⁻¹ * n⁻¹) := by
    rintro M n ℓ' ⟨h1, h2, -, h4⟩
    have hM : IsUnit M.det := by rw [h1]; exact isUnit_one.neg
    have hn : IsUnit n.det := by rcases h2 with h | h <;> rw [h]; exacts [isUnit_one, isUnit_one.neg]
    have hM' : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
    have hn' : n * n⁻¹ = 1 := Matrix.mul_nonsing_inv n hn
    have hMn : IsUnit (n * M).det := by rw [Matrix.det_mul]; exact hn.mul hM
    have hq : n * M * (n * M)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hMn
    rw [Matrix.mul_inv_rev] at hq
    calc ℓ' = ℓ' * (n * M * (M⁻¹ * n⁻¹)) := by rw [hq, Matrix.mul_one]
      _ = (ℓ' * n * M) * (M⁻¹ * n⁻¹) := by simp only [Matrix.mul_assoc]
      _ = M * (n * M⁻¹ * n⁻¹) := by rw [h4]; simp only [Matrix.mul_assoc]
  by_cases h1 : ℓ = 1
  · obtain ⟨M, n, h⟩ := key 0 (by
    intro h; have := congrArg e.symm h
    rw [map_zero, map_ofNat] at this; exact V.zero_ne_two this)
    obtain ⟨hd, -, hu, -⟩ := h
    refine ⟨M, 1, hd, Or.inl Matrix.det_one, hu, ?_⟩
    have hM : IsUnit M.det := by rw [hd]; exact isUnit_one.neg
    simp [h1, Matrix.mul_nonsing_inv M hM]
  · have ht : ℓ.trace ≠ 2 := htr.resolve_left h1
    obtain ⟨P, hP, hlP⟩ := exists_cyclic ℓ hdet h1 hm1
    obtain ⟨M, n, hg⟩ := key ℓ.trace ht
    have hc := hg.conj P hP
    have hl : P * comp ℓ.trace * P⁻¹ = ℓ := by
      rw [← hlP, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP,
        Matrix.mul_one]
    rw [hl] at hc
    exact ⟨_, _, hc.1, hc.2.1, hc.2.2.1, fin _ _ _ hc⟩

/-- The statement in the form used by the `³D₄(3)` fixed-point-free step: `σ` is the cube map on a
field of 27 elements, `Q3Fpf σ M` says `(M ⊗ M^σ) ⊗ M^σσ - 1` is invertible. -/
def Q3Fpf {K : Type*} [Field K] (σ : K →+* K) (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ((M ⊗ₖ M.map σ) ⊗ₖ ((M.map σ).map σ) - 1).det ≠ 0

/-- Covering of `SL₂(K)`, `|K| = 27`, in the `Q3Fpf` form used by the `q = 3` twisted route. -/
theorem h_cover {K : Type*} [Field K] [Finite K] (σ : K →+* K) (hcard : Nat.card K = 27)
    (hσ : ∀ c, σ c = c ^ 3) (S : Matrix.SpecialLinearGroup (Fin 2) K) (hS : S ≠ -1)
    (hS' : S = 1 ∨ (S : Matrix (Fin 2) (Fin 2) K) 0 0 + (S : Matrix (Fin 2) (Fin 2) K) 1 1 ≠ 2) :
    ∃ M N : Matrix (Fin 2) (Fin 2) K, M.det = -1 ∧ (N.det = 1 ∨ N.det = -1) ∧ Q3Fpf σ M ∧
      (S : Matrix (Fin 2) (Fin 2) K) = M * (N * M⁻¹ * N⁻¹) := by
  haveI := Fintype.ofFinite K
  have hF : Fintype.card K = 27 := by rw [← Nat.card_eq_fintype_card, hcard]
  have hm1 : (S : Matrix (Fin 2) (Fin 2) K) ≠ -1 := fun h => hS (Subtype.ext (by simpa using h))
  have hsl : (S : Matrix (Fin 2) (Fin 2) K).det = 1 := S.2
  have htr : (S : Matrix (Fin 2) (Fin 2) K) = 1 ∨ (S : Matrix (Fin 2) (Fin 2) K).trace ≠ 2 := by
    rcases hS' with h | h
    · left; rw [h]; rfl
    · right; simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using h
  obtain ⟨M, N, h1, h2, h3, h4⟩ := hcover hF _ hsl hm1 htr
  refine ⟨M, N, h1, h2, ?_, h4⟩
  have e1 : (M.map σ) = frobM M := by ext i j; simp [frobM, hσ]
  have e2 : ((M.map σ).map σ) = frobM (frobM M) := by rw [e1]; ext i j; simp [frobM, hσ]
  unfold Q3Fpf
  rw [e2, e1]
  exact h3.ne_zero

end CFSG.LeanEval.Ore.HCover
