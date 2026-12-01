module

public import CFSG.Open.StatedDefs
public import Mathlib

/-!
# T1-LS: Levi-type embeddings `SL_k(K) → PSU_n(q)` and `SL_2(q) → PSU_n(q)`

A general principle: if `P` is invertible with `P̄ᵀ P = J` (`J` a hermitian Gram matrix) and `D` is a
group of matrices with `D̄ᵀ J D = J`, `det D = 1`, then `P D P⁻¹` is special unitary for the
standard form.  We pad by an identity block and reindex to `Fin n`.

## Blueprint

Node `LS-Levi` of `BLUEPRINT.md`; used by `LS/Classical.lean` (node `LS-cl`) for type `²A`.

## References

* V. Landazuri, G. Seitz, J. Algebra 32 (1974).
* P. Kleidman, M. Liebeck, *The subgroup structure of the finite classical groups*.
* N. Nikolov, D. Segal, Ann. Math. 165 (2007) (arXiv 1102.3037).
-/

@[expose] public section

set_option autoImplicit false

namespace NikolovSegal.KeyThm.T1

open Matrix CFSG.Open

/-- The core: from hermitian data on an index type `α` with `|α| ≤ n`, a hom `G → PSU_n(q)`. -/
theorem exists_hom_of_hermitian_data (n q : ℕ) (K : Type) [Field K] (σ : K →+* K)
    (hσ : ∀ x, σ x = x ^ q) (α : Type) [Fintype α] [DecidableEq α] (hα : Fintype.card α ≤ n)
    (G : Type) [Group G] (P0 Q0 J0 : Matrix α α K) (hQP : Q0 * P0 = 1)
    (hP : (P0.map σ)ᵀ * P0 = J0) (D0 : G →* Matrix α α K)
    (hD : ∀ g, ((D0 g).map σ)ᵀ * J0 * D0 g = J0) (hdet : ∀ g, (D0 g).det = 1)
    (g0 : G) (hnon : ∀ c : K, D0 g0 ≠ c • (1 : Matrix α α K)) :
    ∃ φ : G →* StatedProj (StatedSU n q K), φ ≠ 1 := by
  classical
  let m := n - Fintype.card α
  have hcard : Fintype.card (α ⊕ Fin m) = n := by simp [m]; omega
  let e : (α ⊕ Fin m) ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let P : Matrix (α ⊕ Fin m) (α ⊕ Fin m) K := fromBlocks P0 0 0 1
  let Q : Matrix (α ⊕ Fin m) (α ⊕ Fin m) K := fromBlocks Q0 0 0 1
  have hQP' : Q * P = 1 := by
    simp [P, Q, fromBlocks_multiply, hQP]
  have hPQ : P * Q = 1 := mul_eq_one_comm.1 hQP'
  let J : Matrix (α ⊕ Fin m) (α ⊕ Fin m) K := fromBlocks J0 0 0 1
  have hPJ : (P.map σ)ᵀ * P = J := by
    simp [P, J, fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply, ← hP]
  let Dm : G →* Matrix (α ⊕ Fin m) (α ⊕ Fin m) K :=
    { toFun := fun g => fromBlocks (D0 g) 0 0 1
      map_one' := by simp
      map_mul' := by intro g h; simp [fromBlocks_multiply] }
  have hDJ : ∀ g, ((Dm g).map σ)ᵀ * J * Dm g = J := by
    intro g
    have := hD g
    simp [Dm, J, fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply, this]
  have h3 : ∀ X, Q * (P * X) = X := fun X => by rw [← mul_assoc, hQP', one_mul]
  let Ψ : G →* Matrix (α ⊕ Fin m) (α ⊕ Fin m) K :=
    { toFun := fun g => P * Dm g * Q
      map_one' := by simp [hPQ]
      map_mul' := by
        intro g h
        simp only [map_mul, mul_assoc, h3] }
  let Φ : G →* Matrix (Fin n) (Fin n) K :=
    (MonoidHomClass.toMonoidHom (Matrix.reindexAlgEquiv K K e)).comp Ψ
  let ψ : G →* GL (Fin n) K := Φ.toHomUnits
  have hu : ∀ g, ((Ψ g).map σ)ᵀ * Ψ g = 1 := by
    intro g
    have hb : ∀ X : Matrix (α ⊕ Fin m) (α ⊕ Fin m) K, (Ψ g).map σ = (P.map σ) * (Dm g).map σ * Q.map σ := by
      intro X; simp [Ψ, Matrix.map_mul]
    have hQ' : (Q.map σ)ᵀ * (P.map σ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Matrix.map_mul, hPQ]; simp
    calc ((Ψ g).map σ)ᵀ * Ψ g
        = (Q.map σ)ᵀ * ((Dm g).map σ)ᵀ * ((P.map σ)ᵀ * P) * Dm g * Q := by
          rw [hb 1]; simp only [Ψ, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.transpose_mul, mul_assoc]
      _ = 1 := by
          rw [hPJ]
          calc (Q.map σ)ᵀ * ((Dm g).map σ)ᵀ * J * Dm g * Q
              = (Q.map σ)ᵀ * (((Dm g).map σ)ᵀ * J * Dm g) * Q := by simp only [mul_assoc]
            _ = 1 := by rw [hDJ, ← hPJ]; calc (Q.map σ)ᵀ * ((P.map σ)ᵀ * P) * Q
                = ((Q.map σ)ᵀ * (P.map σ)ᵀ) * (P * Q) := by simp only [mul_assoc]
              _ = 1 := by rw [hQ', hPQ, one_mul]
  have hdetΨ : ∀ g, (Ψ g).det = 1 := by
    intro g
    have h1 : P.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ]; simp
    have h2 : (Dm g).det = 1 := by simp [Dm, hdet]
    show (P * Dm g * Q).det = 1
    rw [Matrix.det_mul, Matrix.det_mul, h2]
    linear_combination h1
  have hmem : ∀ g, ψ g ∈ StatedSU n q K := by
    intro g
    apply Subgroup.subset_closure
    have hfun : (fun x : K => x ^ q) = ⇑σ := funext fun x => (hσ x).symm
    refine ⟨?_, ?_⟩
    · show (Φ g).det = 1
      have : Φ g = Matrix.reindexAlgEquiv K K e (Ψ g) := rfl
      rw [this, Matrix.det_reindexAlgEquiv]
      exact hdetΨ g
    · show ((Φ g).map (fun x : K => x ^ q))ᵀ * Φ g = 1
      rw [hfun]
      have := hu g
      have h' : Φ g = Matrix.reindex e e (Ψ g) := rfl
      rw [h', Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.transpose_submatrix,
        Matrix.submatrix_mul_equiv, this]
      simp
  let ψ' : G →* StatedSU n q K := ψ.codRestrict _ hmem
  refine ⟨(QuotientGroup.mk' ((StatedScalars (Fin n) K).subgroupOf (StatedSU n q K))).comp ψ', ?_⟩
  intro h1
  have h2 := DFunLike.congr_fun h1 g0
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, MonoidHom.one_apply,
    QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h2
  obtain ⟨u, hu'⟩ := h2
  have h4 : (Φ g0) = Matrix.scalar (Fin n) (u : K) := by
    have := congrArg (fun x : GL (Fin n) K => (x : Matrix (Fin n) (Fin n) K)) hu'
    simpa [ψ', ψ] using this.symm
  have h5 : Ψ g0 = Matrix.scalar (α ⊕ Fin m) (u : K) := by
    have h' : Φ g0 = Matrix.reindexAlgEquiv K K e (Ψ g0) := rfl
    rw [h'] at h4
    apply (Matrix.reindexAlgEquiv K K e).injective
    rw [h4]
    simp [Matrix.scalar_apply]
  have h6 : Dm g0 = (u : K) • (1 : Matrix (α ⊕ Fin m) (α ⊕ Fin m) K) := by
    have : Dm g0 = Q * Ψ g0 * P := by
      show _ = Q * (P * Dm g0 * Q) * P
      simp only [mul_assoc, h3, hQP', mul_one]
    rw [this, h5]
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, hQP']
  apply hnon (u : K)
  ext i j
  have := congrFun (congrFun h6 (Sum.inl i)) (Sum.inl j)
  simpa [Dm, fromBlocks, Matrix.one_apply] using this

/-- The `q`-Frobenius of a field of order `q ^ 2` is an involutive ring endomorphism. -/
theorem exists_frobenius (q : ℕ) (K : Type) [Field K] [Fintype K] (hK : Fintype.card K = q ^ 2) :
    ∃ σ : K →+* K, (∀ x, σ x = x ^ q) ∧ ∀ x, σ (σ x) = x := by
  obtain ⟨p, hp⟩ := CharP.exists K
  haveI := Fact.mk (CharP.char_is_prime K p)
  obtain ⟨n, hpn, hn⟩ := FiniteField.card K p
  have hq : q ∣ p ^ (n : ℕ) := ⟨q, by rw [← hn, hK]; ring⟩
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hpn).1 hq
  refine ⟨iterateFrobenius K p m, fun x => ?_, fun x => ?_⟩
  · rw [iterateFrobenius_def, hm]
  · rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← hm, ← sq, ← hK]
    exact FiniteField.pow_card x

/-- Elements of `K` (`|K| = q²`) with `a^(q+1) = -1`, another one `b ≠ a`, and a non-fixed `t`. -/
theorem exists_isotropic_elements (q : ℕ) (K : Type) [Field K] [Fintype K]
    (hK : Fintype.card K = q ^ 2) (hq : 2 ≤ q) :
    ∃ a b t : K, a ^ (q + 1) = -1 ∧ b ^ (q + 1) = -1 ∧ b ≠ a ∧ t ^ q ≠ t := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units, hK]
  have hq2 : q ^ 2 = (q - 1) * (q + 1) + 1 := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp; ring
  have hmul : (q - 1) * 2 ≤ (q - 1) * (q + 1) := Nat.mul_le_mul_left _ (by omega)
  have hlt : q - 1 < orderOf g := by rw [hord]; omega
  have hne : g ^ (q - 1) ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) hlt
  have hone : (g ^ (q - 1)) ^ (q + 1) = 1 := by
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord]
    exact ⟨1, by rw [hq2]; simp⟩
  have hneg : ((-1 : Kˣ)) ^ (q - 1) = 1 := by
    rcases Nat.even_or_odd q with he | ho
    · have h2 : ringChar K = 2 := by
        refine FiniteField.even_card_iff_char_two.2 ?_
        rw [hK]
        exact Nat.even_iff.1 (Nat.even_pow.2 ⟨he, by norm_num⟩)
      haveI : CharP K 2 := ringChar.of_eq h2
      have : (-1 : Kˣ) = 1 := Units.ext (by simp [CharTwo.neg_eq])
      rw [this, one_pow]
    · exact (Nat.Odd.sub_odd ho odd_one).neg_one_pow
  obtain ⟨m, hm0⟩ := (mem_powers_iff_mem_zpowers).2 (hg (-1 : Kˣ))
  have hm : g ^ m = -1 := hm0
  have hdvd : (q - 1) * (q + 1) ∣ m * (q - 1) := by
    have : g ^ (m * (q - 1)) = 1 := by rw [pow_mul, hm]; exact hneg
    have := orderOf_dvd_of_pow_eq_one this
    rwa [hord, show q ^ 2 - 1 = (q - 1) * (q + 1) by omega] at this
  obtain ⟨s, hs⟩ : (q + 1) ∣ m := by
    rw [mul_comm m] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) hdvd
  have ha : (g ^ s) ^ (q + 1) = -1 := by
    rw [← pow_mul, mul_comm, ← hs, hm]
  refine ⟨((g ^ s : Kˣ) : K), ((g ^ s * g ^ (q - 1) : Kˣ) : K), ((g : Kˣ) : K), ?_, ?_, ?_, ?_⟩
  · have := congrArg (fun x : Kˣ => (x : K)) ha
    simpa using this
  · have := congrArg (fun x : Kˣ => (x : K))
      (show (g ^ s * g ^ (q - 1)) ^ (q + 1) = -1 by rw [mul_pow, ha, hone, mul_one])
    simpa using this
  · intro h
    apply hne
    have := Units.ext h
    simpa using this
  · intro h
    apply hne
    have h' : g ^ q = g := Units.ext (by simpa using h)
    have : g ^ (q - 1) * g = 1 * g := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul, h']
    exact mul_right_cancel this

section Hyperbolic

variable {K : Type} [Field K] (σ : K →+* K) (ι : Type) [Fintype ι] [DecidableEq ι]

/-- Change of basis from `(e_i, e_i')` to the isotropic vectors `(e_i + a e_i', e_i + b e_i')`. -/
def hypP (a b : K) : Matrix (ι ⊕ ι) (ι ⊕ ι) K :=
  fromBlocks 1 1 (a • 1) (b • 1)

/-- Inverse of `hypP`. -/
def hypQ (a b : K) : Matrix (ι ⊕ ι) (ι ⊕ ι) K :=
  (b - a)⁻¹ • fromBlocks (b • 1) (-1) (-(a • 1)) 1

/-- For `b ≠ a`, `hypQ ι a b` is a left inverse of `hypP ι a b`. -/
theorem hypQ_mul_hypP {a b : K} (hba : b ≠ a) : hypQ ι a b * hypP ι a b = 1 := by
  have hd : b - a ≠ 0 := sub_ne_zero.2 hba
  simp only [hypQ, hypP, Matrix.smul_mul, fromBlocks_multiply]
  simp
  have h1 : b • (1 : Matrix ι ι K) + -(a • 1) = (b - a) • 1 := by rw [sub_smul]; abel
  have h2 : -(a • (1 : Matrix ι ι K)) + b • 1 = (b - a) • 1 := by rw [sub_smul]; abel
  rw [h1, h2, ← fromBlocks_one, fromBlocks_smul, smul_smul, inv_mul_cancel₀ hd, one_smul]
  simp

/-- Applying `σ` entrywise to a scalar matrix `c • 1` and transposing gives `σ c • 1`. -/
theorem scalar_map_transpose (c : K) : (((c • (1 : Matrix ι ι K))).map σ)ᵀ = σ c • 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]

/-- Scalar-matrix identity `1 + x • (y • 1) = (1 + x * y) • 1`. -/
theorem one_add_smul_smul (x y : K) : (1 : Matrix ι ι K) + x • (y • (1 : Matrix ι ι K)) =
    (1 + x * y) • 1 := by
  rw [smul_smul, add_smul, one_smul]

/-- Hermitian Gram matrix of `hypP ι a b` when `σ a * a = σ b * b = -1`. -/
theorem hypP_gram {a b : K} (ha : σ a * a = -1) (hb : σ b * b = -1) :
    ((hypP ι a b).map σ)ᵀ * hypP ι a b =
      fromBlocks 0 ((1 + σ a * b) • 1) ((1 + σ b * a) • 1) 0 := by
  simp only [hypP, fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply]
  simp [scalar_map_transpose, one_add_smul_smul]
  refine ⟨Or.inl (by rw [mul_comm, ha]; ring), by rw [mul_comm b], by rw [mul_comm a],
    Or.inl (by rw [mul_comm, hb]; ring)⟩

/-- `A ↦ diag(A, (Āᵀ)⁻¹)` on `K^k ⊕ K^k`. -/
def levD (k : ℕ) : Matrix.SpecialLinearGroup (Fin k) K →* Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K where
  toFun A := fromBlocks (A : Matrix (Fin k) (Fin k) K) 0 0
    (((((A⁻¹ : Matrix.SpecialLinearGroup (Fin k) K) : Matrix (Fin k) (Fin k) K)).map σ)ᵀ)
  map_one' := by simp
  map_mul' A B := by
    simp [fromBlocks_multiply, _root_.mul_inv_rev, Matrix.transpose_mul, Matrix.map_mul]

/-- `levD σ k A` has determinant `1` when `σ` is an involution. -/
theorem levD_det (hσσ : ∀ x, σ (σ x) = x) (k : ℕ) (A : Matrix.SpecialLinearGroup (Fin k) K) :
    (levD σ k A).det = 1 := by
  simp only [levD, MonoidHom.coe_mk, OneHom.coe_mk, det_fromBlocks_zero₂₁, Matrix.det_transpose]
  have : (((A⁻¹ : Matrix.SpecialLinearGroup (Fin k) K) : Matrix (Fin k) (Fin k) K).map σ).det
      = σ (((A⁻¹ : Matrix.SpecialLinearGroup (Fin k) K) : Matrix (Fin k) (Fin k) K).det) := by
    rw [RingHom.map_det]; rfl
  have h1 := Matrix.SpecialLinearGroup.det_coe (A⁻¹)
  rw [this, h1, map_one, Matrix.SpecialLinearGroup.det_coe, one_mul]

/-- `levD σ k A` preserves the hermitian form with Gram matrix `[[0, c], [c', 0]]` (scalar blocks). -/
theorem levD_gram (hσσ : ∀ x, σ (σ x) = x) (k : ℕ) (A : Matrix.SpecialLinearGroup (Fin k) K)
    (c c' : K) :
    ((levD σ k A).map σ)ᵀ * fromBlocks 0 (c • 1) (c' • 1) 0 * levD σ k A =
      fromBlocks 0 (c • 1) (c' • 1) 0 := by
  have hmm : ∀ X : Matrix (Fin k) (Fin k) K, (X.map σ).map σ = X := by
    intro X; ext i j; simp [hσσ]
  have hmm' : ∀ X : Matrix (Fin k) (Fin k) K, (X.map σ)ᵀ.map σ = Xᵀ := by
    intro X; ext i j; simp [hσσ]
  have h2 : ((A⁻¹ : Matrix.SpecialLinearGroup (Fin k) K) : Matrix (Fin k) (Fin k) K) *
      (A : Matrix (Fin k) (Fin k) K) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
  have h1 : ((A : Matrix (Fin k) (Fin k) K).map σ)ᵀ *
      (((A⁻¹ : Matrix.SpecialLinearGroup (Fin k) K) : Matrix (Fin k) (Fin k) K).map σ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, h2]
    simp
  simp only [levD, MonoidHom.coe_mk, OneHom.coe_mk]
  generalize ((A⁻¹ : Matrix.SpecialLinearGroup (Fin k) K) : Matrix (Fin k) (Fin k) K) = Bi at *
  generalize (A : Matrix (Fin k) (Fin k) K) = B at *
  simp [fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply, hmm, hmm', h1, h2]

end Hyperbolic

/-- **Levi embedding** `SL_{⌊n/2⌋}(K) → PSU_n(q)` for `|K| = q²`, `n ≥ 4`. -/
theorem exists_SL_hom_statedSU (n q : ℕ) (K : Type) [Field K] [Fintype K]
    (hK : Fintype.card K = q ^ 2) (hq : 2 ≤ q) (hn : 4 ≤ n) :
    ∃ φ : Matrix.SpecialLinearGroup (Fin (n / 2)) K →* StatedProj (StatedSU n q K), φ ≠ 1 := by
  classical
  obtain ⟨σ, hσ, hσσ⟩ := exists_frobenius q K hK
  obtain ⟨a, b, t, ha, hb, hba, -⟩ := exists_isotropic_elements q K hK hq
  have ha' : σ a * a = -1 := by rw [hσ, ← pow_succ]; exact ha
  have hb' : σ b * b = -1 := by rw [hσ, ← pow_succ]; exact hb
  have hk : 1 < n / 2 := by omega
  have h01 : (⟨0, by omega⟩ : Fin (n / 2)) ≠ ⟨1, hk⟩ := by simp [Fin.ext_iff]
  let g0 : Matrix.SpecialLinearGroup (Fin (n / 2)) K :=
    ⟨Matrix.transvection (⟨0, by omega⟩ : Fin (n / 2)) ⟨1, hk⟩ 1,
      Matrix.det_transvection_of_ne _ _ h01 _⟩
  refine exists_hom_of_hermitian_data n q K σ hσ (Fin (n / 2) ⊕ Fin (n / 2))
    (by simp; omega) _ (hypP _ a b) (hypQ _ a b) _ (hypQ_mul_hypP _ hba)
    (hypP_gram σ _ ha' hb') (levD σ (n / 2)) (fun A => levD_gram σ hσσ _ A _ _)
    (fun A => levD_det σ hσσ _ A) g0 ?_
  intro c hc
  have := congrFun (congrFun hc (Sum.inl ⟨0, by omega⟩)) (Sum.inl ⟨1, hk⟩)
  simp [levD, g0, Matrix.transvection, Matrix.one_apply, h01] at this

/-- A field of order `q` embeds in a field of order `q²`, with image fixed by `x ↦ x ^ q`. -/
theorem exists_embedding (q : ℕ) (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K]
    (hK : Fintype.card K = q ^ 2) (hF : Fintype.card F = q) :
    ∃ ι : F →+* K, ∀ x, ι x ^ q = ι x := by
  obtain ⟨p, hp⟩ := CharP.exists F
  haveI := Fact.mk (CharP.char_is_prime F p)
  obtain ⟨f, hpf, hf⟩ := FiniteField.card F p
  haveI : CharP K p := charP_of_card_eq_prime_pow (f := 2 * f) (by rw [hK, ← hF, hf]; ring)
  letI := ZMod.algebra F p
  letI := ZMod.algebra K p
  have h1 := FiniteField.pow_finrank_eq_card p F
  have h2 := FiniteField.pow_finrank_eq_card p K
  have e1 : Module.finrank (ZMod p) F = f := Nat.pow_right_injective hpf.two_le (h1.trans hf)
  have e2 : Module.finrank (ZMod p) K = 2 * f :=
    Nat.pow_right_injective hpf.two_le (h2.trans (by rw [hK, ← hF, hf]; ring))
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := F) (L := K)
    (by rw [e1, e2]; exact dvd_mul_left _ _)
  refine ⟨φ.toRingHom, fun x => ?_⟩
  show φ x ^ q = φ x
  rw [← map_pow, ← hF, FiniteField.pow_card]

/-- `X ↦ ι X` as a monoid hom `SL_2(F) → M_2(K)`. -/
def mapD {F K : Type} [Field F] [Field K] (ι : F →+* K) (k : ℕ) :
    Matrix.SpecialLinearGroup (Fin k) F →* Matrix (Fin k) (Fin k) K where
  toFun X := (X : Matrix (Fin k) (Fin k) F).map ι
  map_one' := by simp
  map_mul' X Y := by simp [Matrix.map_mul]

/-- `SL_2(q) → PSU_n(q)` for `|K| = q²`, `|F| = q`, `n ≥ 2` (`SU_2(q) ≅ SL_2(q)`). -/
theorem exists_SL2_hom_statedSU (n q : ℕ) (K : Type) [Field K] [Fintype K]
    (hK : Fintype.card K = q ^ 2) (hq : 2 ≤ q) (hn : 2 ≤ n) (F : Type) [Field F] [Fintype F]
    (hF : Fintype.card F = q) :
    ∃ φ : Matrix.SpecialLinearGroup (Fin 2) F →* StatedProj (StatedSU n q K), φ ≠ 1 := by
  classical
  obtain ⟨σ, hσ, hσσ⟩ := exists_frobenius q K hK
  obtain ⟨a, b, t, ha, hb, hba, htq⟩ := exists_isotropic_elements q K hK hq
  obtain ⟨ι, hι⟩ := exists_embedding q F K hK hF
  have ha' : σ a * a = -1 := by rw [hσ, ← pow_succ]; exact ha
  have hb' : σ b * b = -1 := by rw [hσ, ← pow_succ]; exact hb
  have hσι : ∀ x, σ (ι x) = ι x := fun x => by rw [hσ, hι]
  set l : K := t - σ t with hl
  have hl0 : l ≠ 0 := by
    intro h; apply htq; rw [← hσ]; exact (sub_eq_zero.1 h).symm
  have hσl : σ l = -l := by rw [hl, map_sub, hσσ]; ring
  set c : K := 1 + σ a * b with hc
  have hσa0 : σ a ≠ 0 := by intro h; rw [h] at ha'; simp at ha'
  have hc0 : c ≠ 0 := by
    intro h
    apply hba
    have : σ a * b = σ a * a := by rw [ha']; linear_combination h
    exact mul_left_cancel₀ hσa0 this
  set μ : K := l / c with hμ
  have hμ0 : μ ≠ 0 := div_ne_zero hl0 hc0
  have hμc : μ * c = l := by rw [hμ]; field_simp
  have hd : μ * (b - a) ≠ 0 := mul_ne_zero hμ0 (sub_ne_zero.2 hba)
  let P0 : Matrix (Fin 2) (Fin 2) K := !![1, μ; a, μ * b]
  let Q0 : Matrix (Fin 2) (Fin 2) K := (μ * (b - a))⁻¹ • !![μ * b, -μ; -a, 1]
  let J0 : Matrix (Fin 2) (Fin 2) K := !![0, l; -l, 0]
  have hσc : σ (μ * c) = σ l := by rw [hμc]
  have hdetD : ∀ X, (mapD ι 2 X).det = 1 := by
    intro X
    show ((X : Matrix (Fin 2) (Fin 2) F).map ι).det = 1
    rw [show ((X : Matrix (Fin 2) (Fin 2) F).map ι) = ι.mapMatrix X from rfl, ← RingHom.map_det,
      Matrix.SpecialLinearGroup.det_coe, map_one]
  refine exists_hom_of_hermitian_data n q K σ hσ (Fin 2) (by simp; omega) _ P0 Q0 J0 ?_ ?_
    (mapD ι 2) ?_ ?_ ⟨!![1, 1; 0, 1], by simp⟩ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q0, P0, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  · ext i j
    have hσμ : σ μ * σ c = σ l := by rw [← map_mul, hμc]
    have hσc' : σ c = 1 + a * σ b := by rw [hc, map_add, map_mul, hσσ, map_one]
    fin_cases i <;> fin_cases j <;>
      simp [J0, P0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
    · linear_combination ha'
    · linear_combination hμc
    · rw [hσc'] at hσμ
      linear_combination hσμ + hσl
    · linear_combination (σ μ * μ) * hb'
  · intro X
    have hmap : (mapD ι 2 X).map σ = mapD ι 2 X := by
      ext i j; simp [mapD, hσι]
    rw [hmap]
    have hX := hdetD X
    rw [Matrix.det_fin_two] at hX
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;>
      simp only [mapD, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.map_apply] at hX ⊢ <;>
      first | linear_combination (-l) * hX | linear_combination l * hX | ring
  · exact hdetD
  · intro h
    intro hc
    have := congrFun (congrFun hc 0) 1
    simp [mapD] at this

end NikolovSegal.KeyThm.T1
