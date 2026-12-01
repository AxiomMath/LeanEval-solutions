module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.SecondMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.LiftedSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.Assembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.FibreH1c
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.AdicPrime
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.Prime

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# V3 bridge, analytic part: the second moment of the fibre sums over a cofinite set of `r`

For `χ ≠ 1` and `q = p^n`, `Σ_{r ≠ 0,1} |I_χ(r)|² = q² - 2q - 2 - |J|²` (`fibre_second_moment`), so
removing at most `D` values of `r` (each with `|I(r)|² ≤ 4q`, the Weil bound `norm_fibreSum_le`)
changes the sum by `O(q)`.  Used for `pvF_secondMoment`.
-/

@[expose] public noncomputable section

namespace DirichletWeylBound.CharSum

open Assembly

/-- **Two-dimensional trace bound**: if `Tr F = t` on a `2`-dimensional space and all complex eigenvalues
of `F` have `‖z‖ ≤ s`, then `‖ι t‖ ≤ 2 s`. -/
theorem norm_trace_le_two_mul {E : Type*} [Field E] (ι : E →+* ℂ) {V : Type*} [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] (hV : Module.finrank E V = 2) (F : Module.End E V) (s : ℝ)
    (hF : ∀ z : ℂ, (F.charpoly.map ι).IsRoot z → ‖z‖ ≤ s) :
    ‖ι (LinearMap.trace E V F)‖ ≤ 2 * s := by
  let b : Module.Basis (Fin 2) E V := Module.finBasisOfFinrankEq E V hV
  set A : Matrix (Fin 2) (Fin 2) E := LinearMap.toMatrix b b F with hA
  have hAc : A.charpoly = F.charpoly := LinearMap.charpoly_toMatrix F b
  have htr : LinearMap.trace E V F = A.trace := LinearMap.trace_eq_matrix_trace E b F
  set B : Matrix (Fin 2) (Fin 2) ℂ := A.map ι with hB
  have hBc : B.charpoly = F.charpoly.map ι := by
    rw [hB, ← hAc]; exact Matrix.charpoly_map A ι
  have hBt : B.trace = ι A.trace := by
    simp [hB, Matrix.trace]
  rw [htr, ← hBt, Matrix.trace_eq_sum_roots_charpoly]
  have hcard : Multiset.card B.charpoly.roots = 2 := by
    rw [IsAlgClosed.card_roots_eq_natDegree]
    simp
  refine (norm_multiset_sum_le _).trans ?_
  have : ∀ z ∈ B.charpoly.roots, ‖z‖ ≤ s := fun z hz => by
    refine hF z ?_
    rw [← hBc]
    exact (Polynomial.mem_roots (Matrix.charpoly_monic B).ne_zero).1 hz
  refine (Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 this)).trans_eq ?_
  rw [Multiset.card_map, hcard]; simp

/-- **Weil bound for the fibre sum** (lifted characters): for `χ ≠ 1` a character of `𝔽_p^×` and
`r ∈ 𝔽_{p^N} ∖ {0, 1}`, `|I_{χ∘Nm}(r)| ≤ 2 √(p^N)`.  Proof: the fibre `H¹_c` is `2`-dimensional with
trace `-I(r)` and Frobenius weights `≤ √(p^N)` (`exists_fibreH1cData`, for `g = 1`). -/
theorem norm_fibreSum_liftChar_le {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1)
    {N : ℕ} (hN : 1 ≤ N) [Fintype (GaloisField p N)] {r : GaloisField p N} (h0 : r ≠ 0) (h1 : r ≠ 1) :
    ‖fibreSum (liftChar χ N) r‖ ≤ 2 * Real.sqrt ((p : ℝ) ^ N) := by
  classical
  obtain rfl : ‹Fintype (GaloisField p N)› = Fintype.ofFinite _ := Subsingleton.elim _ _
  obtain ⟨ℓ, hℓ, hdiv', hpℓ⟩ := exists_prime_gt_modEq_one' p (p - 1)
    (by have := (Fact.out : p.Prime).two_le; omega)
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  haveI : Fact (ℓ ≠ p) := ⟨hpℓ.ne'⟩
  have hdiv : p - 1 ∣ ℓ - 1 := by
    have := (Nat.modEq_iff_dvd' (by omega)).1 hdiv'.symm
    simpa using this
  obtain ⟨ι⟩ := nonempty_padic_ringHom_complex (ℓ := ℓ)
  haveI : Fact ((1 : Polynomial (ZMod p)) ≠ 0) := ⟨one_ne_zero⟩
  let x : LinePoint (1 : Polynomial (ZMod p)) N := ⟨r, h0, h1, by simp⟩
  obtain ⟨x', φ, hφ, -⟩ := exists_lineFrob_sq hN x
  obtain ⟨D, hD1, -⟩ := exists_fibreH1cData ℓ ι hdiv χ hχ 1 hN x x' φ hφ
  have := norm_trace_le_two_mul ι D.finrank_Vc D.Fc _ D.weights_le
  rw [hD1, norm_neg] at this
  exact this

theorem liftChar_ne_one {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (N : ℕ) :
    liftChar χ N ≠ 1 := by
  intro hc
  apply hχ
  ext c
  obtain ⟨u, hu⟩ := FiniteField.unitsMap_norm_surjective (ZMod p) (GaloisField p N) c
  have := liftChar_apply_unit χ N u
  rw [hc, MulChar.one_apply (u.isUnit)] at this
  rw [MulChar.one_apply c.isUnit, ← hu]
  exact this.symm

/-- Removing at most `D` values of `r` from `Σ_{r≠0,1} |I_χ(r)|²` changes the sum by `O(q)`. -/
theorem abs_sum_fibreSum_sq_sub_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (χ : MulChar K ℂ) (hχ : χ ≠ 1)
    (hW : ∀ r : K, r ≠ 0 → r ≠ 1 → ‖fibreSum χ r‖ ≤ 2 * Real.sqrt (Fintype.card K))
    (D : ℕ) (S : Finset K)
    (hS : S ⊆ Finset.univ.filter (fun r : K => r ≠ 0 ∧ r ≠ 1))
    (hD : (Finset.univ.filter (fun r : K => r ≠ 0 ∧ r ≠ 1) \ S).card ≤ D) :
    |∑ r ∈ S, ‖fibreSum χ r‖ ^ 2 - (Fintype.card K : ℝ) ^ 2| ≤ (5 + 4 * D) * Fintype.card K := by
  set q : ℝ := (Fintype.card K : ℝ) with hq
  have hq1 : (1 : ℝ) ≤ q := by rw [hq]; exact_mod_cast Fintype.card_pos (α := K)
  set F := Finset.univ.filter (fun r : K => r ≠ 0 ∧ r ≠ 1) with hF
  have htot := fibre_second_moment χ hχ
  have hJ := norm_jacobiTwo_sq_le χ hχ
  have hsplit := Finset.sum_sdiff hS (f := fun r => ‖fibreSum χ r‖ ^ 2)
  have hm0 : 0 ≤ ∑ r ∈ F \ S, ‖fibreSum χ r‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hm1 : ∑ r ∈ F \ S, ‖fibreSum χ r‖ ^ 2 ≤ D * (4 * q) := by
    calc ∑ r ∈ F \ S, ‖fibreSum χ r‖ ^ 2 ≤ ∑ _r ∈ F \ S, (4 * q) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' := (Finset.mem_sdiff.1 hr).1
          simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hr'
          have := hW r hr'.1 hr'.2
          calc ‖fibreSum χ r‖ ^ 2 ≤ (2 * Real.sqrt q) ^ 2 := by
                gcongr
            _ = 4 * q := by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
      _ = (F \ S).card * (4 * q) := by simp
      _ ≤ D * (4 * q) := by gcongr
  have hJ0 : 0 ≤ ‖jacobiTwo χ‖ ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D) (by linarith : (0 : ℝ) ≤ q)]

end DirichletWeylBound.CharSum
