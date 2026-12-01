module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SignedHSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.DualAllPrimes

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SignedHDual

open Complex MeasureTheory GlobalZAllPrimes DualLProduct

/-- The signed nonprincipal term retains its unit-character factor. -/
def nonprincipal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (s : Fin 4 → ℂ) : ℂ :=
  DualMomentTransfer.average (fun ψ z => ψ.val (w : ZMod q)*naturalSeries ψ.val χ z) s

/-- The principal term is exactly unchanged by every unit twist, including all signed octants. -/
theorem expression_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (s : Fin 4 → ℂ) :
    SignedHSeries.expression χ w s = DualAllPrimes.principal χ s + nonprincipal χ w s := by
  classical
  let f : DirichletCharacter ℂ q → ℂ := fun ψ => ψ (w : ZMod q)*naturalSeries ψ χ s*DualLRatio.ratio ψ s
  have he : (∑ ψ ∈ Finset.univ.erase 1, f ψ) = ∑ ψ : Nonprincipal q, f ψ.val := by
    apply Finset.sum_subtype
    intro ψ
    simp
  have hsum := Finset.add_sum_erase Finset.univ f (by simp : (1 : DirichletCharacter ℂ q) ∈ Finset.univ)
  change (q.totient : ℂ)⁻¹ * ∑ ψ, f ψ =
    (q.totient : ℂ)⁻¹*naturalSeries 1 χ s*DualLRatio.ratio (1 : DirichletCharacter ℂ q) s +
      (q.totient : ℂ)⁻¹*∑ ψ : Nonprincipal q, f ψ.val
  rw [← hsum,he,mul_add]
  simp only [f,MulChar.one_apply_coe,one_mul,mul_assoc]

theorem Z_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (s : Fin 4 → ℂ) (hs : ∀ i, 1 < (s i).re) :
    SignedHSeries.Z χ w s = DualAllPrimes.principal χ s + nonprincipal χ w s := by
  rw [SignedHSeries.Z_eq_expression χ w s hs,expression_eq]

/-- Twisting by units costs no conductor factor in the true arithmetic coefficient norm. -/
theorem norm_coefficient {q : ℕ} [NeZero q] (ψ χ : DirichletCharacter ℂ q)
    (w : (ZMod q)ˣ) (s : Fin 4 → ℂ) :
    ‖ψ (w : ZMod q)*naturalSeries ψ χ s‖ = ‖naturalSeries ψ χ s‖ := by
  rw [norm_mul,DirichletCharacter.unit_norm_eq_one,one_mul]

/-- Genuine joint holomorphy on the full product half-plane. -/
theorem differentiableAt_nonprincipal {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (w : (ZMod q)ˣ)
    (s : Fin 4 → ℂ) (hs : ∀ i, 1/2 < (s i).re) :
    DifferentiableAt ℂ (nonprincipal χ w) s := by
  have hd : 1 < (s 0+s 3).re := by simp only [Complex.add_re]; linarith [hs 0,hs 3]
  have hi (ψ : Nonprincipal q) : DifferentiableAt ℂ
      (fun z => (ψ.val (w : ZMod q)*naturalSeries ψ.val χ z)*DualLRatio.ratio ψ.val z) s :=
    ((differentiableAt_naturalSeries hq ψ.val χ hχ s hs).const_mul _).mul
      (DualLRatio.differentiableAt_ratio ψ hd)
  unfold nonprincipal DualMomentTransfer.average
  exact (DifferentiableAt.fun_sum (fun ψ _ => hi ψ)).const_mul _

/-- The same dual moment constant works simultaneously for every unit twist. The genuine
prime-field cancellation premise remains explicit and unproved. -/
theorem exists_nonprincipal_moment_bound {A : ℝ} (hA : 2 ≤ A)
    (hprime : PrimeFieldCharacterSumBound A) (a ε : ℝ) (ha : 1/2 < a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (w : (ZMod q)ˣ) (T : ℝ), 1 ≤ T →
      ∀ σ v : Fin 4 → ℝ, (∀ i, a ≤ σ i) →
      (∫ t in -T..T, ‖nonprincipal χ w (verticalSlice σ v t)‖) ≤
        C*(q : ℝ)^(3/2+ε)*(T+∑ i : Fin 4, |v i|)^(1+ε) := by
  obtain ⟨D,hD,hcoeff⟩ := DualAllPrimes.exists_naturalSeries_bound hA hprime a (ε/3) ha (by positivity)
  obtain ⟨C,hC,htrans⟩ := DualMomentTransfer.exists_arithmetic_transfer a ε ha hε
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro q _ hq χ hχ w T hT σ v hσ
  apply htrans q T hT σ v hσ (fun ψ z => ψ.val (w : ZMod q)*naturalSeries ψ.val χ z)
    (fun ψ => (DualAllPrimes.continuous_naturalSeries_slice hq ψ.val χ hχ σ v
      (fun i => ha.trans_le (hσ i))).const_mul _) D hD.le
  intro ψ t _
  rw [norm_coefficient]
  exact hcoeff q hq ψ.val χ hχ (verticalSlice σ v t)
    (by intro i; fin_cases i <;> simpa [verticalSlice] using hσ _)

end DirichletWeylBound.SignedHDual
