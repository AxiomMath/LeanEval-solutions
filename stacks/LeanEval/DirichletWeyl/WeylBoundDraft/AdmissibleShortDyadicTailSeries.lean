module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortDyadicFiniteTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortDyadicTailSeries
open DyadicTailSummation DyadicTailMajorant AdmissibleShortDyadicTail DyadicTailModuli

/-- Literal complex Poisson tail, with its original 1/c and the genuine outer 1/d. -/
def termTail {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T Δ δ : ℝ) (b : Bool) (w : Index×HOctantPoisson.Frequency) : ℂ := by
  classical
  exact if bad ((q:ℝ)*T) δ w.1 then
    Complex.ofReal (((w.1.1+1:ℕ):ℝ)⁻¹)*AdmissibleShortDyadicPoisson.term (r:=r) χ T Δ ((w.1.1+1:ℕ):ℝ) w.1.2 b w.2 else 0

lemma norm_slice {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T Δ δ : ℝ) (b : Bool) (v : Index) :
    (∑'m,‖termTail (r:=r) χ T Δ δ b (v,m)‖)=tail ((q:ℝ)*T) δ (termMass (r:=r) χ T Δ b) v := by
  classical
  have hn : ‖Complex.ofReal (((v.1+1:ℕ):ℝ)⁻¹)‖=((v.1+1:ℕ):ℝ)⁻¹ :=
    Complex.norm_of_nonneg (by positivity)
  unfold termTail tail termMass
  split_ifs
  · simp only [norm_mul,hn,tsum_mul_left]
  · simp

/-- Joint absolute summability includes every frequency, every positive d, and every dyadic index. -/
theorem exists_joint_tail (M δ : ℝ) (hM : 0<M) (hδ : 0<δ) : ∃C : ℝ,0<C ∧
    ∀(q r : ℕ)[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(T Δ : ℝ),
      1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T → ∀b : Bool,
      Summable (fun w => ‖termTail (r:=r) χ T Δ δ b w‖) ∧
      (∑'w,‖termTail (r:=r) χ T Δ δ b w‖)≤C*((q*r:ℕ):ℝ)^10*((q:ℝ)*T)^(-M) := by
  classical
  obtain ⟨C,hC,hb⟩ := exists_term_tail M δ hM hδ
  refine ⟨C,hC,?_⟩
  intro q r _ _ χ T Δ hΔ hDT hQ b
  obtain ⟨hs,hh⟩ := hb q r χ T Δ hΔ hDT hQ b
  have hj : Summable (fun w => ‖termTail (r:=r) χ T Δ δ b w‖) := by
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨?_,?_⟩
    · intro v
      have hm := (AdmissibleShortDyadicPoisson.absolute_summability (r:=r) χ T (by linarith : 0<Δ) (by positivity : (0:ℝ)<(v.1+1:ℕ)) v.2 b).2
      have hn : ‖Complex.ofReal (((v.1+1:ℕ):ℝ)⁻¹)‖=((v.1+1:ℕ):ℝ)⁻¹ :=
        Complex.norm_of_nonneg (by positivity)
      by_cases hbad : bad ((q:ℝ)*T) δ v
      · simpa only [termTail,ite_eq_left hbad,norm_mul,hn] using hm.mul_left (((v.1+1:ℕ):ℝ)⁻¹)
      · simp [termTail,hbad]
    · simpa only [norm_slice] using hs
  refine ⟨hj,?_⟩
  rw [hj.tsum_prod]
  simpa only [norm_slice] using hh

/-- The actual complex joint series is arbitrarily small at each bounded literal modulus. -/
theorem exists_bounded_joint_tail (M L δ : ℝ) (hM : 0<M) (hL : 0≤L) (hδ : 0<δ) : ∃C : ℝ,0<C ∧
    ∀(q r : ℕ)[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(T Δ : ℝ),
      1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T → ((q*r:ℕ):ℝ)≤((q:ℝ)*T)^L → ∀b : Bool,
      Summable (fun w => ‖termTail (r:=r) χ T Δ δ b w‖) ∧
      (∑'w,‖termTail (r:=r) χ T Δ δ b w‖)≤C*((q:ℝ)*T)^(-M) := by
  obtain ⟨C,hC,hb⟩ := exists_joint_tail (M+11*L) δ (by positivity) hδ
  refine ⟨C,hC,?_⟩
  intro q r _ _ χ T Δ hΔ hDT hQ hr b
  obtain ⟨hs,hh⟩ := hb q r χ T Δ hΔ hDT hQ b
  exact ⟨hs,hh.trans (bounded_absorb (by linarith) hL (by positivity) hr hC.le)⟩

/-- All bounded literal moduli, d, dyadic indices, and frequencies in one absolute sum. -/
theorem exists_finite_joint_tail (M L δ : ℝ) (hM : 0<M) (hL : 0≤L) (hδ : 0<δ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),
      1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T → ∀b : Bool,
      Summable (fun w => ∑r∈moduli q ((q:ℝ)*T) L,‖termTail (r:=r+1) χ T Δ δ b w‖) ∧
      (∑'w,∑r∈moduli q ((q:ℝ)*T) L,‖termTail (r:=r+1) χ T Δ δ b w‖)≤C*((q:ℝ)*T)^(-M) := by
  obtain ⟨C,hC,hb⟩ := exists_joint_tail (M+11*L) δ (by positivity) hδ
  refine ⟨C,hC,?_⟩
  intro q _ χ T Δ hΔ hDT hQ b
  exact summable_sum_bound (NeZero.one_le : 1≤q) (by linarith) hC.le
    (fun r w => ‖termTail (r:=r+1) χ T Δ δ b w‖)
    (fun r _ => (hb q (r+1) χ T Δ hΔ hDT hQ b).1)
    (fun r _ => (hb q (r+1) χ T Δ hΔ hDT hQ b).2)

end DirichletWeylBound.AdmissibleShortDyadicTailSeries
