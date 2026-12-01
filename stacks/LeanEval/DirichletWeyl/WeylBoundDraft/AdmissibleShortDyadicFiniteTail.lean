module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortDyadicTail
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicTailModuli

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortDyadicFiniteTail
open DyadicTailSummation DyadicTailMajorant DyadicTailModuli AdmissibleShortDyadicTail

/-- Uniform actual complete-Poisson tail at every literal bounded modulus. -/
theorem exists_term_bound (M L δ : ℝ) (hM : 0<M) (hL : 0≤L) (hδ : 0<δ) : ∃C : ℝ,0<C ∧
    ∀(q r : ℕ)[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(T Δ : ℝ),
      1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T → ((q*r:ℕ):ℝ)≤((q:ℝ)*T)^L → ∀b : Bool,
      Summable (tail ((q:ℝ)*T) δ (termMass (r:=r) χ T Δ b)) ∧
      (∑'v,tail ((q:ℝ)*T) δ (termMass (r:=r) χ T Δ b) v)≤C*((q:ℝ)*T)^(-M) := by
  obtain ⟨C,hC,hb⟩ := exists_term_tail (M+11*L) δ (by positivity) hδ
  refine ⟨C,hC,?_⟩
  intro q r _ _ χ T Δ hΔ hDT hQ hr b
  obtain ⟨hs,hh⟩ := hb q r χ T Δ hΔ hDT hQ b
  exact ⟨hs,hh.trans (bounded_absorb (by linarith) hL (by positivity) hr hC.le)⟩

/-- Uniform exact original primal tail at every literal bounded modulus. -/
theorem exists_primal_bound (M L δ : ℝ) (hM : 0<M) (hL : 0≤L) (hδ : 0<δ) : ∃C : ℝ,0<C ∧
    ∀(q r : ℕ)[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(T Δ : ℝ),
      1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T → ((q*r:ℕ):ℝ)≤((q:ℝ)*T)^L → ∀b : Bool,
      Summable (tail ((q:ℝ)*T) δ (primalMass (r:=r) χ T Δ b)) ∧
      (∑'v,tail ((q:ℝ)*T) δ (primalMass (r:=r) χ T Δ b) v)≤C*((q:ℝ)*T)^(-M) := by
  obtain ⟨C,hC,hb⟩ := exists_primal_tail (M+11*L) δ (by positivity) hδ
  refine ⟨C,hC,?_⟩
  intro q r _ _ χ T Δ hΔ hDT hQ hr b
  obtain ⟨hs,hh⟩ := hb q r χ T Δ hΔ hDT hQ b
  exact ⟨hs,hh.trans (bounded_absorb (by linarith) hL (by positivity) hr hC.le)⟩

/-- Finite literal moduli are summed, with no omitted d, dyadic zero index, or frequency. -/
theorem exists_term_sum_bound (M L δ : ℝ) (hM : 0<M) (hL : 0≤L) (hδ : 0<δ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),
      1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T → ∀b : Bool,
      Summable (fun v => ∑r∈moduli q ((q:ℝ)*T) L,tail ((q:ℝ)*T) δ (termMass (r:=r+1) χ T Δ b) v) ∧
      (∑'v,∑r∈moduli q ((q:ℝ)*T) L,tail ((q:ℝ)*T) δ (termMass (r:=r+1) χ T Δ b) v)≤
        C*((q:ℝ)*T)^(-M) := by
  obtain ⟨C,hC,hb⟩ := exists_term_tail (M+11*L) δ (by positivity) hδ
  refine ⟨C,hC,?_⟩
  intro q _ χ T Δ hΔ hDT hQ b
  exact summable_sum_bound (NeZero.one_le : 1≤q) (by linarith) hC.le
    (fun r => tail ((q:ℝ)*T) δ (termMass (r:=r+1) χ T Δ b))
    (fun r _ => (hb q (r+1) χ T Δ hΔ hDT hQ b).1)
    (fun r _ => (hb q (r+1) χ T Δ hΔ hDT hQ b).2)

/-- Finite-modulus aggregate of the exact original finite primal sums. -/
theorem exists_primal_sum_bound (M L δ : ℝ) (hM : 0<M) (hL : 0≤L) (hδ : 0<δ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),
      1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T → ∀b : Bool,
      Summable (fun v => ∑r∈moduli q ((q:ℝ)*T) L,tail ((q:ℝ)*T) δ (primalMass (r:=r+1) χ T Δ b) v) ∧
      (∑'v,∑r∈moduli q ((q:ℝ)*T) L,tail ((q:ℝ)*T) δ (primalMass (r:=r+1) χ T Δ b) v)≤
        C*((q:ℝ)*T)^(-M) := by
  obtain ⟨C,hC,hb⟩ := exists_primal_tail (M+11*L) δ (by positivity) hδ
  refine ⟨C,hC,?_⟩
  intro q _ χ T Δ hΔ hDT hQ b
  exact summable_sum_bound (NeZero.one_le : 1≤q) (by linarith) hC.le
    (fun r => tail ((q:ℝ)*T) δ (primalMass (r:=r+1) χ T Δ b))
    (fun r _ => (hb q (r+1) χ T Δ hΔ hDT hQ b).1)
    (fun r _ => (hb q (r+1) χ T Δ hΔ hDT hQ b).2)

end DirichletWeylBound.AdmissibleShortDyadicFiniteTail
