module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimalNaturalBlock

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimalOuterDecay
open PrimalNaturalBlock

/-- Exact outer coefficient from the cubic approximate functional equation. -/
def coefficient (d : ℕ) : ℝ := (1/2)*(4/(d:ℝ))

def outerMass {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (n : DyadicSeries.Scale) (d : ℕ) : ℝ :=
  coefficient d * mass (r:=r) χ T d n

def outerBlock {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (n : DyadicSeries.Scale) (d : ℕ) : ℂ :=
  (coefficient d : ℂ) * block (r:=r) χ T d n

lemma coefficient_nonneg (d : ℕ) : 0≤coefficient d := by unfold coefficient;positivity

lemma outerMass_nonneg {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (n : DyadicSeries.Scale) (d : ℕ) : 0≤outerMass (r:=r) χ T n d :=
  mul_nonneg (coefficient_nonneg d) (mass_nonneg χ T d n)

lemma norm_outerBlock_le {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (n : DyadicSeries.Scale) (d : ℕ) :
    ‖outerBlock (r:=r) χ T n d‖≤outerMass (r:=r) χ T n d := by
  rw [outerBlock,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coefficient_nonneg d)]
  exact mul_le_mul_of_nonneg_left (norm_block_le_mass χ T d n) (coefficient_nonneg d)

/-- Explicit polynomial envelope for one fixed physical block; no modulus or dyadic sum is taken. -/
lemma polynomial_envelope (L : ℕ) {Q T c : ℝ} {N : Fin 3 → ℝ}
    (hQ : 1≤Q) (hT : 0≤T) (hTQ : T≤Q) (hc : 0≤c) (hcQ : c≤Q^L)
    (hN : ∀i, 0≤N i) (hNQ : ∀i, N i≤Q^L) :
    (N 0*N 1*N 2)*T^3*(1+c)*(Q*T)^2 ≤ 2*Q^(4*L+7) := by
  have hQ0 : 0≤Q := zero_le_one.trans hQ
  have hp : 1≤Q^L := one_le_pow₀ hQ
  have hc' : 1+c≤2*Q^L := by linarith
  calc
    _ ≤ (Q^L*Q^L*Q^L)*Q^3*(2*Q^L)*(Q*Q)^2 := by gcongr <;> first | apply hNQ | apply hN
    _ = _ := by rw [show 4*L+7=L*4+7 by omega,pow_add,pow_mul];ring

/-- Cubic decay of the original coefficient times the separate-sign primal norm mass. -/
theorem exists_outer_cube (L : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (q r : ℕ) [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (T : ℝ)
      (n : DyadicSeries.Scale), 2≤q → 1≤T → T≤q → q≤q*r →
      ((q*r:ℕ):ℝ)≤(q:ℝ)^L → (∀i, DyadicPoisson.scales n i≤(q:ℝ)^L) →
      ∀ d : ℕ, outerMass (r:=r) χ T n d ≤ C*(q:ℝ)^(4*L+7)/(d:ℝ)^3 := by
  obtain ⟨C,hC,hb⟩ := exists_mass_decay 1
  refine ⟨4*C,by positivity,?_⟩
  intro q r _ _ χ T n hq hT hTq _ hc hN d
  by_cases hd : d=0
  · subst d
    simp [outerMass,coefficient]
  have hd0 : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hc0 : (0:ℝ)≤(q*r:ℕ) := by positivity
  have he := polynomial_envelope L hq1 (by linarith : 0≤T) hTq hc0 hc
    (fun i => (DyadicPoisson.scales_pos n i).le) hN
  have hm := hb q r χ T d n hT hd0
  norm_num only [Nat.mul_one] at hm
  calc
    _ ≤ coefficient d * (C*(DyadicPoisson.scales n 0*DyadicPoisson.scales n 1*DyadicPoisson.scales n 2)*
        T^3*(1+((q*r:ℕ):ℝ))*((q:ℝ)*T)^2/(d:ℝ)^2) :=
      mul_le_mul_of_nonneg_left hm (coefficient_nonneg d)
    _ = (2*C)*((DyadicPoisson.scales n 0*DyadicPoisson.scales n 1*DyadicPoisson.scales n 2)*
        T^3*(1+((q*r:ℕ):ℝ))*((q:ℝ)*T)^2)/(d:ℝ)^3 := by unfold coefficient;ring
    _ ≤ (2*C)*(2*(q:ℝ)^(4*L+7))/(d:ℝ)^3 := by gcongr
    _ = _ := by ring

end DirichletWeylBound.PrimalOuterDecay
