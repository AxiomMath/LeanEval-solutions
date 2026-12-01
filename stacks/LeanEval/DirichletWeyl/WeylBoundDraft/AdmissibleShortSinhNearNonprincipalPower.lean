module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearNonprincipalFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhNearRadiusPower

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearNonprincipalPower
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson PhysicalProfileDyadic
open AdmissibleShortSinhNearNonprincipal AdmissibleShortSinhNearNonprincipalFamily

/-- Uniform small-power growth of the actual original near Mellin mass. -/
lemma exists_mass_bound {D : ℝ} (hD : 0<D) : ∃C : ℝ,0<C ∧
    ∀ {Q a R : ℝ},1≤Q → 0≤a → 0<R → R≤Q^a → mass R (D*Q^a)≤C*Q^(33*a) := by
  let K : ℝ := 53+512*(64*Real.pi)^2
  let C : ℝ := Real.sqrt ((8*D)^3)*(K*(2+D)^3)^10
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro Q a R hQ ha hR hRQ
  have hQ0 : 0<Q := lt_of_lt_of_le zero_lt_one hQ
  have hH : 1≤Q^a := Real.one_le_rpow hQ ha
  have hL : 0<D*Q^a := mul_pos hD (Real.rpow_pos_of_pos hQ0 a)
  have hb := AdmissibleShortSinhNearCubicScale.bound_le hR hL
  have hh := SinhNearRadiusPower.bound hH hD hK.le hR.le hL.le hRQ le_rfl
    (AdmissibleShortSinhNearCubicScale.bound_pos hR hL).le hb
  change mass R (D*Q^a)≤C*(Q^a)^33 at hh
  apply hh.trans_eq
  rw [←Real.rpow_mul_natCast hQ0.le]
  congr 2
  norm_num
  ring

/-- Small exponents are selected before conductor, character, radii and physical cutoffs.
Every smaller cutoff exponent is permitted, so this producer can share a radius with
independent principal and high-frequency estimates. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (δ : ℝ) (hδ : 0<δ) (M : ℕ) {D : ℝ} (hD : 0<D) :
    ∃a₀ ε C : ℝ,0<a₀ ∧ 0<ε ∧ ε≤1 ∧ 0<C ∧
    ∀ {q : ℕ} [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀ (T Δ R a : ℝ) (K : ℕ),
      64*Real.pi≤T → 1≤Δ → Δ≤T → 0<R → R≤T → 0<a → a≤a₀ → R≤((q:ℝ)*T)^a →
      ‖family χ T Δ R (D*((q:ℝ)*T)^a) ε M K‖≤C*Δ*T*((q:ℝ)*T)^δ := by
  let a₀ : ℝ := δ/66
  let ε : ℝ := min 1 (δ/(2*loss M))
  have hloss : 0<loss M := by unfold loss;linarith [SinhBroadPacketCount.order_nonneg M]
  have ha₀ : 0<a₀ := by dsimp [a₀];positivity
  have hε : 0<ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε≤1 := min_le_left _ _
  have he : loss M*ε≤δ/2 := by
    have hh : ε≤δ/(2*loss M) := min_le_right _ _
    have hh' := (le_div_iff₀ (by positivity : (0:ℝ)<2*loss M)).mp hh
    nlinarith
  obtain ⟨C,hC,hb⟩ := AdmissibleShortSinhNearNonprincipalFamily.exists_bound hA hprime ε hε hε1 M
  obtain ⟨B,hB,hbmass⟩ := exists_mass_bound hD
  refine ⟨a₀,ε,C*B,ha₀,hε,hε1,mul_pos hC hB,?_⟩
  intro q _ hq χ hχ T Δ R a K hT hΔ hDT hR hRT ha haa hRQ
  let Q : ℝ := (q:ℝ)*T
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hQ : 1≤Q := by dsimp [Q];nlinarith [Real.pi_gt_three]
  have hQ0 : 0<Q := lt_of_lt_of_le zero_lt_one hQ
  have hL : 0<D*Q^a := mul_pos hD (Real.rpow_pos_of_pos hQ0 a)
  have hT0 : 0<T := by nlinarith [Real.pi_pos]
  have hΔ0 : 0<Δ := by linarith
  have hm := hbmass hQ ha.le hR hRQ
  have hexp : 33*a+loss M*ε≤δ := by dsimp [a₀] at haa;nlinarith
  apply (hb hq χ hχ T Δ R (D*Q^a) K hT hΔ hDT hR hRT hL).trans
  calc
    _ ≤ C*Δ*T*(B*Q^(33*a))*Q^(loss M*ε) := by gcongr
    _ = (C*B)*Δ*T*Q^(33*a+loss M*ε) := by rw [Real.rpow_add hQ0];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ hexp) (by positivity)
end DirichletWeylBound.AdmissibleShortSinhNearNonprincipalPower
