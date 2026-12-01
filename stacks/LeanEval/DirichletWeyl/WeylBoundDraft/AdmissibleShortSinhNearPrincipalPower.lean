module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearPrincipalFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearPrincipalPower
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson PhysicalProfileDyadic
open AdmissibleShortSinhNearFamilySplit AdmissibleShortSinhNearPrincipalFamily

lemma exists_mass_bound {D : ℝ} (hD : 0<D) : ∃C : ℝ,0<C ∧
    ∀ {Q a R : ℝ},1≤Q → 0≤a → 0<R → R≤Q^a → mass R (D*Q^a)≤C*Q^(19*a) := by
  let K : ℝ := 53+512*(64*Real.pi)^2
  let C : ℝ := D^3*(K*(2+D)^3)^5
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro Q a R hQ ha hR hRQ
  have hQ0 : 0<Q := lt_of_lt_of_le zero_lt_one hQ
  have hH : 1≤Q^a := Real.one_le_rpow hQ ha
  have hL : 0<D*Q^a := mul_pos hD (Real.rpow_pos_of_pos hQ0 a)
  have hb := AdmissibleShortSinhNearCubicScale.bound_le hR hL
  have hsum : 1+R+D*Q^a≤(2+D)*Q^a := by nlinarith
  have hphase := (AdmissibleShortSinhNearCubicScale.bound_pos hR hL).le
  have hphaseB : AdmissibleShortSinhNearCubicScale.bound R (D*Q^a)≤K*((2+D)*Q^a)^3 :=
    hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum 3) hK.le)
  calc
    mass R (D*Q^a) ≤ Q^a*(D*Q^a)^3*(K*((2+D)*Q^a)^3)^5 := by unfold mass;gcongr
    _ = C*(Q^a)^19 := by dsimp [C];ring
    _ = _ := by rw [←Real.rpow_mul_natCast hQ0.le];congr 2;norm_num;ring

/-- The same original principal family is uniformly bounded for every smaller radius exponent. -/
theorem exists_bound (δ : ℝ) (hδ : 0<δ) (M : ℕ) {D : ℝ} (hD : 0<D) :
    ∃a₀ ε C : ℝ,0<a₀ ∧ 0<ε ∧ ε≤1 ∧ ε<1/2 ∧ 0<C ∧
    ∀ {q : ℕ} [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀ (T Δ R a : ℝ) (K : ℕ),
      64*Real.pi≤T → 1≤Δ → Δ^2≤T → 0<R → R≤T → 0<a → a≤a₀ → R≤((q:ℝ)*T)^a →
      ‖principalFamily χ T Δ R (D*((q:ℝ)*T)^a) M K (fun _=>1+ε)‖≤C*Δ*((q:ℝ)*T)^δ := by
  let a₀ : ℝ := δ/38
  let ε : ℝ := min (1/4) (δ/(2*loss M))
  have hloss : 0<loss M := by unfold loss;linarith [SinhBroadPacketCount.order_nonneg M]
  have ha₀ : 0<a₀ := by dsimp [a₀];positivity
  have hε : 0<ε := lt_min (by norm_num) (by positivity)
  have hεquarter : ε≤1/4 := min_le_left _ _
  have hε1 : ε≤1 := by linarith
  have hεhalf : ε<1/2 := by linarith
  have he : loss M*ε≤δ/2 := by
    have hh : ε≤δ/(2*loss M) := min_le_right _ _
    have hh' := (le_div_iff₀ (by positivity : (0:ℝ)<2*loss M)).mp hh
    nlinarith
  obtain ⟨C,hC,hb⟩ := AdmissibleShortSinhNearPrincipalFamily.exists_bound ε hε M
  obtain ⟨B,hB,hbmass⟩ := exists_mass_bound hD
  refine ⟨a₀,ε,C*B,ha₀,hε,hε1,hεhalf,mul_pos hC hB,?_⟩
  intro q _ hq χ hχ T Δ R a K hT hΔ hDT hR hRT ha haa hRQ
  let Q : ℝ := (q:ℝ)*T
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hQ : 1≤Q := by dsimp [Q];nlinarith [Real.pi_gt_three]
  have hQ0 : 0<Q := lt_of_lt_of_le zero_lt_one hQ
  have hL : 0<D*Q^a := mul_pos hD (Real.rpow_pos_of_pos hQ0 a)
  have hΔ0 : 0<Δ := by linarith
  have hm := hbmass hQ ha.le hR hRQ
  have hexp : 19*a+loss M*ε≤δ := by dsimp [a₀] at haa;nlinarith
  apply (hb hq χ hχ T Δ R (D*Q^a) K hT hΔ hDT hR hRT hL).trans
  calc
    _ ≤ C*Δ*(B*Q^(19*a))*Q^(loss M*ε) := by gcongr
    _ = (C*B)*Δ*Q^(19*a+loss M*ε) := by rw [Real.rpow_add hQ0];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ hexp) (by positivity)

end DirichletWeylBound.AdmissibleShortSinhNearPrincipalPower
