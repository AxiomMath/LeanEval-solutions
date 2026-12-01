module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroNarrow

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortZeroBad
open HOctantPoisson DyadicTailSummation AdmissibleShortDyadicTail DyadicTailMajorant
open AdmissibleShortHFullFamily AdmissibleShortFiniteRestriction
attribute [local instance] Classical.propDecidable

/-- A real-valued version of the exact positive-modulus reindexing. -/
lemma sum_moduli {q : ℕ} [NeZero q] {Q L : ℝ} (hQ : 0≤Q) (f : ℕ+→ℝ) :
    (∑r∈DyadicTailModuli.moduli q Q L,f (Nat.succPNat r))=
      ∑r∈PositiveFourReindex.initial ⌊Q^L/(q:ℝ)⌋₊,f r := by
  apply Finset.sum_bij (fun r _=>Nat.succPNat r)
  · intro r hr
    exact (RealPoissonPrefix.mem_moduli hQ).mp hr
  · intro r hr s hs he
    exact Nat.succPNat_injective he
  · intro r hr
    refine ⟨r.natPred,?_,PNat.succPNat_natPred r⟩
    apply (RealPoissonPrefix.mem_moduli hQ).mpr
    simpa only [PNat.succPNat_natPred] using hr
  · intro r hr
    rfl

/-- Any finite set of actual zero frequencies is bounded by the complete actual Poisson mass. -/
lemma finite_le_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool)
    (T : ℝ) {Δ : ℝ} (hΔ : 0<Δ) (v : Index) (s : Finset ℕ+) (S : Finset Frequency) :
    ‖AdmissibleShortZeroFinite.finite χ b T Δ ((v.1+1:ℕ):ℝ) v.2 s S‖≤
      ∑r∈s,∑'m,‖AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b r m‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro r hr
  let : NeZero r.val := ⟨r.ne_zero⟩
  have hs := (AdmissibleShortDyadicPoisson.absolute_summability (r:=r.val) χ T hΔ
    (by positivity : (0:ℝ)<(v.1+1:ℕ)) v.2 b).2
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑m∈S,‖AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b r m‖ := by
      apply Finset.sum_le_sum
      intro m hm
      unfold zeroPart
      split_ifs <;> simp
    _ ≤ _ := Summable.sum_le_tsum S (fun _ _=>norm_nonneg _) hs

/-- The actual selected bad dyadics, including their literal 2/d coefficients, have arbitrary
AFE saving. This holds for any selected modulus subset and every finite frequency set. -/
theorem exists_bound (ρ A : ℝ) (hρ : 0<ρ) (hA : 0<A) (M : ℕ) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ),
      1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T → ∀(s : Index→Finset ℕ+) (S : Finset Frequency),
      (∀v,s v⊆PositiveFourReindex.initial (modulusCutoff q T M)) →
      ‖AdmissibleShortZeroNarrow.badPart χ b T Δ ρ s S‖≤C*((q:ℝ)*T)^(-A) := by
  obtain ⟨C,hC,hc⟩ := AdmissibleShortDyadicFiniteTail.exists_term_sum_bound A (modulusOrder M) ρ hA
    (Nat.cast_nonneg _) hρ
  refine ⟨2*C,by positivity,?_⟩
  intro q inst χ b T Δ hΔ hDT hQ s S hsub
  obtain ⟨hsm,hb⟩ := hc q χ T Δ hΔ hDT hQ b
  let f : Index→ℝ := fun v=>∑r∈DyadicTailModuli.moduli q ((q:ℝ)*T) (modulusOrder M),
    tail ((q:ℝ)*T) ρ (termMass (r:=r+1) χ T Δ b) v
  have hf (v : Index) : 0≤f v :=
    Finset.sum_nonneg (fun r _=>tail_nonneg (term_nonneg χ T Δ b) v)
  have hpoint (v : Index) (hv : bad ((q:ℝ)*T) ρ v) :
      ‖coefficient q v*AdmissibleShortZeroFinite.finite χ b T Δ ((v.1+1:ℕ):ℝ) v.2 (s v) S‖≤2*f v := by
    let mass : ℕ+→ℝ := fun r=>∑'m,‖AdmissibleShortDyadicPoisson.positiveTerm χ T Δ
      ((v.1+1:ℕ):ℝ) v.2 b r m‖
    have hmass : ‖AdmissibleShortZeroFinite.finite χ b T Δ ((v.1+1:ℕ):ℝ) v.2 (s v) S‖≤
        ∑r∈DyadicTailModuli.moduli q ((q:ℝ)*T) (modulusOrder M),termMass (r:=r+1) χ T Δ b v := by
      apply (finite_le_mass χ b T (by linarith) v (s v) S).trans
      have he := sum_moduli (q:=q) (L:=modulusOrder M) (by linarith : 0≤(q:ℝ)*T) mass
      change (∑r∈s v,mass r)≤∑r∈DyadicTailModuli.moduli q ((q:ℝ)*T) (modulusOrder M),mass (Nat.succPNat r)
      rw [he]
      exact Finset.sum_le_sum_of_subset_of_nonneg (hsub v) (by intros;exact tsum_nonneg (fun _=>norm_nonneg _))
    rw [norm_mul]
    calc
      _ ≤ (2/((v.1+1:ℕ):ℝ))*(∑r∈DyadicTailModuli.moduli q ((q:ℝ)*T) (modulusOrder M),
          termMass (r:=r+1) χ T Δ b v) :=
        mul_le_mul (AdmissibleShortOuterMass.norm_coefficient_le q v) hmass (norm_nonneg _) (by positivity)
      _ = 2*f v := by simp only [f,tail,hv,ite_true,div_eq_mul_inv,Finset.mul_sum,mul_assoc]
  calc
    _ ≤ ∑v∈(AdmissibleShortDyadicWindow.good ((q:ℝ)*T)).filter (bad ((q:ℝ)*T) ρ),2*f v := by
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun v hv=>hpoint v (Finset.mem_filter.mp hv).2)
    _ = 2*∑v∈(AdmissibleShortDyadicWindow.good ((q:ℝ)*T)).filter (bad ((q:ℝ)*T) ρ),f v := (Finset.mul_sum ..).symm
    _ ≤ 2*∑'v,f v := mul_le_mul_of_nonneg_left (Summable.sum_le_tsum _ (fun v _=>hf v) hsm) (by norm_num)
    _ ≤ _ := by nlinarith

end DirichletWeylBound.AdmissibleShortZeroBad
