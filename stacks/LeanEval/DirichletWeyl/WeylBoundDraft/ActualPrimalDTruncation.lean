module

public import LeanEval.DirichletWeyl.WeylBoundDraft.UncutPrimalDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalTailPowers

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualPrimalDTruncation
open Complex PrimalPositiveLattice UncutPrimalTerms

/-- A positive polynomial cutoff, chosen with exponent independent of the physical data. -/
def cutoff (q M : ℕ) [NeZero q] : ℕ+ := ⟨q^M,pow_pos (NeZero.pos q) M⟩

lemma cutoff_cast (q M : ℕ) [NeZero q] : (cutoff q M:ℝ)=(q:ℝ)^M := by
  simp only [cutoff,PNat.mk_coe,Nat.cast_pow]

lemma tail_eq_union (R : ℕ+) (f : Index → ℂ) (d : ℕ+) (n : Fin 3 → ℕ+) :
    tail R f (d,n) = if R<d ∨ ∃i,R<n i then f (d,n) else 0 := by
  unfold tail
  simp only [mem_box]
  by_cases hd : d≤R <;> by_cases hn : ∀i,n i≤R <;> simp_all

lemma norm_term_le_pair {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (b : Bool) (v : Index) :
    ‖term (r:=r) χ T b v‖≤‖term (r:=r) χ T false v‖+‖term (r:=r) χ T true v‖ := by
  cases b
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

/-- Absolute convergence and actual finite truncation, uniformly for each original sign.
M and K precede q,r,chi,T; the tail is the union of all four unbounded coordinates. -/
theorem exists_truncation (L : ℕ) (B : ℝ) : ∃M : ℕ,∃K : ℝ,0<K ∧
    ∀(q r : ℕ) [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (T : ℝ),
    2≤q → 1≤T → T≤q → ((q*r:ℕ):ℝ)≤(q:ℝ)^L → ∀b : Bool,
    Summable (fun v => ‖term (r:=r) χ T b v‖) ∧
    Summable (fun v => ‖tail (cutoff q M) (term (r:=r) χ T b) v‖) ∧
    (∑'v,term (r:=r) χ T b v)=
      (∑v∈box (cutoff q M),term (r:=r) χ T b v)+
      (∑'v,tail (cutoff q M) (term (r:=r) χ T b) v) ∧
    (∑'v,‖tail (cutoff q M) (term (r:=r) χ T b) v‖)≤K*(q:ℝ)^(-B) ∧
    ‖∑'v,tail (cutoff q M) (term (r:=r) χ T b) v‖≤K*(q:ℝ)^(-B) := by
  obtain ⟨D,hD,hDb⟩ := UncutPrimalDecay.exists_squared_weight L
  obtain ⟨M,hM⟩ := NaturalTailPowers.exists_order (L+27) B
  let W := ∑'v,weight v
  have hW : 0≤W := tsum_nonneg (fun v => (weight_pos v).le)
  refine ⟨M,D*(W+1),by positivity,?_⟩
  intro q r _ _ χ T hq hT hTq hc b
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hA : 0≤D*(q:ℝ)^(L+27) := by positivity
  have hf : ∀v,‖term (r:=r) χ T b v‖≤D*(q:ℝ)^(L+27)*weight v^2 :=
    fun v => (norm_term_le_pair χ T b v).trans (hDb q r χ T hq hT hTq hc v)
  have hs := summable_norm hA hf
  have ht := summable_norm_tail hs (cutoff q M)
  have hsave : (q:ℝ)^(L+27)*((q:ℝ)^M)⁻¹^2≤(q:ℝ)^(-B) := by
    calc
      _ = (q:ℝ)^(L+27)/(q:ℝ)^(2*M) := by
        rw [inv_pow,← pow_mul,Nat.mul_comm M 2,div_eq_mul_inv]
      _ ≤ _ := NaturalTailPowers.saving hq1 (hM.trans (by exact_mod_cast (show M≤2*M by omega)))
  have hb : (∑'v,‖tail (cutoff q M) (term (r:=r) χ T b) v‖)≤D*(W+1)*(q:ℝ)^(-B) := by
    apply (sum_norm_tail_le hA (cutoff q M) hf).trans
    rw [cutoff_cast]
    calc
      _ = D*W*((q:ℝ)^(L+27)*((q:ℝ)^M)⁻¹^2) := by ring
      _ ≤ D*W*(q:ℝ)^(-B) := mul_le_mul_of_nonneg_left hsave (by positivity)
      _ ≤ _ := by gcongr;linarith
  exact ⟨hs,ht,decomposition hs.of_norm _,hb,(norm_tsum_le_tsum_norm ht).trans hb⟩

/-- The actual two-sign series and the sum of separate tail norms at one common cutoff. -/
theorem exists_pair_truncation (L : ℕ) (B : ℝ) : ∃M : ℕ,∃K : ℝ,0<K ∧
    ∀(q r : ℕ) [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (T : ℝ),
    2≤q → 1≤T → T≤q → ((q*r:ℕ):ℝ)≤(q:ℝ)^L →
    Summable (fun v => ‖term (r:=r) χ T false v‖+‖term (r:=r) χ T true v‖) ∧
    Summable (fun v => ‖tail (cutoff q M) (term (r:=r) χ T false) v‖+
      ‖tail (cutoff q M) (term (r:=r) χ T true) v‖) ∧
    (∑'v,(‖tail (cutoff q M) (term (r:=r) χ T false) v‖+
      ‖tail (cutoff q M) (term (r:=r) χ T true) v‖))≤K*(q:ℝ)^(-B) ∧
    ‖(∑'v,(term (r:=r) χ T false v+term (r:=r) χ T true v))-
      (∑v∈box (cutoff q M),(term (r:=r) χ T false v+term (r:=r) χ T true v))‖≤K*(q:ℝ)^(-B) := by
  obtain ⟨M,K,hK,hb⟩ := exists_truncation L B
  refine ⟨M,2*K,by positivity,?_⟩
  intro q r _ _ χ T hq hT hTq hc
  obtain ⟨hp,hpt,hep,hpb,hpn⟩ := hb q r χ T hq hT hTq hc false
  obtain ⟨hm,hmt,hem,hmb,hmn⟩ := hb q r χ T hq hT hTq hc true
  refine ⟨hp.add hm,hpt.add hmt,?_,?_⟩
  · rw [hpt.tsum_add hmt]
    linarith
  · rw [hp.of_norm.tsum_add hm.of_norm,Finset.sum_add_distrib,hep,hem]
    convert (norm_add_le _ _).trans (add_le_add hpn hmn) using 1 <;> congr 1 <;> ring

end DirichletWeylBound.ActualPrimalDTruncation
