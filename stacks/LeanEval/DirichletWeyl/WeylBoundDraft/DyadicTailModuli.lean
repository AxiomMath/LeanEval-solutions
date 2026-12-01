module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicTailMajorant

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.DyadicTailModuli

/-- The natural index r represents the positive complementary modulus r+1 exactly once. -/
def moduli (q : ℕ) (Q L : ℝ) : Finset ℕ :=
  (Finset.range ⌊Q^L⌋₊).filter (fun r => ((q*(r+1):ℕ):ℝ)≤Q^L)

lemma mem_moduli {q r : ℕ} (hq : 1≤q) {Q L : ℝ} (hQ : 0≤Q) :
    r∈moduli q Q L ↔ ((q*(r+1):ℕ):ℝ)≤Q^L := by
  classical
  rw [moduli,Finset.mem_filter]
  constructor
  · exact And.right
  intro h
  refine ⟨Finset.mem_range.mpr ?_,h⟩
  have hr : (r+1:ℕ)≤⌊Q^L⌋₊ := (Nat.le_floor_iff (Real.rpow_nonneg hQ L)).mpr (by
    have hh : r+1≤q*(r+1) := Nat.le_mul_of_pos_left (r+1) (by omega)
    have hh' : ((r+1:ℕ):ℝ)≤(q*(r+1):ℕ) := by exact_mod_cast hh
    exact hh'.trans h)
  omega

lemma card_le (q : ℕ) {Q L : ℝ} (hQ : 0≤Q) : (moduli q Q L).card≤Q^L := by
  have h := Finset.card_filter_le (s:=Finset.range ⌊Q^L⌋₊) (p:=fun r => ((q*(r+1):ℕ):ℝ)≤Q^L)
  simp only [Finset.card_range] at h
  exact (by exact_mod_cast h : ((moduli q Q L).card:ℝ)≤⌊Q^L⌋₊).trans (Nat.floor_le (Real.rpow_nonneg hQ L))

lemma absorb_modulus {Q c C M L : ℝ} (hQ : 0<Q) (hc : 0≤c) (hcQ : c≤Q^L) (hC : 0≤C) :
    C*c^10*Q^(-(M+11*L))≤C*Q^(-M-L) := by
  have he : L*10+(-(M+11*L))=-M-L := by ring
  calc
    _ ≤ C*(Q^L)^10*Q^(-(M+11*L)) := by gcongr
    _ = C*Q^(-M-L) := by
      rw [←Real.rpow_natCast (Q^L) 10,←Real.rpow_mul hQ.le]
      rw [mul_assoc,←Real.rpow_add hQ]
      norm_num only [Nat.cast_ofNat]
      rw [he]

lemma bounded_absorb {Q c C M L : ℝ} (hQ : 1≤Q) (hL : 0≤L)
    (hc : 0≤c) (hcQ : c≤Q^L) (hC : 0≤C) :
    C*c^10*Q^(-(M+11*L))≤C*Q^(-M) := by
  apply (absorb_modulus (zero_lt_one.trans_le hQ) hc hcQ hC).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ (by linarith)) hC

/-- Literal finite-modulus cardinality is absorbed by the extra Q^(-L). -/
theorem sum_bound {q : ℕ} (hq : 1≤q) {Q L M C : ℝ} (hQ : 0<Q) (hC : 0≤C)
    (f : ℕ→ℝ) (hf : ∀r∈moduli q Q L,f r≤C*((q*(r+1):ℕ):ℝ)^10*Q^(-(M+11*L))) :
    (∑r∈moduli q Q L,f r)≤C*Q^(-M) := by
  calc
    _ ≤ ∑_r∈moduli q Q L,C*Q^(-M-L) := by
      apply Finset.sum_le_sum
      intro r hr
      exact (hf r hr).trans (absorb_modulus hQ (by positivity) ((mem_moduli hq hQ.le).mp hr) hC)
    _ = (moduli q Q L).card*(C*Q^(-M-L)) := by simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ Q^L*(C*Q^(-M-L)) := mul_le_mul_of_nonneg_right (card_le q hQ.le) (by positivity)
    _ = C*Q^(-M) := by
      rw [show Q^L*(C*Q^(-M-L))=C*(Q^L*Q^(-M-L)) by ring,←Real.rpow_add hQ]
      congr 2
      ring

theorem summable_sum_bound {ι : Type*} {q : ℕ} (hq : 1≤q) {Q L M C : ℝ}
    (hQ : 0<Q) (hC : 0≤C) (f : ℕ→ι→ℝ)
    (hs : ∀r∈moduli q Q L,Summable (f r))
    (hf : ∀r∈moduli q Q L,(∑'v,f r v)≤C*((q*(r+1):ℕ):ℝ)^10*Q^(-(M+11*L))) :
    Summable (fun v => ∑r∈moduli q Q L,f r v) ∧
      (∑'v,∑r∈moduli q Q L,f r v)≤C*Q^(-M) := by
  refine ⟨summable_sum hs,?_⟩
  rw [Summable.tsum_finsetSum hs]
  exact sum_bound hq hQ hC (fun r => ∑'v,f r v) hf

end DirichletWeylBound.DyadicTailModuli
