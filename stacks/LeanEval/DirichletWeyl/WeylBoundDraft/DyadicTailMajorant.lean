module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicTailSummation

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.DyadicTailMajorant
open DyadicTailDecay DyadicTailSummation

def bad (Q δ : ℝ) (v : Index) : Prop :=
  outside Q δ ((v.1+1:ℕ):ℝ) (2^v.2.1.1) (2^v.2.1.2) (2^v.2.2)

def tail (Q δ : ℝ) (f : Index→ℝ) (v : Index) : ℝ :=
  by classical exact if bad Q δ v then ((v.1+1:ℕ):ℝ)⁻¹*f v else 0

lemma tail_nonneg {Q δ : ℝ} {f : Index→ℝ} (hf : ∀v,0≤f v) (v : Index) :
    0≤tail Q δ f v := by
  classical
  unfold tail
  split
  · exact mul_nonneg (by positivity) (hf v)
  · exact le_rfl

lemma tail_mono {Q δ : ℝ} {f g : Index→ℝ} (h : ∀v,f v≤g v) (v : Index) :
    tail Q δ f v≤tail Q δ g v := by
  classical
  unfold tail
  split_ifs
  · exact mul_le_mul_of_nonneg_left (h v) (by positivity)
  · exact le_rfl

lemma transfer {Q δ A : ℝ} {f g : Index→ℝ} (hf : ∀v,0≤f v) (h : ∀v,f v≤g v)
    (hs : Summable (tail Q δ g)) (hb : (∑'v,tail Q δ g v)≤A) :
    Summable (tail Q δ f) ∧ (∑'v,tail Q δ f v)≤A := by
  have ht := hs.of_nonneg_of_le (tail_nonneg hf) (tail_mono h)
  exact ⟨ht,(ht.tsum_le_tsum (tail_mono h) hs).trans hb⟩

/-- A genuine summable majorant for arbitrary sequences with the actual dyadic AFE shape. -/
theorem sum_bound : ∃K : ℝ,0<K ∧ ∀(Q δ b C : ℝ),0<Q → 0<b → 0≤C →
    ∀f : Index→ℝ,(∀v,0≤f v) →
    (∀v,f v≤C*(volume v.2)^4*decay (5+b) Q ((v.1+1:ℕ):ℝ)
      (2^v.2.1.1) (2^v.2.1.2) (2^v.2.2)) →
    Summable (tail Q δ f) ∧ (∑'v,tail Q δ f v)≤K*C*Q^(15-δ*b) := by
  classical
  obtain ⟨K,hK,hb⟩ := DyadicTailSummation.sum_bound
  refine ⟨K,hK,?_⟩
  intro Q δ b C hQ hbpos hC f hf hbound
  have hle (v : Index) : tail Q δ f v≤(C*Q^(15-δ*b))*weight v := by
    unfold tail
    split_ifs with hbad
    · have h := combined_tail_bound hQ hbpos (by positivity : (0:ℝ)<(v.1+1:ℕ))
        (by positivity : (0:ℝ)<2^v.2.1.1) (by positivity : (0:ℝ)<2^v.2.1.2)
        (by positivity : (0:ℝ)<2^v.2.2) hbad
      calc
        _ ≤ ((v.1+1:ℕ):ℝ)⁻¹*(C*(volume v.2)^4*decay (5+b) Q ((v.1+1:ℕ):ℝ)
            (2^v.2.1.1) (2^v.2.1.2) (2^v.2.2)) := mul_le_mul_of_nonneg_left (hbound v) (by positivity)
        _ = C*(((v.1+1:ℕ):ℝ)⁻¹*(2^v.2.1.1*2^v.2.1.2*2^v.2.2)^4*
            decay (5+b) Q ((v.1+1:ℕ):ℝ) (2^v.2.1.1) (2^v.2.1.2) (2^v.2.2)) := by unfold volume;ring
        _ ≤ C*(Q^(15-δ*b)*(((v.1+1:ℕ):ℝ)^11)⁻¹*(2^v.2.1.1*2^v.2.1.2*2^v.2.2)⁻¹) :=
          mul_le_mul_of_nonneg_left h hC
        _ = _ := by rw [weight,geometric_eq];unfold volume;ring
    · exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hQ.le _)) (nonneg v)
  obtain ⟨hs,hh⟩ := hb (C*Q^(15-δ*b)) (by positivity) (tail Q δ f) (tail_nonneg hf) hle
  exact ⟨hs,hh.trans_eq (by ring)⟩

end DirichletWeylBound.DyadicTailMajorant
