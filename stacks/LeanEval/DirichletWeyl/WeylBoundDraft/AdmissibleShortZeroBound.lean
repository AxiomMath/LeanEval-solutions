module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroNumerology

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortZeroBound
open Real MeasureTheory HOctantPoisson
open scoped FourierTransform

lemma coefficient_identity (q r : ℕ) (hq : 0<q) (ε C B Δ R : ℝ) (N : Fin 3 → ℝ) :
    C*(q:ℝ)^(ε-2)/((q*r:ℕ):ℝ)^2*(B*Δ*sqrt (N 0*N 1*N 2))*
      SupportedZeroFrequencyDecay.bound q r (N 0/((q:ℝ)*r*R))
        (N 1/((q:ℝ)*r*R)) (N 2/((q:ℝ)*r*R))=
      (C*B*(q:ℝ)^ε)*AdmissibleShortZeroNumerology.coefficient q r N R Δ := by
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  rw [Real.rpow_sub hq0,Real.rpow_two,Nat.cast_mul]
  unfold AdmissibleShortZeroNumerology.coefficient
  ring

/-- Actual NEWshort zero terms on a dyadic modulus shell have the sharp Delta*T scale.
The sole oscillatory input is the literal normalized Fourier estimate; all zero patterns,
finite frequencies, arithmetic support and the r=1 exception are handled by the proof. -/
theorem exists_shell_bound (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℝ,0<K ∧ ∀ (q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀ (b : Bool) (T Δ d : ℝ)
      (n : DyadicSeries.Scale) (s : Finset ℕ+) (S : Finset Frequency)
      (N : Fin 3 → ℝ) (R : ℕ → ℝ) (B C D : ℝ),
      (∀i,1≤N i) → (q:ℝ)/2≤C → 1≤T → 1≤D → 0≤Δ → 0≤B →
      N 1*N 2≤(q:ℝ)^2*T^2*D^2 →
      T≤sqrt (N 0*N 1*N 2)/C → sqrt (N 0*N 1*N 2)/C≤T*D →
      (∀r∈s,C/2≤(q:ℝ)*r.val ∧ (q:ℝ)*r.val≤2*C) →
      (∀r∈s,0<R r.val ∧ R r.val≤D) →
      (∀r∈s,∀m : ZeroFrequencyDecay.Frequency,m.1*m.2.1*m.2.2=0 →
        ‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d ((q*r.val:ℕ):ℝ) n b)
          (MultidimensionalPoisson.latticePoint 3 (((q*r.val:ℕ):ℝ)⁻¹) (ZeroPlusSeries.frequencyEquiv m))‖≤
            (B*Δ*sqrt (N 0*N 1*N 2))*ZeroFrequencyDecay.decayProduct
              (N 0/((q:ℝ)*r.val*R r.val)) (N 1/((q:ℝ)*r.val*R r.val))
              (N 2/((q:ℝ)*r.val*R r.val)) m) →
      ‖AdmissibleShortZeroFinite.finite χ b T Δ d n s S‖≤
        K*B*(q:ℝ)^ε*Δ*T*D^4*(q.divisors.card:ℝ)^2 := by
  obtain ⟨K,hK,hb⟩ := AdmissibleShortZeroFinite.exists_bound ε hε
  refine ⟨264*K,by positivity,?_⟩
  intro q _ hq χ hχ b T Δ d n s S N R B C D hN hC hT hD hΔ hB hpair hXlo hXhi hs hR hF
  have hq0 : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  have hn0 := hN 0
  have hn1 := hN 1
  have hn2 := hN 2
  have h := hb q hq χ hχ b T Δ d n s S
    (fun r i=>N i/((q:ℝ)*r.val*R r.val)) (fun _=>B*Δ*sqrt (N 0*N 1*N 2)) (by
      intro r hr i
      have hi := hN i
      have hr0 : (0:ℝ)<r.val := Nat.cast_pos.mpr r.pos
      have hR0 := (hR r hr).1
      positivity) (by intros;positivity) hF
  let sn : Finset ℕ := s.image PNat.val
  have hsn : ∀r∈sn,0<r ∧ C/2≤(q:ℝ)*r ∧ (q:ℝ)*r≤2*C := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨a.pos,hs a ha⟩
  have hRn : ∀r∈sn,0<R r ∧ R r≤D := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
    exact hR a ha
  have hnum := AdmissibleShortZeroNumerology.sum_le sn q (NeZero.pos q) N hN R hC hT hD hΔ
    hpair hXlo hXhi hsn hRn
  change (∑r∈s.image PNat.val,AdmissibleShortZeroNumerology.coefficient q r N (R r) Δ)≤_ at hnum
  rw [Finset.sum_image (by intro a _ b _ hab;exact Subtype.ext hab)] at hnum
  calc
    _ ≤ ∑r∈s,K*(q:ℝ)^(ε-2)/((q*r.val:ℕ):ℝ)^2*(B*Δ*sqrt (N 0*N 1*N 2))*
        SupportedZeroFrequencyDecay.bound q r.val (N 0/((q:ℝ)*r.val*R r.val))
          (N 1/((q:ℝ)*r.val*R r.val)) (N 2/((q:ℝ)*r.val*R r.val)) := h
    _ = (K*B*(q:ℝ)^ε)*∑r∈s,AdmissibleShortZeroNumerology.coefficient q r.val N (R r.val) Δ := by
      simp_rw [coefficient_identity q _ (NeZero.pos q)]
      rw [Finset.mul_sum]
    _ ≤ (K*B*(q:ℝ)^ε)*(264*Δ*T*D^4*(q.divisors.card:ℝ)^2) :=
      mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortZeroBound
