module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroBroadNumerology
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortZeroBroad
open Real MeasureTheory HOctantPoisson
open scoped FourierTransform

/-- The actual normalized zero Fourier estimate is consumed on the full constant resonance
band. The physical T in the weight is preserved, with every arithmetic zero stratum included. -/
theorem exists_bound (ε : ℝ) (hε : 0<ε) :
    ∃K : ℝ,0<K ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀(b : Bool) (T Δ d : ℝ)
        (n : DyadicSeries.Scale) (s : Finset ℕ+) (S : Finset Frequency)
        (N : Fin 3 → ℝ) (R : ℕ → ℝ) (B D : ℝ),
      (∀i,1≤N i) → 32≤T → 1≤D → 0≤Δ → 0≤B → N 1*N 2≤(q:ℝ)^2*T^2*D^2 →
      (∀r∈s,T/(16*Real.pi)≤sqrt (N 0*N 1*N 2)/((q:ℝ)*r.val) ∧
        sqrt (N 0*N 1*N 2)/((q:ℝ)*r.val)≤4*T) →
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
  refine ⟨(66*128^4)*K,by positivity,?_⟩
  intro q _ hq χ hχ b T Δ d n s S N R B D hN hT hD hΔ hB hpair hs hR hF
  have hq0 : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  have h := hb q hq χ hχ b T Δ d n s S
    (fun r i=>N i/((q:ℝ)*r.val*R r.val)) (fun _=>B*Δ*sqrt (N 0*N 1*N 2)) (by
      intro r hr i
      have hi := hN i
      have hr0 : (0:ℝ)<r.val := Nat.cast_pos.mpr r.pos
      have hR0 := (hR r hr).1
      positivity) (by intros;positivity) hF
  let sn : Finset ℕ := s.image PNat.val
  have hsn : ∀r∈sn,0<r ∧ T/(16*Real.pi)≤sqrt (N 0*N 1*N 2)/((q:ℝ)*r) ∧
      sqrt (N 0*N 1*N 2)/((q:ℝ)*r)≤4*T := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨a.pos,hs a ha⟩
  have hRn : ∀r∈sn,0<R r ∧ R r≤D := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
    exact hR a ha
  have hnum := ZeroBroadNumerology.sum_le sn q (NeZero.pos q) N hN R hT hD hΔ hpair hsn hRn
  change (∑r∈s.image PNat.val,AdmissibleShortZeroNumerology.coefficient q r N (R r) Δ)≤_ at hnum
  rw [Finset.sum_image (by intro a _ b _ hab;exact Subtype.ext hab)] at hnum
  calc
    _ ≤ ∑r∈s,K*(q:ℝ)^(ε-2)/((q*r.val:ℕ):ℝ)^2*(B*Δ*sqrt (N 0*N 1*N 2))*
        SupportedZeroFrequencyDecay.bound q r.val (N 0/((q:ℝ)*r.val*R r.val))
          (N 1/((q:ℝ)*r.val*R r.val)) (N 2/((q:ℝ)*r.val*R r.val)) := h
    _ = (K*B*(q:ℝ)^ε)*∑r∈s,AdmissibleShortZeroNumerology.coefficient q r.val N (R r.val) Δ := by
      simp_rw [AdmissibleShortZeroBound.coefficient_identity q _ (NeZero.pos q)]
      rw [Finset.mul_sum]
    _ ≤ (K*B*(q:ℝ)^ε)*((66*128^4)*Δ*T*D^4*(q.divisors.card:ℝ)^2) :=
      mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortZeroBroad
