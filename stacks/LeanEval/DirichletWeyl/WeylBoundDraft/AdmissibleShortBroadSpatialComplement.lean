module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSpatialComplementPhysical
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadPhysicalMassBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortBroadSpatialComplement
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortSpatialComplementPhysical AdmissibleShortBroadPhysicalMassBound

/-- Positive modulus specialization of the literal PLUS retained Poisson term. -/
def retainedPositive {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ d : ℝ)
    (n : DyadicSeries.Scale)(r : ℕ+)(m : Frequency) : ℂ :=
  letI : NeZero r.val := ⟨r.ne_zero⟩
  retainedTerm (r:=r.val) χ T Δ d n m

def remainderPositive {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ d : ℝ)
    (n : DyadicSeries.Scale)(r : ℕ+)(m : Frequency) : ℂ :=
  letI : NeZero r.val := ⟨r.ne_zero⟩
  remainderTerm (r:=r.val) χ T Δ d n m

def retained {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M K : ℕ) : ℂ :=
  family q T M (AdmissibleShortHeightProfile.large q T K)
    (fun v e z=>retainedPositive χ T Δ ((v.1+1:ℕ):ℝ) v.2 z.2.2 (octant e (HActualMellin.frequency z)))

def remainder {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M K : ℕ) : ℂ :=
  family q T M (AdmissibleShortHeightProfile.large q T K)
    (fun v e z=>remainderPositive χ T Δ ((v.1+1:ℕ):ℝ) v.2 z.2.2 (octant e (HActualMellin.frequency z)))

/-- The selected broad PLUS H family splits before any principal/nonprincipal projection. -/
lemma decomposition {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    {T Δ : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T)(M K : ℕ) :
    (∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
      ∑k∈AdmissibleShortHeightProfile.large q T K v,AdmissibleShortBroadPhysicalSpectrum.series χ false T Δ M v e k)=
      retained χ T Δ M K+remainder χ T Δ M K := by
  rw [original_eq χ hχ,retained,remainder,←family_add]
  apply congrArg (family q T M (AdmissibleShortHeightProfile.large q T K))
  funext v e z
  let : NeZero z.2.2.val := ⟨z.2.2.ne_zero⟩
  exact term_decomposition χ hΔ hDT (by positivity) v.2 (octant e (HActualMellin.frequency z))

/-- Full actual broad PLUS spatial remainder on the retained height branch has arbitrary T-saving.
The true broad cutoff cardinality, harmonic d-weight and spatial Jacobian are retained explicitly. -/
theorem exists_bound (B : ℝ)(M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(K : ℕ),
      64*Real.pi≤T → 1≤Δ → Δ≤T →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      ‖remainder χ T Δ M K‖≤C*((q:ℝ)*T)^loss M*T^(-B) := by
  obtain ⟨N,hN⟩ := exists_nat_ge (B+2)
  obtain ⟨C,hC,hc⟩ := AdmissibleShortSpatialComplementPhysical.exists_term_bound N
  obtain ⟨D,hD,hd⟩ := AdmissibleShortBroadPhysicalMassBound.exists_bound
  refine ⟨D*C*(64*Real.pi)^N,by positivity,?_⟩
  intro q iq χ T Δ K hT hΔ hDT hK
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hT2 : 2≤T := by nlinarith [Real.pi_gt_three]
  have hQ : 2≤(q:ℝ)*T := by nlinarith
  have hR : 1≤T/(64*Real.pi) := (le_div_iff₀ (by positivity)).mpr (by simpa using hT)
  change ‖family q T M (AdmissibleShortHeightProfile.large q T K) _‖≤_
  have h := hd q T M K (AdmissibleShortHeightProfile.large q T K)
    (fun v e z=>remainderPositive χ T Δ ((v.1+1:ℕ):ℝ) v.2 z.2.2 (octant e (HActualMellin.frequency z)))
    (C*(64*Real.pi)^N*T^(-B)) hQ (by positivity) (fun v=>Finset.filter_subset ..) hK ?_
  · exact h.trans_eq (by ring)
  intro v hv e z hz hm
  let : NeZero z.2.2.val := ⟨z.2.2.ne_zero⟩
  have hx := AdmissibleShortBroadPhysicalMass.large_argument T M K v z hm
  have hb := hc q z.2.2.val χ T Δ ((v.1+1:ℕ):ℝ) v.2 hΔ hDT (by positivity) (hR.trans hx)
    (octant e (HActualMellin.frequency z))
  have hp := SpatialComplementPower.height N (by linarith : 1≤T) hDT
    (by positivity : 0<64*Real.pi) hx hN
  apply hb.trans
  calc
    _ = C*(Δ*T*(NormalizedMinusEstimate.argumentScale v.2 ((q*z.2.2.val:ℕ):ℝ))^(-(N:ℝ)))*
        Real.sqrt (NormalizedMinusEstimate.volumeScale v.2) := by ring
    _ ≤ C*((64*Real.pi)^N*T^(-B))*Real.sqrt (NormalizedMinusEstimate.volumeScale v.2) := by gcongr
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortBroadSpatialComplement
