module

public import LeanEval.Ore.Lie.TwistedE6.G.FourFpfDefs

/-!
# ²E₆(4) node 0 fpf: entries of the level-`s` root-operator span
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LeanEval.Ore.TwistedE6G

variable {K : Type*} [Field K] {n : ℕ}

theorem Ex.zero (G : Fin n → ℤ) (s : ℤ) : Ex G s (0 : Module.End K (Fin n →₀ K)) :=
  fun a b hne => absurd (by simp) hne

theorem Ex.add {G : Fin n → ℤ} {s : ℤ} {X Y : Module.End K (Fin n →₀ K)} (hX : Ex G s X)
    (hY : Ex G s Y) : Ex G s (X + Y) := by
  intro a b hne
  by_cases h : X (Finsupp.single a 1) b = 0
  · apply hY a b
    intro h2; apply hne; simp [h, h2]
  · exact hX a b h

theorem Ex.smul {G : Fin n → ℤ} {s : ℤ} {X : Module.End K (Fin n →₀ K)} (hX : Ex G s X) (c : K) :
    Ex G s (c • X) := by
  intro a b hne
  apply hX a b
  intro h; apply hne; simp [h]

theorem ex_sh_eq_zero {G : Fin n → ℤ} {s t : ℤ} {X : Module.End K (Fin n →₀ K)}
    (h1 : Ex G s X) (h2 : Sh G t X) (hst : s < t) : X = 0 := by
  refine Finsupp.lhom_ext fun a c => ?_
  have e : (Finsupp.single a c : Fin n →₀ K) = c • Finsupp.single a 1 := by simp
  rw [e, map_smul]
  have : X (Finsupp.single a 1) = 0 := by
    ext b
    by_contra hne
    have h3 := h1 a b hne
    have h4 := h2 a b hne
    omega
  simp [this]

/-- the span of root operators of `α₂`-level `s` -/
@[expose] def Lspan (k : Type*) [Field k] (s : ℤ) :
    Submodule k (Module.End k (Fin e6Data.d →₀ k)) :=
  Submodule.span k {X | ∃ γ ∈ rootFinset Tag.E6, γ (nd 1) = s ∧ X = e6Data.rootOp k γ}

theorem det_E6 : (Tag.cartan .E6).det = 3 := by decide +kernel

theorem ex_rootOp {k : Type*} [Field k] {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) :
    Ex G2 (3 * γ (nd 1)) (e6Data.rootOp k γ) := by
  intro a b h
  have hp := signed_entry (e6Data_valid.isSignedMap_rootOp (R := k) hγ) h
  have := e6Data.isGrading_fgrade w2 a b γ hp
  unfold G2
  rw [this, det_E6]
  rfl

theorem lspan_ex {k : Type*} [Field k] {s : ℤ} {X : Module.End k (Fin e6Data.d →₀ k)}
    (hX : X ∈ Lspan k s) : Ex G2 (3 * s) X := by
  refine Submodule.span_induction ?_ (Ex.zero _ _) (fun _ _ _ _ => Ex.add) (fun c _ _ h => h.smul c) hX
  rintro _ ⟨γ, hγ, hs, rfl⟩
  rw [← hs]
  exact ex_rootOp (mem_rootFinset.1 hγ)

theorem lspan_indep {k : Type*} [Field k] (s : ℤ) :
    LinearIndependent k (fun γ : {γ // γ ∈ rootFinset Tag.E6 ∧ γ (nd 1) = s} =>
      e6Data.rootOp k (γ : Fin (Tag.rank .E6) → ℤ)) := by
  rw [linearIndependent_iff']
  intro t c hc i hi
  obtain ⟨a, b, ε, hε, hab, hwt⟩ := e6Data_valid.exists_rootOp_single_ne_zero k
    (mem_rootFinset.1 i.2.1)
  have h0 := congrArg (fun X => X (Finsupp.single a 1) b) hc
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.coe_finset_sum, Finset.sum_apply,
    Finsupp.coe_smul, Pi.smul_apply, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply] at h0
  rw [Finset.sum_eq_single_of_mem i hi] at h0
  · rw [hab] at h0
    simp at h0
    rcases h0 with h0 | h0
    · exact h0
    · exact absurd h0 (by rcases hε with rfl | rfl <;> simp)
  · intro j hj hne
    have : e6Data.rootOp k (j : Fin (Tag.rank .E6) → ℤ) (Finsupp.single a 1) b = 0 := by
      by_contra hne'
      have hp := signed_entry (e6Data_valid.isSignedMap_rootOp (R := k) (mem_rootFinset.1 j.2.1)) hne'
      apply hne
      apply Subtype.ext
      exact (toWeight_injective posDef_cartan_E6 (add_left_cancel (hp.symm.trans hwt))).symm ▸ rfl
    simp [this]

end CFSG.LeanEval.Ore.TwistedE6Core
