module

public import LeanEval.Ore.Lie.TwistedE6.G.Z2Tor
public import LeanEval.Ore.Lie.TwistedE6.G.RGTwisted
public import LeanEval.Ore.Lie.TwistedE6.G.TwoGauss
public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfStub
public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfCover

/-!
# ²E₆(2): sorried inputs of the assembly (`tasks/2e6-two.md`)

* `two_step1` (T2-G): relative Gauss step 1 for the node-3 parabolic at `q = 2`;
* `two_fcover` (T2-F + T2-C): an order-17 element `f` of `G1two` with a real inverter `R`, fixed-point-free
  on both radicals, and `G1two = {P f P⁻¹ · Q f Q⁻¹}`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

include hθ in
/-- **T2-G**, from `two_gauss_step1` (no field-size hypothesis needed). -/
theorem two_step1 (hk : Nat.card k = 2 ^ 2) (hFr : ∀ c, θ c = c ^ 2) (g : fixedGroup k θ)
    (hg : g ∉ Subgroup.center (fixedGroup k θ)) :
    ∃ kk : fixedGroup k θ, ∃ x ∈ NegRadN k θ (nf 3) 1, ∃ vl ∈ G1two k θ,
      ∃ t ∈ ⨆ j, hHat k θ j, ∃ ul ∈ G1two k θ, ∃ y ∈ RadN k θ (nf 3) 1,
      kk * g * kk⁻¹ = x * (vl * t * ul) * y :=
  two_gauss_step1 hθ g

/-- **T2-F + T2-C.** From `two_cover`, T2-F's `f`/`R` (`TwoFpfF`, `TwoFpfCover`) and `two_fpf`. -/
theorem two_fcover (hk : Nat.card k = 2 ^ 2) (hFr : ∀ c, θ c = c ^ 2) :
    ∃ f R : fixedGroup k θ, f ∈ G1two k θ ∧ R ∈ G1two k θ ∧ f ^ 17 = 1 ∧ f ≠ 1 ∧
      R * f⁻¹ * R⁻¹ = f ∧
      (∀ z ∈ NegRadN k θ (nf 3) 1, f * z = z * f → z = 1) ∧
      (∀ z ∈ RadN k θ (nf 3) 1, f * z = z * f → z = 1) ∧
      ∀ A ∈ G1two k θ, ∃ P ∈ G1two k θ, ∃ Q ∈ G1two k θ, A = P * f * P⁻¹ * (Q * f * Q⁻¹) := by
  obtain ⟨E⟩ := TwoFpf.exists_emb (k := k) (by rw [hk]; norm_num)
  have hω : (E.phi .w) ^ 2 + E.phi .w + 1 = 0 := by
    have : E.phi (.w * .w + .w + 1) = E.phi 0 := congrArg E.phi (by decide)
    rw [map_add, map_add, map_mul, map_one, map_zero] at this
    rwa [sq]
  have hθ' := TwoFpf.Emb.invol E hFr
  have hf := TwoFpf.fE_eq_fCover E hFr
  have hR := TwoFpf.RE_eq E hFr
  obtain ⟨hN, hP⟩ := two_fpf hθ' hk hFr (E.phi .w) hω
  refine ⟨TwoFpf.fE E hFr, TwoFpf.RE E hFr, TwoFpf.fE_mem E hFr, TwoFpf.RE_mem E hFr,
    TwoFpf.fE_pow E hFr, TwoFpf.fE_ne_one E hFr, TwoFpf.RE_inv E hFr, ?_, ?_, ?_⟩
  · rw [hf]; exact hN
  · rw [hf]; exact hP
  · rw [hf]; exact two_cover hθ' hk hFr (E.phi .w) hω

end CFSG.LeanEval.Ore.TwistedE6Core
