module

public import LeanEval.Ore.Lie.TwistedE6.G.FourCert1

/-!
# ²E₆(4), node 0: from the `20 × 20` certificate to `LspanC`

`LspanC K s` is the span of the root operators of the 20 roots with `α₂`-coefficient `s`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LeanEval.Ore.ExcResidue
  CFSG.LieType.Steinberg.TwistedE6

local instance : NeZero e6Data.d := ⟨by decide +kernel⟩

variable (K : Type*) [Field K]

/-- the span of the root operators of the roots of level `s` at `α₂` -/
@[expose] def LspanC (s : ℤ) : Submodule K (Module.End K (Fin e6Data.d →₀ K)) :=
  Submodule.span K {X | ∃ γ ∈ rootFinset Tag.E6, γ (nd 1) = s ∧ X = e6Data.rootOp K γ}

variable {K}

/-- `ks` lists (the indices of) the roots of level `s`, at most 20 of them -/
@[expose] def KsSpec (s : ℤ) (ks : List ℕ) : Prop :=
  (∀ γ ∈ rootFinset Tag.E6, γ (nd 1) = s → ∃ i : Fin 20, γ = (Tag.rootCertificate .E6).root (ks.getD i 0)) ∧
    ∀ i : Fin 20, ks.getD i 0 < 72

instance (s ks) : Decidable (KsSpec s ks) := by unfold KsSpec; infer_instance

theorem Lspan_le (s : ℤ) {ks : List ℕ} (hks : KsSpec s ks) (h2 : (2 : K) = 0) :
    LspanC K s ≤ Submodule.span K (Set.range fun i : Fin 20 => toEndM (Rm K (ks.getD i 0))) := by
  refine Submodule.span_le.2 ?_
  rintro X ⟨γ, hγ, hl, rfl⟩
  obtain ⟨i, hi⟩ := hks.1 γ hγ hl
  apply Submodule.subset_span
  refine ⟨i, ?_⟩
  rw [hi, MinData.rootOp_root (by
    have := hks.2 i
    have h72 : (Tag.rootCertificate .E6).roots.length = 72 := by decide +kernel
    omega), E_eq_Rm h2]

theorem cert_span (e : GF16 →+* K) {F : Matrix (Fin e6Data.d) (Fin e6Data.d) GF16} {c : GF16}
    {s : ℤ} {ks : List ℕ} {pos : List (ℕ × ℕ)} {Q L : List (List ℕ)} (hks : KsSpec s ks)
    (hcert : CertOK F c ks pos Q L) (X : Module.End K (Fin e6Data.d →₀ K)) (hX : X ∈ LspanC K s)
    (h : (e c) • (toEndM (F.map e) * X) = X * toEndM (F.map e)) : X = 0 := by
  have h2 : (2 : K) = 0 := by
    have := congrArg e two_eq_zero_gf16
    rwa [map_ofNat, map_zero] at this
  have hX' := Lspan_le s hks h2 hX
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hX'
  have hXm : X = toEndM (∑ i, x i • Rm K (ks.getD i 0)) := by
    rw [← hx]
    simp [toEndM, map_sum, map_smul]
  have h' : (e c) • ((F.map e) * ∑ i, x i • Rm K (ks.getD i 0)) =
      (∑ i, x i • Rm K (ks.getD i 0)) * (F.map e) := by
    apply toEndM_injective
    rw [toEndM_smul, toEndM_mul, toEndM_mul]
    rw [hXm] at h
    exact h
  have hx0 := cert_core e hcert x h'
  rw [hXm, hx0]
  simp [toEndM]

end CFSG.LeanEval.Ore.TwistedE6Core
