module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.BlockAct

/-!
# Node `lf-E-pair`: two corrected standard automorphisms produce one scalar map on `X_k`/`Y_k`

For two standard automorphisms `γa, γb`: if one of them fixes `k` it is used alone; if both move
`k` (`E6`, odd `ε`) the composite `δb ∘ δa` fixes `k` and
`[x, δb δa] = [x, δa] · [δa x, δb]` (`twComm_mul`), with `δa` uncorrected and `δb` corrected.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.E

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley NikolovSegal.Quasisimple.LargeField.A
  NikolovSegal.Quasisimple.LargeField

theorem ex_single {τ : Tag} {K : Type} [Field K] (sg : Bool) (k : Fin τ.rank) (d : ℕ)
    (a : Fin τ.rank → Kˣ) (σ : K ≃+* K) (ε : ℕ) (hk : exactPerm τ ε k = k)
    (lam : K) (h : adjointGroup τ K)
    (hh : ∀ (j : Fin τ.rank) (t : K), h * rootElt τ K sg j t * h⁻¹ =
        rootElt τ K sg j ((if j = k then (lam ^ d) else 1) * t)) (t : K) :
    twComm (MulAut.conj h * exactNormalAut τ K a σ ε) (rootElt τ K sg k t) =
      rootElt τ K sg k ((acoef sg a k * lam ^ d) * σ t - t) := by
  unfold twComm
  rw [ex_act sg a σ ε h _ hh, hk, rootElt_neg, ← rootElt_add]
  congr 1
  simp only [if_true]
  ring

theorem ex_pair {τ : Tag} (hτ : IsE τ) : ∃ d : ℕ, 0 < d ∧ d ≤ 3 ∧ ∀ (K : Type) [Field K]
    (sg : Bool) (k : Fin τ.rank) (γa γb : MulAut (adjointGroup τ K)),
    γa ∈ stdE τ K → γb ∈ stdE τ K → ∃ μ : K, μ ≠ 0 ∧ ∃ φ : K ≃+* K, ∀ lam : Kˣ,
      ∃ ca cb : adjointGroup τ K, ∀ t : K, ∃ xa xb : adjointGroup τ K,
        twComm (MulAut.conj ca * γa) xa * twComm (MulAut.conj cb * γb) xb =
          rootElt τ K sg k ((μ * (lam : K) ^ d) * φ t - t) := by
  obtain ⟨d, h0, h3, H⟩ := ex_torus_sg hτ
  refine ⟨d, h0, h3, fun K _ sg k γa γb ha hb => ?_⟩
  obtain ⟨a, σ, ε, rfl⟩ := ha
  obtain ⟨a', σ', ε', rfl⟩ := hb
  by_cases hA : exactPerm τ ε k = k
  · refine ⟨acoef sg a k, acoef_ne_zero sg a k, σ, fun lam => ?_⟩
    obtain ⟨h, hh⟩ := H K sg k lam
    refine ⟨h, 1, fun t => ⟨rootElt τ K sg k t, 1, ?_⟩⟩
    rw [ex_single sg k d a σ ε hA lam h hh t]
    simp [twComm]
  by_cases hB : exactPerm τ ε' k = k
  · refine ⟨acoef sg a' k, acoef_ne_zero sg a' k, σ', fun lam => ?_⟩
    obtain ⟨h, hh⟩ := H K sg k lam
    refine ⟨1, h, fun t => ⟨1, rootElt τ K sg k t, ?_⟩⟩
    rw [ex_single sg k d a' σ' ε' hB lam h hh t]
    simp [twComm]
  · refine ⟨acoef sg a' k * σ' (acoef sg a (exactPerm τ ε k)),
      mul_ne_zero (acoef_ne_zero sg a' k) ((map_ne_zero σ').2 (acoef_ne_zero sg a _)),
      σ.trans σ', fun lam => ?_⟩
    obtain ⟨h, hh⟩ := H K sg k lam
    refine ⟨1, h, fun t => ⟨rootElt τ K sg k t,
      (MulAut.conj (1 : adjointGroup τ K) * exactNormalAut τ K a σ ε) (rootElt τ K sg k t), ?_⟩⟩
    rw [← twComm_mul]
    unfold twComm
    have h1 := ex_act sg a σ ε (1 : adjointGroup τ K) (fun _ => 1) (fun j t => by simp) k t
    rw [MulAut.mul_apply, h1, ex_act sg a' σ' ε' h _ hh, ex_perm_swap hτ ε ε' k hA hB,
      rootElt_neg, ← rootElt_add]
    congr 1
    simp only [if_true, one_mul, map_mul, RingEquiv.trans_apply]
    ring

end NikolovSegal.Quasisimple.LargeField.E
