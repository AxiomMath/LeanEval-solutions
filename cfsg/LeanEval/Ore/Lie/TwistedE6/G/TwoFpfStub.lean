module

public import LeanEval.Ore.Lie.TwistedE6.G.TwoCoverFinal
public import LeanEval.Ore.Lie.TwistedE6.G.RGTwisted
public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfChk
public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfLayers
public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfCover

/-!
# ²E₆(2): the fixed-point-free half of `two_fcover` (T2-F)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

include hθ in
/-- **T2-F (fpf).** `fCover` centralises no nontrivial element of either radical layer. -/
theorem two_fpf (hk : Nat.card k = 2 ^ 2) (hFr : ∀ c, θ c = c ^ 2) (ω : k)
    (hω : ω ^ 2 + ω + 1 = 0) :
    (∀ z ∈ NegRadN k θ (nf 3) 1, fCover hθ ω * z = z * fCover hθ ω → z = 1) ∧
    (∀ z ∈ RadN k θ (nf 3) 1, fCover hθ ω * z = z * fCover hθ ω → z = 1) := by
  obtain ⟨E, hE⟩ := TwoFpf.exists_emb_of_omega (k := k) (by rw [hk]; norm_num) hω
  have hfc : fCover hθ ω = TwoFpf.fE E hFr := by
    rw [← hE]; exact (TwoFpf.fE_eq_fCover E hFr).symm
  rw [hfc]
  obtain ⟨hR, hN⟩ := two_fpf_of_hsurj hθ E hFr (TwoFpf.fE E hFr) (TwoFpf.fE_mem E hFr)
    (TwoFpf.hsurj_tab E hFr (wtN (nf 3)) 1 TwoFpf.wtN3_apply 1 TwoFpf.wPos1
      TwoFpf.tabA_pos1 TwoFpf.tabB_pos1 TwoFpf.wPos1_okS)
    (TwoFpf.hsurj_tab E hFr (wtN (nf 3)) 1 TwoFpf.wtN3_apply 2 TwoFpf.wPos2
      TwoFpf.tabA_pos2 TwoFpf.tabB_pos2 TwoFpf.wPos2_okS)
    (TwoFpf.hsurj_tab E hFr (-wtN (nf 3)) (-1) TwoFpf.negwtN3_apply 1 TwoFpf.wNeg1
      TwoFpf.tabA_neg1 TwoFpf.tabB_neg1 TwoFpf.wNeg1_okS)
    (TwoFpf.hsurj_tab E hFr (-wtN (nf 3)) (-1) TwoFpf.negwtN3_apply 2 TwoFpf.wNeg2
      TwoFpf.tabA_neg2 TwoFpf.tabB_neg2 TwoFpf.wNeg2_okS)
  exact ⟨hN, hR⟩

end CFSG.LeanEval.Ore.TwistedE6Core
