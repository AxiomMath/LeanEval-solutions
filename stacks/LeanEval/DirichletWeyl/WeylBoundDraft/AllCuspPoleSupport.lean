module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspScatteringRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPacketPrincipalParts

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPoleSupport
open Complex CanonicalMeromorphicPrincipalPart AllCuspLogPackets AllCuspComplexLogPackets

lemma polarOrder_zero_of_analyticAt {f : ℂ → ℂ} {s : ℂ} (hf : AnalyticAt ℂ f s) :
    meromorphicPolarOrderAt f s=0 := by
  have ho := hf.meromorphicOrderAt_nonneg
  unfold meromorphicPolarOrderAt
  rcases eq_or_ne (meromorphicOrderAt f s) ⊤ with ht | ht
  · simp [ht]
  · rw [←WithTop.coe_untop₀_of_ne_top ht] at ho
    have hn : 0 ≤ (meromorphicOrderAt f s).untop₀ := by exact_mod_cast ho
    exact Int.toNat_eq_zero.mpr (neg_nonpos.mpr hn)

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma poleOrder_zero (i j : SingularCusp χ) (g h : Test) {s : ℂ}
    (hs : 1/2 ≤ s.re) (hsHalf : s ≠ 1/2) (hsOne : s ≠ 1) :
    AllCuspPacketPrincipalParts.poleOrder χ i j g h s=0 :=
  polarOrder_zero_of_analyticAt (AllCuspScatteringRegularity.analyticAt_kernel χ i j g h hs hsHalf hsOne)

/-- Every possible pole on the closed critical half-plane is one of the two explicit real points. -/
lemma pole_support (i j : SingularCusp χ) (g h : Test) {s : ℂ}
    (hs : 1/2 ≤ s.re) (hp : 0 < AllCuspPacketPrincipalParts.poleOrder χ i j g h s) :
    s=1/2 ∨ s=1 := by
  by_cases hh : s=1/2
  · exact .inl hh
  by_cases h1 : s=1
  · exact .inr h1
  rw [poleOrder_zero χ i j g h hs hh h1] at hp
  omega

lemma principalPart_zero (i j : SingularCusp χ) (g h : Test) {s : ℂ}
    (hs : 1/2 ≤ s.re) (hsHalf : s ≠ 1/2) (hsOne : s ≠ 1) (z : ℂ) :
    AllCuspPacketPrincipalParts.principalPart χ i j g h s z=0 := by
  apply Finset.sum_eq_zero
  intro k hk
  have hb := k.isLt
  have hz : k.val < 0 := hb.trans_le (le_of_eq (poleOrder_zero χ i j g h hs hsHalf hsOne))
  omega

end DirichletWeylBound.AllCuspPoleSupport
