module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwistFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalSignedTwistedCoefficients
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualParityMellinSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.MaassSpectralOrderBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelfFrickeCompletion
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterMellinParity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalGaussTwistMellin
open Complex MeasureTheory Set EffectiveNebentypus AutomorphicLaplacian
open OriginalGaussTwist
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
  (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
  (μ : ℕ → ℝ)
  (hT : ∀ p : ℕ, ∀ hp : p.Prime, ∀ hpq : p.Coprime q,
    let : Fact p.Prime := ⟨hp⟩
    χ (p:ZMod q) • PrimeHeckeL2.operator p hpq χ u.val=(μ p:ℂ) • u.val)
  (c : ℂ) (hR : OriginalReflection.operator χ u.val=c • u.val)

include hχ hc hT hR in
/-- Actual even finite twist Mellin formula in Re s>3, uniformly for ordinary and exceptional orders. -/
theorem even_mellin (hL : 0≤lam) (hpar : χ (-1)*c=1) {s : ℂ} (hs : 3<s.re) :
    IntegrableOn (fun y : ℝ => SelfFrickeProfiles.axis (function χ u lam he) y*(y:ℂ)^(s-3/2)) (Ioi 0) ∧
    (∫ y : ℝ in Ioi 0, SelfFrickeProfiles.axis (function χ u lam he) y*(y:ℂ)^(s-3/2))=
      (OriginalHeckeCoefficients.coefficient χ u lam he 1/2)*(Real.pi:ℂ)^(-s)*
        Gamma ((s+Complex.sqrt (1/4-(lam:ℂ)))/2)*Gamma ((s-Complex.sqrt (1/4-(lam:ℂ)))/2)*
        LSeries (OriginalHeckeNormalization.coefficient χ u lam he) s := by
  obtain ⟨C,_hC,hb⟩ := OriginalNormalizedCoefficientGrowth.exists_bound χ u lam he
  have hp (n : ℤ) : OriginalSignedTwistedCoefficients.coefficient χ u lam he (-n)=
      OriginalSignedTwistedCoefficients.coefficient χ u lam he n := by
    rw [OriginalSignedTwistedCoefficients.parity χ u lam he c hR,hpar,one_mul]
  have hν : |(Complex.sqrt (1/4-(lam:ℂ))).re|<s.re :=
    (MaassSpectralOrderBound.sqrt_bound hL).trans_lt (by linarith)
  exact ActualParityMellinSeries.even_mellin _ (smooth χ u lam he)
    (OriginalGaussTwistFourier.periodic χ u lam he hc) _ _
    (OriginalSignedTwistedCoefficients.subexponential χ u lam he)
    (OriginalSignedTwistedCoefficients.zero χ u lam he)
    (fun n y hy => OriginalGaussTwistFourier.coefficient χ u lam he hc hχ n hy) hp _ _
    (OriginalSignedTwistedCoefficients.positive χ u lam he μ hT) hb hν (by norm_num; exact hs)

include hχ hc hT hR in
/-- Actual odd finite twist y*Dx Mellin formula in the same explicit half-plane. -/
theorem odd_mellin (hL : 0≤lam) (hpar : χ (-1)*c= -1) {s : ℂ} (hs : 3<s.re) :
    IntegrableOn (fun y : ℝ => SelfFrickeProfiles.oddAxis (function χ u lam he) y*(y:ℂ)^(s-3/2)) (Ioi 0) ∧
    (∫ y : ℝ in Ioi 0, SelfFrickeProfiles.oddAxis (function χ u lam he) y*(y:ℂ)^(s-3/2))=
      (I*OriginalHeckeCoefficients.coefficient χ u lam he 1)*(Real.pi:ℂ)^(-s)*
        Gamma ((s+1+Complex.sqrt (1/4-(lam:ℂ)))/2)*Gamma ((s+1-Complex.sqrt (1/4-(lam:ℂ)))/2)*
        LSeries (OriginalHeckeNormalization.coefficient χ u lam he) s := by
  obtain ⟨C,_hC,hb⟩ := OriginalNormalizedCoefficientGrowth.exists_bound χ u lam he
  have hp (n : ℤ) : OriginalSignedTwistedCoefficients.coefficient χ u lam he (-n)=
      -OriginalSignedTwistedCoefficients.coefficient χ u lam he n := by
    rw [OriginalSignedTwistedCoefficients.parity χ u lam he c hR,hpar,neg_one_mul]
  have hν : |(Complex.sqrt (1/4-(lam:ℂ))).re|<(s+1).re := by
    have hh := MaassSpectralOrderBound.sqrt_bound hL
    simp only [Complex.add_re,Complex.one_re]
    linarith
  exact ActualParityMellinSeries.odd_mellin _ (smooth χ u lam he)
    (OriginalGaussTwistFourier.periodic χ u lam he hc) _ _
    (OriginalSignedTwistedCoefficients.subexponential χ u lam he)
    (OriginalSignedTwistedCoefficients.zero χ u lam he)
    (fun n y hy => OriginalGaussTwistFourier.coefficient χ u lam he hc hχ n hy) hp _ _
    (OriginalSignedTwistedCoefficients.positive χ u lam he μ hT) hb hν (by norm_num; exact hs)

include hχ hc hT hR in
/-- The actual parity-selected conductor-q Mellin completion, with its exact unnormalized Gamma factor. -/
theorem selected (hL : 0≤lam) (hcsq : c^2=1) {s : ℂ} (hs : 3<s.re) :
    let δ := MellinParitySelection.odd (χ (-1)) c
    let r : ℂ := if δ then 1 else 0
    let a : ℂ := if δ then I*OriginalHeckeCoefficients.coefficient χ u lam he 1
      else OriginalHeckeCoefficients.coefficient χ u lam he 1/2
    IntegrableOn (fun y : ℝ => SelfFrickeCompletion.profile (function χ u lam he) δ y*(y:ℂ)^(s-3/2)) (Ioi 0) ∧
    MaassMellinCompletion.completed (SelfFrickeCompletion.profile (function χ u lam he) δ) q s=
      (q:ℂ)^(s-1/2)*(a*(Real.pi:ℂ)^(-s)*Gamma ((s+r+Complex.sqrt (1/4-(lam:ℂ)))/2)*
        Gamma ((s+r-Complex.sqrt (1/4-(lam:ℂ)))/2)*LSeries (OriginalHeckeNormalization.coefficient χ u lam he) s) := by
  have hp := MellinParitySelection.parity (χ (-1)) c (CharacterMellinParity.square χ) hcsq
  cases hd : MellinParitySelection.odd (χ (-1)) c
  · have hpar : χ (-1)*c=1 := by simpa only [hd,Bool.false_eq_true,↓reduceIte] using hp.symm
    obtain ⟨hi,hm⟩ := even_mellin χ hχ u lam he hc μ hT c hR hL hpar hs
    simp only [Bool.false_eq_true,↓reduceIte,add_zero,SelfFrickeCompletion.profile]
    refine ⟨hi,?_⟩
    simpa only [MaassMellinCompletion.completed,Complex.ofReal_natCast] using
      congrArg ((q:ℂ)^(s-1/2)*·) hm
  · have hpar : χ (-1)*c= -1 := by simpa only [hd,↓reduceIte] using hp.symm
    obtain ⟨hi,hm⟩ := odd_mellin χ hχ u lam he hc μ hT c hR hL hpar hs
    simp only [↓reduceIte,SelfFrickeCompletion.profile]
    refine ⟨hi,?_⟩
    simpa only [MaassMellinCompletion.completed,Complex.ofReal_natCast] using
      congrArg ((q:ℂ)^(s-1/2)*·) hm

end DirichletWeylBound.OriginalGaussTwistMellin
