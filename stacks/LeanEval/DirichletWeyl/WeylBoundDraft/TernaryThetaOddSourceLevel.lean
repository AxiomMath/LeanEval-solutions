module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddFinite

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddSourceLevel
open UpperHalfPlane CongruenceSubgroup TernaryThetaOddFinite

lemma gamma_reduce {M N : ℕ} (hMN : M∣N) : Gamma N≤Gamma M := by
  intro g hg
  have h := Gamma_mem.mp hg
  let f : ZMod N →+* ZMod M := ZMod.castHom hMN (ZMod M)
  apply Gamma_mem.mpr
  exact ⟨by simpa only [map_intCast,map_one,map_zero] using congrArg f h.1,
    by simpa only [map_intCast,map_one,map_zero] using congrArg f h.2.1,
    by simpa only [map_intCast,map_one,map_zero] using congrArg f h.2.2.1,
    by simpa only [map_intCast,map_one,map_zero] using congrArg f h.2.2.2⟩

lemma gamma_level {N : ℕ} {g : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hg : g∈Gamma (3*N)) :
    g∈Gamma0 N ∧ g∈Gamma 3 := by
  have hn := gamma_reduce (show N∣3*N by exact dvd_mul_left N 3) hg
  exact ⟨(Gamma_mem.mp hn).2.2.1,gamma_reduce (dvd_mul_right 3 N) hg⟩

lemma raw_invariant {N : ℕ} (g : Gamma (3*N)) (z τ : ℍ) :
    raw N (g.val • z) τ=raw N z τ := by
  obtain ⟨hN,h3⟩ := gamma_level g.property
  exact TernaryThetaOddFinite.raw_invariant ⟨g.val,hN⟩ h3 z τ

lemma normalized_invariant {N : ℕ} (g : Gamma (3*N)) (z τ : ℍ) :
    normalized N (g.val • z) τ=normalized N z τ := by
  simp only [normalized,raw_invariant]

end DirichletWeylBound.TernaryThetaOddSourceLevel
