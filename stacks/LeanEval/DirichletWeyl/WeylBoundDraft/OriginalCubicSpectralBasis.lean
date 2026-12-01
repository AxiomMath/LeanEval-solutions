module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPositiveTwistEigenbasis
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalHeckeMultiplicativity
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalTwistAnalytic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCubicSpectralBasis
open EffectiveNebentypus AutomorphicLaplacian CuspidalZeroModeClosed
variable {q : ℕ} [NeZero q]

/-- A genuine common original cusp Hilbert basis, with actual differential, prime Hecke,
reflection and Mellin data; every bounded original spectral cutoff is finite. -/
structure Basis (χ : DirichletCharacter ℂ q) where
  ι : Type
  e : HilbertBasis ι ℂ (closedSubmodule χ)
  lam : ι → ℝ
  parity : ι → ℝ
  μ : ℕ → ι → ℝ
  hd : ∀ i, (e i).val∈Domain (character χ) (norm_character χ)
  he : ∀ i, laplacian (character χ) (norm_character χ) ⟨(e i).val,hd i⟩=(lam i:ℂ) • (e i).val
  positive : ∀ i, 0<lam i
  prime : ∀ p : ℕ, ∀ hp : p.Prime, ∀ hpq : p.Coprime q,
    let : Fact p.Prime := ⟨hp⟩
    ∀ i, χ (p:ZMod q) • PrimeHeckeL2.operator p hpq χ (e i).val=(μ p i:ℂ) • (e i).val
  sign : ∀ i, parity i=1 ∨ parity i= -1
  reflection : ∀ i, OriginalReflection.operator χ (e i).val=(parity i:ℂ) • (e i).val
  mellin : ∀ i, OriginalTwistMellinData.Data χ ⟨(e i).val,hd i⟩ (lam i) (he i) (parity i:ℂ)
  bounded : ∀ L : ℝ, 0≤L → Finite {i : ι // lam i≤L}

/-- The actual proved positive joint eigenbasis constructs this data without extra premises. -/
theorem nonempty (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) : Nonempty (Basis χ) := by
  obtain ⟨ι,e,lam,parity,μ,hL,hT,hsign,hR,hfinite⟩ :=
    OriginalPositiveTwistEigenbasis.exists_basis χ hχ
  have hex : ∀ i, ∃ hd : (e i).val∈Domain (character χ) (norm_character χ),
      ∃ he : laplacian (character χ) (norm_character χ) ⟨(e i).val,hd⟩=(lam i:ℂ) • (e i).val,
        OriginalTwistMellinData.Data χ ⟨(e i).val,hd⟩ (lam i) he (parity i:ℂ) := fun i => (hL i).2
  choose hd he hm using hex
  exact ⟨⟨ι,e,lam,parity,μ,hd,he,fun i => (hL i).1,hT,hsign,hR,hm,hfinite⟩⟩

namespace Basis
variable {χ : DirichletCharacter ℂ q} (b : Basis χ)

/-- The exact domain vector of the common Hilbert basis. -/
def vector (i : b.ι) : Domain (character χ) (norm_character χ) := ⟨(b.e i).val,b.hd i⟩

/-- All normalized coefficient Laws are derived from the prime equations of this same basis. -/
theorem laws (i : b.ι) :
    OriginalHeckeNormalization.Laws χ (b.vector i) (b.lam i) (b.he i) (fun p => b.μ p i) :=
  OriginalHeckeNormalization.laws χ (b.vector i) (b.lam i) (b.he i)
    (fun p => b.μ p i) (fun p hp hpq => b.prime p hp hpq i)

/-- The actual parity-selected central value of a basis vector. -/
def central (i : b.ι) : ℂ :=
  OriginalTwistCompletion.LFunction χ (b.vector i) (b.lam i) (b.he i) (b.parity i:ℂ) (1/2)

/-- Actual odd central values vanish by the proved functional equation and uncompletion. -/
lemma central_odd (i : b.ι) (hi : b.parity i= -1) : b.central i=0 := by
  simpa only [central,hi,Complex.ofReal_neg,Complex.ofReal_one] using
    (OriginalTwistAnalytic.central_zero χ (b.vector i) (b.lam i) (b.he i) (b.e i).property).2

/-- The actual bounded spectral set, obtained from compact-resolvent finiteness. -/
def cutoff (L : ℝ) (hL : 0≤L) : Finset b.ι := by
  classical
  exact (show {i : b.ι | b.lam i≤L}.Finite from b.bounded L hL).toFinset

@[simp] lemma mem_cutoff (L : ℝ) (hL : 0≤L) (i : b.ι) :
    i∈b.cutoff L hL ↔ b.lam i≤L := by
  classical
  simp only [cutoff,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]

/-- Literal finite subset of even vectors, retaining all positive eigenvalues below cutoff. -/
def evenCutoff (L : ℝ) (hL : 0≤L) : Finset b.ι := by
  classical
  exact (b.cutoff L hL).filter (fun i => b.parity i=1)

@[simp] lemma mem_evenCutoff (L : ℝ) (hL : 0≤L) (i : b.ι) :
    i∈b.evenCutoff L hL ↔ b.lam i≤L ∧ b.parity i=1 := by
  classical
  simp only [evenCutoff,Finset.mem_filter,mem_cutoff]

/-- No exceptional values are omitted from the even cutoff. -/
lemma branches (L : ℝ) (hL : 0≤L) (i : b.ι) (hi : i∈b.evenCutoff L hL) :
    b.parity i=1 ∧ b.lam i≤L ∧ (1/4≤b.lam i ∨ 0<b.lam i ∧ b.lam i<1/4) := by
  obtain ⟨hle,heven⟩ := (b.mem_evenCutoff L hL i).mp hi
  exact ⟨heven,hle,(le_or_gt (1/4) (b.lam i)).imp id (fun h => ⟨b.positive i,h⟩)⟩

end Basis
end DirichletWeylBound.OriginalCubicSpectralBasis
