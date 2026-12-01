module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspArithmeticAtomGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspAFEArithmeticGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspEvenAtomGram
open Classical Complex AllCuspResidueGram AllCuspArithmeticAtomGram
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The original two signed-divisor responses, averaged with the literal even-parity factor. -/
def evenChannel (ψ : DirichletCharacter ℂ q) (K : ZMod q×ZMod q→ℂ)
    (t : ℝ) (n : ℕ) (hn : 0<n) : ℂ :=
  (channel ψ K (conj ((1/2:ℂ)+I*t)) (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn.ne'))+
    channel ψ K (conj ((1/2:ℂ)+I*t)) (n:ℤ) (by exact_mod_cast hn.ne'))/2

/-- Original chi twist and mode phase, placed in the actual physical Gram orientation. -/
def factor (ψ : DirichletCharacter ℂ q) (K : ZMod q×ZMod q→ℂ)
    (t : ℝ) (n : ℕ) (hn : 0<n) : ℂ :=
  conj (χ (n:ZMod q))*conj (AllCuspArithmeticGram.mode t (n:ℤ))*evenChannel ψ K t n hn

/-- All four reflected terms factor exactly into the two original even channel responses. -/
lemma reflected_of_matrix
    (α : DirichletCharacter ℂ q→Type*) [∀ ψ,Fintype (α ψ)]
    (A : ∀ ψ,α ψ→ZMod q×ZMod q→ℂ) (nA : ∀ ψ,α ψ→ℝ)
    (hM : ∀ ψ x y,matrix χ ψ ψ x y=
      ∑ a : α ψ,((q:ℂ)^2*(Nat.totient q:ℂ)/(nA ψ a:ℂ))*A ψ a x*conj (A ψ a y))
    (t : ℝ) (n m : ℕ) (hn : 0<n) (hm : 0<m) :
    (1/4:ℂ)*AllCuspAFEArithmeticGram.reflected χ t n m hn hm=
      (Real.cosh (Real.pi*t):ℂ)*conj (AllCuspArithmeticGram.mode t (m:ℤ))*
        AllCuspArithmeticGram.mode t (n:ℤ)*
      (∑ ψ : DirichletCharacter ℂ q,∑ a : α ψ,((Nat.totient q:ℂ)/(nA ψ a:ℂ))*
        evenChannel ψ (A ψ a) t m hm*conj (evenChannel ψ (A ψ a) t n hn)) := by
  simp only [AllCuspAFEArithmeticGram.reflected,amplitude_of_matrix χ α A nA hM,
    AllCuspArithmeticGram.mode,abs_neg,neg_neg]
  simp only [←Finset.sum_add_distrib,Finset.mul_sum,evenChannel,map_div₀,map_add,map_ofNat]
  apply Finset.sum_congr rfl
  intro ψ _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Exact original even-profile density as an atom Gram, retaining the positive spectral cutoff. -/
lemma profile_of_matrix
    (α : DirichletCharacter ℂ q→Type*) [∀ ψ,Fintype (α ψ)]
    (A : ∀ ψ,α ψ→ZMod q×ZMod q→ℂ) (nA : ∀ ψ,α ψ→ℝ)
    (hM : ∀ ψ x y,matrix χ ψ ψ x y=
      ∑ a : α ψ,((q:ℂ)^2*(Nat.totient q:ℂ)/(nA ψ a:ℂ))*A ψ a x*conj (A ψ a y))
    (t : ℝ) (n m : ℕ) (hn : 0<n) (hm : 0<m) (P Q : ℝ→ℂ) :
    (∑ j : AllCuspLogPackets.SingularCusp χ,
      conj (AllCuspProfileBesselCoefficients.evenValue χ j n hn P t)*
        AllCuspProfileBesselCoefficients.evenValue χ j m hm Q t)=
      if 0<t then (Real.cosh (Real.pi*t):ℂ)/(2*Real.pi:ℂ)*
        (∑ ψ : DirichletCharacter ℂ q,∑ a : α ψ,((Nat.totient q:ℂ)/(nA ψ a:ℂ))*
          conj (factor χ ψ (A ψ a) t n hn*P t)*(factor χ ψ (A ψ a) t m hm*Q t))
      else 0 := by
  rw [AllCuspAFEArithmeticGram.even_profile_gram]
  split_ifs with ht
  · have hr := reflected_of_matrix χ α A nA hM t n m hn hm
    have he : (1/4:ℂ)*(2*Real.pi:ℂ)⁻¹*AllCuspAFEArithmeticGram.reflected χ t n m hn hm=
        (2*Real.pi:ℂ)⁻¹*((1/4:ℂ)*AllCuspAFEArithmeticGram.reflected χ t n m hn hm) := by ring
    rw [he,hr]
    simp only [Finset.mul_sum,factor,map_mul,conj_conj]
    apply Finset.sum_congr rfl
    intro ψ _
    apply Finset.sum_congr rfl
    intro a _
    ring
  · rfl

end DirichletWeylBound.AllCuspEvenAtomGram
