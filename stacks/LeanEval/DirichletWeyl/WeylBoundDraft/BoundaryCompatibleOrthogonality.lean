module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundarySeparatedSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCompatibleNormalForm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryCompatibleOrthogonality
open Complex BoundaryCompatibleNormalForm BoundarySeparatedRow
open scoped ComplexConjugate

/-- Two compatible normal forms for the same original character are either identical
or have disjoint support. Repeated tensor presentations do not give extra channels. -/
theorem equal_or_cross_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (K L : ZMod q×ZMod q→ℂ) (hK : HasForm χ K) (hL : HasForm χ L) :
    K=L ∨ ∀ cd, K cd*conj (L cd)=0 := by
  obtain ⟨a,b,rfl,h,κ,η,hK,cK⟩ := hK
  obtain ⟨a',b',hq,h',κ',η',hL,cL⟩ := hL
  by_cases ha : a=a'
  · subst a'
    have ha0 : 0<a := Nat.pos_of_ne_zero (by
      intro hz
      exact NeZero.ne (a*b) (by rw [hz,zero_mul]))
    have hb : b=b' := Nat.eq_of_mul_eq_mul_left ha0 hq
    subst b'
    obtain ⟨rfl,rfl⟩ := factors h χ κ η cK
    obtain ⟨rfl,rfl⟩ := factors h' χ κ' η' cL
    left
    funext cd
    rcases cd with ⟨c,d⟩
    obtain ⟨c,rfl⟩ := ZMod.intCast_surjective c
    obtain ⟨d,rfl⟩ := ZMod.intCast_surjective d
    rw [hK,hL]
  · right
    intro cd
    have h1 := hK (cd.1.val:ℤ) (cd.2.val:ℤ)
    have h2 := hL (cd.1.val:ℤ) (cd.2.val:ℤ)
    simp only [Int.cast_natCast,ZMod.natCast_zmod_val] at h1 h2
    change K cd = _ at h1
    change L cd = _ at h2
    rw [h1,h2]
    simpa only [ZMod.natCast_zmod_val] using
      BoundarySeparatedSupport.cross_zero h h' hq ha κ η κ' η' cd.1.val cd.2.val

/-- Distinct actual atoms at odd level have exactly zero finite residue Gram, including
coincident scalar-character ratios. -/
theorem atom_gram_zero {q : ℕ} [NeZero q] (ho : Odd q) (χ : DirichletCharacter ℂ q)
    (K L : ZMod q×ZMod q→ℂ) (hK : BoundaryAtomData.Atom q χ K)
    (hL : BoundaryAtomData.Atom q χ L) (hne : K≠L) :
    ∑ cd : ZMod q×ZMod q, K cd*conj (L cd)=0 := by
  have hh := equal_or_cross_zero χ K L (of_atom hK ho) (of_atom hL ho)
  exact Finset.sum_eq_zero (fun cd _ => (hh.resolve_left hne) cd)

end DirichletWeylBound.BoundaryCompatibleOrthogonality
