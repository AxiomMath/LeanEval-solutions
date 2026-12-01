module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundarySeparatedRow
public import Mathlib.Data.Nat.GCD.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundarySeparatedSupport
open Complex BoundarySeparatedRow BoundaryPartialFourierDecomposition
open scoped ComplexConjugate

/-- A nonzero separated atom records its axis modulus exactly as gcd of the first
coordinate with the level. This distinguishes atoms even when scalar characters coincide. -/
theorem gcd_eq {a b : ℕ} (h : a.Coprime b) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b) (c d : ℕ)
    (hr : row h κ η (c:ZMod (a*b)) (d:ZMod (a*b))≠0) : c.gcd (a*b)=a := by
  simp only [row,map_natCast,Prod.fst_natCast,Prod.snd_natCast] at hr
  have hz : (c:ZMod a)=0 := by
    by_contra hn
    exact (mul_ne_zero_iff.mp hr).1 (by simp only [axis,hn,ite_false])
  have hu : IsUnit (c:ZMod b) := by
    by_contra hn
    exact (mul_ne_zero_iff.mp hr).2 ((η⁻¹).map_nonunit hn)
  have ha : a∣c := (ZMod.natCast_eq_zero_iff c a).mp hz
  have hb : c.Coprime b := (ZMod.isUnit_iff_coprime c b).mp hu
  apply Nat.dvd_antisymm
  · have hh := Nat.gcd_mul_right_dvd_mul_gcd c a b
    simpa only [Nat.gcd_eq_right ha,hb.gcd_eq_one,mul_one] using hh
  · exact Nat.dvd_gcd ha (a.dvd_mul_right b)

/-- Different axis moduli at the same level have disjoint literal residue support. -/
theorem cross_zero {a b a' b' : ℕ} (h : a.Coprime b) (h' : a'.Coprime b')
    (hq : a*b=a'*b') (ha : a≠a')
    (κ : DirichletCharacter ℂ a) (η : DirichletCharacter ℂ b)
    (κ' : DirichletCharacter ℂ a') (η' : DirichletCharacter ℂ b') (c d : ℕ) :
    row h κ η (c:ZMod (a*b)) (d:ZMod (a*b)) *
      conj (row h' κ' η' (c:ZMod (a'*b')) (d:ZMod (a'*b')))=0 := by
  by_cases h0 : row h κ η (c:ZMod (a*b)) (d:ZMod (a*b))=0
  · rw [h0,zero_mul]
  · have h1 : row h' κ' η' (c:ZMod (a'*b')) (d:ZMod (a'*b'))=0 := by
      by_contra hn
      have H := gcd_eq h κ η c d h0
      rw [hq,gcd_eq h' κ' η' c d hn] at H
      exact ha H.symm
    rw [h1,map_zero,mul_zero]

/-- The finite residue Gram of distinct separated axis channels vanishes exactly,
without assuming their unit-scalar characters are different. -/
theorem finite_gram_zero {a b a' b' : ℕ} [NeZero (a*b)]
    (h : a.Coprime b) (h' : a'.Coprime b') (hq : a*b=a'*b') (ha : a≠a')
    (κ : DirichletCharacter ℂ a) (η : DirichletCharacter ℂ b)
    (κ' : DirichletCharacter ℂ a') (η' : DirichletCharacter ℂ b') :
    ∑ cd : ZMod (a*b)×ZMod (a*b),
      row h κ η cd.1 cd.2 *
        conj (row h' κ' η' (cd.1.val:ZMod (a'*b')) (cd.2.val:ZMod (a'*b')))=0 := by
  apply Finset.sum_eq_zero
  intro cd _
  simpa only [ZMod.natCast_zmod_val] using
    cross_zero h h' hq ha κ η κ' η' cd.1.val cd.2.val

end DirichletWeylBound.BoundarySeparatedSupport
