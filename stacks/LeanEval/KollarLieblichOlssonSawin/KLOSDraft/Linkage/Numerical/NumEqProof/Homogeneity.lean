module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Degree
public import StacksFrontier.AlgebraicGeometry.Ample.AmpleCriteria
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity

set_option maxSynthPendingDepth 3

/-!
# Homogeneity of the degree in the invertible sheaf

`degree k f d (L^{⊗n}) x = n^d * degree k f d L x` (multilinearity of Snapper intersection
numbers, Stacks 0BER, applied slot by slot).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order
open Stacks.SheafOfModules.Invertible (tensorPower)

universe u

namespace KLOS

variable (k : Type u) [Field k] {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  (i : Z ⟶ X) [IsClosedImmersion i] (d : ℕ) (hd : topologicalKrullDim Z ≤ (d : WithBot ℕ∞))

/-- `intersectionNumber` with the instance argument explicit. -/
def iN (G : Fin d → X.Modules)
    (hG : ∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (G q)) : ℤ :=
  @intersectionNumber k _ X Z f _ i _ d hd G hG

include hd in
theorem iN_congr {G G' : Fin d → X.Modules}
    {hG : ∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (G q)}
    {hG' : ∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (G' q)} (h : G = G') :
    iN k f i d hd G hG = iN k f i d hd G' hG' := by
  subst h; rfl

theorem iN_update_tensorPower (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (n : ℕ)
    (P : X.Modules) (hP : P = tensorPower X.presheaf X.ringCatSheaf.2 L (n : ℤ))
    [hPi : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P]
    (G : Fin d → X.Modules)
    (hG : ∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (G q)) (j : Fin d)
    (hj : G j = L) :
    iN k f i d hd (Function.update G j P) (fun q => isInvertible_update G j P q) =
      n * iN k f i d hd G hG := by
  subst hj hP
  exact intersectionNumber_update_tensorPower k f i d hd G j n

theorem iN_tensorPower_const (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (n : ℕ)
    (P : X.Modules) (hP : P = tensorPower X.presheaf X.ringCatSheaf.2 L (n : ℤ))
    [hPi : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P] :
    iN k f i d hd (fun _ => P) (fun _ => hPi) =
      (n : ℤ) ^ d * iN k f i d hd (fun _ => L) (fun _ => inferInstance) := by
  let F : ℕ → Fin d → X.Modules := fun t j => if (j : ℕ) < t then P else L
  have hF : ∀ t q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (F t q) := by
    intro t q
    by_cases h : (q : ℕ) < t
    · have : F t q = P := if_pos h
      rw [this]; exact hPi
    · have : F t q = L := if_neg h
      rw [this]; infer_instance
  have main : ∀ t, t ≤ d →
      iN k f i d hd (F t) (hF t) =
        (n : ℤ) ^ t * iN k f i d hd (fun _ => L) (fun _ => inferInstance) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [pow_zero, one_mul]
      exact iN_congr k f i d hd (by funext j; exact if_neg (Nat.not_lt_zero _))
    | succ t ih =>
      intro ht
      have hupd : F (t + 1) = Function.update (F t) ⟨t, ht⟩ P := by
        funext j
        by_cases hj : j = ⟨t, ht⟩
        · subst hj
          rw [Function.update_self]
          exact if_pos (Nat.lt_succ_self t)
        · rw [Function.update_of_ne hj]
          have : (j : ℕ) ≠ t := fun h => hj (Fin.ext h)
          by_cases h1 : (j : ℕ) < t
          · exact (if_pos (Nat.lt_succ_of_lt h1)).trans (if_pos h1).symm
          · exact (if_neg (by omega)).trans (if_neg h1).symm
      have h1 := iN_update_tensorPower k f i d hd L n P hP (F t) (hF t) ⟨t, ht⟩
        (if_neg (Nat.lt_irrefl t))
      rw [pow_succ, mul_comm _ (n : ℤ), mul_assoc, ← ih (by omega), ← h1]
      exact iN_congr k f i d hd hupd
  have := main d le_rfl
  rw [← this]
  exact iN_congr k f i d hd (by funext j; exact (if_pos j.2).symm)

/-- `deg_{L^{⊗n}}(D) = n^d · deg_L(D)`. -/
theorem degree_tensorPower {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (k : Type u)
    [Field k] (f : X ⟶ Spec (.of k)) [IsProper f] (d : ℕ) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (n : ℕ)
    (P : X.Modules) (hP : P = tensorPower X.presheaf X.ringCatSheaf.2 L (n : ℤ))
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P] (x : CodimOne X) :
    degree k f d P x = (n : ℤ) ^ d * degree k f d L x := by
  unfold degree
  split_ifs with h
  · exact iN_tensorPower_const k f _ d h L n P hP
  · simp

end KLOS

end
