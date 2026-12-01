module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.RR.Intersect2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.RR.Quad
public import StacksFrontier.AlgebraicGeometry.TwistedSheaf.EulerPolynomialProper
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorFirstDifference

set_option maxSynthPendingDepth 3

/-!
# Riemann–Roch on a proper surface

For invertible `L, M` on a proper scheme `X` of dimension `≤ 2` over a field, the function
`n ↦ χ(L^n ⊗ M)` is a polynomial of degree `≤ 2` with leading coefficient `(L·L)/2`,
for all `n : ℤ` (Snapper; Stacks 0BEM, 0BEP).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.HodgeRR

attribute [local instance] AlgebraicGeometry.isInvertible_update

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]

section
variable (L M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]

/-- `𝒪 ⊗ M^0 ⊗ L^a ≅ L^a`. -/
def twistZeroIso (a : ℤ) :
    twistedSheaf (unitMod X) ![M, L] (Fin.cons 0 fun _ => a) ≅ tpow L a :=
  twistedSheafConsZeroIso (unitMod X) ![M, L] (fun _ => a) ≪≫
    (Iso.refl _ : twistedSheaf (unitMod X) (fun t : Fin 1 => (![M, L] : Fin 2 → X.Modules) t.succ)
      (fun _ => a) ≅ (unitMod X).tensorObj (tpow L a)) ≪≫
    Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor _ _ (tpow L a)


/-- `𝒪 ⊗ M^1 ⊗ L^a ≅ L^a ⊗ M`. -/
def twistOneIso (a : ℤ) :
    twistedSheaf (unitMod X) ![M, L] (Fin.cons 1 fun _ => a) ≅ (tpow L a).tensorObj M :=
  twistedSheafConsOneIso (unitMod X) ![M, L] (fun _ => a) ≪≫
    Stacks.SheafOfModules.Invertible.tensorProductIso _ _
      ((Iso.refl _ : twistedSheaf (unitMod X)
        (fun t : Fin 1 => (![M, L] : Fin 2 → X.Modules) t.succ) (fun _ => a) ≅
          (unitMod X).tensorObj (tpow L a)) ≪≫
        Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor _ _ (tpow L a))
      (Iso.refl M)

theorem exists_quad (hd : topologicalKrullDim X ≤ 2) : ∃ q : MvPolynomial (Fin 2) ℚ, q.totalDegree ≤ 2 ∧
    (∀ a : ℤ, ((chiInv f (tpow L a) : ℤ) : ℚ) = MvPolynomial.eval ![0, (a : ℚ)] q) ∧
    (∀ a : ℤ, ((chiInv f ((tpow L a).tensorObj M) : ℤ) : ℚ) =
      MvPolynomial.eval ![1, (a : ℚ)] q) := by
  have hunit : (SheafOfModules.unit X.ringCatSheaf : X.Modules).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k f
  obtain ⟨q, hqdeg, hqeval⟩ := exists_eulerPolynomial_twistedSheaf_of_isProper k f
    (![M, L] : Fin 2 → X.Modules) (unitMod X) hunit
  refine ⟨q, ?_, ?_, ?_⟩
  · rcases hqdeg with h | h
    · simp [h]
    · have h2 : topologicalKrullDim (SheafOfModules.supp (unitMod X)) ≤ 2 :=
        le_trans (topologicalKrullDim_subspace_le X _) hd
      exact_mod_cast le_trans h h2
  · intro a
    have h := hqeval (Fin.cons 0 fun _ => a)
    have e : (fun j => (((Fin.cons 0 fun _ => a : Fin 2 → ℤ) j : ℤ) : ℚ)) =
        ![0, (a : ℚ)] := by
      funext j; fin_cases j <;> simp
    rw [e] at h
    rw [h]
    have := SheafOfModules.isCoherent_of_isInvertible k f (tpow L a)
    have := twistedSheaf_isCoherent (unitMod X) (![M, L] : Fin 2 → X.Modules)
      (Fin.cons 0 fun _ => a)
    congr 1
    exact eulerCharacteristic_eq_of_iso k f (twistZeroIso L M a).symm
  · intro a
    have h := hqeval (Fin.cons 1 fun _ => a)
    have e : (fun j => (((Fin.cons 1 fun _ => a : Fin 2 → ℤ) j : ℤ) : ℚ)) =
        ![1, (a : ℚ)] := by
      funext j; fin_cases j <;> simp
    rw [e] at h
    rw [h]
    have := SheafOfModules.isCoherent_of_isInvertible k f ((tpow L a).tensorObj M)
    have := twistedSheaf_isCoherent (unitMod X) (![M, L] : Fin 2 → X.Modules)
      (Fin.cons 1 fun _ => a)
    congr 1
    exact eulerCharacteristic_eq_of_iso k f (twistOneIso L M a).symm


/-- `L^2 ≅ L ⊗ L`. -/
def tpowTwoIso : tpow L 2 ≅ L.tensorObj L :=
  Stacks.SheafOfModules.Invertible.tensorPowerReindex X.presheaf X.ringCatSheaf.2 L
      (by norm_num : (2 : ℤ) = 1 + 1) ≪≫
    (Stacks.SheafOfModules.Invertible.tensorPowerSuccIso X.presheaf X.ringCatSheaf.2 L 1).symm ≪≫
    Stacks.SheafOfModules.Invertible.tensorProductIso _ _
      (Stacks.SheafOfModules.Invertible.tensorPowerOneIso X.presheaf X.ringCatSheaf.2 L)
      (Iso.refl L)

/-- **Riemann–Roch on a proper surface** (Snapper): for invertible `L, M` on a proper
`k`-scheme of dimension `≤ 2`, `n ↦ χ(L^n ⊗ M)` is, for every `n : ℤ`, the value of a
polynomial of degree `≤ 2` with leading coefficient `(L·L)/2`. -/
theorem riemannRoch_poly (hd : topologicalKrullDim X ≤ 2) :
    ∃ p : Polynomial ℚ, p.degree ≤ 2 ∧ p.coeff 2 = (KLOS.intersect2 f hd L L : ℚ) / 2 ∧
      ∀ n : ℤ, p.eval (n : ℚ) = ((chiInv f ((tpow L n).tensorObj M) : ℤ) : ℚ) := by
  obtain ⟨q, hq, hA, hB⟩ := exists_quad f L M hd
  have hLL : ((KLOS.intersect2 f hd L L : ℤ) : ℚ) = 2 * qc q 0 2 := by
    rw [intersect2_eq_chi]
    have h2 : chiInv f (L.tensorObj L) = chiInv f (tpow L 2) := (chiInv_congr f (tpowTwoIso L)).symm
    have h1 : chiInv f L = chiInv f (tpow L 1) :=
      (chiInv_congr f (Stacks.SheafOfModules.Invertible.tensorPowerOneIso X.presheaf
        X.ringCatSheaf.2 L)).symm
    have h0 : chiInv f (unitMod X) = chiInv f (tpow L 0) := rfl
    rw [h2, h1, h0]
    push_cast
    rw [hA, hA, hA]
    simp only [eval_quad q hq]
    push_cast
    simp
    ring
  refine ⟨Polynomial.C (qc q 0 0 + qc q 1 0 + qc q 2 0) +
    Polynomial.C (qc q 0 1 + qc q 1 1) * Polynomial.X + Polynomial.C (qc q 0 2) * Polynomial.X ^ 2,
    ?_, ?_, ?_⟩
  · compute_degree
  · rw [hLL]; simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_C_mul]
  · intro n
    rw [hB, eval_quad q hq]
    simp
    ring

end

end KLOS.HodgeRR
end
