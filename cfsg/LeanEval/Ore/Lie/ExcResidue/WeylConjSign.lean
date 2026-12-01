module

public import LeanEval.Ore.Lie.ExcResidue.WeylFlipOdd
public import CFSG.LieType.Chevalley.AllRootWeylConjugation

/-!
# Conjugation of `pinnedX` by a product of simple Weyl elements, with signs (any field)

`nWord w * pinnedX α c * (nWord w)⁻¹ = pinnedX (w α) (wordSign w α * c)`, where `wordSign` is the
product of the `allRootWeylSign`s along the orbit.  Then the reflection `n = U s_i U⁻¹`
(`U = nWord u`) acts on `pinnedX` by an explicit scalar.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable {τ : Tag} {K : Type} [Field K]

/-- the Weyl element `U s_i U⁻¹` -/
@[expose] def nRefl (τ : Tag) (K : Type) [Field K] (u : List (Fin τ.rank)) (i : Fin τ.rank) :
    ModGL τ K := nWord τ K u * weylElt τ K i 1 * (nWord τ K u)⁻¹

theorem nRefl_mem (u : List (Fin τ.rank)) (i : Fin τ.rank) :
    nRefl τ K u i ∈ adjointGroup τ K :=
  mul_mem (mul_mem (nWord_mem u) (weylElt_mem_adjointGroup i 1)) (inv_mem (nWord_mem u))

/-- the scalar by which `nRefl u i` scales `pinnedX α` (given `α' = u⁻¹ α`) -/
@[expose] def reflSgn (τ : Tag) (u : List (Fin τ.rank)) (i : Fin τ.rank)
    (α' : Fin τ.rank → ℤ) : ℤ :=
  wordSign τ u (reflect τ i α') * allRootWeylSign τ i α' * wordSign τ u α'

theorem nRefl_conj_pinnedX (u : List (Fin τ.rank)) (i : Fin τ.rank)
    {α α' : Fin τ.rank → ℤ} (hα' : IsRoot τ α') (hu : wordImage τ u α' = α)
    (hσ : wordSign τ u α' * wordSign τ u α' = 1) (c : K) :
    nRefl τ K u i * pinnedX τ K α c * (nRefl τ K u i)⁻¹ =
      pinnedX τ K (wordImage τ u (reflect τ i α')) ((reflSgn τ u i α' : K) * c) := by
  have hσK : ((wordSign τ u α' : ℤ) : K) * ((wordSign τ u α' : ℤ) : K) = 1 := by
    exact_mod_cast congrArg (Int.cast (R := K)) hσ
  have e1 := nWord_conj_pinnedX_signed (K := K) u hα' (((wordSign τ u α' : ℤ) : K) * c)
  rw [hu, ← mul_assoc, hσK, one_mul] at e1
  have e2 : (nWord τ K u)⁻¹ * pinnedX τ K α c * nWord τ K u =
      pinnedX τ K α' (((wordSign τ u α' : ℤ) : K) * c) := by
    rw [← e1]; group
  have hr : IsRoot τ (reflect τ i α') := IsRoot.reflect i hα'
  have e3 := weylElt_one_mul_pinnedX_mul_inv K i hα' (((wordSign τ u α' : ℤ) : K) * c)
  have e4 := nWord_conj_pinnedX_signed (K := K) u hr
    (((allRootWeylSign τ i α' : ℤ) : K) * (((wordSign τ u α' : ℤ) : K) * c))
  calc nRefl τ K u i * pinnedX τ K α c * (nRefl τ K u i)⁻¹
      = nWord τ K u * (weylElt τ K i 1 * ((nWord τ K u)⁻¹ * pinnedX τ K α c * nWord τ K u) *
          (weylElt τ K i 1)⁻¹) * (nWord τ K u)⁻¹ := by
        simp only [nRefl]; group
    _ = _ := by
        rw [e2, e3, e4]
        refine congrArg (pinnedX τ K _) ?_
        simp only [reflSgn]
        push_cast
        ring

end CFSG.LeanEval.Ore.ExcResidue
