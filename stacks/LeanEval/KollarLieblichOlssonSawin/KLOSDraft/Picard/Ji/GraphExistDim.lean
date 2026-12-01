module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphExistDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Facts
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
public import StacksFrontier.AlgebraicGeometry.Variety.Projective.DimensionOfProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceCoordinates

set_option maxSynthPendingDepth 3

/-!
# Ji S0: dimension facts for the graph normalisation
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Order

universe u

namespace KLOS.Ji.Abstract

variable {k : Type u} [Field k]

/-- Dimension of the generic fibre of a dominant morphism of integral schemes of finite type over
`k`: `dim (X'_η) = dim X' - dim P`.  (Use the black box `KLOS.Chow.N2.dim_formula` with
`T = univ`, or StacksDraft's dimension formula Stacks 02JX/0AFF; relate the set-theoretic fibre
`univ ∩ q ⁻¹' {η}` to the scheme `q.fiber η` by the homeomorphism `Scheme.Hom.fiberHomeo`.) -/
theorem topologicalKrullDim_generic_fibre {X' P : Scheme.{u}} [IsIntegral X'] [IsIntegral P]
    (a : X' ⟶ Spec (.of k)) (b : P ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    [LocallyOfFiniteType b] [QuasiCompact b] (q : X' ⟶ P) (hq : q ≫ b = a) [IsDominant q]
    {d e : ℕ} (hd : topologicalKrullDim X' = d) (he : topologicalKrullDim P = e) (hed : e ≤ d) :
    topologicalKrullDim (q.fiber (genericPoint P)) = ((d - e : ℕ) : WithBot ℕ∞) := by
  have hcl : closure {genericPoint P} = (Set.univ : Set P) := (genericPoint_spec P).def
  have hη' : closure (q '' (Set.univ : Set X')) = closure {genericPoint P} := by
    rw [hcl, Set.image_univ]
    exact q.denseRange.closure_range
  have hf := KLOS.Chow.N2.dim_formula a b q hq (T := Set.univ) (IrreducibleSpace.isIrreducible_univ X')
    isClosed_univ (genericPoint P) hη'
  rw [Set.univ_inter] at hf
  have h1 : topologicalKrullDim (Set.univ : Set X') = topologicalKrullDim X' :=
    (Homeomorph.Set.univ X').isHomeomorph.topologicalKrullDim_eq
  have h2 : topologicalKrullDim (closure {genericPoint P} : Set P) = topologicalKrullDim P := by
    rw [hcl]; exact (Homeomorph.Set.univ P).isHomeomorph.topologicalKrullDim_eq
  have h3 : topologicalKrullDim (q.fiber (genericPoint P)) =
      topologicalKrullDim (q.base ⁻¹' {genericPoint P} : Set X') :=
    (q.fiberHomeo (genericPoint P)).isHomeomorph.topologicalKrullDim_eq
  rw [h1, h2, hd, he] at hf
  rw [h3]
  generalize topologicalKrullDim (q.base ⁻¹' {genericPoint P} : Set X') = f at hf ⊢
  induction f using WithBot.recBotCoe with
  | bot => simp at hf
  | coe c =>
    induction c using ENat.recTopCoe with
    | top =>
      exfalso
      have h : ((d : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        rw [show ((e : ℕ) : WithBot ℕ∞) = (((e : ℕ) : ℕ∞) : WithBot ℕ∞) from rfl,
          ← WithBot.coe_add] at hf
        simpa using hf
      exact ENat.coe_ne_top d (WithBot.coe_injective h)
    | coe n =>
      have : d = e + n := by exact_mod_cast hf
      subst this
      simp

/-- A nonempty open of an integral scheme of finite type over a field has the same dimension. -/
theorem topologicalKrullDim_open_eq {Y : Scheme.{u}} [IsIntegral Y] (a : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType a] [QuasiCompact a] (V : Y.Opens) (hV : Nonempty V) :
    topologicalKrullDim V = topologicalKrullDim Y := by
  obtain ⟨x, hx⟩ := hV
  exact (topologicalKrullDim_eq_of_isOpen k Y a (V : Set Y) V.2 ⟨x, hx⟩).symm

/-- `dim ℙᵐ_k = m`. -/
theorem topologicalKrullDim_projectiveSpaceOver_field (m : ℕ) :
    topologicalKrullDim (projectiveSpaceOver m (Spec (.of k))) = m := by
  let b : Module.Basis (Fin (m + 1)) k (Fin (m + 1) → k) := Pi.basisFun k (Fin (m + 1))
  have h := topologicalKrullDim_projectiveSpaceOfModule_of_basis b
  rw [← IsHomeomorph.topologicalKrullDim_eq _
    (Scheme.homeoOfIso (basisProjectiveSpaceIso b)).isHomeomorph] at h
  exact h

end KLOS.Ji.Abstract

end
