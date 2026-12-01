module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.PoincareSectionPoints.Spread
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.PoincareSectionPoints.Charts
public import Mathlib.FieldTheory.Normal.Closure

set_option maxSynthPendingDepth 3

/-!
# Assembling the spreading: a finite Galois extension through which all `g(b)` factor
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  KLOS.Neron.Spec KLOS.Descent

universe u

namespace KLOS.AV.PSP

variable {L K : Type u} [Field L] [Field K] [Algebra L K]

/-- finitely many finitely generated subalgebras of an algebraic extension lie in a finite Galois
subextension. -/
theorem exists_galois_containing [IsGalois L K] {ι : Type u} [Finite ι]
    (S : ι → Subalgebra L K) (hS : ∀ i, (S i).FG) :
    ∃ N : IntermediateField L K, FiniteDimensional L N ∧ IsGalois L N ∧
      ∀ i, S i ≤ N.toSubalgebra := by
  classical
  haveI := Fintype.ofFinite ι
  choose T hT using hS
  let M := FiniteGaloisIntermediateField.adjoin L ((Finset.univ.biUnion T : Finset K) : Set K)
  refine ⟨M.toIntermediateField, M.finiteDimensional, M.isGalois, fun i => ?_⟩
  rw [← hT i, Algebra.adjoin_le_iff]
  intro x hx
  apply FiniteGaloisIntermediateField.subset_adjoin L
  simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion]
  exact ⟨i, hx⟩

variable {J B : Over (Spec (.of L))} [GrpObj J] [GrpObj B] [LocallyOfFinitePresentation J.hom]

/-- **Spreading out** `g : B_K ⟶ J_K` on rational points: there is a finite Galois `N/L` inside `K`
such that for every `b ∈ B(L)` the point `g(b) ∈ J(K)` comes from `J(N)`. -/
theorem exists_galois_points [IsGalois L K] [CompactSpace B.left]
    (g : baseChangeOver (algebraMap L K) B ⟶ baseChangeOver (algebraMap L K) J) :
    ∃ N : IntermediateField L K, FiniteDimensional L N ∧ IsGalois L N ∧
      ∀ b : PtsAt B (RingHom.id L), ∃ x : PtsAt J (algebraMap L N),
        PtsAt.map J N.val.toRingHom (RingHom.ext fun a => N.val.commutes a :
            N.val.toRingHom.comp (algebraMap L N) = (RingHom.id K).comp (algebraMap L K)) x =
          Gg g (RingHom.id K) (PtsAt.map B (algebraMap L K)
            (RingHom.ext fun a => rfl : (algebraMap L K).comp (RingHom.id L) =
              (RingHom.id K).comp (algebraMap L K)) b) := by
  obtain ⟨ι, hfin, R, _, _, p, hcov⟩ := exists_charts B
  choose S hSfg hS using fun i => spread_chart g (R i) (p i)
  obtain ⟨N, hfd, hgal, hle⟩ := exists_galois_containing S hSfg
  refine ⟨N, hfd, hgal, fun b => ?_⟩
  obtain ⟨i, β, hβ⟩ := hcov b
  obtain ⟨x, hx⟩ := hS i β
  let ρ : S i →ₐ[L] N :=
    { toFun := fun x => ⟨x.1, hle i x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have e : N.val.toRingHom.comp ρ.toRingHom = (S i).val.toRingHom := RingHom.ext fun _ => rfl
  have h1 : ρ.toRingHom.comp (algebraMap L (S i)) = algebraMap L N := RingHom.ext fun _ => rfl
  refine ⟨PtsAt.map J ρ.toRingHom h1 x, ?_⟩
  rw [map_map' J ρ.toRingHom N.val.toRingHom (S i).val.toRingHom h1
    (RingHom.ext fun a => N.val.commutes a) (RingHom.ext fun a => (S i).val.commutes a) e x, hx, hβ]

end KLOS.AV.PSP

end
