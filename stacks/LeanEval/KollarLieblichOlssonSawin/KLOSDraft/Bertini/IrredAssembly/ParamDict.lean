module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniGenericMember
public import StacksFrontier.AlgebraicGeometry.AffineSpaceOpenFieldDescent

set_option maxSynthPendingDepth 3

/-!
# Nonempty opens of the parameter space contain the non-vanishing locus of a polynomial
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace KLOS.Bertini

open Stacks.Bertini

variable (D : FamilyDivisors.{u, u})

/-- The `k`-point of the parameter space attached to `a` is the spectrum of the evaluation, read
through `SpecIso`. -/
theorem parameterPoint_eq_specMap_eval (a : Fin (Module.finrank D.k D.V) → D.k) :
    D.parameterPoint (K := D.k) a =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun i : D.basisIndex => a i.down))) ≫
        (AffineSpace.SpecIso D.basisIndex (.of D.k)).inv := by
  set ψ := MvPolynomial.eval (fun i : D.basisIndex => a i.down) with hψ
  refine AffineSpace.hom_ext ?_ fun i => ?_
  · rw [D.parameterPoint_comp_base, Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
    have : (CommRingCat.ofHom (algebraMap D.k D.k)) =
        CommRingCat.ofHom (MvPolynomial.C (σ := D.basisIndex) (R := D.k)) ≫ CommRingCat.ofHom ψ := by
      ext x
      simp [ψ]
    rw [this]
  · rw [D.parameterPoint_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.SpecIso_inv_appTop_coord]
    have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ))) (MvPolynomial.X i)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    rw [← h]
    simp [ψ]



/-- A nonempty open of the parameter space contains all `k`-points where a fixed nonzero
polynomial does not vanish. -/
theorem exists_poly_param_mem (U : D.parameterBase.Opens) (hU : (U : Set D.parameterBase).Nonempty) :
    ∃ P : MvPolynomial (Fin (Module.finrank D.k D.V)) D.k, P ≠ 0 ∧
      ∀ a : Fin (Module.finrank D.k D.V) → D.k, MvPolynomial.eval a P ≠ 0 →
        ∀ p : Spec (.of D.k), D.parameterPoint (K := D.k) a p ∈ U := by
  let e := AffineSpace.SpecIso D.basisIndex (.of D.k)
  let h := Scheme.homeoOfIso e
  have hopen : IsOpen (h '' (U : Set D.parameterBase)) := h.isOpenMap _ U.isOpen
  have hne : (h '' (U : Set D.parameterBase)).Nonempty := hU.image _
  obtain ⟨g, hg0, hg⟩ := AffineSpace.exists_ne_zero_forall_mem_of_isAlgebraic (n := D.basisIndex)
    D.k D.k hopen hne
  refine ⟨MvPolynomial.rename ULift.down g, ?_, fun a ha p => ?_⟩
  · exact (MvPolynomial.rename_injective _ ULift.down_injective).ne hg0 |> fun h => by
      simpa using h
  · set ψ := MvPolynomial.eval (fun i : D.basisIndex => a i.down) with hψ
    have key : h (D.parameterPoint (K := D.k) a p) =
        (Spec.map (CommRingCat.ofHom ψ)) p := by
      rw [parameterPoint_eq_specMap_eval]
      show e.hom.base (e.inv.base ((Spec.map (CommRingCat.ofHom ψ)).base p)) = _
      rw [← Scheme.Hom.comp_apply, e.inv_hom_id]
      rfl
    have hψg : ψ g ≠ 0 := by
      have : MvPolynomial.eval a (MvPolynomial.rename ULift.down g) = ψ g := by
        simp [ψ, MvPolynomial.eval_rename, Function.comp_def]
      rw [← this]; exact ha
    refine (h.injective.mem_set_image).mp (hg _ ?_)
    rw [key]
    have hp0 := @Ideal.eq_bot_of_prime D.k _ (PrimeSpectrum.asIdeal (R := D.k) p)
      (PrimeSpectrum.isPrime (R := D.k) p)
    intro hmem
    have hmem0 : ψ (MvPolynomial.map (algebraMap D.k D.k) g) ∈
        PrimeSpectrum.asIdeal (R := D.k) p := hmem
    have e1' : ψ (MvPolynomial.map (algebraMap D.k D.k) g) = ψ g := by
      rw [Algebra.algebraMap_self, MvPolynomial.map_id]
    have hmem' : ψ g ∈ PrimeSpectrum.asIdeal (R := D.k) p :=
      (congrArg (· ∈ PrimeSpectrum.asIdeal (R := D.k) p) e1').mp hmem0
    rw [hp0] at hmem'
    exact hψg (by simpa using hmem')

end KLOS.Bertini

end
