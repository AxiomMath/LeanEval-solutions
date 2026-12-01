module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.TanSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import StacksFrontier.AlgebraicGeometry.ImmersionEvaluationSurjective.JetFinrank
public import StacksFrontier.RingTheory.LocalRing.MaximalIdealSqQuotient

set_option maxSynthPendingDepth 3

/-!
# Second-order jets of a very ample system at a regular closed point of a surface (WP6)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample KLOS.Bertini
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji.Tan

section Regular

open IsLocalRing in
/-- For a regular local ring `R` of Krull dimension `d` containing a field `k` mapping onto the
residue field, `dim_k R/𝔪² = 1 + d`. -/
theorem finrank_quotient_maximalIdeal_sq_of_regular {R : Type*} [CommRing R] [IsLocalRing R]
    [IsRegularLocalRing R] {k : Type*} [Field k] [Algebra k R]
    (hbij : Function.Bijective (algebraMap k (ResidueField R))) (d : ℕ)
    (hd : ringKrullDim R = d) :
    Module.finrank k (R ⧸ maximalIdeal R ^ 2) = 1 + d := by
  have : IsNoetherianRing R := inferInstance
  have ek : k ≃ₐ[k] ResidueField R := AlgEquiv.ofBijective (Algebra.ofId k _) hbij
  have hres : Module.finrank k (ResidueField R) = 1 := by
    rw [← ek.toLinearEquiv.finrank_eq, Module.finrank_self]
  have : Module.Finite k (ResidueField R) := Module.Finite.equiv ek.toLinearEquiv
  have hcot : Module.finrank k (CotangentSpace R) = d := by
    have hmul := Module.finrank_mul_finrank k (ResidueField R) (CotangentSpace R)
    rw [hres, one_mul] at hmul
    have hreg := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
    rw [hd] at hreg
    rw [← hmul]
    exact_mod_cast hreg
  rw [Stacks.LocalRing.MaximalIdealSq.finrank_quotient_maximalIdeal_sq k R, hcot, hres]
  omega

end Regular

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

open Stacks.ImmersionEvaluationSurjective in
/-- The target of the evaluation at a regular closed point of a surface has dimension `3`. -/
theorem finrank_evalQuotient_eq_three [IsAlgClosed k] [IsIntegral X] [LocallyOfFiniteType f]
    (hdim : topologicalKrullDim X = 2) {x : X}
    (hx : IsClosed ({x} : Set X)) (hr : KLOS.IsRegPt x) :
    Module.finrank k (evalQuotient f L x) = 3 := by
  rw [Stacks.StalkJet.finrank_evalQuotient_eq_finrank_jetQuotient L f x]
  have hcoh : ringKrullDim (X.presheaf.stalk x) = ((2 : ℕ) : WithBot ℕ∞) := by
    have h1 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f x
    have h2 := topologicalKrullDimAt_eq_krullDimOfRing_stalk k X f x hx
    rw [← h2, ← h1, hdim]; rfl
  letI : Module k (Stacks.StalkJet.jetQuotient X x) := Module.compHom _ (baseGerm f x)
  letI : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
  have : IsScalarTower k (X.presheaf.stalk x) (Stacks.StalkJet.jetQuotient X x) :=
    ⟨fun c r m => mul_smul (baseGerm f x c) r m⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsRegularLocalRing (X.presheaf.stalk x) := hr
  have hbij : Function.Bijective (algebraMap k (IsLocalRing.ResidueField (X.presheaf.stalk x))) :=
    AlgebraicGeometry.bijective_algebraMap_residueField_of_isClosed f x hx
  have e : Stacks.StalkJet.jetQuotient X x ≃ₗ[X.presheaf.stalk x]
      (X.presheaf.stalk x ⧸ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2) :=
    Submodule.quotEquivOfEq _ _ (by simp)
  rw [(e.restrictScalars k).finrank_eq,
    finrank_quotient_maximalIdeal_sq_of_regular hbij 2 hcoh]

/-- **WP6.**  `k` algebraically closed, `X` integral of finite type over `k` with `dim X = 2`, `L`
very ample, `x` a regular closed point.  If `h⁰(L) ≠ 3` then there is a nonzero section of `L`
with germ in `𝔪ₓ² Lₓ`.
Proof idea: the evaluation `Γ(L) → Lₓ/𝔪ₓ²Lₓ` is surjective
(`Stacks.ImmersionEvaluationSurjective.surjective_evalQuotient_of_isClosed`), and the target has
`k`-dimension `1 + dim 𝔪ₓ/𝔪ₓ² = 1 + dim 𝒪ₓ = 3` (regular local ring of dimension `coheight x = 2`
with residue field `k`).  If the kernel vanished, `Γ(L) ≅ Lₓ/𝔪ₓ²Lₓ` would be 3-dimensional. -/
theorem exists_ne_zero_mem_jetTwo [IsAlgClosed k] [IsIntegral X] [LocallyOfFiniteType f]
    (hdim : topologicalKrullDim X = 2) (h : IsVeryAmpleModule f L) {x : X}
    (hx : IsClosed ({x} : Set X)) (hr : KLOS.IsRegPt x)
    (hne : Module.finrank k (⊤ : KLOS.Bertini.LinSys f L) ≠ 3) :
    ∃ r ∈ jetSub f L x 2, r ≠ 0 := by
  by_contra hcon
  push Not at hcon
  open Stacks.ImmersionEvaluationSurjective in
  have h3 := finrank_evalQuotient_eq_three (f := f) (L := L) hdim hx hr
  obtain ⟨N, s, hs, hci⟩ := h
  let b : Module.Basis (Fin (N + 1)) k (Fin (N + 1) → k) := Pi.basisFun k _
  have himm : IsImmersion (toProjectiveSpaceOfModule b s hs f) := by
    haveI := hci
    unfold toProjectiveSpaceOfModule
    infer_instance
  have hsurj := Stacks.ImmersionEvaluationSurjective.surjective_evalQuotient_of_isClosed
    s hs f b hx
  let Φ : Stacks.Bertini.globalSections k f L →ₗ[k]
      Stacks.ImmersionEvaluationSurjective.evalQuotient f L x :=
    { toFun := fun v => Stacks.ImmersionEvaluationSurjective.evalQuotientMk f x
        ((L.presheaf.Γgerm x).hom (v : Γ(L, ⊤)))
      map_add' := fun a b => by
        have : (L.presheaf.Γgerm x).hom ((a + b : Stacks.Bertini.globalSections k f L) :
            Γ(L, ⊤)) = (L.presheaf.Γgerm x).hom (a : Γ(L, ⊤)) +
              (L.presheaf.Γgerm x).hom (b : Γ(L, ⊤)) := map_add _ _ _
        rw [this]; rfl
      map_smul' := fun c v => by
        have : (L.presheaf.Γgerm x).hom ((c • v : Stacks.Bertini.globalSections k f L) :
            Γ(L, ⊤)) = Stacks.ImmersionEvaluationSurjective.baseGerm f x c •
              (L.presheaf.Γgerm x).hom (v : Γ(L, ⊤)) :=
          Stacks.ModuleStalk.Γgerm_smul L x _ _
        rw [this]; rfl }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have : v ∈ jetSub f L x 2 := by
      show (L.presheaf.Γgerm x).hom (v : Γ(L, ⊤)) ∈ maxPowSmul L x 2
      exact (Submodule.Quotient.mk_eq_zero _).1 hv
    exact hcon v this
  have hsj : Function.Surjective Φ := by
    intro q
    obtain ⟨c, hc⟩ := hsurj q
    let sg : Fin (N + 1) → Stacks.Bertini.globalSections k f L := fun j => s j
    refine ⟨∑ j, c j • sg j, ?_⟩
    rw [← hc]
    have hj : ∀ j, Φ (c j • sg j) = Submodule.Quotient.mk
        (p := Stacks.ImmersionEvaluationSurjective.maximalSqSmul L x)
        (Stacks.ImmersionEvaluationSurjective.baseGerm f x (c j) •
          (L.presheaf.Γgerm x).hom (s j)) := fun j => by
      rw [map_smul]; rfl
    rw [map_sum, Finset.sum_congr rfl (fun j _ => hj j)]
    exact (map_sum (Submodule.mkQ (Stacks.ImmersionEvaluationSurjective.maximalSqSmul L x)) _
      _).symm
  have := (LinearEquiv.ofBijective Φ ⟨hinj, hsj⟩).finrank_eq
  rw [h3] at this
  exact hne (by rw [finrank_top]; exact this)

end KLOS.Ji.Tan

end
