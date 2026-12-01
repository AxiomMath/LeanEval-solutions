module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxShrink
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceRestrict

set_option maxSynthPendingDepth 3

/-!
# `exists_chow_trace'` (assembly)

See `TraceMaxShrink.lean` for the plan.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A : Type u} [CommRing A]
  [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
  (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]

/-- The maximal constant pair over `U_f`, as a `CPair` (chosen). -/
def chowPair (f : A) (hf : f ≠ 0) :
    letI := Jloc.grp f J; CPair (Over.mk (specStruct k (Localization.Away f))) (Jloc f J) := by
  classical
  letI := Jloc.grp f J
  haveI := isDomain_away (R := A) hf
  haveI := isAbelianScheme_Jloc f J
  have h := exists_chow_trace (k := k) (Over.mk (specStruct k (Localization.Away f))) (Jloc f J)
  letI := h.choose_spec.choose
  exact ⟨h.choose, h.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.isConstantPair⟩

theorem chowPair_max (f : A) (hf : f ≠ 0) :
    letI := Jloc.grp f J
    ∀ q : CPair (Over.mk (specStruct k (Localization.Away f))) (Jloc f J),
      q.Le (chowPair J f hf) := by
  classical
  letI := Jloc.grp f J
  haveI := isDomain_away (R := A) hf
  haveI := isAbelianScheme_Jloc f J
  intro q
  have h := exists_chow_trace (k := k) (Over.mk (specStruct k (Localization.Away f))) (Jloc f J)
  letI := h.choose_spec.choose
  obtain ⟨n, h', hn, hh, e⟩ :=
    h.choose_spec.choose_spec.choose_spec.factors q.B q.τ q.isConst
  exact ⟨n, h', hn, hh, e⟩

/-- the dimension of the Chow trace over `U_f`. -/
def chowDim (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] [Algebra k A]
    [Algebra.FiniteType k A] (f : A) (hf : f ≠ 0) : ℕ :=
  letI := Jloc.grp f J
  Stacks.Groupoids.abelianVarietyDimension (chowPair (k := k) J f hf).B

theorem exists_max_chowDim :
    ∃ (f₀ : A) (hf₀ : f₀ ≠ 0), ∀ (f : A) (hf : f ≠ 0), chowDim J k f hf ≤ chowDim J k f₀ hf₀ := by
  classical
  obtain ⟨N, hN⟩ := dim_bound_uniform (k := k) J
  let S : Set ℕ := {n | ∃ (f : A) (hf : f ≠ 0), chowDim J k f hf = n}
  have hne : S.Nonempty := ⟨_, 1, one_ne_zero, rfl⟩
  have hbdd : BddAbove S := ⟨N, by
    rintro n ⟨f, hf, rfl⟩
    exact hN f hf _⟩
  obtain ⟨f₀, hf₀, h₀⟩ := Nat.sSup_mem hne hbdd
  exact ⟨f₀, hf₀, fun f hf => h₀ ▸ le_csSup hbdd ⟨f, hf, rfl⟩⟩

theorem chowDim_le_dim (f f' : A) (hf : f ≠ 0) (hf' : f' ≠ 0)
    (h : chowDim J k f' hf' ≤ chowDim J k f hf) :
    letI := Jloc.grp f' J
    letI := Jloc.grp f J
    Stacks.Groupoids.abelianVarietyDimension (chowPair (k := k) J f' hf').B ≤
      Stacks.Groupoids.abelianVarietyDimension (chowPair (k := k) J f hf).B := h

/-- Maximality transfers to a pair of the same dimension. -/
theorem le_of_maximal {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {R : Type u} [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    {𝒥 : Over (Spec (CommRingCat.of R))} [GrpObj 𝒥] [IsAbelianScheme 𝒥]
    (m r : CPair (Over.mk (specStruct k R)) 𝒥)
    (hm : ∀ q : CPair (Over.mk (specStruct k R)) 𝒥, q.Le m) (hr : r.Le m)
    (hd : Stacks.Groupoids.abelianVarietyDimension m.B ≤
      Stacks.Groupoids.abelianVarietyDimension r.B) :
    ∀ q : CPair (Over.mk (specStruct k R)) 𝒥, q.Le r :=
  fun q => (hm q).trans (CPair.Le.symm_of_dim_le hr hd)

/-- **D5a'.** Existence of the Chow trace after shrinking the base: there are `f₀ ≠ 0` and a
constant pair `(B, τ)` over the basic open `U_{f₀}` that is maximal (in the sense of
`IsMaxConstantPair'`, applied to the ring `A_{f₀}` and the abelian scheme `𝒥|_{U_{f₀}}`) among
constant pairs over all basic opens of `U_{f₀}`.  (No extension of homomorphisms over the normal
base is needed: choose `f₀` maximising the dimension of the Chow trace over `U_f`.) -/
theorem exists_chow_trace' :
    ∃ (f₀ : A) (_ : f₀ ≠ 0) (B : Over (Spec (CommRingCat.of k))) (_ : GrpObj B)
      (τ : (baseChangeFun k (Localization.Away f₀)).obj B ⟶ Jloc f₀ J),
      IsMaxConstantPair' (Jloc f₀ J) B τ := by
  classical
  obtain ⟨f₀, hf₀, hmax⟩ := exists_max_chowDim (k := k) J
  letI := Jloc.grp f₀ J
  haveI := isDomain_away (R := A) hf₀
  haveI := isAbelianScheme_Jloc f₀ J
  let p0 := chowPair (k := k) J f₀ hf₀
  refine ⟨f₀, hf₀, p0.B, p0.grp, p0.τ, p0.isConst, ?_⟩
  intro g hg B' _ τ' hc
  obtain ⟨g'', hg'', ε, ρ₁₃, D₃₂, D₁₃, hcomp, hproj⟩ := away_away (k := k) f₀ hf₀ g hg J
  haveI := isDomain_away (R := Localization.Away f₀) hg
  haveI := isDomain_away (R := A) (mul_ne_zero hf₀ hg'')
  letI := Jloc.grp g (Jloc f₀ J)
  letI := Jloc.grp (f₀ * g'') J
  haveI := isAbelianScheme_Jloc g (Jloc f₀ J)
  haveI := isAbelianScheme_Jloc (f₀ * g'') J
  have hinj12 : Function.Injective
      (IsScalarTower.toAlgHom k (Localization.Away f₀) (Localization.Away g)) :=
    injective_algebraMap_away hg
  have hinj13 : Function.Injective ρ₁₃ := by
    have : Function.Injective (ε.toAlgHom.comp ρ₁₃) := by rw [hcomp]; exact hinj12
    exact Function.Injective.of_comp this
  let p' : CPair (Over.mk (specStruct k (Localization.Away g))) (Jloc g (Jloc f₀ J)) :=
    ⟨B', τ', hc⟩
  let res13 := resPair ρ₁₃ hinj13 D₁₃ p0
  let m3 := chowPair (k := k) J (f₀ * g'') (mul_ne_zero hf₀ hg'')
  have h1 : res13.Le m3 := chowPair_max J (f₀ * g'') _ res13
  have hd2 := chowDim_le_dim (k := k) J f₀ (f₀ * g'') hf₀ (mul_ne_zero hf₀ hg'')
    (hmax (f₀ * g'') (mul_ne_zero hf₀ hg''))
  have hall := le_of_maximal m3 res13 (chowPair_max J (f₀ * g'') _) h1 hd2
  obtain ⟨p3, h3a, h3b⟩ := resPair_iso_surj ε D₃₂ p'
  have h3 : p3.Le res13 := hall p3
  have h4 := resPair_le ε.toAlgHom ε.injective D₃₂ h3
  have h5 := (resPair_comp ρ₁₃ hinj13 ε.toAlgHom ε.injective
    (IsScalarTower.toAlgHom k (Localization.Away f₀) (Localization.Away g)) hinj12 hcomp
    D₁₃ D₃₂ (locBaseData g (Jloc f₀ J)) hproj p0).2
  obtain ⟨n, h, hn, hh, e⟩ := (h3b.trans h4).trans h5
  refine ⟨n, h, hn, hh, ?_⟩
  have hfst := resPair_τ_fst (IsScalarTower.toAlgHom k (Localization.Away f₀) (Localization.Away g))
    hinj12 (locBaseData g (Jloc f₀ J)) p0
  have e' := congrArg (fun t => t.left ≫ pullback.fst (Jloc f₀ J).hom (locMap g)) e
  simp only [Over.comp_left, Category.assoc] at e'
  have hfst2 : (resPair (IsScalarTower.toAlgHom k (Localization.Away f₀) (Localization.Away g))
        hinj12 (locBaseData g (Jloc f₀ J)) p0).τ.left ≫
      pullback.fst (Jloc f₀ J).hom (locMap g) = qMap g p0.B ≫ p0.τ.left := by
    erw [Category.id_comp] at hfst
    exact hfst
  erw [Category.assoc, hfst2] at e'
  exact e'

end KLOS.Descent

end

