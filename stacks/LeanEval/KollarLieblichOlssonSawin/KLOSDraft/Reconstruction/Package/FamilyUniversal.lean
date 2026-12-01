module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.FamilyBaseChange

set_option maxSynthPendingDepth 3

/-!
# The universal family `Z(Σ aᵢ bᵢ) ⊂ X ×_κ T` is flat over `T`

`X → Spec κ` geometrically integral, `M` invertible on `X`, `bᵢ ∈ Γ(X, M)` `κ`-independent,
`h : T → Spec κ` and coefficients `aᵢ ∈ Γ(T, 𝒪_T)` not all vanishing at any point of `T`.
Then the zero scheme of `Σ q^♯ aᵢ • p^* bᵢ` on `Y = X ×_κ T` is flat over `T`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Family

variable {X : Scheme.{u}} {κ : Type u} [Field κ]

variable {g : X ⟶ Spec (.of κ)} {M : X.Modules}
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]

/-- Base change of independent sections along a field extension stays independent
(linear independence over `K` of `w^* bᵢ`). -/
theorem secOf_ne_zero_of_isPullback [IsIntegral X] {n : ℕ} {b : Fin n → Γ(M, ⊤)}
    (hb : IndepSections g M b) {K : Type u} [Field K] (j : Spec (.of K) ⟶ Spec (.of κ))
    {W : Scheme.{u}} (w : W ⟶ X) (r : W ⟶ Spec (.of K)) (hw : IsPullback w r g j)
    (y : Fin n → K) (hy : y ≠ 0) :
    secOf M w b (fun i => r.appTop ((Scheme.ΓSpecIso (.of K)).inv (y i))) ≠ 0 :=
  secOf_ne_zero_of_isPullback' hb j w r hw y hy

/-- A base change of a geometrically integral morphism to a field is integral. -/
theorem isIntegral_of_isPullback (hr : GeometricallyReduced g) (hi : GeometricallyIrreducible g)
    {K : Type u} [Field K] (j : Spec (.of K) ⟶ Spec (.of κ))
    {W : Scheme.{u}} (w : W ⟶ X) (r : W ⟶ Spec (.of K)) (hw : IsPullback w r g j) :
    IsIntegral W := by
  have h1 : IsReduced W := hr.geometrically_isReduced j w r hw
  have h2 : IrreducibleSpace W := hi.geometrically_irreducibleSpace j w r hw
  exact isIntegral_of_irreducibleSpace_of_isReduced W

theorem isPullback_fiber {T : Scheme.{u}} (h : T ⟶ Spec (.of κ)) (t : T) :
    IsPullback ((pullback.snd g h).fiberι t ≫ pullback.fst g h)
      (pullback.snd (pullback.snd g h) (T.fromSpecResidueField t)) g
      (T.fromSpecResidueField t ≫ h) :=
  IsPullback.paste_horiz (IsPullback.of_hasPullback (pullback.snd g h) (T.fromSpecResidueField t))
    (IsPullback.of_hasPullback g h)

/-- The universal section does not vanish on any fibre. -/
theorem pullbackGlobalSections_fiber_ne_zero [IsIntegral X] {n : ℕ} {b : Fin n → Γ(M, ⊤)}
    (hb : IndepSections g M b) {T : Scheme.{u}} (h : T ⟶ Spec (.of κ)) (a : Fin n → Γ(T, ⊤))
    (ha : ∀ t : T, ∃ i, (T.fromSpecResidueField t).appTop (a i) ≠ 0) (t : T) :
    pullbackGlobalSections ((pullback.snd g h).fiberι t)
      ((Scheme.Modules.pullback (pullback.fst g h)).obj M)
      (secOf M (pullback.fst g h) b (fun i => (pullback.snd g h).appTop (a i))) ≠ 0 := by
  intro hzero
  obtain ⟨i0, hi0⟩ := ha t
  set q := pullback.snd g h with hqdef
  set f := q.fiberι t with hf
  set r := pullback.snd q (T.fromSpecResidueField t) with hr'
  let y : Fin n → T.residueField t := fun i =>
    (Scheme.ΓSpecIso (.of (T.residueField t))).hom ((T.fromSpecResidueField t).appTop (a i))
  have hy : y ≠ 0 := fun h0 => hi0 (by
    have := congrFun h0 i0
    have h2 : (Scheme.ΓSpecIso (.of (T.residueField t))).hom ((T.fromSpecResidueField t).appTop (a i0)) = 0 := this
    exact (RingEquiv.map_eq_zero_iff
      (Scheme.ΓSpecIso (.of (T.residueField t))).commRingCatIsoToRingEquiv).1 h2)
  have hc : ∀ i, f.appTop (q.appTop (a i)) =
      r.appTop ((Scheme.ΓSpecIso (.of (T.residueField t))).inv (y i)) := by
    intro i
    have hcond : f ≫ q = r ≫ T.fromSpecResidueField t := pullback.condition
    have e1 : f.appTop (q.appTop (a i)) = (f ≫ q).appTop (a i) := rfl
    rw [e1, hcond]
    show r.appTop ((T.fromSpecResidueField t).appTop (a i)) = _
    simp only [y]
    congr 1
    simp
  have key := pullbackComp_pullbackGlobalSections_secOf M (pullback.fst g h) f b
    (fun i => q.appTop (a i))
  rw [hzero, map_zero] at key
  simp only [hc] at key
  exact secOf_ne_zero_of_isPullback hb _ _ _ (isPullback_fiber h t) y hy key.symm

theorem flat_zeroScheme_univ [IsIntegral X] [LocallyOfFiniteType g]
    (hr : GeometricallyReduced g) (hi : GeometricallyIrreducible g) {n : ℕ} {b : Fin n → Γ(M, ⊤)}
    (hb : IndepSections g M b) {T : Scheme.{u}} (h : T ⟶ Spec (.of κ)) (a : Fin n → Γ(T, ⊤))
    (ha : ∀ t : T, ∃ i, (T.fromSpecResidueField t).appTop (a i) ≠ 0) :
    Flat ((zeroScheme (pullback g h) ((Scheme.Modules.pullback (pullback.fst g h)).obj M)
        (secOf M (pullback.fst g h) b (fun i => (pullback.snd g h).appTop (a i)))).subschemeι ≫
      pullback.snd g h) := by
  haveI : LocallyOfFinitePresentation g := inferInstance
  haveI : ∀ t : T, IsIntegral ((pullback.snd g h).fiber t) := fun t =>
    isIntegral_of_isPullback hr hi _ _ _ (isPullback_fiber h t)
  exact (Stacks.AbelMap.isRelativeEffectiveCartierDivisor_zeroScheme
    ((Scheme.Modules.pullback (pullback.fst g h)).obj M) (pullback.snd g h)
    (secOf M (pullback.fst g h) b (fun i => (pullback.snd g h).appTop (a i)))
    (pullbackGlobalSections_fiber_ne_zero hb h a ha)).2

end KLOS.Family

end
