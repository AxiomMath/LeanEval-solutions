module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianDef
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.P1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.FunctionField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.KerGenericFibre

set_option maxSynthPendingDepth 3

/-!
# Néron's specialization theorem: the nodes (book 8.4.5)

Proof architecture (see `blueprint/B-neron.md`). Throughout `Setting k U T j π` holds.

* `Setting.irreducibleSpace` (N0): `U` is irreducible, so has a generic point and a function field.
* `ker_genericFibre` (N1): a class of `Pic T` that is trivial on the generic fibre `T_η` comes
  from `Pic U`; `Pic U` is torsion since `U ≠ ℙ¹` (N1a); hence the kernel of
  `Pic T → Pic T_η` is torsion.
* `genericFibre_setting` (N2a): the generic fibre is a smooth projective geometrically connected
  curve over the function field `K(U) = k(t)`, which is finitely generated of characteristic 0
  (N2c).
* `pic_fg_of_curve` (N2b): now `KLOS.MordellWeil.pic_fg_of_curve` (`Arithmetic/MordellWeil/Main.lean`).
* N3 (`hilbert_specialization`) was deleted; see `Neron/Main.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.SheafOfModules

universe u

namespace KLOS.Neron

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- (N0) The base `U` is irreducible (a nonempty open subscheme of `ℙ¹_k`). -/
theorem Setting.irreducibleSpace (h : Setting k U T j π) : IrreducibleSpace U :=
  haveI := h.isOpenImmersion
  haveI := h.nonempty
  haveI : IsIntegral U := isIntegral_of_openImmersion (j := j)
  inferInstance

/-- (N0') The base `U` is integral. -/
theorem Setting.isIntegral (h : Setting k U T j π) : IsIntegral U :=
  haveI := h.isOpenImmersion
  haveI := h.nonempty
  isIntegral_of_openImmersion (j := j)

/-- The generic fibre `T_η` where `η` is the generic point of `U`. -/
def genericFibre (h : Setting k U T j π) : Scheme.{u} :=
  haveI := h.isIntegral
  pullback π (U.fromSpecStalk (genericPoint U))

/-- The inclusion of the generic fibre `T_η ⟶ T` where `η` is the generic point of `U`. -/
def genericFibreι (h : Setting k U T j π) : genericFibre h ⟶ T :=
  pullback.fst _ _

/-- (N1) The kernel of `Pic T ⟶ Pic T_η` is torsion: a class trivial on the generic fibre is
`π^*M` for `M ∈ Pic U` (vertical divisors on the regular scheme `T` are pulled back from `U`
because the fibres are irreducible), and `Pic U` is torsion since `U ≠ ℙ¹`. -/
theorem ker_genericFibre (h : Setting k U T j π) (x : T.picardGroup)
    (hx : pullbackPicardHom (genericFibreι h) x = 0) : IsOfFinAddOrder x := by
  haveI := h.isIntegral_T
  haveI := h.isIntegral_U
  haveI := h.isLocallyNoetherian_T
  haveI := h.isLocallyNoetherian_U
  haveI := h.compactSpace_T
  haveI : IsNoetherian T := ⟨⟩
  obtain ⟨M, hM, y, hy⟩ := h.exists_pullback_of_ker x hx
  haveI := h.isOpenImmersion
  haveI := h.nonempty
  have hy' := isOfFinAddOrder_picardGroup_of_openImmersion j h.notSurjective y
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hy' ⊢
  obtain ⟨N, hN, hNy⟩ := hy'
  refine ⟨N * M, Nat.mul_pos hN hM, ?_⟩
  rw [mul_smul, ← hy, ← map_nsmul, hNy, map_zero]

/-- The structure morphism of the generic fibre to `Spec K(U)`. -/
def genericFibreπ (h : Setting k U T j π) :
    genericFibre h ⟶ Spec (.of (@Scheme.functionField U h.irreducibleSpace)) :=
  pullback.snd _ _

/-- (N2a) The generic fibre is a smooth projective curve with geometrically connected fibres
over the function field of `U` (stability under base change; connectedness of geometric fibres
by pasting of pullbacks). -/
theorem genericFibre_setting (h : Setting k U T j π) :
    SmoothOfRelativeDimension 1 (genericFibreπ h) ∧ IsProjectiveMorphism (genericFibreπ h) ∧
      GeomConnectedFibres (genericFibreπ h) := by
  haveI := h.irreducibleSpace
  haveI := h.isIntegral
  refine ⟨?_, ?_, ?_⟩
  · haveI := h.smooth
    exact (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback π _) h.smooth
  · exact h.projective.baseChange _
  · intro L _ y
    haveI : ConnectedSpace ((pullback π (y ≫ U.fromSpecStalk (genericPoint U)) : Scheme.{u}) : Type u) :=
      h.connected L _
    let e := Scheme.homeoOfIso (pullbackLeftPullbackSndIso π (U.fromSpecStalk (genericPoint U)) y)
    exact (Homeomorph.surjective e.symm).connectedSpace e.symm.continuous

/-- (N2c) The function field `K(U) ≅ k(t)` of `U` has characteristic `0`. -/
theorem charZero_functionField [CharZero k] (h : Setting k U T j π) :
    CharZero (@Scheme.functionField U h.irreducibleSpace) := by
  haveI := h.isOpenImmersion
  haveI := h.isIntegral
  exact charZero_functionField_openImmersion (j := j) h.irreducibleSpace

/-- (N2c) The function field `K(U) ≅ k(t)` of `U` is finitely generated over `ℚ` when `k` is. -/
theorem functionField_essFiniteType [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (h : Setting k U T j π) :
    letI := h.isIntegral
    haveI := charZero_functionField h
    Algebra.EssFiniteType ℚ (@Scheme.functionField U h.irreducibleSpace) := by
  haveI := h.isOpenImmersion
  letI := h.isIntegral
  exact essFiniteType_functionField_openImmersion hk (j := j) h.irreducibleSpace

-- (N2b) `pic_fg_of_curve` lives in `KLOSDraft/Arithmetic/MordellWeil/Main.lean`
-- (`KLOS.MordellWeil.pic_fg_of_curve`).  The original N3 `hilbert_specialization` (Hilbertian +
-- `HasFiniteRank (Pic T)`) was not provable by the Kummer/Hilbert route and has been deleted; the
-- theorem used is `Spec.neron_specialization_hilbert` (`Neron/Main.lean`).

end KLOS.Neron

end
