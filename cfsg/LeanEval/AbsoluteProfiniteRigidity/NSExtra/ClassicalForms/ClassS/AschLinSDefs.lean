module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.AschbacherLinearDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.ClassCount
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.AschLinCommon

/-!
# Class `𝒮` for `PSL_n(q)`: definitions and literature nodes

Maximal subgroups of `SL_n(K)` lying in none of the (inclusive) geometric predicates are, by
Aschbacher's theorem, "almost simple modulo scalars": they are the normalisers of
quasi-simple, absolutely irreducible subgroups `T`.  This file contains the definitions
(`IsQuasisimpleSL`, `AbsIrrSL`, `sY`, the conjugation action on subgroups of `SL_n(K)`) and
the four **literature nodes** from which `psl_classCount_residual_le`
(`AschLinResidual.lean`) is derived:

* `aschbacher_residual_exists_quasisimple` (Aschbacher 1984, Main Theorem);
* `sY_isoReps_le` (2a): few isomorphism types of such `T` (Landazuri–Seitz–Zalesskii, Lübeck,
  Liebeck–Martin–Shalev 2005 §2);
* `sY_glClasses_fiber_le` (2b): few `GL_n`-classes in each isomorphism type;
* `slClasses_le_mul_glClasses` (2c): `GL_n(K)`-classes split into at most `n` `SL_n(K)`-classes
  (elementary, `ncard_slOrbits_le` in `AschLinCommon.lean`).

All exponents are generous: `n²` (2a), `n³ (log₂ q + 1)` (2b), `n` (2c), total `n⁶ (log₂ q + 1)`.
-/

@[expose] public section

namespace RandomGeneration.AschLinS

open Matrix
open scoped Pointwise

variable {K : Type*} [Field K] {n : ℕ}

/-- `T ≤ SL_n(K)` is quasisimple: perfect, with `T / Z(T)` simple. -/
def IsQuasisimpleSL (T : Subgroup (SpecialLinearGroup (Fin n) K)) : Prop :=
  ⁅T, T⁆ = T ∧ IsSimpleGroup (↥T ⧸ Subgroup.center ↥T)

/-- `T ≤ SL_n(K)` acts absolutely irreducibly on `K^n`.  For a finite field, by Burnside's
theorem (and `Matrix`-algebra density), absolute irreducibility of `T` is equivalent to the
`K`-span of the matrices of `T` being all of `M_n(K)`. -/
def AbsIrrSL (T : Subgroup (SpecialLinearGroup (Fin n) K)) : Prop :=
  Submodule.span K (((↑) : SpecialLinearGroup (Fin n) K → Matrix (Fin n) (Fin n) K) ''
    (T : Set (SpecialLinearGroup (Fin n) K))) = ⊤

variable (K n) in
/-- The set of quasisimple, absolutely irreducible subgroups `T` of `SL_n(K)` that occur as
socles of residual maximal subgroups: `T ≤ M̂ ≤ N(T)` for the preimage `M̂` of a maximal subgroup of
`PSL_n(K)` lying in none of the geometric classes. (Restricting to these is essential: all
quasisimple absolutely irreducible subgroups would include e.g. `SL_n(K₀)` for every subfield
`K₀`, and the counts `sY_isoReps_le`, `sY_glClasses_fiber_le` would fail.) -/
def sY : Set (Subgroup (SpecialLinearGroup (Fin n) K)) :=
  {T | IsQuasisimpleSL T ∧ AbsIrrSL T ∧
    ∃ M : Subgroup (ProjectiveSpecialLinearGroup (Fin n) K), IsCoatom M ∧
      ¬ AschbacherGeometricSL (pslPreimage M) ∧ T ≤ pslPreimage M ∧
      pslPreimage M ≤ Subgroup.normalizer (T : Set (SpecialLinearGroup (Fin n) K))}

variable (K n) in
/-- Type synonym: subgroups of `SL_n(K)`, with `SL_n(K)` acting by conjugation. -/
def SubSL : Type _ := Subgroup (SpecialLinearGroup (Fin n) K)

noncomputable instance : MulAction (SpecialLinearGroup (Fin n) K) (SubSL K n) :=
  MulAction.compHom (Subgroup (SpecialLinearGroup (Fin n) K))
    (ConjAct.toConjAct : SpecialLinearGroup (Fin n) K ≃* ConjAct (SpecialLinearGroup (Fin n) K)).toMonoidHom

theorem smul_def (g : SpecialLinearGroup (Fin n) K) (T : SubSL K n) :
    (g • T : SubSL K n) = (T : Subgroup (SpecialLinearGroup (Fin n) K)).map
      (MulAut.conj g).toMonoidHom := by
  let T' : Subgroup (SpecialLinearGroup (Fin n) K) := T
  show ConjAct.toConjAct g • T' = T'.map (MulAut.conj g).toMonoidHom
  ext x
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  simp [Subgroup.mem_map, ConjAct.smul_def]

/-- The `SL_n(K)`-conjugacy class of a subgroup of `SL_n(K)`. -/
noncomputable def slClass (T : Subgroup (SpecialLinearGroup (Fin n) K)) :
    Quotient (MulAction.orbitRel (SpecialLinearGroup (Fin n) K) (SubSL K n)) :=
  Quotient.mk _ (T : SubSL K n)

/-- The `GL_n(K)`-conjugacy class (in `GL_n(K)`) of a subgroup of `SL_n(K)`. -/
noncomputable def glClass (T : Subgroup (SpecialLinearGroup (Fin n) K)) :
    Quotient (MulAction.orbitRel (ConjAct (GL (Fin n) K)) (Subgroup (GL (Fin n) K))) :=
  Quotient.mk _ (T.map (Matrix.SpecialLinearGroup.toGL))

-- Node K-A-𝒮1 (Aschbacher, residual part) is `AschLinSAsch.aschbacher_residual_exists_quasisimple'`
-- (AschLinSAsch.lean), decomposed into S1–S6.

/-- Subgroups of `GL_n(K)`, with `GL_n(K)` acting by conjugation (type synonym, to let `GL_n(K)`
itself act). -/
abbrev SubGL (K : Type*) [Field K] (n : ℕ) : Type _ := Subgroup (GL (Fin n) K)

noncomputable instance : MulAction (GL (Fin n) K) (SubGL K n) :=
  MulAction.compHom (Subgroup (GL (Fin n) K))
    (ConjAct.toConjAct : GL (Fin n) K ≃* ConjAct (GL (Fin n) K)).toMonoidHom

theorem subGL_smul_def (g : GL (Fin n) K) (H : SubGL K n) :
    (g • H : SubGL K n) = ConjAct.toConjAct g • (H : Subgroup (GL (Fin n) K)) := rfl

theorem toGL_map_smul (s : SpecialLinearGroup (Fin n) K) (T : SubSL K n) :
    ((Matrix.SpecialLinearGroup.toGL s) • (((T : Subgroup (SpecialLinearGroup (Fin n) K)).map
      (Matrix.SpecialLinearGroup.toGL)  : Subgroup (GL (Fin n) K)) : SubGL K n) : SubGL K n) =
    (((s • T : SubSL K n) : Subgroup (SpecialLinearGroup (Fin n) K)).map
      (Matrix.SpecialLinearGroup.toGL) : Subgroup (GL (Fin n) K)) := by
  rw [subGL_smul_def, smul_def]
  ext x
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  simp only [Subgroup.mem_map, ConjAct.smul_def]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨s * y * s⁻¹, ⟨y, hy, by simp⟩, by simp⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, by simp⟩

theorem glClass_eq_iff (T T' : Subgroup (SpecialLinearGroup (Fin n) K)) :
    glClass T = glClass T' ↔ ∃ g : GL (Fin n) K,
      g • (T'.map Matrix.SpecialLinearGroup.toGL : SubGL K n) =
        (T.map Matrix.SpecialLinearGroup.toGL : SubGL K n) := by
  unfold glClass
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨ConjAct.ofConjAct g, hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨ConjAct.toConjAct g, hg⟩

/-- The `GL_n(K)`-class is constant on `SL_n(K)`-orbits. -/
noncomputable def slToGl :
    Quotient (MulAction.orbitRel (SpecialLinearGroup (Fin n) K) (SubSL K n)) →
      Quotient (MulAction.orbitRel (ConjAct (GL (Fin n) K)) (Subgroup (GL (Fin n) K))) :=
  Quotient.lift (fun T : SubSL K n => glClass (T : Subgroup (SpecialLinearGroup (Fin n) K)))
    (by
      intro a b h
      have h : MulAction.orbitRel (SpecialLinearGroup (Fin n) K) (SubSL K n) a b := h
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h
      obtain ⟨s, hs⟩ := h
      show glClass (a : Subgroup (SpecialLinearGroup (Fin n) K)) =
        glClass (b : Subgroup (SpecialLinearGroup (Fin n) K))
      refine (glClass_eq_iff (K := K) (n := n) (show Subgroup _ from a)
        (show Subgroup _ from b)).2 ⟨Matrix.SpecialLinearGroup.toGL s, ?_⟩
      exact (toGL_map_smul s b).trans (by rw [hs]))

/-- The map from `SL`-classes to `R`-classes of subgroups of `GL`, `R = range toGL`. -/
noncomputable def slToR :
    Quotient (MulAction.orbitRel (SpecialLinearGroup (Fin n) K) (SubSL K n)) →
      Quotient (MulAction.orbitRel
        (Matrix.SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) K →* GL (Fin n) K).range
        (SubGL K n)) :=
  Quotient.lift (fun T : SubSL K n =>
    Quotient.mk _ ((T : Subgroup (SpecialLinearGroup (Fin n) K)).map
      Matrix.SpecialLinearGroup.toGL : SubGL K n))
    (by
      intro a b h
      have h : MulAction.orbitRel (SpecialLinearGroup (Fin n) K) (SubSL K n) a b := h
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h
      obtain ⟨s, hs⟩ := h
      apply Quotient.sound
      show MulAction.orbitRel _ (SubGL K n) _ _
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      refine ⟨⟨Matrix.SpecialLinearGroup.toGL s, s, rfl⟩, ?_⟩
      exact (toGL_map_smul s b).trans (by rw [hs]))

theorem slToR_injective :
    Function.Injective (slToR (K := K) (n := n)) := by
  intro a b h
  induction a using Quotient.inductionOn with | _ a => ?_
  induction b using Quotient.inductionOn with | _ b => ?_
  apply Quotient.sound
  have h' : MulAction.orbitRel _ (SubGL K n) _ _ := Quotient.exact h
  show MulAction.orbitRel (SpecialLinearGroup (Fin n) K) (SubSL K n) a b
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h' ⊢
  obtain ⟨⟨_, s, rfl⟩, hs⟩ := h'
  refine ⟨s, ?_⟩
  have hs' : (Matrix.SpecialLinearGroup.toGL s •
      (Subgroup.map Matrix.SpecialLinearGroup.toGL (b : Subgroup (SpecialLinearGroup (Fin n) K)) :
        SubGL K n) : SubGL K n) =
      Subgroup.map Matrix.SpecialLinearGroup.toGL (a : Subgroup (SpecialLinearGroup (Fin n) K)) :=
    hs
  have hs'' := (toGL_map_smul s b).symm.trans hs'
  have hinj : Function.Injective
      (Matrix.SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) K →* GL (Fin n) K) := by
    intro x y hxy
    ext i j
    have := congrArg (fun g : GL (Fin n) K => (g : Matrix (Fin n) (Fin n) K) i j) hxy
    simpa using this
  have := Subgroup.map_injective hinj hs''
  exact this

theorem slToGl_mk (T : Subgroup (SpecialLinearGroup (Fin n) K)) :
    slToGl (slClass T) = glClass T := rfl

/-- **Node K-A-𝒮2c (elementary; `ncard_slOrbits_le`).** Each `GL_n(K)`-class of subgroups of
`SL_n(K)` is a union of at most `n` `SL_n(K)`-classes (`GL_n = SL_n · {diag(a,1,…,1)}`, and
`diag(c,…,c)` acts trivially on subgroups). -/
theorem slClasses_le_mul_glClasses (K : Type) [Field K] [Fintype K] (n : ℕ) (hn : 1 ≤ n)
    (Y : Set (Subgroup (SpecialLinearGroup (Fin n) K))) :
    (slClass '' Y).ncard ≤ n * (glClass '' Y).ncard := by
  classical
  haveI : Finite (SpecialLinearGroup (Fin n) K) := inferInstance
  haveI : Finite (Subgroup (SpecialLinearGroup (Fin n) K)) := inferInstance
  have hfin : (slClass '' Y).Finite := Set.toFinite _
  have hfin2 : (glClass '' Y).Finite := Set.toFinite _
  -- fibre bound
  have fiber : ∀ c, ((slClass '' Y) ∩ slToGl ⁻¹' {c}).ncard ≤ n := by
    intro c
    by_cases he : ((slClass '' Y) ∩ slToGl ⁻¹' {c}).Nonempty
    · obtain ⟨a0, ha0, ha0c⟩ := he
      obtain ⟨T0, -, rfl⟩ := ha0
      set x0 : SubGL K n := (T0.map Matrix.SpecialLinearGroup.toGL : SubGL K n)
      have hsc : ∀ c : Kˣ, (Matrix.GeneralLinearGroup.scalar (Fin n) c) • x0 = x0 := by
        intro c
        rw [subGL_smul_def]
        have hc : ∀ g : GL (Fin n) K, Matrix.GeneralLinearGroup.scalar (Fin n) c * g =
            g * Matrix.GeneralLinearGroup.scalar (Fin n) c := by
          intro g
          apply Units.ext
          ext i j
          simp [Matrix.GeneralLinearGroup.scalar, Matrix.diagonal_mul, Matrix.mul_diagonal,
            mul_comm]
        ext x
        rw [Subgroup.mem_smul_pointwise_iff_exists]
        simp only [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have : Matrix.GeneralLinearGroup.scalar (Fin n) c * y *
              (Matrix.GeneralLinearGroup.scalar (Fin n) c)⁻¹ = y := by
            rw [hc]; group
          rw [this]; exact hy
        · intro hx
          refine ⟨x, hx, ?_⟩
          rw [hc]; group
      have h1 := RandomGeneration.ncard_slOrbits_le (K := K) hn x0 hsc
      calc ((slClass '' Y) ∩ slToGl ⁻¹' {c}).ncard
          = (slToR '' ((slClass '' Y) ∩ slToGl ⁻¹' {c})).ncard :=
            (Set.ncard_image_of_injective _ slToR_injective).symm
        _ ≤ _ := ?_
        _ ≤ n := h1
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro _ ⟨q, ⟨⟨T, -, rfl⟩, hq⟩, rfl⟩
      refine ⟨_, ?_, rfl⟩
      have hq' : glClass T = glClass T0 := by
        have : slToGl (slClass T) = c := hq
        rw [slToGl_mk] at this
        rw [this]; exact ha0c.symm
      rw [glClass_eq_iff] at hq'
      obtain ⟨g, hg⟩ := hq'
      exact ⟨g, hg⟩
    · rw [Set.not_nonempty_iff_eq_empty] at he
      rw [he]; simp
  set s := hfin.toFinset
  set t := hfin2.toFinset
  have hmaps : ∀ a ∈ s, slToGl a ∈ t := by
    intro a ha
    obtain ⟨T, hT, rfl⟩ := Set.Finite.mem_toFinset _ |>.1 ha
    exact (Set.Finite.mem_toFinset _).2 ⟨T, hT, rfl⟩
  have key := Finset.card_le_mul_card_image_of_maps_to hmaps n (by
    intro c _
    have := fiber c
    rw [← Set.ncard_coe_finset]
    refine le_trans (le_of_eq ?_) this
    congr 1
    ext a
    simp [s])
  rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset] at *
  simp only [s, t, Set.Finite.coe_toFinset] at key
  exact key

end RandomGeneration.AschLinS
