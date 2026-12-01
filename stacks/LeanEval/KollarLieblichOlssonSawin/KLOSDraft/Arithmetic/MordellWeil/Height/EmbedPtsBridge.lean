module

public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.Basic
public import StacksFrontier.AlgebraicGeometry.Curves.PencilDegree
public import StacksFrontier.AlgebraicGeometry.Morphisms.DescentLocusValuationRing
public import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.DegreeTwoGeneration

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.ProjectiveSpaceModuli Stacks.Ample

namespace KLOS.MordellWeil.Height

universe u

variable (L : Type u) [Field L]

/-- The spectrum `Spec L` of the field `L`, as a scheme. -/
abbrev SpecL : Scheme.{u} := Spec (CommRingCat.of L)

/-- The identification `L ≃ Γ(Spec L, ⊤)`. -/
def ιG : L ≃+* Γ(SpecL L, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of L)).commRingCatIsoToRingEquiv.symm

/-- The section of the structure sheaf of `Spec L` given by `a : L`. -/
def uSec (a : L) : Γ(unitModule (SpecL L), ⊤) := ιG L a


/-- The unit section `1` of the structure sheaf of `Spec L`. -/
def uOne : Γ(unitModule (SpecL L), ⊤) := (1 : Γ(SpecL L, ⊤))

theorem uSec_eq_smul_one (a : L) :
    uSec L a = (ιG L a : Γ(SpecL L, ⊤)) • uOne L := by
  show (ιG L a : Γ(SpecL L, ⊤)) = (ιG L a : Γ(SpecL L, ⊤)) * (1 : Γ(SpecL L, ⊤))
  exact (mul_one _).symm

theorem app_uSec {M : (SpecL L).Modules} (f : unitModule (SpecL L) ⟶ M) (a : L) :
    Scheme.Modules.Hom.app f ⊤ (uSec L a) = ιG L a • Scheme.Modules.Hom.app f ⊤ (uOne L) := by
  rw [uSec_eq_smul_one, Scheme.Modules.Hom.app_smul]

example (M : (SpecL L).Modules) (f : unitModule (SpecL L) ⟶ M) :
   (SheafOfModules.unitHomEquiv M f).val (Opposite.op ⊤) = Scheme.Modules.Hom.app f ⊤ (uOne L) := rfl


theorem isUnit_ιG {a : L} (ha : a ≠ 0) : IsUnit (ιG L a : Γ(SpecL L, ⊤)) :=
  (Ne.isUnit ha).map (ιG L)

theorem generates_uSec {n : ℕ} (c : Fin (n + 1) → L) (hc : c ≠ 0) :
    Stacks.ProjectiveFromSections.GeneratesStalks (fun i => uSec L (c i)) := by
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun x => ⟨i, ?_⟩
  exact AlgebraicGeometry.ValuativeTriviality.mem_nonvanishingLocus_unitModule_of_isUnit _
    (isUnit_ιG L hi) x

/-- The tuple `(𝒪, c)` on `Spec L`. -/
def unitTuple {n : ℕ} (c : Fin (n + 1) → L) (hc : c ≠ 0) : GeneratingTuple (SpecL L) n where
  bundle := unitModule (SpecL L)
  isInvertible := inferInstance
  coord := fun i => uSec L (c i)
  generates := generates_uSec L c hc

/-- A section of an invertible module on `Spec L` that does not vanish at the (unique) point gives
a trivialisation `𝒪 ≅ N` sending `1` to the section. -/
theorem exists_unit_iso {N : (SpecL L).Modules} [IsInvertibleModule (SpecL L) N] (s : Γ(N, ⊤))
    (x0 : SpecL L) (hx : x0 ∈ nonvanishingLocus N s) :
    ∃ e : unitModule (SpecL L) ≅ N, Scheme.Modules.Hom.app e.hom ⊤ (uOne L) = s := by
  set σ := (Stacks.NonvanishingSpelling.sectionsEquiv (SpecL L) N).symm s with hσ
  have hs : Stacks.SheafOfModules.nonvanishingLocus (X := (SpecL L).toRingedSpace) N σ
      = Set.univ := by
    rw [hσ, Stacks.NonvanishingSpelling.stalkNonvanishingLocus_symm_eq]
    exact Set.eq_univ_of_forall fun x => by rw [Subsingleton.elim x x0]; exact hx
  have hiso := isIso_unitHomEquiv_symm_of_nonvanishingLocus_eq_univ N σ hs
  refine ⟨@asIso _ _ _ _ (N.unitHomEquiv.symm σ) hiso, ?_⟩
  have h2 := congrArg (Stacks.NonvanishingSpelling.sectionsEquiv (SpecL L) N)
    (Equiv.apply_symm_apply N.unitHomEquiv σ)
  exact h2.trans (Equiv.apply_symm_apply _ _)

/-- Every invertible module on `Spec L` with a generating family of sections is trivial, by an
isomorphism sending one of the sections to `1`. -/
theorem exists_iso_unit {n : ℕ} (t : GeneratingTuple (SpecL L) n) :
    ∃ (φ : t.bundle ≅ unitModule (SpecL L)) (i : Fin (n + 1)),
      Scheme.Modules.Hom.app φ.hom ⊤ (t.coord i) = uOne L := by
  have x0 : SpecL L := Classical.arbitrary _
  obtain ⟨i, hi⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks
    t.coord t.generates x0
  obtain ⟨e, he⟩ := exists_unit_iso L (t.coord i) x0 hi
  refine ⟨e.symm, i, ?_⟩
  rw [← he]
  exact AlgebraicGeometry.SectionsEqualizer.moduleIso_hom_inv_app e.symm _

/-- Multiplication by a nonzero scalar is an automorphism of `𝒪` on `Spec L`. -/
theorem exists_unit_iso_smul {a : L} (ha : a ≠ 0) :
    ∃ e : unitModule (SpecL L) ≅ unitModule (SpecL L),
      Scheme.Modules.Hom.app e.hom ⊤ (uOne L) = uSec L a :=
  exists_unit_iso L (uSec L a) (Classical.arbitrary _)
    (AlgebraicGeometry.ValuativeTriviality.mem_nonvanishingLocus_unitModule_of_isUnit _
      (isUnit_ιG L ha) _)

variable {L}

/-- The coordinates of the sections of a tuple on `Spec L` in a trivialisation. -/
def coordVec {n : ℕ} {t : GeneratingTuple (SpecL L) n} (φ : t.bundle ≅ unitModule (SpecL L)) :
    Fin (n + 1) → L :=
  fun i => (ιG L).symm (Scheme.Modules.Hom.app φ.hom ⊤ (t.coord i) : Γ(SpecL L, ⊤))

theorem app_coord_eq {n : ℕ} {t : GeneratingTuple (SpecL L) n} (φ : t.bundle ≅ unitModule (SpecL L))
    (i : Fin (n + 1)) : Scheme.Modules.Hom.app φ.hom ⊤ (t.coord i) = uSec L (coordVec φ i) := by
  exact ((ιG L).apply_symm_apply
    (Scheme.Modules.Hom.app φ.hom ⊤ (t.coord i) : Γ(SpecL L, ⊤))).symm

theorem coordVec_ne_zero {n : ℕ} {t : GeneratingTuple (SpecL L) n}
    (φ : t.bundle ≅ unitModule (SpecL L)) : coordVec φ ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks
    t.coord t.generates (Classical.arbitrary (SpecL L))
  have h0 : t.coord i = 0 := by
    have h1 : Scheme.Modules.Hom.app φ.hom ⊤ (t.coord i) = 0 := by
      rw [app_coord_eq, h]
      show ιG L 0 = 0
      exact map_zero _
    have h2 := AlgebraicGeometry.SectionsEqualizer.moduleIso_hom_inv_app φ.symm (t.coord i)
    have h3 : Scheme.Modules.Hom.app φ.inv ⊤ (Scheme.Modules.Hom.app φ.hom ⊤ (t.coord i))
        = t.coord i := h2
    rw [← h3, h1]
    exact map_zero _
  have hi' : Classical.arbitrary (SpecL L) ∈ nonvanishingLocus t.bundle (t.coord i) := hi
  rw [h0, nonvanishingLocus_zero] at hi'
  exact hi'

theorem isomorphic_unitTuple {n : ℕ} {t : GeneratingTuple (SpecL L) n}
    (φ : t.bundle ≅ unitModule (SpecL L)) :
    Isomorphic t (unitTuple L (coordVec φ) (coordVec_ne_zero φ)) :=
  ⟨φ, app_coord_eq φ⟩

theorem exists_smul_of_isomorphic_unitTuple {n : ℕ} {c c' : Fin (n + 1) → L} {hc : c ≠ 0}
    {hc' : c' ≠ 0} (h : Isomorphic (unitTuple L c hc) (unitTuple L c' hc')) :
    ∃ a : L, a ≠ 0 ∧ c' = a • c := by
  obtain ⟨β, hβ⟩ := h
  let β' : unitModule (SpecL L) ≅ unitModule (SpecL L) := β
  have hβ' : ∀ i, Scheme.Modules.Hom.app β'.hom ⊤ (uSec L (c i)) = uSec L (c' i) := hβ
  set u : Γ(SpecL L, ⊤) := (Scheme.Modules.Hom.app β'.hom ⊤ (uOne L) : Γ(SpecL L, ⊤)) with hu
  have hkey : ∀ i, c' i = c i * (ιG L).symm u := by
    intro i
    have h2 := hβ' i
    rw [app_uSec L β'.hom (c i)] at h2
    apply (ιG L).injective
    have h3 : (ιG L (c i) : Γ(SpecL L, ⊤)) * u = ιG L (c' i) := h2
    rw [map_mul, RingEquiv.apply_symm_apply, h3]
  refine ⟨(ιG L).symm u, ?_, ?_⟩
  · intro h0
    apply hc'
    funext i
    rw [hkey i, h0]
    simp
  · funext i
    rw [hkey i]
    simp [mul_comm]

theorem isomorphic_unitTuple_smul {n : ℕ} {c : Fin (n + 1) → L} (hc : c ≠ 0) {a : L} (ha : a ≠ 0)
    (hc' : a • c ≠ 0) : Isomorphic (unitTuple L c hc) (unitTuple L (a • c) hc') := by
  obtain ⟨e, he⟩ := exists_unit_iso_smul L ha
  refine ⟨e, fun i => ?_⟩
  show Scheme.Modules.Hom.app e.hom ⊤ (uSec L (c i)) = uSec L (a * c i)
  rw [app_uSec L e.hom (c i), he]
  show (ιG L (c i) : Γ(SpecL L, ⊤)) * ιG L a = ιG L (a * c i)
  rw [map_mul, mul_comm]

/-! ### The morphism attached to a tuple, and the classifying bijection -/

section Tuples

open Stacks.ProjectiveFromSections Limits

variable {X : Scheme.{u}} {n : ℕ}

theorem isPinned_toProjectiveSpaceAtUniverse (t : GeneratingTuple X n) :
    IsPinned t (toProjectiveSpaceAtUniverse t.coord t.generates) :=
  fun i => ι_toProjectiveSpaceAtUniverse t.coord t.generates i

theorem pointsOfHom_toProjectiveSpaceAtUniverse (t : GeneratingTuple X n) :
    pointsOfHom (toProjectiveSpaceAtUniverse t.coord t.generates) = ⟦t⟧ :=
  Quotient.sound (isomorphic_tautological_of_isPinned (isPinned_toProjectiveSpaceAtUniverse t))

theorem toProjectiveSpaceAtUniverse_congr {t t' : GeneratingTuple X n} (h : Isomorphic t t') :
    toProjectiveSpaceAtUniverse t.coord t.generates =
      toProjectiveSpaceAtUniverse t'.coord t'.generates :=
  pointsOfHom_injective (by
    rw [pointsOfHom_toProjectiveSpaceAtUniverse, pointsOfHom_toProjectiveSpaceAtUniverse]
    exact Quotient.sound h)

theorem isomorphic_of_toProjectiveSpaceAtUniverse_eq {t t' : GeneratingTuple X n}
    (h : toProjectiveSpaceAtUniverse t.coord t.generates =
      toProjectiveSpaceAtUniverse t'.coord t'.generates) : Isomorphic t t' := by
  have := congrArg pointsOfHom h
  rw [pointsOfHom_toProjectiveSpaceAtUniverse, pointsOfHom_toProjectiveSpaceAtUniverse] at this
  exact Quotient.exact this

/-- Two morphisms into `ℙⁿ_S` agree if they agree over `S` and on the integral model. -/
theorem hom_ext_projectiveSpaceOver {Y S : Scheme.{u}} {a b : Y ⟶ projectiveSpaceOver n S}
    (h1 : a ≫ pullback.fst (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} n)) =
      b ≫ pullback.fst (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} n)))
    (h2 : a ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      b ≫ projectiveSpaceOver.toIntegralAtUniverse n S) : a = b :=
  pullback.hom_ext h1 h2

/-- `x : Spec L ⟶ ℙⁿ_L` is a section of the structure morphism (an `L`-rational point). -/
def IsRationalPt {n : ℕ} (x : SpecL L ⟶ projectiveSpaceOver n (SpecL L)) : Prop :=
  x ≫ pullback.fst (terminal.from (SpecL L)) (terminal.from (projectiveSpaceAtUniverse.{u} n)) =
    𝟙 _

/-- The `L`-rational point of `ℙⁿ_L` with coordinates `c ≠ 0`. -/
def ptOfCoords {n : ℕ} (c : Fin (n + 1) → L) (hc : c ≠ 0) :
    SpecL L ⟶ projectiveSpaceOver n (SpecL L) :=
  toProjectiveSpaceOver (L := unitModule (SpecL L)) (fun i => uSec L (c i))
    (generates_uSec L c hc) (𝟙 (SpecL L))

theorem isRationalPt_ptOfCoords {n : ℕ} (c : Fin (n + 1) → L) (hc : c ≠ 0) :
    IsRationalPt (ptOfCoords c hc) :=
  toProjectiveSpaceOver_fst _ _ _

theorem ptOfCoords_snd {n : ℕ} (c : Fin (n + 1) → L) (hc : c ≠ 0) :
    ptOfCoords c hc ≫ projectiveSpaceOver.toIntegralAtUniverse n (SpecL L) =
      toProjectiveSpaceAtUniverse (unitTuple L c hc).coord (unitTuple L c hc).generates :=
  toProjectiveSpaceOver_snd _ _ _

theorem ptOfCoords_congr {n : ℕ} {c c' : Fin (n + 1) → L} {hc : c ≠ 0} {hc' : c' ≠ 0}
    (h : Isomorphic (unitTuple L c hc) (unitTuple L c' hc')) :
    ptOfCoords c hc = ptOfCoords c' hc' :=
  hom_ext_projectiveSpaceOver
    ((isRationalPt_ptOfCoords c hc).trans (isRationalPt_ptOfCoords c' hc').symm)
    (by rw [ptOfCoords_snd, ptOfCoords_snd]; exact toProjectiveSpaceAtUniverse_congr h)

theorem exists_smul_of_ptOfCoords_eq {n : ℕ} {c c' : Fin (n + 1) → L} {hc : c ≠ 0} {hc' : c' ≠ 0}
    (h : ptOfCoords c hc = ptOfCoords c' hc') : ∃ a : L, a ≠ 0 ∧ c' = a • c := by
  have h2 := congrArg (· ≫ projectiveSpaceOver.toIntegralAtUniverse n (SpecL L)) h
  simp only [ptOfCoords_snd] at h2
  exact exists_smul_of_isomorphic_unitTuple (isomorphic_of_toProjectiveSpaceAtUniverse_eq h2)

theorem ptOfCoords_smul {n : ℕ} {c : Fin (n + 1) → L} (hc : c ≠ 0) {a : L} (ha : a ≠ 0)
    (hc' : a • c ≠ 0) : ptOfCoords (a • c) hc' = ptOfCoords c hc :=
  (ptOfCoords_congr (isomorphic_unitTuple_smul hc ha hc')).symm

/-- Every `L`-rational point of `ℙⁿ_L` is of the form `ptOfCoords c`. -/
theorem exists_ptOfCoords_eq {n : ℕ} {x : SpecL L ⟶ projectiveSpaceOver n (SpecL L)}
    (hx : IsRationalPt x) : ∃ (c : Fin (n + 1) → L) (hc : c ≠ 0), ptOfCoords c hc = x := by
  set g := x ≫ projectiveSpaceOver.toIntegralAtUniverse n (SpecL L) with hg
  obtain ⟨φ, -⟩ := exists_iso_unit L (tautological g)
  refine ⟨coordVec φ, coordVec_ne_zero φ, hom_ext_projectiveSpaceOver
    ((isRationalPt_ptOfCoords _ _).trans hx.symm) ?_⟩
  rw [ptOfCoords_snd]
  have h1 := toProjectiveSpaceAtUniverse_congr (isomorphic_unitTuple φ)
  have h2 : toProjectiveSpaceAtUniverse (tautological g).coord (tautological g).generates = g :=
    pointsOfHom_injective (by rw [pointsOfHom_toProjectiveSpaceAtUniverse]; rfl)
  exact h1.symm.trans h2

/-! #### (c1) Rational points of `ℙⁿ_L` and `Projectivization L (Fin (n+1) → L)` -/

theorem ptOfCoords_eq_of_mk_eq {n : ℕ} {c c' : Fin (n + 1) → L} {hc : c ≠ 0} {hc' : c' ≠ 0}
    (h : Projectivization.mk L c hc = Projectivization.mk L c' hc') :
    ptOfCoords c hc = ptOfCoords c' hc' := by
  rw [Projectivization.mk_eq_mk_iff] at h
  obtain ⟨a, ha⟩ := h
  subst ha
  exact ptOfCoords_smul hc' a.ne_zero _

theorem mk_eq_mk_of_ptOfCoords_eq {n : ℕ} {c c' : Fin (n + 1) → L} {hc : c ≠ 0} {hc' : c' ≠ 0}
    (h : ptOfCoords c hc = ptOfCoords c' hc') :
    Projectivization.mk L c hc = Projectivization.mk L c' hc' := by
  obtain ⟨a, ha, hac⟩ := exists_smul_of_ptOfCoords_eq h
  rw [Projectivization.mk_eq_mk_iff]
  subst hac
  refine ⟨(Units.mk0 a ha)⁻¹, ?_⟩
  funext i
  simp [Units.smul_def, ha]

/-- The rational point of `ℙⁿ_L` attached to a projective point. -/
def ptOfProj {n : ℕ} (p : Projectivization L (Fin (n + 1) → L)) :
    {x : SpecL L ⟶ projectiveSpaceOver n (SpecL L) // IsRationalPt x} :=
  ⟨ptOfCoords p.rep p.rep_nonzero, isRationalPt_ptOfCoords _ _⟩

theorem ptOfProj_mk {n : ℕ} (c : Fin (n + 1) → L) (hc : c ≠ 0) :
    (ptOfProj (Projectivization.mk L c hc)).1 = ptOfCoords c hc :=
  ptOfCoords_eq_of_mk_eq (Projectivization.mk_rep _)

theorem ptOfProj_bijective (n : ℕ) :
    Function.Bijective (ptOfProj (L := L) (n := n)) := by
  constructor
  · intro p q h
    have h1 : ptOfCoords p.rep p.rep_nonzero = ptOfCoords q.rep q.rep_nonzero :=
      congrArg Subtype.val h
    have := mk_eq_mk_of_ptOfCoords_eq h1
    rwa [Projectivization.mk_rep, Projectivization.mk_rep] at this
  · rintro ⟨x, hx⟩
    obtain ⟨c, hc, hcx⟩ := exists_ptOfCoords_eq hx
    exact ⟨Projectivization.mk L c hc, Subtype.ext ((ptOfProj_mk c hc).trans hcx)⟩

/-- **(c1)** `L`-rational points of `ℙⁿ_L` (sections of the structure morphism) are in bijection
with `Projectivization L (Fin (n+1) → L)`. -/
def rationalPtEquiv (L : Type u) [Field L] (n : ℕ) :
    Projectivization L (Fin (n + 1) → L) ≃
      {x : SpecL L ⟶ projectiveSpaceOver n (SpecL L) // IsRationalPt x} :=
  Equiv.ofBijective _ (ptOfProj_bijective n)

/-! #### (c2) Values of sections at a rational point -/

/-- Every pulled-back tuple at a rational point `Spec L ⟶ X` is trivial. -/
theorem exists_pullback_iso_unit (t : GeneratingTuple X n) (x : SpecL L ⟶ X) :
    ∃ φ : (pullbackTuple x t).bundle ≅ unitModule (SpecL L), True :=
  (exists_iso_unit L (pullbackTuple x t)).elim fun φ _ => ⟨φ, trivial⟩

/-- **(c2)** Let `(M, s)` be an invertible module with generating sections on `X/L`, `x` an
`L`-rational point of `X`, and `φ : x^*M ≅ 𝒪` a trivialisation.  Then the rational point
`x ≫ φ_{(M,s)}` of `ℙⁿ_L` has the coordinates `(φ(x^* s_i))_i` (identified with elements of `L`
through `Γ(Spec L, 𝒪) = L`). -/
theorem comp_toProjectiveSpaceOver (t : GeneratingTuple X n) (f : X ⟶ SpecL L)
    (x : SpecL L ⟶ X) (hx : x ≫ f = 𝟙 _)
    (φ : (pullbackTuple x t).bundle ≅ unitModule (SpecL L)) :
    x ≫ toProjectiveSpaceOver t.coord t.generates f = ptOfCoords (coordVec φ) (coordVec_ne_zero φ) := by
  refine hom_ext_projectiveSpaceOver ?_ ?_
  · rw [Category.assoc, toProjectiveSpaceOver_fst, hx]
    exact (isRationalPt_ptOfCoords _ _).symm
  · rw [Category.assoc, toProjectiveSpaceOver_snd, ptOfCoords_snd]
    refine pointsOfHom_injective ?_
    rw [pointsOfHom_comp, pointsOfHom_toProjectiveSpaceAtUniverse,
      pointsOfHom_toProjectiveSpaceAtUniverse, pullbackPoints_mk]
    exact Quotient.sound (isomorphic_unitTuple φ)

/-- **(c2), projective form.**  The projective point of the rational point `x ≫ φ_{(M,s)}` is
`[φ(x^* s_i)]_i`. -/
theorem rationalPtEquiv_symm_comp_toProjectiveSpaceOver (t : GeneratingTuple X n)
    (f : X ⟶ SpecL L) (x : SpecL L ⟶ X) (hx : x ≫ f = 𝟙 _)
    (φ : (pullbackTuple x t).bundle ≅ unitModule (SpecL L)) :
    ∃ hrat : IsRationalPt (x ≫ toProjectiveSpaceOver t.coord t.generates f),
      (rationalPtEquiv L n).symm ⟨_, hrat⟩ =
        Projectivization.mk L (coordVec φ) (coordVec_ne_zero φ) := by
  have h := comp_toProjectiveSpaceOver t f x hx φ
  have hrat : IsRationalPt (x ≫ toProjectiveSpaceOver t.coord t.generates f) := by
    rw [h]; exact isRationalPt_ptOfCoords _ _
  refine ⟨hrat, ?_⟩
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext (h.trans (ptOfProj_mk _ _).symm)

/-- Two trivialisations give proportional coordinate vectors. -/
theorem exists_smul_coordVec {t : GeneratingTuple (SpecL L) n}
    (φ φ' : t.bundle ≅ unitModule (SpecL L)) :
    ∃ a : L, a ≠ 0 ∧ coordVec φ' = a • coordVec φ :=
  exists_smul_of_isomorphic_unitTuple
    (isomorphic_trans (isomorphic_symm (isomorphic_unitTuple φ)) (isomorphic_unitTuple φ'))

/-- The morphism attached to a tuple only depends on the tuple up to isomorphism. -/
theorem toProjectiveSpaceOver_congr {S : Scheme.{u}} {t t' : GeneratingTuple X n}
    (h : Isomorphic t t') (f : X ⟶ S) :
    toProjectiveSpaceOver t.coord t.generates f = toProjectiveSpaceOver t'.coord t'.generates f :=
  hom_ext_projectiveSpaceOver (by rw [toProjectiveSpaceOver_fst, toProjectiveSpaceOver_fst])
    (by rw [toProjectiveSpaceOver_snd, toProjectiveSpaceOver_snd]
        exact toProjectiveSpaceAtUniverse_congr h)

/-- The morphism attached to a tuple is compatible with pullback. -/
theorem comp_toProjectiveSpaceOver_pullbackTuple {Y S : Scheme.{u}} (ψ : Y ⟶ X)
    (t : GeneratingTuple X n) (g : X ⟶ S) :
    ψ ≫ toProjectiveSpaceOver t.coord t.generates g =
      toProjectiveSpaceOver (pullbackTuple ψ t).coord (pullbackTuple ψ t).generates (ψ ≫ g) := by
  refine hom_ext_projectiveSpaceOver ?_ ?_
  · rw [Category.assoc, toProjectiveSpaceOver_fst, toProjectiveSpaceOver_fst]
  · rw [Category.assoc, toProjectiveSpaceOver_snd, toProjectiveSpaceOver_snd]
    refine pointsOfHom_injective ?_
    rw [pointsOfHom_comp, pointsOfHom_toProjectiveSpaceAtUniverse,
      pointsOfHom_toProjectiveSpaceAtUniverse, pullbackPoints_mk]

/-- **(c2) in terms of `(M, s)`.**  For `M` invertible on `X/L` with generating sections `s`, an
`L`-point `x` of `X` and a trivialisation `φ : x^*M ≅ 𝒪_{Spec L}`: the rational point
`x ≫ toProjectiveSpaceOver s hs f` of `ℙⁿ_L` is the point with coordinates
`(φ (pullbackGlobalSections x M (s i)))_i ∈ Γ(Spec L, 𝒪) ≅ L`. -/
theorem comp_toProjectiveSpaceOver_sections (M : X.Modules) [IsInvertibleModule X M]
    (s : Fin (n + 1) → Γ(M, ⊤)) (hs : Stacks.ProjectiveFromSections.GeneratesStalks s)
    (f : X ⟶ SpecL L) (x : SpecL L ⟶ X) (hx : x ≫ f = 𝟙 _)
    (φ : (Scheme.Modules.pullback x).obj M ≅ unitModule (SpecL L)) :
    ∃ hc : (fun i => (ιG L).symm
        (Scheme.Modules.Hom.app φ.hom ⊤ (pullbackGlobalSections x M (s i)) : Γ(SpecL L, ⊤))) ≠ 0,
      x ≫ toProjectiveSpaceOver s hs f = ptOfCoords _ hc :=
  ⟨coordVec_ne_zero (t := pullbackTuple x ⟨M, inferInstance, s, hs⟩) φ,
    comp_toProjectiveSpaceOver (⟨M, inferInstance, s, hs⟩ : GeneratingTuple X n) f x hx φ⟩

end Tuples

end KLOS.MordellWeil.Height
end
