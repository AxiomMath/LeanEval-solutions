module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.Defs

/-!
# Absolutely irreducible subgroups, case A: structure of the centre

Node 3 (A1/R1) of `BLUEPRINT-AbsIrr.md` (§1), split from `CaseA.lean`.

* `caseA_center_le_scalars`, `caseA_scalars_inf_le_center`: for `H ≤ GL ι F` with scalar commutant
  (Schur's lemma for absolutely irreducible `H`), `Z(H) = H ∩ Z(GL ι F)`, i.e. the centre of `H` is
  exactly the scalar matrices lying in `H`.
* `caseA_structure`: if moreover the image of `H` modulo scalars is nontrivial elementary abelian,
  then `Z(H)` is cyclic of order at most `q`, and `H / Z(H)` is elementary abelian
  (`CentralElemAb H`).

Literature: Schur's lemma; Isaacs, *Character Theory of Finite Groups*, Ch. 2; the case `C6` of
Aschbacher (1984) / Kleidman-Liebeck §4.6 (extraspecial-type normalisers).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

/-- Under the scalar-commutant hypothesis, `Z(H)` consists of scalar matrices. -/
theorem caseA_center_le_scalars (H : Subgroup (GL ι F)) (hS : IsScalarCommutant H) :
    ((Subgroup.center H).map H.subtype) ≤ CFSG.Open.StatedScalars ι F := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨c, hc⟩ := hS (z : GL ι F) (fun h hh => by
    have := Subgroup.mem_center_iff.1 hz ⟨h, hh⟩
    have := congrArg (fun x : H => ((x : GL ι F) : Matrix ι ι F)) this
    simpa using this.symm)
  have hmem : (z : GL ι F) ∈ Subgroup.center (GL ι F) := by
    rw [Subgroup.mem_center_iff]
    intro g
    apply Units.ext
    simp only [Units.val_mul]
    rw [hc]
    simp
  rw [CFSG.Open.StatedScalars, ← Matrix.GeneralLinearGroup.center_eq_range_scalar]
  exact hmem

/-- Conversely, a scalar matrix lying in `H` is central in `H`. -/
theorem caseA_scalars_inf_le_center (H : Subgroup (GL ι F)) (z : H)
    (hz : (z : GL ι F) ∈ CFSG.Open.StatedScalars ι F) : z ∈ Subgroup.center H := by
  rw [Subgroup.mem_center_iff]
  intro g
  have : (z : GL ι F) ∈ Subgroup.center (GL ι F) := by
    rw [CFSG.Open.StatedScalars, ← Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
    exact hz
  apply Subtype.ext
  exact Subgroup.mem_center_iff.1 this g

/-- **Node 3 (A1, R1).**  If `H` is absolutely irreducible and its image modulo scalars is a
nontrivial elementary abelian `r`-group, then `Z(H) = H ∩ Z` is cyclic of order dividing `q-1`
and `H / Z(H)` is elementary abelian. -/
theorem caseA_structure [Fintype F] (H : Subgroup (GL ι F)) (hI : IsIrred H)
    (hS : IsScalarCommutant H) (hA : ModScalarsElemAb H) :
    IsCyclic (Subgroup.center H) ∧ Nat.card (Subgroup.center H) ≤ Fintype.card F ∧
      CentralElemAb H := by
  have hle := caseA_center_le_scalars H hS
  let sc : Fˣ →* GL ι F := Matrix.GeneralLinearGroup.scalar ι
  let A : Subgroup Fˣ := H.comap sc
  let g : A →* Subgroup.center H :=
    { toFun := fun u => ⟨⟨sc u, u.2⟩,
        caseA_scalars_inf_le_center H ⟨sc u, u.2⟩ ⟨u, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨u, hu⟩ := hle ⟨z.1, z.2, rfl⟩
    refine ⟨⟨u, by show sc u ∈ H; simp only [sc]; rw [hu]; exact z.1.2⟩, ?_⟩
    exact Subtype.ext (Subtype.ext hu)
  refine ⟨isCyclic_of_surjective g hg, ?_, ?_⟩
  · calc Nat.card (Subgroup.center H) ≤ Nat.card A := Nat.card_le_card_of_surjective g hg
      _ ≤ Nat.card Fˣ := Nat.card_le_card_of_injective (fun x => x.1) Subtype.val_injective
      _ ≤ Nat.card F := Nat.card_le_card_of_injective Units.val Units.val_injective
      _ = Fintype.card F := Nat.card_eq_fintype_card
  · let gm : H →* CFSG.Open.StatedProj (⊤ : Subgroup (GL ι F)) :=
      (QuotientGroup.mk' ((CFSG.Open.StatedScalars ι F).subgroupOf ⊤)).comp
        (Subgroup.inclusion le_top)
    have hker : ∀ a : H, gm a = 1 ↔ a ∈ Subgroup.center H := by
      intro a
      constructor
      · intro h
        have : (Subgroup.inclusion le_top a : GL ι F) ∈ CFSG.Open.StatedScalars ι F := by
          have h' := (QuotientGroup.eq_one_iff _).1 h
          exact h'
        exact caseA_scalars_inf_le_center H a this
      · intro h
        have := caseA_center_le_scalars H hS ⟨a, h, rfl⟩
        exact (QuotientGroup.eq_one_iff _).2 this
    have hmem : ∀ a : H, gm a ∈ modScalars H := fun a => ⟨Subgroup.inclusion le_top a, a.2, rfl⟩
    let L : H ⧸ Subgroup.center H →* CFSG.Open.StatedProj (⊤ : Subgroup (GL ι F)) :=
      QuotientGroup.lift _ gm (fun a ha => (hker a).2 ha)
    have hL : Function.Injective L := by
      rw [injective_iff_map_eq_one]
      intro x hx
      induction x using QuotientGroup.induction_on with
      | H a => exact (QuotientGroup.eq_one_iff a).2 ((hker a).1 hx)
    obtain ⟨_, hcomm, r, hr, hexp⟩ := hA
    refine ⟨⟨⟨fun x y => ?_⟩⟩, r, hr, fun x => ?_⟩
    · apply hL
      induction x using QuotientGroup.induction_on with
      | H a =>
        induction y using QuotientGroup.induction_on with
        | H b =>
          simp only [← QuotientGroup.mk_mul, L, QuotientGroup.lift_mk, map_mul]
          have := hcomm.is_comm.comm (⟨gm a, hmem a⟩ : modScalars H) ⟨gm b, hmem b⟩
          exact congrArg Subtype.val this
    · apply hL
      induction x using QuotientGroup.induction_on with
      | H a =>
        rw [map_pow, map_one]
        simp only [L, QuotientGroup.lift_mk]
        exact hexp _ (hmem a)

end NikolovSegal.MS.Forms.AbsIrr
