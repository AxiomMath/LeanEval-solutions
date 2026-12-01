module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.Defs

/-!
# Case-3 subgroups: basic facts

`BLUEPRINT-MSForms.md` §2 (scheme case 3) and §3 (orbit count O3).

Transport of characteristic simplicity along injective maps (`stMap`, the embedding
`StatedProj Ŝ →* StatedProj ⊤`), the description `modScalars_liftS` of lifts modulo scalars, and
the properties of members of `abs3 Ŝ` (`mem_abs3`): absolutely irreducible, characteristically
simple modulo scalars.  Used by `AbsIrrDeep.lean` and `Abs3ViaPSL.lean`.

**References.** Aschbacher (1984), classes C5–C8 and S; Kleidman–Liebeck §1.2 (characteristically simple groups); Nikolov–Segal, Ann. Math. 165 (2007), §§ on the class bound.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

section Abs3

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

/-- Pushing a `SimpleProdIn` forward along an injective homomorphism. -/
theorem simpleProdIn_map {G H : Type*} [Group G] [Group H] {φ : G →* H}
    (hφ : Function.Injective φ) {M N : Subgroup G} {m : ℕ} {T : Fin m → Subgroup G}
    (h : ONS.SimpleProdIn M N m T) :
    ONS.SimpleProdIn (M.map φ) (N.map φ) m (fun i => (T i).map φ) where
  le i := Subgroup.map_mono (h.le i)
  simple i := by
    haveI := h.simple i
    exact (Subgroup.equivMapOfInjective (T i) φ hφ).symm.isSimpleGroup
  nonab i hcm := by
    apply h.nonab i
    refine ⟨⟨fun a b => ?_⟩⟩
    have := hcm.is_comm.comm ⟨φ a, a, a.2, rfl⟩ ⟨φ b, b, b.2, rfl⟩
    exact Subtype.ext (hφ (by simpa [map_mul] using congrArg Subtype.val this))
  comm i j hij a ha b hb := by
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    rw [← map_mul, ← map_mul, h.comm i j hij a' ha' b' hb']
  sup := by rw [← Subgroup.map_iSup, h.sup]
  card := by
    simp only [Subgroup.card_map_of_injective hφ]
    exact h.card
  conj x hx i := by
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨j, hj⟩ := h.conj y hy i
    refine ⟨j, ?_⟩
    rw [← hj, Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext x; simp

/-- Characteristic simplicity transports along injective homomorphisms. -/
theorem isCharSimpleSub_map {G H : Type*} [Group G] [Group H] {φ : G →* H}
    (hφ : Function.Injective φ) {L : Subgroup G} (h : IsCharSimpleSub L) :
    IsCharSimpleSub (L.map φ) := by
  obtain ⟨h0, h1 | ⟨m, T, hm, hT⟩⟩ := h
  · refine ⟨fun e => h0 ?_, Or.inl ⟨?_, ?_⟩⟩
    · exact Subgroup.map_injective hφ (e.trans (Subgroup.map_bot _).symm)
    · obtain ⟨⟨hc⟩, r, hr, hx⟩ := h1
      refine ⟨⟨fun a b => ?_⟩⟩
      obtain ⟨a', ha', ha⟩ := a.2
      obtain ⟨b', hb', hb⟩ := b.2
      apply Subtype.ext
      show (a : H) * b = b * a
      rw [← ha, ← hb, ← map_mul, ← map_mul]
      exact congrArg φ (congrArg Subtype.val (hc.comm ⟨a', ha'⟩ ⟨b', hb'⟩))
    · obtain ⟨-, r, hr, hx⟩ := h1
      exact ⟨r, hr, by
        rintro _ ⟨y, hy, rfl⟩
        rw [← map_pow, hx y hy, map_one]⟩
  · refine ⟨fun e => h0 ?_, Or.inr ⟨m, fun i => (T i).map φ, hm, simpleProdIn_map hφ hT⟩⟩
    exact Subgroup.map_injective hφ (e.trans (Subgroup.map_bot _).symm)

/-- Absolutely irreducible: semisimple with scalar commutant implies irreducible. -/
theorem isIrred_of_semisimple_scalarComm {H : Subgroup (GL ι K)} (hs : IsSemisimpleRep H)
    (hc : IsScalarCommutant H) : IsIrred H := by
  intro W hW
  obtain ⟨W', hW', hWW'⟩ := hs W hW
  have hWWsup : W ⊔ W' = ⊤ := hWW'.sup_eq_top
  let f : (ι → K) →ₗ[K] (ι → K) := W.subtype ∘ₗ Submodule.linearProjOfIsCompl W W' hWW'
  have hfW : ∀ v, f v ∈ W := fun v => (Submodule.linearProjOfIsCompl W W' hWW' v).2
  have hf1 : ∀ w ∈ W, f w = w := fun w hw => by
    exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hWW' ⟨w, hw⟩)
  have hf2 : ∀ w ∈ W', f w = 0 := fun w hw => by
    have := Submodule.linearProjOfIsCompl_apply_right hWW' ⟨w, hw⟩
    simp only [f, LinearMap.comp_apply, Submodule.coe_subtype]
    rw [show Submodule.linearProjOfIsCompl W W' hWW' w = 0 from this]; rfl
  let X : Matrix ι ι K := LinearMap.toMatrix' f
  have hX : ∀ v, X *ᵥ v = f v := fun v => by
    simp [X, LinearMap.toMatrix'_mulVec]
  have hXc : X ∈ commutant H := by
    intro h hh
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have hv : v ∈ W ⊔ W' := by rw [hWWsup]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hX, Matrix.mulVec_add, map_add,
      hf1 a ha, hf2 b hb, hf1 _ (hW h hh a ha), hf2 _ (hW' h hh b hb), hf2 _ (hW' h hh b hb),
      Matrix.mulVec_zero, add_zero]
  obtain ⟨c, hcX⟩ := hc X hXc
  have hfc : ∀ v, f v = c • v := fun v => by
    rw [← hX, hcX]; ext i; simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]
  by_cases h0 : c = 0
  · left
    rw [eq_bot_iff]
    intro w hw
    have := hf1 w hw
    rw [hfc, h0] at this
    simpa using this.symm
  · right
    rw [eq_top_iff]
    intro v _
    have := hfW v
    rw [hfc] at this
    simpa [h0] using W.smul_mem c⁻¹ this

/-- The map `StatedProj Ŝ → StatedProj ⊤` induced by the inclusion `Ŝ ≤ GL`. -/
noncomputable def stMap (Ŝ : Subgroup (GL ι K)) :
    StatedProj Ŝ →* StatedProj (⊤ : Subgroup (GL ι K)) :=
  QuotientGroup.map _ _ (Subgroup.inclusion (le_top : Ŝ ≤ ⊤)) (by
    intro x hx
    exact hx)

/-- `stMap Ŝ` sends the class of `x ∈ Ŝ` to the class of `x` in `StatedProj ⊤`. -/
theorem stMap_mk (Ŝ : Subgroup (GL ι K)) (x : Ŝ) :
    stMap Ŝ (projS Ŝ x) = projS ⊤ (Subgroup.inclusion le_top x) := rfl

/-- The map `stMap Ŝ : StatedProj Ŝ →* StatedProj ⊤` is injective. -/
theorem stMap_injective (Ŝ : Subgroup (GL ι K)) : Function.Injective (stMap Ŝ) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
  exact (QuotientGroup.eq_one_iff _).2 ((QuotientGroup.eq_one_iff (Subgroup.inclusion (le_top : Ŝ ≤ ⊤) x)).1 hz)

/-- Modulo scalars, the lift `liftS Ŝ L` is the image of `L` under `stMap Ŝ`. -/
theorem modScalars_liftS (Ŝ : Subgroup (GL ι K)) (L : Subgroup (StatedProj Ŝ)) :
    AbsIrr.modScalars (liftS Ŝ L) = L.map (stMap Ŝ) := by
  ext z
  constructor
  · rintro ⟨⟨h, hh⟩, hmem, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hmem
    exact ⟨projS Ŝ x, hx, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective l
    exact ⟨⟨(x : GL ι K), trivial⟩, ⟨x, hl, rfl⟩, rfl⟩

/-- The lift of a subgroup of `StatedProj Ŝ` is contained in `Ŝ`. -/
theorem liftS_le (Ŝ : Subgroup (GL ι K)) (L : Subgroup (StatedProj Ŝ)) : liftS Ŝ L ≤ Ŝ :=
  Subgroup.map_subtype_le _

/-- A member of `abs3 Ŝ` lies in `Ŝ`, is irreducible with scalar commutant, and is characteristically simple modulo scalars. -/
theorem mem_abs3 {Ŝ : Subgroup (GL ι K)} {H : Subgroup (GL ι K)} (hH : H ∈ abs3 Ŝ) :
    H ≤ Ŝ ∧ IsIrred H ∧ IsScalarCommutant H ∧ IsCharSimpleModScalars H := by
  obtain ⟨L, ⟨hL, -, hs, hc⟩, rfl⟩ := hH
  refine ⟨liftS_le Ŝ L, isIrred_of_semisimple_scalarComm hs hc, hc, ?_⟩
  unfold IsCharSimpleModScalars
  have := modScalars_liftS Ŝ L
  simp only [AbsIrr.modScalars] at this
  rw [this]
  exact isCharSimpleSub_map (stMap_injective Ŝ) hL

end Abs3

end NikolovSegal.MS.Forms
