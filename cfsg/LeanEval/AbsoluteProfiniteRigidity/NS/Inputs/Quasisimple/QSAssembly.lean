module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Catalog
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Alternating
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Lie
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Facts
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSTypeA
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Tactic.Group

/-!
# Assembly of `TwistedCoverQS` (node `qs-qsasm`)

For `S` finite quasisimple, `S̄ = S/Z(S)` is a finite non-abelian simple group, so by the
classification it is alternating, of Lie type, or sporadic:
* `|S̄|` bounded (sporadic, `A₅`, `A₆`): `|S|` bounded by Schur–Baer, so finitely many groups;
* `S̄` alternating (`n ≥ 7`) or Lie over a small field: bounded `|Out S| ≤ |Out S̄|` and
  bounded `δ*(S)` give `TwistedCover S (n² δ*)`;
* `S̄` Lie over a large field: `AutCover S M`, so `TwistedCover S M`.
-/

public section

theorem qsasm_index_comap_le {G G' : Type*} [Group G] [Group G'] [Finite G'] (H : Subgroup G')
    (f : G →* G') : (H.comap f).index ≤ H.index := by
  have key : ∀ x y : G,
      QuotientGroup.leftRel (H.comap f) x y ↔ QuotientGroup.leftRel H (f x) (f y) := by
    simp only [QuotientGroup.leftRel_apply]
    exact fun x y => iff_of_eq congr($(by rw [f.map_mul, f.map_inv]) ∈ H)
  have hinj : Function.Injective (Quotient.map' f fun x y => (key x y).mp :
      G ⧸ H.comap f → G' ⧸ H) := by
    simp_rw [← Quotient.eq''] at key
    refine Quotient.ind' fun x => ?_
    refine Quotient.ind' fun y => ?_
    exact (key x y).mpr
  exact Nat.card_le_card_of_injective _ hinj


namespace NikolovSegal.Quasisimple

universe u

section Out
variable {S A : Type*} [Group S] [Group A]

theorem qsasm_central_dev_eq {G H : Type*} [Group G] [Group H] (hG : commutator G = ⊤)
    (f g : G →* H) (hdev : ∀ x, (g x)⁻¹ * f x ∈ Subgroup.center H) : f = g := by
  let φ : G →* Subgroup.center H :=
    MonoidHom.mk' (fun x => ⟨(g x)⁻¹ * f x, hdev x⟩) (fun x y => by
      apply Subtype.ext
      have hc := Subgroup.mem_center_iff.mp (hdev x) (g y)⁻¹
      show (g (x * y))⁻¹ * f (x * y) = ((g x)⁻¹ * f x) * ((g y)⁻¹ * f y)
      rw [map_mul, map_mul, _root_.mul_inv_rev]
      calc (g y)⁻¹ * (g x)⁻¹ * (f x * f y) = (g y)⁻¹ * ((g x)⁻¹ * f x) * f y := by group
        _ = ((g y)⁻¹ * ((g x)⁻¹ * f x)) * f y := rfl
        _ = (((g x)⁻¹ * f x) * (g y)⁻¹) * f y := by rw [hc]
        _ = ((g x)⁻¹ * f x) * ((g y)⁻¹ * f y) := by group)
  ext x
  have hk : x ∈ φ.ker := Abelianization.commutator_subset_ker φ (by rw [hG]; trivial)
  have h1 := congrArg Subtype.val (show φ x = 1 from hk)
  have h2 : (g x)⁻¹ * f x = 1 := h1
  exact (inv_mul_eq_one.mp h2).symm

/-- Induced automorphism of `S / Z(S)`. -/
@[expose] noncomputable def qsasmAutQ (α : MulAut S) : MulAut (S ⧸ Subgroup.center S) :=
  QuotientGroup.congr (Subgroup.center S) (Subgroup.center S) α (Subgroup.map_center_eq α)

theorem qsasmAutQ_mk (α : MulAut S) (x : S) :
    qsasmAutQ α (x : S ⧸ Subgroup.center S) = ((α x : S) : S ⧸ Subgroup.center S) := rfl

@[expose] noncomputable def qsasmAutA (e : S ⧸ Subgroup.center S ≃* A) : MulAut S →* MulAut A where
  toFun α := e.symm.trans ((qsasmAutQ α).trans e)
  map_one' := by
    ext a
    obtain ⟨q, rfl⟩ := e.surjective a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    simp [qsasmAutQ_mk]
  map_mul' α β := by
    ext a
    obtain ⟨q, rfl⟩ := e.surjective a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    simp [qsasmAutQ_mk]

theorem qsasmAutA_apply (e : S ⧸ Subgroup.center S ≃* A) (α : MulAut S) (x : S) :
    qsasmAutA e α (e (x : S ⧸ Subgroup.center S)) = e ((α x : S) : S ⧸ Subgroup.center S) := by
  simp [qsasmAutA, qsasmAutQ_mk]

theorem qsasm_outer_index_le [Finite A] (hS : commutator S = ⊤) (e : S ⧸ Subgroup.center S ≃* A) :
    (MulAut.conj (G := S)).range.index ≤ (MulAut.conj (G := A)).range.index := by
  have h : (MulAut.conj (G := S)).range =
      (MulAut.conj (G := A)).range.comap (qsasmAutA e) := by
    ext α
    simp only [MonoidHom.mem_range, Subgroup.mem_comap]
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨e (s : S ⧸ Subgroup.center S), ?_⟩
      ext a
      obtain ⟨q, rfl⟩ := e.surjective a
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rw [qsasmAutA_apply]
      simp [MulAut.conj_apply]
    · rintro ⟨a, ha⟩
      obtain ⟨q, rfl⟩ := e.surjective a
      obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨s, ?_⟩
      let β : S →* S := (MulAut.conj s⁻¹).toMonoidHom.comp α.toMonoidHom
      have hβ : β = MonoidHom.id S := by
        apply qsasm_central_dev_eq hS
        intro x
        have h2 : e ((α x : S) : S ⧸ Subgroup.center S) =
            e ((s * x * s⁻¹ : S) : S ⧸ Subgroup.center S) := by
          rw [← qsasmAutA_apply e α x, ← ha]
          simp [MulAut.conj_apply]
        have h3 := QuotientGroup.eq.mp (e.injective h2)
        have h4 : (s * x * s⁻¹)⁻¹ * α x ∈ Subgroup.center S := by
          have := (Subgroup.center S).inv_mem h3
          simpa using this
        have h5 := Subgroup.Normal.conj_mem (inferInstance : (Subgroup.center S).Normal) _ h4 s⁻¹
        have e5 : s⁻¹ * ((s * x * s⁻¹)⁻¹ * α x) * s⁻¹⁻¹ = (id x)⁻¹ * β x := by
          simp only [β, MonoidHom.comp_apply, id]
          simp [MulAut.conj_apply, mul_assoc]
        rw [e5] at h5
        exact h5
      ext x
      have := congrArg (fun f : S →* S => f x) hβ
      simp only [β, MonoidHom.comp_apply, MonoidHom.id_apply] at this
      simp only [MulAut.conj_apply, MulEquiv.coe_toMonoidHom, inv_inv] at this
      simp only [MulAut.conj_apply]
      calc s * x * s⁻¹ = s * (s⁻¹ * α x * s) * s⁻¹ := by rw [this]
        _ = α x := by group
  rw [h]
  exact qsasm_index_comap_le _ _

end Out

theorem qsasm_card_alt_le {n : ℕ} (hn : n ≤ 6) (h5 : 5 ≤ n) :
    Nat.card (ULift.{u} (alternatingGroup (Fin n))) ≤ 360 := by
  rw [Nat.card_congr Equiv.ulift, Nat.card_eq_fintype_card]
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [card_alternatingGroup, Fintype.card_fin]
  interval_cases n <;> simp [Nat.factorial]

/-- Finitely many finite perfect groups of order `≤ C` up to isomorphism: a uniform `D`. -/
theorem qsasm_exists_twistedCover_of_perfect_card_le (C : ℕ) : ∃ D : ℕ, ∀ (S : Type u) [Group S]
    [Finite S], commutator S = ⊤ → Nat.card S ≤ C → TwistedCover S D := by
  refine ⟨(C.factorial) ^ 2 * C, fun S _ _ hperf hC => ?_⟩
  set n := Nat.card (MulAut S) with hn
  have hn0 : 0 < n := Nat.card_pos
  have hidx : (MulAut.conj (G := S)).range.index ≤ n :=
    Nat.le_of_dvd hn0 (Subgroup.index_dvd_card _)
  have hnC : n ≤ C.factorial := by
    calc n ≤ Nat.card (Equiv.Perm S) :=
          Nat.card_le_card_of_injective _ (fun e₁ e₂ (h : e₁.toEquiv = e₂.toEquiv) =>
            MulEquiv.ext (fun x => congrArg (fun f => f x) h) :
              Function.Injective (fun e : MulAut S => e.toEquiv))
      _ = (Nat.card S).factorial := Nat.card_perm
      _ ≤ C.factorial := Nat.factorial_le hC
  have h1 := TwistedCover.of_commWidth_outer (CommWidthLE.of_perfect hperf) hidx hn0
  exact h1.mono (Nat.mul_le_mul (Nat.pow_le_pow_left hnC 2) hC)

/-- The simple quotient of a quasisimple group is non-abelian. -/
theorem qsasm_not_comm_quot {S : Type u} [Group S] (hperf : commutator S = ⊤)
    (hs : IsSimpleGroup (S ⧸ Subgroup.center S)) : ¬ IsMulCommutative (S ⧸ Subgroup.center S) := by
  intro hc
  have hle : commutator S ≤ Subgroup.center S := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, ← QuotientGroup.eq_one_iff]
    simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    have := hc.is_comm.comm (a : S ⧸ Subgroup.center S) b
    rw [this]
    group
  rw [hperf, top_le_iff] at hle
  haveI := hs
  obtain ⟨x, hx⟩ := exists_ne (1 : S ⧸ Subgroup.center S)
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  exact hx ((QuotientGroup.eq_one_iff y).2 (by rw [hle]; trivial))

end NikolovSegal.Quasisimple

namespace NikolovSegal.KeyThm

universe u

open NikolovSegal.Quasisimple

/-- **`TwistedCoverQS` from the classification.** -/
theorem twistedCoverQS_of_classification (hCFSG : TauCeti.ClassificationStatement.{u}) :
    TwistedCoverQS.{u} := by
  obtain ⟨B, hB⟩ := exists_card_sporadic_le
  set c0 := max 360 B with hc0
  obtain ⟨D0, hD0⟩ := qsasm_exists_twistedCover_of_perfect_card_le.{u} (c0 ^ (c0 ^ 3 + 1))
  obtain ⟨δ, hδ⟩ := quasisimpleCommWidth_of_classification.{u} hCFSG
  obtain ⟨K₀, M₁, hA⟩ := LargeField.qs_typeA_catalog_autCover.{u}
  obtain ⟨K₁, M₂, hR⟩ := LargeField.qs_lie_largeField_autCover_rest.{u}
  obtain ⟨N, hN0, hN⟩ := lie_outer_index_le (max K₀ K₁)
  set D := max D0 (max (2 ^ 2 * δ) (max (N ^ 2 * δ) (max M₁ M₂))) with hD
  refine ⟨D, ?_⟩
  -- the statement for a fixed `S̄`
  have small : ∀ (S : Type u) [Group S] [Finite S], commutator S = ⊤ →
      Nat.card (S ⧸ Subgroup.center S) ≤ c0 → TwistedCover S D := fun S _ _ hp hc =>
    TwistedCover.mono (le_max_left _ _) (hD0 S hp (card_le_of_perfect_center hp hc))
  have key := simple_cases hCFSG
    (fun T _ => ∀ (S : Type u) [Group S] [Finite S], IsQuasisimple S →
      (S ⧸ Subgroup.center S ≃* T) → TwistedCover S D)
    (fun e h S _ _ hQ e' => h S hQ (e'.trans e.symm))
    ?_ ?_ ?_
  · intro S _ _ hQ α β g
    obtain ⟨hp, hs⟩ := hQ
    haveI : Finite (S ⧸ Subgroup.center S) := inferInstance
    exact key (S ⧸ Subgroup.center S) ⟨inferInstance, hs, qsasm_not_comm_quot hp hs⟩ S ⟨hp, hs⟩
      (MulEquiv.refl _) α β g
  · intro n hn S _ _ hQ e
    have e' : S ⧸ Subgroup.center S ≃* alternatingGroup (Fin n) := e.trans MulEquiv.ulift
    by_cases h7 : 7 ≤ n
    · have hw : CommWidthLE S δ := fun g => hδ S hQ g
      have hi := (qsasm_outer_index_le hQ.1 e').trans (alt_outer_index_le h7)
      exact TwistedCover.mono (by omega) (TwistedCover.of_commWidth_outer hw hi (by norm_num))
    · apply small S hQ.1
      rw [Nat.card_congr e.toEquiv]
      exact (qsasm_card_alt_le (by omega) hn).trans (le_max_left _ _)
  · intro d S _ _ hQ e
    haveI : Finite d.Group := (lie_isNonabSimple d).1
    have e' : S ⧸ Subgroup.center S ≃* d.Group := e.trans MulEquiv.ulift
    by_cases hd : d.fieldOrder ≤ max K₀ K₁
    · have hw : CommWidthLE S δ := fun g => hδ S hQ g
      have hi := (qsasm_outer_index_le hQ.1 e').trans (hN d hd)
      exact TwistedCover.mono (by omega) (TwistedCover.of_commWidth_outer hw hi hN0)
    · have hperf : Group.IsPerfect S := ⟨hQ.1⟩
      by_cases hA' : ∃ (r : ℕ) (q : TauCeti.PrimePower), d.1 = .A r q ∧ 2 ≤ r
      · obtain ⟨r, q, hr, hr2⟩ := hA'
        exact TwistedCover.mono (by omega)
          (TwistedCover.of_autCover (hA d r q hr hr2 (lt_of_le_of_lt (le_max_left _ _)
            (not_le.mp hd)) hperf e'))
      · exact TwistedCover.mono (by omega)
          (TwistedCover.of_autCover (hR d hA' (lt_of_le_of_lt (le_max_right _ _)
            (not_le.mp hd)) hperf e'))
  · intro s S _ _ hQ e
    apply small S hQ.1
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Equiv.ulift]
    exact (hB s).trans (le_max_right _ _)

end NikolovSegal.KeyThm
