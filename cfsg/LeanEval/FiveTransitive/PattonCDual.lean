module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.FieldTheory.Finite.Basic
public import LeanEval.FiveTransitive.PattonCDef
public import LeanEval.FiveTransitive.PattonCTrans
public import LeanEval.FiveTransitive.PattonCCount

@[expose] public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Patton

open Module

theorem natCard_dual_eq {k : Type} [Field k] [Finite k] {W : Type} [AddCommGroup W] [Module k W]
    [Finite W] : Nat.card (Dual k W) = Nat.card W := by
  haveI : Module.Finite k W := Module.Finite.of_finite
  rw [natCard_eq_pow_finrank (K := k) (V := Dual k W), natCard_eq_pow_finrank (K := k) (V := W),
    Subspace.dual_finrank_eq]

theorem card_dualAnn_mul {k : Type} [Field k] [Finite k] {W : Type} [AddCommGroup W] [Module k W]
    [Finite W] (B : Submodule k W) :
    Nat.card B.dualAnnihilator * Nat.card B = Nat.card W := by
  haveI : Finite (W ⧸ B) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective B)
  have h1 : Nat.card B.dualAnnihilator = Nat.card (W ⧸ B) := by
    rw [← Nat.card_congr (Submodule.dualQuotEquivDualAnnihilator B).toEquiv]
    exact natCard_dual_eq
  rw [h1, mul_comm, ← Submodule.card_eq_card_quotient_mul_card]

variable {F : Type} [Field F] [Fintype F] {V : Type} [AddCommGroup V] [Module F V] [Finite V]

/-- Annihilator of `B` under the pairing `(φ, x) ↦ ω (φ x)`. -/
def Ann (p : ℕ) (ω : F →+ ZMod p) (B : AddSubgroup V) : AddSubgroup (Dual F V) where
  carrier := {φ | ∀ x ∈ B, ω (φ x) = 0}
  add_mem' := by
    intro a b ha hb x hx
    simp [ha x hx, hb x hx]
  zero_mem' := by intro x _; simp
  neg_mem' := by
    intro a ha x hx
    simp [ha x hx]

theorem mem_Ann {p : ℕ} {ω : F →+ ZMod p} {B : AddSubgroup V} {φ : Dual F V} :
    φ ∈ Ann p ω B ↔ ∀ x ∈ B, ω (φ x) = 0 := Iff.rfl

theorem card_Ann (p : ℕ) [Fact p.Prime] [CharP F p] (ω : F →+ ZMod p) (hω : ∃ x, ω x ≠ 0)
    (A : AddSubgroup V) : Nat.card (Ann p ω A) = A.index := by
  classical
  haveI : Module.Finite F V := Module.Finite.of_finite
  have hp : ∀ x : V, p • x = 0 := fun x => by
    rw [← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]
  haveI : Module (ZMod p) V := AddCommGroup.zmodModule hp
  let T : Dual F V →+ (V →ₗ[ZMod p] ZMod p) :=
    { toFun := fun φ => (ω.comp φ.toAddMonoidHom).toZModLinearMap p
      map_zero' := LinearMap.ext fun x => by
        simp
      map_add' := fun a b => LinearMap.ext fun x => by
        simp }
  have hTapp : ∀ (φ : Dual F V) (x : V), T φ x = ω (φ x) :=
    fun φ x => rfl
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ
    by_contra hne
    obtain ⟨x0, hx0⟩ : ∃ x, φ x ≠ 0 := by
      by_contra h; push Not at h; exact hne (LinearMap.ext h)
    obtain ⟨y, hy⟩ := hω
    apply hy
    have := LinearMap.congr_fun hφ (((y / φ x0)) • x0)
    rw [hTapp] at this
    simpa [hx0] using this
  haveI : Finite (Dual F V) := Module.finite_of_finite F
  haveI : Module.Finite (ZMod p) V := Module.Finite.of_finite
  haveI : Finite (V →ₗ[ZMod p] ZMod p) := Module.finite_of_finite (ZMod p)
  have hc1 : Nat.card (Dual F V) = Nat.card V := natCard_dual_eq
  have hc2 : Nat.card (V →ₗ[ZMod p] ZMod p) = Nat.card V := natCard_dual_eq (k := ZMod p)
  have hbij : Function.Bijective T := hinj.bijective_of_nat_card_le (by omega)
  let A' : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p A
  have hmem : ∀ φ : Dual F V, φ ∈ Ann p ω A ↔ (T φ : Dual (ZMod p) V) ∈ A'.dualAnnihilator := by
    intro φ
    rw [Submodule.mem_dualAnnihilator, mem_Ann]
    exact ⟨fun h w hw => (hTapp φ w).trans (h w hw), fun h x hx => (hTapp φ x).symm.trans (h x hx)⟩
  have h1 : Nat.card (Ann p ω A) = Nat.card A'.dualAnnihilator :=
    Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective T hbij) (fun φ => hmem φ))
  have h2 : Nat.card A' = Nat.card A := rfl
  have h3 := card_dualAnn_mul A'
  have h4 := AddSubgroup.card_mul_index A
  have hpos : 0 < Nat.card A := Nat.card_pos
  rw [← h1, h2] at h3
  have : Nat.card (Ann p ω A) * Nat.card A = A.index * Nat.card A := by
    rw [h3, mul_comm A.index, h4]
  exact Nat.eq_of_mul_eq_mul_right hpos this


theorem exists_nonzero_hom (p : ℕ) [Fact p.Prime] [CharP F p] :
    ∃ ω : F →+ ZMod p, ∃ x, ω x ≠ 0 := by
  have hp : ∀ x : F, p • x = 0 := fun x => by
    rw [← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]
  haveI : Module (ZMod p) F := AddCommGroup.zmodModule hp
  by_contra hcon
  push Not at hcon
  have : ∀ f : Dual (ZMod p) F, f 1 = 0 := fun f => hcon f.toAddMonoidHom 1
  exact one_ne_zero ((forall_dual_apply_eq_zero_iff (ZMod p) (1 : F)).mp this)

/-- The count lemma when the index is at most `q` (via the trace-dual). -/
theorem count_small (hV : 2 ≤ finrank F V) (A : AddSubgroup V) (h1 : A ≠ ⊤)
    (hi : A.index ≤ Fintype.card F) :
    Fintype.card F * (Fintype.card F ^ finrank F V - 1) ≤
      (Fintype.card F - 1) * ((slOrbit F A).ncard * A.index) := by
  classical
  haveI : Module.Finite F V := Module.Finite.of_finite
  obtain ⟨p, hpc⟩ := CharP.exists F
  haveI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨ω, hω⟩ := exists_nonzero_hom (F := F) p
  have hcard := card_Ann p ω hω A
  have hi2 : 2 ≤ A.index := by
    have h0 : A.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
    have h1' : A.index ≠ 1 := fun h => h1 (AddSubgroup.index_eq_one.mp h)
    omega
  haveI : Finite (Dual F V) := Module.finite_of_finite F
  haveI : Finite (AddSubgroup V) :=
    Finite.of_injective (fun H : AddSubgroup V => (H : Set V)) SetLike.coe_injective
  obtain ⟨ψ0, hψ0A, hψ0⟩ : ∃ ψ ∈ Ann p ω A, ψ ≠ 0 := by
    have : 1 < Nat.card (Ann p ω A) := by omega
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := Finite.one_lt_card_iff_nontrivial.mp this |>.exists_pair_ne
    by_cases ha0 : a = 0
    · refine ⟨b, hb, fun h => hab ?_⟩
      subst ha0; subst h; rfl
    · exact ⟨a, ha, ha0⟩
  let X := ↥(slOrbit F A)
  have hch : ∀ B : X, ∃ ℓ : V ≃ₗ[F] V, LinearEquiv.det ℓ = 1 ∧
      (B : AddSubgroup V) = A.map ℓ.toLinearMap.toAddMonoidHom := fun B => B.2
  choose ℓ hℓ1 hℓ2 using hch
  let T := {ψ : Dual F V // ψ ∈ Ann p ω A ∧ ψ ≠ 0}
  let NZ := {φ : Dual F V // φ ≠ 0}
  haveI : Finite X := inferInstanceAs (Finite ↥(slOrbit F A))
  haveI : Finite T := inferInstanceAs (Finite {ψ : Dual F V // ψ ∈ Ann p ω A ∧ ψ ≠ 0})
  have hcomp_ne : ∀ (e : V ≃ₗ[F] V) (ψ : Dual F V), ψ ≠ 0 → ψ ∘ₗ e.symm.toLinearMap ≠ 0 := by
    intro e ψ hψ h
    apply hψ
    ext x
    have := LinearMap.congr_fun h (e x)
    simpa using this
  let f : X × T → NZ := fun p' =>
    ⟨p'.2.1 ∘ₗ (ℓ p'.1).symm.toLinearMap, hcomp_ne _ _ p'.2.2.2⟩
  have hf : Function.Surjective f := by
    rintro ⟨φ, hφ⟩
    obtain ⟨ℓ0, h0, h0φ⟩ := exists_sl_dual hV hψ0 hφ
    -- φ (ℓ0 x) = ψ0 x
    let B : X := ⟨A.map ℓ0.toLinearMap.toAddMonoidHom, ℓ0, h0, rfl⟩
    have hφB : ∀ y ∈ (B : AddSubgroup V), ω (φ y) = 0 := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hy
      have := hψ0A x hx
      rw [← h0φ x] at this
      simpa using this
    have hψ'A : φ ∘ₗ (ℓ B).toLinearMap ∈ Ann p ω A := by
      intro x hx
      apply hφB
      rw [hℓ2 B]
      exact ⟨x, hx, rfl⟩
    have hψ'ne : φ ∘ₗ (ℓ B).toLinearMap ≠ 0 := by
      intro h
      apply hφ
      ext y
      have := LinearMap.congr_fun h ((ℓ B).symm y)
      simpa using this
    refine ⟨(B, ⟨φ ∘ₗ (ℓ B).toLinearMap, hψ'A, hψ'ne⟩), ?_⟩
    apply Subtype.ext
    ext y
    simp [f]
  have h2 : Nat.card NZ ≤ Nat.card X * Nat.card T := by
    rw [← Nat.card_prod]
    exact Nat.card_le_card_of_surjective f hf
  have hNZ : Nat.card NZ = Fintype.card F ^ finrank F V - 1 := by
    letI : Fintype (Dual F V) := Fintype.ofFinite _
    letI : Fintype NZ := Fintype.ofFinite _
    have h1 : Nat.card (Dual F V) = Fintype.card F ^ finrank F V := by
      rw [natCard_dual_eq, Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
    rw [Nat.card_eq_fintype_card]
    simp only [NZ, ne_eq]
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, h1]
  have hT : Nat.card T = A.index - 1 := by
    letI : Fintype (Ann p ω A) := Fintype.ofFinite _
    letI : Fintype T := Fintype.ofFinite _
    have e : T ≃ {x : Ann p ω A // x ≠ 0} :=
      { toFun := fun t => ⟨⟨t.1, t.2.1⟩, fun h => t.2.2 (congrArg Subtype.val h)⟩
        invFun := fun x => ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩
        left_inv := fun t => rfl
        right_inv := fun x => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    simp only [ne_eq]
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, hcard]
  rw [hNZ, hT] at h2
  have hX : Nat.card X = (slOrbit F A).ncard := Nat.card_coe_set_eq _
  set q := Fintype.card F
  set i := A.index
  set X' := Nat.card X
  have hq : 2 ≤ q := by have := Fintype.one_lt_card (α := F); omega
  have hqi : q * (i - 1) ≤ (q - 1) * i := by
    have hi1 : 1 ≤ i := by omega
    have hq1 : 1 ≤ q := by omega
    zify [hi1, hq1]
    have : (i : ℤ) ≤ q := by exact_mod_cast hi
    nlinarith
  have : q * (X' * (i - 1)) ≤ (q - 1) * (X' * i) := by
    calc q * (X' * (i - 1)) = X' * (q * (i - 1)) := by ring
      _ ≤ X' * ((q - 1) * i) := Nat.mul_le_mul_left _ hqi
      _ = (q - 1) * (X' * i) := by ring
  rw [← hX]
  calc q * (q ^ finrank F V - 1) ≤ q * (X' * (i - 1)) := Nat.mul_le_mul_left _ h2
    _ ≤ (q - 1) * (X' * i) := this

end CFSG.Applications.LeanEval.FiveTransitive.Patton
