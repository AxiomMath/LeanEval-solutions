module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.WeilCopy.AlgebraicGeometry.EtaleCohomology.Trace.RationalCohomologyLevels
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.RhoTwo.FibreDimLES

set_option maxSynthPendingDepth 3

/-!
# R2-DIM: the short exact sequence `0 → ℤ/ℓ → ℤ/ℓ^{m+2} → ℤ/ℓ^{m+1} → 0`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w' u

namespace RamanujanPetersson

section Aux

variable (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ)

private instance neZeroPowAux (k : ℕ) : NeZero (ℓ ^ k) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩

/-- Multiplication by `ℓ^(m+1)`, `ℤ/ℓ → ℤ/ℓ^(m+2)`. -/
def sesF : ZMod ℓ →+ ZMod (ℓ ^ (m + 1 + 1)) :=
  ZMod.lift ℓ ⟨(AddMonoidHom.mulLeft ((ℓ : ZMod (ℓ ^ (m + 1 + 1))) ^ (m + 1))).comp
    (Int.castAddHom _), by
      have : ((ℓ ^ (m + 1 + 1) : ℕ) : ZMod (ℓ ^ (m + 1 + 1))) = 0 := ZMod.natCast_self _
      simp only [AddMonoidHom.comp_apply, Int.coe_castAddHom, AddMonoidHom.coe_mulLeft]
      push_cast at this ⊢
      rw [← this]; ring⟩

lemma sesF_apply (x : ZMod ℓ) :
    sesF ℓ m x = (ℓ : ZMod (ℓ ^ (m + 1 + 1))) ^ (m + 1) * ((x.val : ℕ) : ZMod (ℓ ^ (m + 1 + 1))) := by
  have hx : x = (((x.val : ℕ) : ℤ) : ZMod ℓ) := by simp
  conv_lhs => rw [hx]
  unfold sesF
  rw [ZMod.lift_coe]
  simp

lemma sesG_zero_iff (y : ZMod (ℓ ^ (m + 1 + 1))) :
    ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (m + 1))) (ZMod (ℓ ^ (m + 1))) y = 0 ↔
      ∃ c : ℕ, y.val = ℓ ^ (m + 1) * c := by
  have hy : y = ((y.val : ℕ) : ZMod (ℓ ^ (m + 1 + 1))) := (ZMod.natCast_zmod_val y).symm
  conv_lhs => rw [hy]
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩; exact ⟨c, hc⟩

lemma sesF_inj : Function.Injective (sesF ℓ m) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [sesF_apply] at hx
  have h1 : (((ℓ ^ (m + 1) * x.val : ℕ)) : ZMod (ℓ ^ (m + 1 + 1))) = 0 := by
    push_cast; exact hx
  rw [ZMod.natCast_eq_zero_iff, pow_succ] at h1
  have h2 : ℓ ∣ x.val := by
    have := (Nat.mul_dvd_mul_iff_left (pow_pos (Fact.out : ℓ.Prime).pos (m + 1))).1
      (by simpa [mul_comm] using h1 : ℓ ^ (m + 1) * ℓ ∣ ℓ ^ (m + 1) * x.val)
    exact this
  have : ((x.val : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h2
  simpa using this

lemma sesF_range (x : ZMod ℓ) :
    ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (m + 1))) (ZMod (ℓ ^ (m + 1))) (sesF ℓ m x) = 0 := by
  rw [sesF_apply, map_mul, map_pow, map_natCast, map_natCast]
  have : (ℓ : ZMod (ℓ ^ (m + 1))) ^ (m + 1) = 0 := by
    have := ZMod.natCast_self (ℓ ^ (m + 1)); push_cast at this; exact this
  rw [this, zero_mul]

lemma sesF_surj_ker (y : ZMod (ℓ ^ (m + 1 + 1)))
    (hy : ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (m + 1))) (ZMod (ℓ ^ (m + 1))) y = 0) :
    ∃ x, sesF ℓ m x = y := by
  obtain ⟨c, hc⟩ := (sesG_zero_iff ℓ m y).1 hy
  refine ⟨(c : ZMod ℓ), ?_⟩
  rw [sesF_apply]
  have hy' : y = ((y.val : ℕ) : ZMod (ℓ ^ (m + 1 + 1))) := (ZMod.natCast_zmod_val y).symm
  conv_rhs => rw [hy', hc]
  push_cast
  -- ((c : ZMod ℓ).val : ZMod N) vs c: differ by a multiple of ℓ, killed by ℓ^(m+1)
  have hd : (ℓ : ℤ) ∣ (((c : ZMod ℓ).val : ℤ) - c : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
  obtain ⟨k, hk⟩ := hd
  have : ((c : ZMod ℓ).val : ZMod (ℓ ^ (m + 1 + 1))) = c + ℓ * k := by
    have h := congrArg (fun z : ℤ => (z : ZMod (ℓ ^ (m + 1 + 1)))) hk
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at h
    linear_combination h
  rw [this]
  have hN : (ℓ : ZMod (ℓ ^ (m + 1 + 1))) ^ (m + 1) * ℓ = 0 := by
    have := ZMod.natCast_self (ℓ ^ (m + 1 + 1)); push_cast at this; rw [← this]; ring
  linear_combination (k : ZMod (ℓ ^ (m + 1 + 1))) * hN

end Aux

theorem exists_shortExact_uliftZModPow (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ) :
    ∃ (f : AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)) ⟶
        AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ (m + 1 + 1)))))
      (w : f ≫ Weil.uliftZModPowReduction.{u} ℓ m = 0),
      (ShortComplex.mk f (Weil.uliftZModPowReduction.{u} ℓ m) w).ShortExact := by
  let f : AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)) ⟶
      AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ (m + 1 + 1)))) :=
    AddCommGrpCat.ofHom
      { toFun := fun x => ULift.up (sesF ℓ m x.down)
        map_zero' := ULift.ext (map_zero _)
        map_add' := fun x y => ULift.ext (map_add _ x.down y.down) }
  have w : f ≫ Weil.uliftZModPowReduction.{u} ℓ m = 0 := by
    ext ⟨x⟩
    exact congrArg ULift.up (sesF_range ℓ m x)
  refine ⟨f, w, ?_⟩
  exact
  { exact := by
      rw [ShortComplex.ab_exact_iff_function_exact]
      intro y
      constructor
      · intro hy
        obtain ⟨x, hx⟩ := sesF_surj_ker ℓ m y.down (congrArg ULift.down hy)
        exact ⟨⟨x⟩, ULift.ext hx⟩
      · rintro ⟨x, rfl⟩
        exact congrArg ULift.up (sesF_range ℓ m x.down)
    mono_f := by
      rw [AddCommGrpCat.mono_iff_injective]
      intro x y h
      exact ULift.ext (sesF_inj ℓ m (congrArg ULift.down h))
    epi_g := by
      rw [AddCommGrpCat.epi_iff_surjective]
      intro y
      refine ⟨⟨((y.down.val : ℕ) : ZMod (ℓ ^ (m + 1 + 1)))⟩, ULift.ext ?_⟩
      change ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (m + 1))) (ZMod (ℓ ^ (m + 1)))
        ((y.down.val : ℕ) : ZMod (ℓ ^ (m + 1 + 1))) = y.down
      rw [map_natCast, ZMod.natCast_zmod_val] }


section Sheaf

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{u + 1}]

local instance pfl_constSheaf :
    PreservesFiniteLimits (constantSheaf J AddCommGrpCat.{u + 1}) :=
  inferInstanceAs (PreservesFiniteLimits (Functor.const Cᵒᵖ ⋙ presheafToSheaf J _))

local instance pfc_constSheaf :
    PreservesFiniteColimits (constantSheaf J AddCommGrpCat.{u + 1}) :=
  inferInstanceAs (PreservesFiniteColimits (Functor.const Cᵒᵖ ⋙ presheafToSheaf J _))

theorem surjective_H_map_constant_zmodPow [HasExt.{w'} (Sheaf J AddCommGrpCat.{u + 1})]
    (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ)
    (h₁ : Nat.card (Sheaf.H.{w'} ((constantSheaf J AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))) 2) = ℓ)
    (h₂ : Nat.card (Sheaf.H.{w'} ((constantSheaf J AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ (m + 1 + 1)))))) 2) = ℓ ^ (m + 1 + 1))
    (h₃ : Nat.card (Sheaf.H.{w'} ((constantSheaf J AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ (m + 1)))))) 2) = ℓ ^ (m + 1))
    (h₄ : Subsingleton (Sheaf.H.{w'} ((constantSheaf J AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))) 3)) :
    Function.Surjective (Sheaf.H.map.{w'}
      ((constantSheaf J AddCommGrpCat.{u + 1}).map (Weil.uliftZModPowReduction.{u} ℓ m)) 1) := by
  obtain ⟨f, w, hS⟩ := exists_shortExact_uliftZModPow.{u} ℓ m
  let S := (ShortComplex.mk f (Weil.uliftZModPowReduction.{u} ℓ m) w).map
    (constantSheaf J AddCommGrpCat.{u + 1})
  have hS' : S.ShortExact := hS.map_of_exact (constantSheaf J AddCommGrpCat.{u + 1})
  have hpos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  haveI hfin : Finite (Sheaf.H.{w'} S.X₂ 2) :=
    Nat.finite_of_card_ne_zero (by
      change Nat.card (Sheaf.H.{w'} ((constantSheaf J AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ (m + 1 + 1)))))) 2) ≠ 0
      rw [h₂]; positivity)
  have key := surjective_H_map_one_of_card.{w', u + 1} (S := S) hS' ℓ (ℓ ^ (m + 1)) hpos
    (by positivity) (h₁ := h₁) (h₂ := by
      change Nat.card (Sheaf.H.{w'} ((constantSheaf J AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ (m + 1 + 1)))))) 2) = _
      rw [h₂]; ring) (h₃ := h₃) (h₄ := h₄)
  exact key

end Sheaf

end RamanujanPetersson
