module

public import LeanEval.Ore.Sporadic.M3B.StepTM
public import LeanEval.Ore.Sporadic.M3B.Rho
public import LeanEval.Ore.Sporadic.M3B.ConjMfix
public import LeanEval.Ore.Sporadic.M3B.OrderA.UbFinal
public import LeanEval.Ore.Sporadic.M3B.L3B.Rho39Data
public import LeanEval.Ore.Sporadic.M3B.L3B.Rho39Syl

/-!
# Order-13 elements of `ρ(H0)` and fixed spaces

An element `y` of order `13` of `GL₁₂(𝔽₃)` without nonzero fixed vector forces
`mfix A ≢ 8` for every `A` commuting with `y` (`3 ^ 8 ≢ 1 mod 13`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.B.Pinned Polynomial Matrix Module UPure

/-- The explicit order-13 matrix `y0Mat` has no nonzero fixed vector (its minimal polynomial `Φ₁₃`
is coprime to `X - 1`). -/
theorem y0_fixfree (v : Fin 12 → ZMod 3) (h : y0Mat *ᵥ v = v) : v = 0 := by
  have h1 : aeval y0Mat phi13 *ᵥ v = 0 := by rw [y0_phi]; simp
  have h2 : ∀ n : ℕ, y0Mat ^ n *ᵥ v = v := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, ih]
  have h3 : aeval y0Mat phi13 *ᵥ v = (13 : ZMod 3) • v := by
    simp only [phi13, map_add, map_pow, aeval_X, map_one, Matrix.add_mulVec, h2,
      Matrix.one_mulVec]
    ext i; simp [Pi.add_apply, h]
    generalize v i = a; revert a; decide
  rw [h3] at h1
  have : (13 : ZMod 3) = 1 := by decide
  rw [this, one_smul] at h1
  exact h1

/-- any order-13 element of `ρ(H0)` has no nonzero fixed vector -/
theorem rho_fixfree : ∀ y ∈ rhoH0.range, orderOf y = 13 →
    ∀ v : Fin 12 → ZMod 3, (y : Matrix (Fin 12) (Fin 12) (ZMod 3)) *ᵥ v = v → v = 0 := by
  intro y hy hy13 v hv
  haveI : Finite rhoH0.range := inferInstance
  have hy0 : y0 ∈ rhoH0.range := by
    have := gen_mem_range
    have h1 := this gen1 (Set.mem_insert _ _)
    have h2 := this gen2 (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have h3 := this gen3 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem h1 h3) h2) h2) h3) h1
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hcard : Nat.card rhoH0.range = 13 * (2 * 448345497600 / 13) := by
    rw [CFSG.LeanEval.Ore.M3B.card_rhoH0_range]
  have hm : ¬ 13 ∣ (2 * 448345497600 / 13) := by norm_num
  obtain ⟨g, hg⟩ := CFSG.LeanEval.Ore.M3B.exists_conj_mem_zpowers hcard hm
    (x := (⟨y0, hy0⟩ : rhoH0.range)) (y := (⟨y, hy⟩ : rhoH0.range))
    (by rw [← Subgroup.orderOf_coe]; exact orderOf_y0)
    (by rw [← Subgroup.orderOf_coe]; exact hy13)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg
  have hk' : y0 ^ k = (g : GL (Fin 12) (ZMod 3)) * y * (g : GL (Fin 12) (ZMod 3))⁻¹ := by
    have := congrArg (fun z : rhoH0.range => (z : GL (Fin 12) (ZMod 3))) hk
    simpa using this
  generalize (g : GL (Fin 12) (ZMod 3)) = gg at hk'
  have hord : orderOf (gg * y * gg⁻¹) = 13 := by
    rw [← hy13]
    exact orderOf_injective (MulAut.conj gg).toMonoidHom (MulAut.conj gg).injective y
  have hzp : Subgroup.zpowers (gg * y * gg⁻¹) = Subgroup.zpowers y0 := by
    refine Subgroup.eq_of_le_of_card_ge ?_ ?_
    · rw [Subgroup.zpowers_le, ← hk']; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers y0) _
    · rw [Nat.card_zpowers, Nat.card_zpowers, hord, orderOf_y0]
  have hy0mem : y0 ∈ Subgroup.zpowers (gg * y * gg⁻¹) := by rw [hzp]; exact Subgroup.mem_zpowers y0
  let Stab : Subgroup (GL (Fin 12) (ZMod 3)) :=
    { carrier := {g | (g : Matrix (Fin 12) (Fin 12) (ZMod 3)) *ᵥ
        ((gg : Matrix (Fin 12) (Fin 12) (ZMod 3)) *ᵥ v) = (gg : Matrix (Fin 12) (Fin 12) (ZMod 3)) *ᵥ v}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq, Units.val_mul] at *
        rw [← Matrix.mulVec_mulVec, hb, ha]
      one_mem' := by simp
      inv_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at *
        conv_lhs => rw [← ha]
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec] }
  have hst : gg * y * gg⁻¹ ∈ Stab := by
    show (((gg * y * gg⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))) *ᵥ _ = _
    simp only [Units.val_mul, ← Matrix.mulVec_mulVec]
    have : ((gg⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) *ᵥ
        ((gg : Matrix (Fin 12) (Fin 12) (ZMod 3)) *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [this, hv]
  have h0 : y0 ∈ Stab := Subgroup.zpowers_le.mpr hst hy0mem
  have h0' : y0Mat *ᵥ ((gg : Matrix (Fin 12) (Fin 12) (ZMod 3)) *ᵥ v) =
      (gg : Matrix (Fin 12) (Fin 12) (ZMod 3)) *ᵥ v := by rw [← y0_val]; exact h0
  have hz := y0_fixfree _ h0'
  have : v = (gg⁻¹ : GL (Fin 12) (ZMod 3)).1 *ᵥ ((gg : Matrix (Fin 12) (Fin 12) (ZMod 3)) *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  rw [this, hz]; simp

/-- a `y`-stable subspace of `𝔽₃¹²` on which `y` (of order `13`) has no nonzero fixed vector does
not have dimension `8` (`13 ∤ 3 ^ 8 - 1`). -/
theorem finrank_ne_eight_of_stable (y : GL (Fin 12) (ZMod 3)) (hy : orderOf y = 13)
    (hfree : ∀ v : Fin 12 → ZMod 3, (y : Matrix (Fin 12) (Fin 12) (ZMod 3)) *ᵥ v = v → v = 0)
    (S : Submodule (ZMod 3) (Fin 12 → ZMod 3))
    (hstab : ∀ v ∈ S, (y : Matrix (Fin 12) (Fin 12) (ZMod 3)) *ᵥ v ∈ S) :
    Module.finrank (ZMod 3) S ≠ 8 := by
  intro h8
  classical
  haveI : Fintype S := Fintype.ofFinite S
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  let f : Function.End S := fun x => ⟨(y : Matrix (Fin 12) (Fin 12) (ZMod 3)) *ᵥ (x : Fin 12 → ZMod 3),
    hstab _ x.2⟩
  have hfn : ∀ (n : ℕ) (x : S), ((f ^ n) x : Fin 12 → ZMod 3) =
      ((y ^ n : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) *ᵥ (x : Fin 12 → ZMod 3) := by
    intro n
    induction n with
    | zero => intro x; show (x : Fin 12 → ZMod 3) = _; simp
    | succ n ih =>
      intro x
      rw [pow_succ]
      show ((f ^ n) (f x) : Fin 12 → ZMod 3) = _
      rw [ih, pow_succ, Units.val_mul, ← Matrix.mulVec_mulVec]
  have hg : f ^ 13 ^ 1 = 1 := by
    funext x
    apply Subtype.ext
    rw [pow_one, hfn, show y ^ 13 = 1 from by rw [← hy]; exact pow_orderOf_eq_one y]
    simp
    rfl
  have key := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := 13) (n := 1) hg
  have hfp : Fintype.card (Function.fixedPoints f) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨0, ?_⟩, ?_⟩
    · show f 0 = 0
      apply Subtype.ext
      simp [f]
    · rintro ⟨x, hx⟩
      apply Subtype.ext
      have hx' : f x = x := hx
      have := congrArg Subtype.val hx'
      exact Subtype.ext (hfree _ this)
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  letI : AddCommGroup S := Submodule.addCommGroup S
  letI : Module (ZMod 3) S := Submodule.module S
  have h8' : Module.finrank (ZMod 3) S = 8 := h8
  have hc : Fintype.card S = 3 ^ Module.finrank (ZMod 3) S := by
    rw [@Module.card_eq_pow_finrank (ZMod 3) ↥S _ _ (Submodule.module S) _ _, ZMod.card]
  rw [hfp, hc, h8'] at key
  revert key; decide

/-- If `y` has order `13` and no fixed vector, any `A` commuting with `y` has `mfix A ≠ 8`, since
`3^8 ≢ 1 mod 13`. -/
theorem mfix_ne_eight_of_comm (y A : GL (Fin 12) (ZMod 3)) (hy : orderOf y = 13)
    (hfree : ∀ v : Fin 12 → ZMod 3, (y : Matrix (Fin 12) (Fin 12) (ZMod 3)) *ᵥ v = v → v = 0)
    (hc : A * y = y * A) : mfix A ≠ 8 := by
  rw [mfix_eq_finrank_ker]
  refine finrank_ne_eight_of_stable y hy hfree _ ?_
  have hmem : ∀ v : Fin 12 → ZMod 3, v ∈ LinearMap.ker
      (Matrix.toLin' ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1)) ↔
      (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) *ᵥ v = v := by
    intro v
    simp [LinearMap.mem_ker, Matrix.sub_mulVec, sub_eq_zero]
  intro v hv
  rw [hmem] at hv ⊢
  have := congrArg Units.val hc
  rw [Units.val_mul, Units.val_mul] at this
  rw [Matrix.mulVec_mulVec, this, ← Matrix.mulVec_mulVec, hv]

end CFSG.LeanEval.Ore.M3B
