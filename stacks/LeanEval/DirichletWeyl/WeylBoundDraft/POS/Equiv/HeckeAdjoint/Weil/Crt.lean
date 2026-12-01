module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.Words
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.WordJ
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.Multiplier

set_option maxSynthPendingDepth 3

/-!
# CRT splitting of the Weil representation (BLUEPRINT-POS-PHASE-CRT.md)

Write `N = N' * m` with `m` coprime to `2 N'` (in the application `N' = 2^s`, `m` odd).  The quadratic module
`G_N = Residues (width N) (period N) = ℤ/8N² × (ℤ/4N)²` is the orthogonal sum of a copy of `G_{N'}` and of the
*split* odd module `G_m = ℤ/m² × (ℤ/m)²`.  Instead of building the tensor product we use only the following
consequence of the splitting: with

* `crtProj : G_N →+ G_{N'}` (reduction, with the odd part of the scaling `x ↦ m⁻¹ x`, `z ↦ m⁻¹ z` that makes it an isometry
  on the isotropic-lattice side),
* `crtH = {(x,y,z) | m ∣ x, m ∣ z} ≤ G_N`, (the self-dual isotropic subgroup `H_m` of `G_m` times `G_{N'}`),
* `crtPsi U r = 1_{crtH}(r) · U (crtProj r)`,

one has `ρ_N(ℓ) ∘ crtPsi = m^{2·[ℓ = S]} · crtPsi ∘ ρ_{N'}(ℓ)` for every letter `ℓ` (`T_crtPsi`, `S_crtPsi`), hence for
every word (`wordRho_crtPsi`), and therefore

`κ_N(w) = m^{2(#S - 1)} κ_{N'}(w)`  for every word with lower-left entry prime to `2N`  (`kappaW_crt`),

with **no condition on the intermediate Euclid remainders**.  Consequently the Weil multiplier statement `WeilMultiplier`
for `N' * m` follows from the one for `N'` (`WeilMultiplier.crt`), the Jacobi symbol / `ζ₄` shape coming entirely from
the 2-part.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open UpperHalfPlane TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant TernaryThetaRectangularVectorTranslation
  TernaryThetaRectangularVectorPhase TernaryThetaAffineSourceSpace
open scoped MatrixGroups

namespace Weil

/-- Shorthand for the quadratic module `Residues (width N) (period N)`. -/
abbrev Res (N : ℕ) := Residues (width N) (period N)

section Defs

variable (N' m : ℕ)

lemma crt_dvd_x : 2 * (width N') ^ 2 ∣ 2 * (width (N' * m)) ^ 2 :=
  ⟨m ^ 2, by unfold width; ring⟩

lemma crt_dvd_y : period N' ∣ period (N' * m) := ⟨m, by unfold period; ring⟩

lemma crt_dvd_mx : m ∣ 2 * (width (N' * m)) ^ 2 := ⟨2 * 4 * N' ^ 2 * m, by unfold width; ring⟩

lemma crt_dvd_my : m ∣ period (N' * m) := ⟨4 * N', by unfold period; ring⟩

/-- The inverse of `m` modulo `2 (width N')²` (a natural number representative). -/
def crtInv : ℕ := ((m : ZMod (2 * (width N') ^ 2))⁻¹).val

/-- The projection `G_{N' m} → G_{N'}`: `(x, y, z) ↦ (m⁻¹ x, y, m⁻¹ z)` (reductions; `m⁻¹ = crtInv`). -/
def crtProj : Res (N' * m) →+ Res N' where
  toFun r := ((crtInv N' m : ZMod (2 * (width N') ^ 2)) * ZMod.castHom (crt_dvd_x N' m) _ r.1,
    ZMod.castHom (crt_dvd_y N' m) _ r.2.1,
    (crtInv N' m : ZMod (period N')) * ZMod.castHom (crt_dvd_y N' m) _ r.2.2)
  map_zero' := by simp
  map_add' a b := by ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add]

/-- Reduction mod `m` of `x` and `z`. -/
def crtMod : Res (N' * m) →+ ZMod m × ZMod m where
  toFun r := (ZMod.castHom (crt_dvd_mx N' m) _ r.1, ZMod.castHom (crt_dvd_my N' m) _ r.2.2)
  map_zero' := by simp
  map_add' a b := by ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add]

/-- The subgroup `{(x,y,z) | m ∣ x, m ∣ z}` (`= G_{N'} ⊕ H_m`, `H_m` self-dual isotropic in the odd part). -/
def crtH : AddSubgroup (Res (N' * m)) := (crtMod N' m).ker

/-- The kernel `K` of `crtProj` inside `crtH` (`≅ H_m`). -/
def crtK : AddSubgroup (Res (N' * m)) := crtH N' m ⊓ (crtProj N' m).ker

lemma mem_crtK {k : Res (N' * m)} : k ∈ crtK N' m ↔ k ∈ crtH N' m ∧ crtProj N' m k = 0 := by
  simp [crtK]

instance : DecidablePred (· ∈ crtH N' m) := Classical.decPred _

instance : DecidablePred (· ∈ crtK N' m) := Classical.decPred _

variable [NeZero N'] [NeZero m]

/-- `crtPsi U = 1_{crtH} · (U ∘ crtProj)`. -/
def crtPsi : (Res N' → ℂ) →ₗ[ℂ] (Res (N' * m) → ℂ) where
  toFun U r := if r ∈ crtH N' m then U (crtProj N' m r) else 0
  map_add' U V := by funext r; by_cases h : r ∈ crtH N' m <;> simp [h]
  map_smul' c U := by funext r; by_cases h : r ∈ crtH N' m <;> simp [h]

lemma crtPsi_apply (U : Res N' → ℂ) (r : Res (N' * m)) :
    crtPsi N' m U r = if r ∈ crtH N' m then U (crtProj N' m r) else 0 := rfl

end Defs

section Local

variable {N' m : ℕ} [NeZero N'] [NeZero m]

/-- `m * crtInv ≡ 1 (mod 2 (width N')²)` when `m` is prime to `2N'`. -/
lemma crtInv_spec (h : m.Coprime (2 * N')) : m * crtInv N' m ≡ 1 [MOD 2 * (width N') ^ 2] := by
  have h2 : m.Coprime 2 := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 N') h
  have hc : m.Coprime (2 * (width N') ^ 2) := by
    unfold width
    exact Nat.Coprime.mul_right h2 (Nat.Coprime.pow_right 2 h)
  haveI : NeZero (2 * (width N') ^ 2) := ⟨by unfold width; have := NeZero.ne N'; positivity⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [Nat.cast_mul, crtInv, ZMod.natCast_zmod_val, Nat.cast_one]
  exact ZMod.coe_mul_inv_eq_one m hc

/-- Integral form of `crtInv_spec`: `m * crtInv = 1 + 8 N'² k`. -/
lemma crtInv_int (h : m.Coprime (2 * N')) : ∃ k : ℤ, ((m * crtInv N' m : ℕ) : ℤ) = 1 + 8 * N' ^ 2 * k := by
  have := (Nat.modEq_iff_dvd.1 (crtInv_spec h).symm)
  obtain ⟨k, hk⟩ := this
  refine ⟨k, ?_⟩
  unfold width at hk
  push_cast at hk ⊢
  linarith

/-- Integral lifts of elements of `crtH`. -/
lemma crtH_lift {r : Res (N' * m)} (hr : r ∈ crtH N' m) :
    ∃ (v : Fin 3 → ℤ) (a c : ℤ), residue _ _ v = r ∧ v 0 = m * a ∧ v 2 = m * c := by
  set v := TernaryThetaRectangularCosetArithmetic.representative _ _ r with hv
  have hres : residue _ _ v = r := TernaryThetaRectangularCosetArithmetic.residue_representative _ _ r
  have h0 : crtMod N' m r = 0 := hr
  rw [← hres] at h0
  have e1 : ((v 0 : ℤ) : ZMod m) = 0 := by
    have := congrArg Prod.fst h0
    simpa [crtMod, residue, ZMod.cast_intCast (crt_dvd_mx N' m), ZMod.cast_intCast (crt_dvd_my N' m)] using this
  have e2 : ((v 2 : ℤ) : ZMod m) = 0 := by
    have := congrArg Prod.snd h0
    simpa [crtMod, residue, ZMod.cast_intCast (crt_dvd_mx N' m), ZMod.cast_intCast (crt_dvd_my N' m)] using this
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1 e1
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1 e2
  exact ⟨v, a, c, hres, ha, hc⟩

lemma crtProj_residue (v : Fin 3 → ℤ) :
    crtProj N' m (residue _ _ v) = residue (width N') (period N')
      ![(crtInv N' m : ℤ) * v 0, v 1, (crtInv N' m : ℤ) * v 2] := by
  ext <;> simp [crtProj, residue, ZMod.cast_intCast (crt_dvd_x N' m), ZMod.cast_intCast (crt_dvd_y N' m)]

open Heis TernaryThetaRectangularCosetArithmetic TernaryThetaRectangularVectorPhase TernaryThetaRectangularDual in
lemma sPhase_residue_residue (M N : ℕ) [NeZero M] [NeZero N] (v w : Fin 3 → ℤ) :
    sPhase M N (residue M N v) (residue M N w) = TernaryThetaCosetTranslation.e (Pr M N v w) := by
  rw [sPhase_eq_Pr]
  apply TernaryThetaCosetTranslation.e_eq_of_integral_sub
  obtain ⟨k, hk⟩ := polar_residue_integral M N (representative M N (residue M N v)) v
    (representative M N (residue M N w)) w (residue_representative M N _) (residue_representative M N _)
  refine ⟨k, ?_⟩
  have hPr : ∀ v w, Pr M N v w = ((TernaryThetaPolar.polar (parameter M N v) (parameter M N w) : ℚ) : ℝ) := by
    intro v w
    rw [TernaryThetaRectangularDual.polar_parameter]
    push_cast
    rfl
  rw [hPr, hPr]
  exact_mod_cast hk

open Heis in
lemma tph_crtProj (h : m.Coprime (2 * N')) {r : Res (N' * m)} (hr : r ∈ crtH N' m) :
    tph (N' * m) r = tph N' (crtProj N' m r) := by
  obtain ⟨v, a, c, rfl, h0, h2⟩ := crtH_lift hr
  obtain ⟨k, hk⟩ := crtInv_int h
  rw [crtProj_residue]
  unfold tph
  rw [tPhase_residue, tPhase_residue]
  apply TernaryThetaCosetTranslation.e_eq_of_integral_sub
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hN : (N' : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N'
  have hk' : (m : ℝ) * crtInv N' m = 1 + 8 * N' ^ 2 * k := by exact_mod_cast hk
  have hinv : (crtInv N' m : ℝ) = (1 + 8 * N' ^ 2 * k) / m := by
    field_simp; linarith
  refine ⟨-k * (1 + 4 * N' ^ 2 * k) * a ^ 2 - 2 * N' * k * v 1 * c, ?_⟩
  simp only [Qr, h0, h2, width, period]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
  push_cast
  rw [hinv]
  field_simp
  ring

open Heis TernaryThetaRectangularVectorPhase in
lemma sPhase_crtProj (h : m.Coprime (2 * N')) {r s : Res (N' * m)} (hr : r ∈ crtH N' m)
    (hs : s ∈ crtH N' m) :
    sPhase (width (N' * m)) (period (N' * m)) r s =
      sPhase (width N') (period N') (crtProj N' m r) (crtProj N' m s) := by
  obtain ⟨v, a, c, rfl, h0, h2⟩ := crtH_lift hr
  obtain ⟨v', a', c', rfl, h0', h2'⟩ := crtH_lift hs
  obtain ⟨k, hk⟩ := crtInv_int h
  rw [crtProj_residue, crtProj_residue]
  rw [sPhase_residue_residue, sPhase_residue_residue]
  apply TernaryThetaCosetTranslation.e_eq_of_integral_sub
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hN : (N' : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N'
  have hk' : (m : ℝ) * crtInv N' m = 1 + 8 * N' ^ 2 * k := by exact_mod_cast hk
  have hinv : (crtInv N' m : ℝ) = (1 + 8 * N' ^ 2 * k) / m := by
    field_simp; linarith
  refine ⟨-k * (2 + 8 * N' ^ 2 * k) * a * a' - 2 * N' * k * (v 1 * c' + c * v' 1), ?_⟩
  simp only [Pr, h0, h2, h0', h2', width, period]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
  push_cast
  rw [hinv]
  field_simp
  ring

/-- Cardinality of the source of a surjective hom of finite additive groups. -/
lemma card_eq_card_mul_card_ker {G H : Type*} [AddGroup G] [AddGroup H] (φ : G →+ H)
    (hφ : Function.Surjective φ) : Nat.card G = Nat.card H * Nat.card φ.ker := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker]
  congr 1
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).toEquiv

lemma crtMod_surjective : Function.Surjective (crtMod N' m) := by
  rintro ⟨a, b⟩
  obtain ⟨x, hx⟩ := ZMod.ringHom_surjective (ZMod.castHom (crt_dvd_mx N' m) (ZMod m)) a
  obtain ⟨z, hz⟩ := ZMod.ringHom_surjective (ZMod.castHom (crt_dvd_my N' m) (ZMod m)) b
  exact ⟨(x, 0, z), by simp only [crtMod, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [hx, hz]⟩

lemma crtProj_surjective_H (h : m.Coprime (2 * N')) (t : Res N') : ∃ s ∈ crtH N' m, crtProj N' m s = t := by
  have hinv : (m : ZMod (2 * (width N') ^ 2)) * (crtInv N' m : ZMod (2 * (width N') ^ 2)) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (crtInv_spec h)
    simpa using this
  have hdvd : period N' ∣ 2 * (width N') ^ 2 := ⟨2 * N', by unfold period width; ring⟩
  have hinv' : (m : ZMod (period N')) * (crtInv N' m : ZMod (period N')) = 1 := by
    have := congrArg (ZMod.castHom hdvd (ZMod (period N'))) hinv
    simp only [map_mul, map_natCast, map_one] at this
    exact this
  refine ⟨((((m * t.1.val : ℕ)) : ZMod (2 * (width (N' * m)) ^ 2)), (t.2.1.val : ZMod (period (N' * m))),
    ((m * t.2.2.val : ℕ) : ZMod (period (N' * m)))), ?_, ?_⟩
  · rw [crtH, AddMonoidHom.mem_ker]
    ext <;> simp only [crtMod, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Nat.cast_mul, map_mul, map_natCast,
      ZMod.natCast_self, zero_mul, Prod.fst_zero, Prod.snd_zero]
  · have e1 : (crtInv N' m : ZMod (2 * (width N') ^ 2)) * (m : ZMod (2 * (width N') ^ 2)) = 1 := by
      exact (mul_comm _ _).trans hinv
    have e2 : (crtInv N' m : ZMod (period N')) * (m : ZMod (period N')) = 1 := by
      exact (mul_comm _ _).trans hinv'
    ext <;> simp only [crtProj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Nat.cast_mul, map_mul, map_natCast,
      ZMod.natCast_zmod_val, ← mul_assoc, e1, e2, one_mul, mul_one]

lemma natCard_Res (n : ℕ) [NeZero n] : Nat.card (Res n) = 2 * (2 * n) ^ 2 * (4 * n) * (4 * n) := by
  simp [Res, Residues, Nat.card_prod, Nat.card_zmod, width, period, mul_assoc]

lemma card_crtK (h : m.Coprime (2 * N')) : Nat.card (crtK N' m) = m ^ 2 := by
  let φ : crtH N' m →+ Res N' := (crtProj N' m).comp (crtH N' m).subtype
  have hφ : Function.Surjective φ := by
    intro t
    obtain ⟨s, hs, hst⟩ := crtProj_surjective_H h t
    exact ⟨⟨s, hs⟩, hst⟩
  have h1 := card_eq_card_mul_card_ker φ hφ
  have h2 := card_eq_card_mul_card_ker (crtMod N' m) crtMod_surjective
  have h3 : Nat.card φ.ker = Nat.card (crtK N' m) := by
    refine Nat.card_congr
      { toFun := fun k => ⟨k.1.1, (mem_crtK N' m).2 ⟨k.1.2, k.2⟩⟩
        invFun := fun k => ⟨⟨k.1, ((mem_crtK N' m).1 k.2).1⟩, ((mem_crtK N' m).1 k.2).2⟩
        left_inv := fun k => rfl
        right_inv := fun k => rfl }
  have h4 : Nat.card (Res (N' * m)) = Nat.card (Res N') * m ^ 4 := by
    rw [natCard_Res, natCard_Res]; push_cast; ring
  have h5 : Nat.card (ZMod m × ZMod m) = m ^ 2 := by simp [Nat.card_prod, Nat.card_zmod, sq]
  have h6 : Nat.card (crtMod N' m).ker = Nat.card (crtH N' m) := rfl
  have hpos : 0 < Nat.card (Res N') := by rw [natCard_Res]; have := NeZero.pos N'; positivity
  rw [h5, h6, h1, h3, h4] at h2
  have hm : 0 < m ^ 2 := by have := NeZero.pos m; positivity
  have h7 : m ^ 2 * (Nat.card (Res N') * Nat.card (crtK N' m)) = m ^ 2 * (Nat.card (Res N') * m ^ 2) := by
    rw [← h2]; ring
  exact Nat.eq_of_mul_eq_mul_left hpos (Nat.eq_of_mul_eq_mul_left hm h7)

open TernaryThetaRectangularVectorCharacters in
lemma sPhase_add_right {A N : ℕ} [NeZero A] [NeZero N] (r s t : Residues A N) :
    sPhase A N r (s + t) = sPhase A N r s * sPhase A N r t := by
  simp only [sPhase_character, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

open TernaryThetaRectangularVectorCharacters in
lemma sPhase_zero_right {A N : ℕ} [NeZero A] [NeZero N] (r : Residues A N) :
    sPhase A N r 0 = 1 := by
  simp [sPhase_character]

open TernaryThetaRectangularVectorCharacters in
lemma exists_phase_ne_one (r : Res (N' * m)) (hr : r ∉ crtH N' m) :
    ∃ k ∈ crtK N' m, sPhase (width (N' * m)) (period (N' * m)) r k ≠ 1 := by
  have hm0 := NeZero.pos m
  have hN0 := NeZero.pos N'
  by_cases hx : ZMod.castHom (crt_dvd_mx N' m) (ZMod m) r.1 = 0
  · have hz : ZMod.castHom (crt_dvd_my N' m) (ZMod m) r.2.2 ≠ 0 := by
      intro hz; exact hr (by rw [crtH, AddMonoidHom.mem_ker]; exact Prod.ext hx hz)
    have hz' : ((r.2.2.val : ℕ) : ZMod m) ≠ 0 := by
      intro h0; apply hz
      rw [← ZMod.natCast_zmod_val r.2.2, map_natCast]; exact h0
    obtain ⟨b, hb⟩ : ∃ b : ZMod m, ZMod.stdAddChar (N := m) (((r.2.2.val : ℕ) : ZMod m) * b) ≠ 1 := by
      by_contra hcon
      push Not at hcon
      exact (ZMod.isPrimitive_stdAddChar m hz') (DFunLike.ext _ _ fun b => by
        simpa [AddChar.mulShift_apply] using hcon b)
    refine ⟨(0, ((4 * N' * b.val : ℕ) : ZMod (period (N' * m))), 0), ?_, ?_⟩
    · rw [mem_crtK]
      constructor
      · rw [crtH, AddMonoidHom.mem_ker]
        ext <;> simp only [crtMod, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zero, Prod.fst_zero, Prod.snd_zero]
      · ext <;> simp only [crtProj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zero, mul_zero, Prod.fst_zero,
          Prod.snd_zero, map_natCast]
        have h0 : ((4 * N' * b.val : ℕ) : ZMod (period N')) = 0 := by
          have : (period N') ∣ 4 * N' * b.val := ⟨b.val, by unfold period; ring⟩
          exact (ZMod.natCast_eq_zero_iff _ _).2 this
        exact h0
    · rw [sPhase_character]
      simp only [mul_zero, AddChar.map_zero_eq_one, one_mul, mul_one]
      have e1 : r.2.2 * ((4 * N' * b.val : ℕ) : ZMod (period (N' * m))) =
          (((r.2.2.val * (4 * N' * b.val) : ℕ) : ℤ) : ZMod (period (N' * m))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      have e2 : ((r.2.2.val : ℕ) : ZMod m) * b = (((r.2.2.val * b.val : ℕ) : ℤ) : ZMod m) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      have key : ZMod.stdAddChar (N := period (N' * m))
          (r.2.2 * ((4 * N' * b.val : ℕ) : ZMod (period (N' * m)))) =
          ZMod.stdAddChar (N := m) (((r.2.2.val : ℕ) : ZMod m) * b) := by
        rw [e1, e2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
        congr 1
        have : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
        have : (N' : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
        push_cast; unfold period; field_simp; push_cast; ring
      rw [key]; exact hb
  · have hx' : ((r.1.val : ℕ) : ZMod m) ≠ 0 := by
      intro h0; apply hx
      rw [← ZMod.natCast_zmod_val r.1, map_natCast]; exact h0
    obtain ⟨b, hb⟩ : ∃ b : ZMod m, ZMod.stdAddChar (N := m) (((r.1.val : ℕ) : ZMod m) * b) ≠ 1 := by
      by_contra hcon
      push Not at hcon
      exact (ZMod.isPrimitive_stdAddChar m hx') (DFunLike.ext _ _ fun b => by
        simpa [AddChar.mulShift_apply] using hcon b)
    refine ⟨(((2 * (width N') ^ 2 * m * b.val : ℕ) : ZMod (2 * (width (N' * m)) ^ 2)), 0, 0), ?_, ?_⟩
    · rw [mem_crtK]
      constructor
      · rw [crtH, AddMonoidHom.mem_ker]
        ext <;> simp only [crtMod, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Nat.cast_mul, map_mul, map_natCast,
          ZMod.natCast_self, mul_zero, zero_mul, Prod.fst_zero, Prod.snd_zero, map_zero]
      · ext <;> simp only [crtProj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Nat.cast_mul, map_mul, map_natCast,
          ZMod.natCast_self, mul_zero, zero_mul, Prod.fst_zero, Prod.snd_zero, map_zero]
        have h0 : (2 : ZMod (2 * width N' ^ 2)) * (width N' : ZMod (2 * width N' ^ 2)) ^ 2 = 0 := by
          have := ZMod.natCast_self (2 * width N' ^ 2); push_cast at this; exact this
        simp only [Nat.cast_pow, Nat.cast_ofNat]
        linear_combination ((crtInv N' m : ZMod (2 * width N' ^ 2)) * (m : ZMod (2 * width N' ^ 2)) *
          (b.val : ZMod (2 * width N' ^ 2))) * h0
    · rw [sPhase_character]
      simp only [mul_zero, AddChar.map_zero_eq_one, mul_one]
      have e1 : r.1 * ((2 * width N' ^ 2 * m * b.val : ℕ) : ZMod (2 * (width (N' * m)) ^ 2)) =
          (((r.1.val * (2 * width N' ^ 2 * m * b.val) : ℕ) : ℤ) : ZMod (2 * (width (N' * m)) ^ 2)) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      have e2 : ((r.1.val : ℕ) : ZMod m) * b = (((r.1.val * b.val : ℕ) : ℤ) : ZMod m) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      have key : ZMod.stdAddChar (N := 2 * (width (N' * m)) ^ 2)
          (r.1 * ((2 * width N' ^ 2 * m * b.val : ℕ) : ZMod (2 * (width (N' * m)) ^ 2))) =
          ZMod.stdAddChar (N := m) (((r.1.val : ℕ) : ZMod m) * b) := by
        rw [e1, e2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
        congr 1
        have : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
        have : (N' : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
        push_cast; unfold width; field_simp; push_cast; ring
      rw [key]; exact hb
  
/-- Orthogonality over `K`: `Σ_{k ∈ K} sPhase_N(r, k) = m² · 1_{crtH}(r)`. -/
lemma sum_crtK (h : m.Coprime (2 * N')) (r : Res (N' * m)) :
    ∑ k : Res (N' * m), (if k ∈ crtK N' m then sPhase (width (N' * m)) (period (N' * m)) r k else 0) =
      if r ∈ crtH N' m then (m : ℂ) ^ 2 else 0 := by
  classical
  have hsub : ∑ k : Res (N' * m), (if k ∈ crtK N' m then sPhase (width (N' * m)) (period (N' * m)) r k else 0)
      = ∑ k : crtK N' m, sPhase (width (N' * m)) (period (N' * m)) r k := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun x => by simp) _
  let ψ : AddChar (crtK N' m) ℂ :=
    { toFun := fun k => sPhase (width (N' * m)) (period (N' * m)) r k.1
      map_zero_eq_one' := sPhase_zero_right r
      map_add_eq_mul' := fun a b => sPhase_add_right r a.1 b.1 }
  rw [hsub]
  by_cases hr : r ∈ crtH N' m
  · rw [if_pos hr]
    have : ψ = 1 := by
      ext k
      show sPhase (width (N' * m)) (period (N' * m)) r k.1 = 1
      have hk := (mem_crtK N' m).1 k.2
      rw [sPhase_crtProj h hr hk.1, hk.2, sPhase_zero_right]
    have h2 := AddChar.sum_eq_card_of_eq_one this
    have h3 : (∑ k : crtK N' m, sPhase (width (N' * m)) (period (N' * m)) r k.1) = ∑ a, ψ a := rfl
    rw [h3, h2, ← Nat.card_eq_fintype_card, card_crtK h]
    simp
  · rw [if_neg hr]
    have : ψ ≠ 1 := by
      intro h1
      obtain ⟨k, hk, hne⟩ := exists_phase_ne_one r hr
      have h2 := DFunLike.congr_fun h1 ⟨k, hk⟩
      exact hne (by rw [AddChar.one_apply] at h2; exact h2)
    exact AddChar.sum_eq_zero_of_ne_one this

/-- **(Leaf B)** `S` intertwines `crtPsi`: `S_N (Ψ U) = m² · Ψ (S_{N'} U)`.
Proof sketch (1-2 h given A1, A2): `crtProj` restricted to `crtH` is onto `G_{N'}` with kernel
`K = {r | π r = 0, m ∣ x, m ∣ z} ≅ H_m`, `|K| = m²`.  Split `Σ_{s ∈ crtH}` into the cosets `s₀ + K`.
For `s₀ ∈ crtH`, `Σ_{k ∈ K} sPhase_N(r, s₀ + k) = sPhase_N(r,s₀) Σ_{k∈K} sPhase_N(r,k)`; the character
`k ↦ sPhase_N(r,k)` of `K` is trivial iff `r ∈ crtH` (`K^⊥ = crtH`: `B(r,k) = x x_k/(m ...)+...` is the standard pairing of
`ℤ/m` with itself), giving `m²·1_{crtH}(r)`; for `r ∈ crtH` use A2 to replace `sPhase_N(r,s₀)` by `sPhase_{N'}(π r, π s₀)`. -/
lemma S_crtPsi (h : m.Coprime (2 * N')) (U : Res N' → ℂ) :
    S (N' * m) (crtPsi N' m U) = ((m : ℂ) ^ 2) • crtPsi N' m (S N' U) := by
  classical
  funext r
  change ∑ s, sPhase (width (N' * m)) (period (N' * m)) r s * crtPsi N' m U s =
    (m : ℂ) ^ 2 * crtPsi N' m (S N' U) r
  simp only [crtPsi_apply]
  have hfib : ∀ t : Res N', (∑ s ∈ Finset.univ.filter (fun s => crtProj N' m s = t),
      sPhase (width (N' * m)) (period (N' * m)) r s * (if s ∈ crtH N' m then U (crtProj N' m s) else 0)) =
      U t * (∑ k : Res (N' * m), if k ∈ crtK N' m then sPhase (width (N' * m)) (period (N' * m)) r k else 0) *
        (if r ∈ crtH N' m then sPhase (width N') (period N') (crtProj N' m r) t else 0) := by
    intro t
    obtain ⟨s0, hs0, hts⟩ := crtProj_surjective_H h t
    rw [Finset.sum_filter]
    rw [← Fintype.sum_equiv (Equiv.addLeft s0) (fun k => (if crtProj N' m (s0 + k) = t then
      sPhase (width (N' * m)) (period (N' * m)) r (s0 + k) *
        (if s0 + k ∈ crtH N' m then U (crtProj N' m (s0 + k)) else 0) else 0)) _ (fun _ => rfl)]
    have hterm : ∀ k : Res (N' * m), (if crtProj N' m (s0 + k) = t then
        sPhase (width (N' * m)) (period (N' * m)) r (s0 + k) *
          (if s0 + k ∈ crtH N' m then U (crtProj N' m (s0 + k)) else 0) else 0) =
        (if k ∈ crtK N' m then sPhase (width (N' * m)) (period (N' * m)) r k else 0) *
          (U t * sPhase (width (N' * m)) (period (N' * m)) r s0) := by
      intro k
      rw [map_add, hts, sPhase_add_right]
      by_cases hk : k ∈ crtK N' m
      · obtain ⟨hkH, hk0⟩ := (mem_crtK N' m).1 hk
        have : s0 + k ∈ crtH N' m := add_mem hs0 hkH
        simp [hk, hk0, this]; ring
      · by_cases h0 : crtProj N' m k = 0
        · have : k ∉ crtH N' m := fun hkH => hk ((mem_crtK N' m).2 ⟨hkH, h0⟩)
          have h2 : s0 + k ∉ crtH N' m := fun h2 => this (by simpa using sub_mem h2 hs0)
          simp [hk, h0, h2]
        · simp [hk, h0]
    simp_rw [hterm]
    rw [← Finset.sum_mul, sum_crtK h]
    by_cases hr : r ∈ crtH N' m
    · rw [if_pos hr, if_pos hr, sPhase_crtProj h hr hs0, hts]; ring
    · simp [hr]
  rw [← Finset.sum_fiberwise Finset.univ (crtProj N' m)]
  simp_rw [hfib]
  rw [sum_crtK h]
  by_cases hr : r ∈ crtH N' m
  · simp only [if_pos hr]
    change _ = (m : ℂ) ^ 2 * ∑ t, sPhase (width N') (period N') (crtProj N' m r) t * U t
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  · simp [hr]

lemma T_crtPsi (h : m.Coprime (2 * N')) (U : Res N' → ℂ) :
    T (N' * m) (crtPsi N' m U) = crtPsi N' m (T N' U) := by
  funext r
  change tph (N' * m) r * crtPsi N' m U r = crtPsi N' m (fun r => tph N' r * U r) r
  rw [crtPsi_apply, crtPsi_apply]
  by_cases hr : r ∈ crtH N' m
  · simp [hr, tph_crtProj h hr]
  · simp [hr]

lemma Tinv_crtPsi (h : m.Coprime (2 * N')) (U : Res N' → ℂ) :
    Tinv (N' * m) (crtPsi N' m U) = crtPsi N' m (Tinv N' U) := by
  funext r
  change (tph (N' * m) r)⁻¹ * crtPsi N' m U r = crtPsi N' m (fun r => (tph N' r)⁻¹ * U r) r
  rw [crtPsi_apply, crtPsi_apply]
  by_cases hr : r ∈ crtH N' m
  · simp [hr, tph_crtProj h hr]
  · simp [hr]

/-- `ρ_N(w) ∘ Ψ = m^{2 #S(w)} · Ψ ∘ ρ_{N'}(w)`. -/
theorem wordRho_crtPsi (h : m.Coprime (2 * N')) (w : List Letter) (U : Res N' → ℂ) :
    wordRho (N' * m) w (crtPsi N' m U) =
      ((m : ℂ) ^ 2) ^ (w.count Letter.sL) • crtPsi N' m (wordRho N' w U) := by
  induction w with
  | nil => simp [wordRho]
  | cons l w ih =>
    rcases l with _ | _ | _
    · simp only [wordRho, Letter.rho, LinearMap.comp_apply]
      rw [ih, map_smul, S_crtPsi h, smul_smul, List.count_cons_self, pow_succ ((m : ℂ) ^ 2)]
    · simp only [wordRho, Letter.rho, LinearMap.comp_apply]
      rw [ih, map_smul, T_crtPsi h, List.count_cons_of_ne (by simp)]
    · simp only [wordRho, Letter.rho, LinearMap.comp_apply]
      rw [ih, map_smul, Tinv_crtPsi h, List.count_cons_of_ne (by simp)]

lemma exists_cInv_crt (N : ℕ) [NeZero N] (c : ℤ) (hc : c.natAbs.Coprime (2 * N)) :
    ∃ C : ℤ, (kernelLevel N : ℤ) ∣ c * C - 1 := by
  have hd : kernelLevel N ∣ (2 * N) ^ 5 := ⟨N ^ 3, by unfold kernelLevel; ring⟩
  have h1 : c.natAbs.Coprime (kernelLevel N) :=
    Nat.Coprime.coprime_dvd_right hd (Nat.Coprime.pow_right 5 hc)
  have h2 : IsCoprime c (kernelLevel N : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using h1
  obtain ⟨C, u, hCu⟩ := h2
  exact ⟨C, ⟨-u, by linear_combination hCu⟩⟩

lemma S_apply_zero' {N : ℕ} [NeZero N] (U : Res N → ℂ) : S N U 0 = ∑ t, U t := by
  change ∑ s, sPhase (width N) (period N) 0 s * U s = _
  refine Finset.sum_congr rfl fun s _ => ?_
  have := (wq N).s_zero_left s
  change sPhase (width N) (period N) 0 s = 1 at this
  rw [this, one_mul]

/-- `Σ_s Ψ(δ₀)(s) = m²` (`|H_m| = m²`), a by-product of `S_crtPsi`. -/
lemma sum_crtPsi_delta (h : m.Coprime (2 * N')) :
    ∑ s, crtPsi N' m (Pi.single 0 1) s = (m : ℂ) ^ 2 := by
  have h1 := congrFun (S_crtPsi h (Pi.single 0 1)) 0
  rw [S_apply_zero'] at h1
  rw [h1, Pi.smul_apply, crtPsi_apply, if_pos (zero_mem _), map_zero, S_apply_zero']
  simp

/-- **Odd-part kernel constant.**  For every word `w` whose lower-left entry is prime to `2 N' m`
(no condition on the intermediate Euclid remainders):
`m² · κ_{N' m}(w) = m^{2 #S(w)} · κ_{N'}(w)`, i.e. `κ_{N'm}(w) = m^{2(#S - 1)} κ_{N'}(w)`. -/
theorem kappaW_crt (h : m.Coprime (2 * N')) (w : List Letter)
    (hc : ((wordMat w) 1 0).natAbs.Coprime (2 * (N' * m))) :
    (m : ℂ) ^ 2 * kappaW (N' * m) w = ((m : ℂ) ^ 2) ^ (w.count Letter.sL) * kappaW N' w := by
  have hdet : (wordMat w 0 0) * (wordMat w 1 1) - (wordMat w 0 1) * (wordMat w 1 0) = 1 := by
    have := (wordMat w).det_coe
    rw [Matrix.det_fin_two] at this
    exact this
  obtain ⟨C, hC⟩ := exists_cInv_crt (N' * m) _ hc
  obtain ⟨κ0, hκ0, hκ⟩ := (wq (N' * m)).kernel_of_word (X := wordRho (N' * m) w) hdet
    (wordSign_mul_self w) hC (wordRho_intertwines w)
  have key := congrFun (wordRho_crtPsi h w (Pi.single 0 1)) 0
  rw [hκ, Pi.smul_apply, crtPsi_apply, if_pos (zero_mem _), map_zero] at key
  have hsum : ∑ s, (wq (N' * m)).kern (wordMat w 0 0) (wordMat w 1 1) C (-(wordSign w * C)) 0 s *
      crtPsi N' m (Pi.single 0 1) s = (m : ℂ) ^ 2 := by
    rw [← sum_crtPsi_delta h]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ crtH N' m
    · rw [crtPsi_apply, if_pos hs]
      by_cases h0 : crtProj N' m s = 0
      · have ht : tph (N' * m) s = 1 := by rw [tph_crtProj h hs, h0]; exact (wq N').t_zero
        simp only [Heis.QuadData.kern, (wq _).t_zero, (wq _).s_zero_left, one_zpow, one_mul]
        change tph (N' * m) s ^ (wordMat w 1 1 * C) * _ = _
        rw [ht, one_zpow, one_mul]
      · simp [h0]
    · simp [crtPsi_apply, hs]
  rw [hsum] at key
  have hk : kappaW (N' * m) w = κ0 := hκ0.symm
  rw [hk]
  unfold kappaW
  simp only [smul_eq_mul] at key
  rw [mul_comm]
  exact key

lemma kapEps_crt (h : m.Coprime (2 * N')) (w : List Letter) (ε : ℂ)
    (hc : ((wordMat w) 1 0).natAbs.Coprime (2 * (N' * m))) :
    (m : ℂ) ^ 2 * kapEps (N' * m) w ε = ((m : ℂ) ^ 2) ^ (w.count Letter.sL) * kapEps N' w ε := by
  unfold kapEps
  split_ifs
  · linear_combination ε * kappaW_crt h w hc
  · exact kappaW_crt h w hc

/-- `wordJ` times the normaliser power does not depend on the level (consequence of `wordJ_cpow`). -/
lemma wordJ_mul_normalizer_eq (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] (b : Bool) (w : List Letter) (σ : ℍ) :
    wordJ N₁ b w σ * (TernaryThetaAffineSourceUnitary.normalizer N₁ : ℂ) ^ (w.count Letter.sL) =
      wordJ N₂ b w σ * (TernaryThetaAffineSourceUnitary.normalizer N₂ : ℂ) ^ (w.count Letter.sL) := by
  rw [wordJ_cpow, wordJ_cpow]

/-- **WM for `N' m` from WM for `N'`** (the odd part contributes only the positive constant `m^{2(#S-1)}`;
the Jacobi symbol and `ζ₄` come from the `N'`-statement, which already contains the full lower-left entry). -/
theorem WeilMultiplier.crt (h : m.Coprime (2 * N')) {w : List Letter}
    (hc : ((wordMat w) 1 0).natAbs.Coprime (2 * (N' * m))) (hw : WeilMultiplier N' w) :
    WeilMultiplier (N' * m) w := by
  intro b σ
  obtain ⟨r, hr, e⟩ := hw b σ
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  refine ⟨r * (m : ℝ) ^ (2 * w.count Letter.sL) / (m : ℝ) ^ 2, by positivity, ?_⟩
  have hm2 : (m : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne m)
  have e1 := kapEps_crt h w (epsOf b) hc
  have e2 := wordJ_mul_normalizer_eq (N' * m) N' b w σ
  apply mul_left_cancel₀ hm2
  calc (m : ℂ) ^ 2 * (kapEps (N' * m) w (epsOf b) * wordJ (N' * m) b w σ *
        (TernaryThetaAffineSourceUnitary.normalizer (N' * m) : ℂ) ^ (w.count Letter.sL))
      = ((m : ℂ) ^ 2 * kapEps (N' * m) w (epsOf b)) * (wordJ (N' * m) b w σ *
        (TernaryThetaAffineSourceUnitary.normalizer (N' * m) : ℂ) ^ (w.count Letter.sL)) := by ring
    _ = ((m : ℂ) ^ 2) ^ (w.count Letter.sL) * (kapEps N' w (epsOf b) * wordJ N' b w σ *
        (TernaryThetaAffineSourceUnitary.normalizer N' : ℂ) ^ (w.count Letter.sL)) := by
        rw [e1, e2]; ring
    _ = _ := by
        have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
        rw [e]; push_cast
        field_simp
        ring

end Local

end Weil
end DirichletWeylBound.POS.Equiv
