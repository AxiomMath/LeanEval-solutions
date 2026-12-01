module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib

set_option maxSynthPendingDepth 3

/-!
# Index of `Γ₀(N)` in `SL₂(ℤ)` (Dedekind's formula)

Ported (trimmed) from TauCeti `NumberTheory/ModularForms/CongruenceSubgroups/Basic.lean` (Chris Birkbeck,
Apache 2.0).
-/
@[expose] public section

open Matrix Matrix.SpecialLinearGroup

open scoped MatrixGroups Pointwise

variable {N : ℕ}

namespace Matrix.SpecialLinearGroup

lemma fin_two_mul_sub_mul_eq_one {R : Type*} [CommRing R] (g : SL(2, R)) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.det_coe

@[simp]
theorem map_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {n : Type*} [Fintype n]
    [DecidableEq n] (f : R →+* S) (g : S →+* T) :
    (map (n := n) g).comp (map f) = map (g.comp f) := rfl

@[simp]
lemma inv_apply_one_zero {R : Type*} [CommRing R] (M : SpecialLinearGroup (Fin 2) R) :
    (M⁻¹ : SpecialLinearGroup (Fin 2) R) 1 0 = -(M 1 0) := by
  rw [SL2_inv_expl]
  rfl

@[simp]
lemma inv_apply_one_one {R : Type*} [CommRing R] (M : SpecialLinearGroup (Fin 2) R) :
    (M⁻¹ : SpecialLinearGroup (Fin 2) R) 1 1 = M 0 0 := by
  rw [SL2_inv_expl]
  rfl

end Matrix.SpecialLinearGroup

namespace ZMod

lemma exists_dvd_sub_val_mul (n : ℕ) [NeZero n] (a b : ℤ)
    (hb : IsUnit ((b : ℤ) : ZMod n)) : ∃ j : ZMod n, (n : ℤ) ∣ a - (j.val : ℤ) * b := by
  obtain ⟨u, hu⟩ := hb
  refine ⟨(a : ZMod n) * ↑u⁻¹, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, mul_assoc]
  have hunit : (↑u⁻¹ * ((b : ℤ) : ZMod n) : ZMod n) = 1 := by rw [← hu, Units.inv_mul]
  rw [hunit, mul_one, sub_self]

end ZMod

namespace Int

theorem exists_modEq_and_modEq_of_modEq_gcd {m n x y : ℤ}
    (h : x ≡ y [ZMOD ↑(Int.gcd m n)]) :
    ∃ z : ℤ, z ≡ x [ZMOD m] ∧ z ≡ y [ZMOD n] := by
  rw [Int.modEq_iff_dvd] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨x + m * (Int.gcdA m n * k), ?_, ?_⟩
  · exact Int.modEq_iff_dvd.mpr ⟨-(Int.gcdA m n * k), by ring⟩
  · refine Int.modEq_iff_dvd.mpr ⟨Int.gcdB m n * k, ?_⟩
    have hy : y = x + (↑(Int.gcd m n) : ℤ) * k := by
      calc
        y = (y - x) + x := by ring
        _ = (↑(Int.gcd m n) : ℤ) * k + x := by rw [hk]
        _ = x + (↑(Int.gcd m n) : ℤ) * k := by ring
    rw [hy, Int.gcd_eq_gcd_ab]
    ring

end Int

namespace ZMod

variable {d : ℕ}

theorem intCast_lcm_eq_of_eq_of_eq {a b : ℕ} {x y : ℤ} (ha : (x : ZMod a) = y)
    (hb : (x : ZMod b) = y) : (x : ZMod (Nat.lcm a b)) = y := by
  rw [ZMod.intCast_eq_intCast_iff] at ha hb ⊢
  have hlcm : (↑(Nat.lcm a b) : ℤ) = ↑(Int.lcm (a : ℤ) (b : ℤ)) := by simp [Int.lcm, Nat.lcm]
  rw [hlcm, ← Int.modEq_and_modEq_iff_modEq_lcm]
  exact ⟨ha, hb⟩

end ZMod

namespace Subgroup

variable {G : Type*} [Group G]

-- `Subgroup.index_inf` is now in Mathlib.


theorem relIndex_sup_of_le_normalizer {H N : Subgroup G} (hH : H ≤ normalizer N) :
    H.relIndex (H ⊔ N) = H.relIndex N := by
  -- The inclusion `N → H ⊔ N` induces a bijection on cosets of `H`.
  have hle : N ≤ H ⊔ N := le_sup_right
  have key (x y : N) : QuotientGroup.leftRel (H.subgroupOf N) x y ↔
      QuotientGroup.leftRel (H.subgroupOf (H ⊔ N)) (inclusion hle x) (inclusion hle y) := by
    simp [QuotientGroup.leftRel_apply, mem_subgroupOf]
  refine (Nat.card_congr (Equiv.ofBijective
    (Quotient.map' (inclusion hle) fun x y ↦ (key x y).1) ⟨?_, ?_⟩)).symm
  · refine Quotient.ind' fun x ↦ Quotient.ind' fun y h ↦ ?_
    exact Quotient.sound' ((key x y).2 (Quotient.exact' h))
  · -- Write `g = h * n` with `h ∈ H` and `n ∈ N`: then `g` lies in the coset of `h * n * h⁻¹ ∈ N`.
    rintro ⟨g, hg⟩
    rw [← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right H N hH] at hg
    obtain ⟨h, hh, n, hn, rfl⟩ := hg
    refine ⟨Quotient.mk'' ⟨h * n * h⁻¹, (mem_normalizer_iff.1 (hH hh) n).1 hn⟩,
      Quotient.sound' ?_⟩
    rw [QuotientGroup.leftRel_apply, mem_subgroupOf]
    simpa [mul_assoc] using hh
end Subgroup

section SLStrong

variable {d : ℕ}

private lemma isCoprime_emod {a₁ c₁ : ℤ}
    (hac : IsCoprime (a₁ : ZMod d) (c₁ : ZMod d)) :
    IsCoprime (c₁ : ZMod d) ((a₁ % c₁ : ℤ) : ZMod d) := by
  have h : (a₁ % c₁ : ℤ) = a₁ + c₁ * (-(a₁ / c₁)) := by rw [Int.emod_def]; ring
  rw [h]
  push_cast
  exact hac.symm.add_mul_left_right _
/-- Coprime residues modulo `d` lift to coprime integers: if `a` and `c` are coprime in
`ZMod d`, there are integers `a₀`, `c₀` reducing to `a`, `c` with `IsCoprime a₀ c₀`. -/
theorem IsCoprime.exists_int_lifts {a c : ZMod d}
    (hac : IsCoprime a c) :
    ∃ a₀ c₀ : ℤ, (a₀ : ZMod d) = a ∧ (c₀ : ZMod d) = c ∧ IsCoprime a₀ c₀ := by
  obtain ⟨a₁, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨c₁, rfl⟩ := ZMod.intCast_surjective c
  suffices h : ∀ n, ∀ a₁ c₁ : ℤ, c₁.natAbs ≤ n →
      IsCoprime (a₁ : ZMod d) (c₁ : ZMod d) →
      ∃ a₀ c₀ : ℤ, (a₀ : ZMod d) = a₁ ∧ (c₀ : ZMod d) = c₁ ∧ IsCoprime a₀ c₀ from
    h c₁.natAbs a₁ c₁ le_rfl hac
  have zero_case : ∀ a₁ : ℤ, IsCoprime (a₁ : ZMod d) 0 →
      ∃ a₀ c₀ : ℤ,
        (a₀ : ZMod d) = a₁ ∧ (c₀ : ZMod d) = 0 ∧ IsCoprime a₀ c₀ := by
    intro a₁ hac
    have hunit : IsUnit (a₁ : ZMod d) := by rwa [isCoprime_zero_right] at hac
    rw [ZMod.coe_int_isUnit_iff_isCoprime] at hunit
    exact ⟨a₁, d, rfl, by simp, hunit.symm⟩
  intro n
  induction n with
  | zero =>
    intro a₁ c₁ hle hac
    have hc₁ : c₁ = 0 := by omega
    subst hc₁
    simpa using zero_case a₁ (by simpa using hac)
  | succ n ih =>
    intro a₁ c₁ hle hac
    by_cases hc₁ : c₁ = 0
    · subst hc₁; simpa using zero_case a₁ (by simpa using hac)
    obtain ⟨c₀, r₀, hc₀, hr₀, hcop⟩ := ih c₁ (a₁ % c₁)
      (Nat.lt_succ_iff.mp ((EuclideanDomain.remainder_lt a₁ hc₁).trans_le hle)) (isCoprime_emod hac)
    refine ⟨r₀ + a₁ / c₁ * c₀, c₀, ?_, hc₀, hcop.symm.add_mul_right_left _⟩
    conv_rhs => rw [← Int.emod_add_ediv_mul a₁ c₁]
    push_cast
    rw [hr₀, hc₀]

namespace Matrix.SpecialLinearGroup

variable {R : Type*} [CommRing R]

@[simp]
lemma inv_apply_zero_zero (M : SpecialLinearGroup (Fin 2) R) :
    (M⁻¹ : SpecialLinearGroup (Fin 2) R) 0 0 = M 1 1 := by
  rw [SL2_inv_expl]
  rfl

@[simp]
lemma inv_apply_zero_one (M : SpecialLinearGroup (Fin 2) R) :
    (M⁻¹ : SpecialLinearGroup (Fin 2) R) 0 1 = -(M 0 1) := by
  rw [SL2_inv_expl]
  rfl

private lemma mul_apply_one_zero (M g : SpecialLinearGroup (Fin 2) R) :
    (M * g) 1 0 = M 1 0 * g 0 0 + M 1 1 * g 1 0 := by
  simp [coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mul_apply_zero_zero (M g : SpecialLinearGroup (Fin 2) R) :
    (M * g) 0 0 = M 0 0 * g 0 0 + M 0 1 * g 1 0 := by
  simp [coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma inv_mul_one_zero_eq_zero
    (M g : SpecialLinearGroup (Fin 2) R)
    (h0 : M 0 0 = g 0 0) (h1 : M 1 0 = g 1 0) : (M⁻¹ * g) 1 0 = 0 := by
  rw [mul_apply_one_zero, inv_apply_one_zero, inv_apply_one_one, ← h0, ← h1]
  ring

private lemma inv_mul_zero_zero_eq_one
    (M g : SpecialLinearGroup (Fin 2) R)
    (h0 : M 0 0 = g 0 0) (h1 : M 1 0 = g 1 0) : (M⁻¹ * g) 0 0 = 1 := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 :=
    fin_two_mul_sub_mul_eq_one M
  rw [mul_apply_zero_zero, inv_apply_zero_zero, inv_apply_zero_one, ← h0, ← h1]
  linear_combination hdet

/-- An element of `SL₂(ℤ/dℤ)` with first column `(1, 0)` is upper unitriangular, and lifts
to `SL₂(ℤ)` as a transvection, by lifting its upper-right entry. -/
private lemma exists_map_eq_of_col_eq (h : SpecialLinearGroup (Fin 2) (ZMod d))
    (h00 : h 0 0 = 1) (h10 : h 1 0 = 0) :
    ∃ τ : SpecialLinearGroup (Fin 2) ℤ,
      SpecialLinearGroup.map (Int.castRingHom (ZMod d)) τ = h := by
  obtain ⟨t₀, ht₀⟩ := ZMod.intCast_surjective (h 0 1)
  have h11 : h 1 1 = 1 := by
    have hdet := fin_two_mul_sub_mul_eq_one h
    rw [h00, h10] at hdet
    linear_combination hdet
  refine ⟨transvection (by decide : (0 : Fin 2) ≠ 1) t₀, ?_⟩
  ext i j
  simp only [map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
    transvection_coe]
  fin_cases i <;> fin_cases j <;> simp [h00, h10, h11, ht₀]

/-- **Strong approximation for `SL₂` over `ℤ`**: the reduction map `SL₂(ℤ) → SL₂(ℤ/dℤ)` is
surjective. -/
theorem map_intCast_zmod_surjective :
    Function.Surjective (SpecialLinearGroup.map (Int.castRingHom (ZMod d)) :
      SpecialLinearGroup (Fin 2) ℤ →* SpecialLinearGroup (Fin 2) (ZMod d)) := by
  intro g
  obtain ⟨a₀, c₀, ha₀, hc₀, hcop⟩ := (g.isCoprime_col 0).exists_int_lifts
  obtain ⟨σ, hσ0, hσ1⟩ := hcop.exists_SL2_col (0 : Fin 2)
  set M := SpecialLinearGroup.map (Int.castRingHom (ZMod d)) σ with hMdef
  have hentry : ∀ i j, M i j = ((σ i j : ℤ) : ZMod d) := fun i j => by
    rw [hMdef]
    simp only [map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
  have hcol0 : M 0 0 = g 0 0 := by rw [hentry, hσ0, ha₀]
  have hcol1 : M 1 0 = g 1 0 := by rw [hentry, hσ1, hc₀]
  obtain ⟨τ, hτ⟩ := exists_map_eq_of_col_eq (M⁻¹ * g)
    (inv_mul_zero_zero_eq_one M g hcol0 hcol1) (inv_mul_one_zero_eq_zero M g hcol0 hcol1)
  exact ⟨σ * τ, by rw [map_mul, ← hMdef, hτ, mul_inv_cancel_left]⟩


/-- **Strong approximation for `SL₂` at two coprime moduli**: for coprime `d` and `d'`, the joint
reduction `SL₂(ℤ) → SL₂(ℤ/dℤ) × SL₂(ℤ/d'ℤ)` is surjective. So a prescribed reduction modulo `d`
and a prescribed reduction modulo `d'` are realized simultaneously by a single integral matrix. -/
theorem map_intCast_zmod_prod_surjective {d d' : ℕ} (hcop : d.Coprime d') :
    Function.Surjective
      ((map (Int.castRingHom (ZMod d))).prod (map (Int.castRingHom (ZMod d'))) :
        SL(2, ℤ) →* SL(2, ZMod d) × SL(2, ZMod d')) := by
  -- `map_intCast_zmod_surjective` is the one-modulus statement, applied here at `d * d'`: the
  -- Chinese remainder theorem glues the pair of targets into one matrix over `ZMod (d * d')`,
  -- whose determinant is `1` because it is `1` in each factor separately.
  rintro ⟨A, B⟩
  set e := ZMod.chineseRemainder hcop with hE
  -- The two targets, glued entrywise into a single matrix over `ZMod (d * d')`.
  set C : Matrix (Fin 2) (Fin 2) (ZMod (d * d')) :=
    .of fun i j => e.symm (A i j, B i j) with hC
  -- `e` carries `C.det` to the determinant of the glued matrix, and each coordinate ring hom
  -- carries that to the determinant of the corresponding target, which is `1`.
  have hfst : (RingHom.fst (ZMod d) (ZMod d')).mapMatrix (e.mapMatrix C) =
      (A : Matrix (Fin 2) (Fin 2) (ZMod d)) := by ext i j; simp [hC]
  have hsnd : (RingHom.snd (ZMod d) (ZMod d')).mapMatrix (e.mapMatrix C) =
      (B : Matrix (Fin 2) (Fin 2) (ZMod d')) := by ext i j; simp [hC]
  have hdet : C.det = 1 := by
    refine e.injective ?_
    rw [map_one, e.map_det]
    -- each coordinate projection is a ring hom (`RingHom.coe_fst`/`coe_snd` name the identity
    -- with `Prod.fst`/`Prod.snd`), so `RingHom.map_det` applies to it
    have hp1 : ∀ x : ZMod d × ZMod d', x.1 = RingHom.fst (ZMod d) (ZMod d') x :=
      fun x => congrFun RingHom.coe_fst.symm x
    have hp2 : ∀ x : ZMod d × ZMod d', x.2 = RingHom.snd (ZMod d) (ZMod d') x :=
      fun x => congrFun RingHom.coe_snd.symm x
    have h1 : ((e.mapMatrix C).det).1 = 1 := by
      rw [hp1, RingHom.map_det, hfst, A.det_coe]
    have h2 : ((e.mapMatrix C).det).2 = 1 := by
      rw [hp2, RingHom.map_det, hsnd, B.det_coe]
    exact Prod.ext h1 h2
  obtain ⟨γ, hγ⟩ := map_intCast_zmod_surjective (d := d * d') ⟨C, hdet⟩
  -- Reading the glued matrix back off in each factor is applying a ring hom to an integer cast.
  have hentry : ∀ i j, ((γ i j : ℤ) : ZMod (d * d')) = e.symm (A i j, B i j) := fun i j => by
    have := congrArg (fun M : SL(2, ZMod (d * d')) => M i j) hγ
    simpa only [map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply, hC, Matrix.of_apply,
      Int.coe_castRingHom] using this
  -- the two prescribed reductions, read off together: `e` is a ring hom, so `map_intCast`
  -- carries the class of an integer modulo `d * d'` to the pair of its classes, and cancelling
  -- `e` against `e.symm` in `hentry` then gives both components at once
  have hpair : ∀ i j, ((((γ i j : ℤ) : ZMod d)), (((γ i j : ℤ) : ZMod d'))) = (A i j, B i j) :=
    fun i j => by
      rw [show ((((γ i j : ℤ) : ZMod d)), (((γ i j : ℤ) : ZMod d'))) =
          e (((γ i j : ℤ) : ZMod (d * d'))) from by rw [hE, map_intCast]; rfl,
        hentry i j, RingEquiv.apply_symm_apply]
  refine ⟨γ, Prod.ext ?_ ?_⟩
  · ext i j
    simpa only [MonoidHom.prod_apply, map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
      Int.coe_castRingHom] using congrArg Prod.fst (hpair i j)
  · ext i j
    simpa only [MonoidHom.prod_apply, map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
      Int.coe_castRingHom] using congrArg Prod.snd (hpair i j)

/-- **Entrywise kernel test**: `γ ∈ SL(ι, ℤ)` lies in the principal congruence subgroup of level
`N`, the kernel of reduction modulo `N`, iff it is congruent to the identity modulo `N`
entrywise. -/
theorem mem_ker_map_intCast_zmod_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {γ : SpecialLinearGroup ι ℤ} :
    γ ∈ (map (Int.castRingHom (ZMod N))).ker ↔
      ∀ i j, (N : ℤ) ∣ (γ : Matrix ι ι ℤ) i j - if i = j then 1 else 0 := by
  simp [SpecialLinearGroup.ext_iff, Matrix.one_apply, apply_ite,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, sub_eq_zero]

end Matrix.SpecialLinearGroup

end SLStrong

namespace CongruenceSubgroup

/-- `Γ₁` is antitone in the level: if `M ∣ N` then `Γ₁(N) ≤ Γ₁(M)`, since reducing the
congruences `a ≡ d ≡ 1`, `c ≡ 0` modulo `N` along `ZMod N → ZMod M` gives them modulo `M`. -/
theorem Gamma1_le_Gamma1_of_dvd {M N : ℕ} (h : M ∣ N) : Gamma1 N ≤ Gamma1 M := by
  intro A hA
  rw [Gamma1_mem] at hA ⊢
  exact ⟨by simpa [map_intCast, map_one, map_zero] using congr_arg (ZMod.castHom h (ZMod M)) hA.1,
    by simpa [map_intCast, map_one, map_zero] using congr_arg (ZMod.castHom h (ZMod M)) hA.2.1,
    by simpa [map_intCast, map_one, map_zero] using congr_arg (ZMod.castHom h (ZMod M)) hA.2.2⟩

/-- `Γ` is antitone in the level: if `M ∣ N` then `Γ(N) ≤ Γ(M)`. Reduction modulo `M` factors
through reduction modulo `N`, so a matrix congruent to the identity modulo `N` is congruent to
the identity modulo `M`. `CongruenceSubgroup.Gamma1_le_Gamma1_of_dvd` and
`CongruenceSubgroup.Gamma0_le_Gamma0_of_dvd` are the corresponding statements for the other
two families. -/
theorem Gamma_le_Gamma_of_dvd {M N : ℕ} (h : M ∣ N) : Gamma N ≤ Gamma M := fun A hA ↦
  Gamma_mem'.mpr <| by
    -- `ℤ` is initial, so reduction mod `M` *is* reduction mod `N` followed by `ZMod N → ZMod M`
    rw [show (Int.castRingHom (ZMod M) : ℤ →+* ZMod M) =
        (ZMod.castHom h (ZMod M)).comp (Int.castRingHom (ZMod N)) from Subsingleton.elim _ _,
      ← Matrix.SpecialLinearGroup.map_comp, MonoidHom.comp_apply, Gamma_mem'.mp hA, map_one]

/-- `Γ(N) ≤ Γ₁(N)`: the principal congruence subgroup sits inside `Γ₁(N)`, since the three
congruences `a ≡ 1`, `d ≡ 1`, `c ≡ 0` that `Γ₁(N)` imposes are three of the four that `Γ(N)`
does. -/
theorem Gamma_le_Gamma1 (N : ℕ) : Gamma N ≤ Gamma1 N := fun _ hA ↦
  (Gamma1_mem _ _).mpr ⟨(Gamma_mem.mp hA).1, (Gamma_mem.mp hA).2.2.2, (Gamma_mem.mp hA).2.2.1⟩

/-- `Γ(N) ≤ Γ₀(N)`: the principal congruence subgroup sits inside `Γ₀(N)`, along the chain
`Γ(N) ≤ Γ₁(N) ≤ Γ₀(N)`. -/
theorem Gamma_le_Gamma0 (N : ℕ) : Gamma N ≤ Gamma0 N :=
  (Gamma_le_Gamma1 N).trans (Gamma1_in_Gamma0 N)

/-- **`Γ₀(N)` membership as an integer divisibility.** `CongruenceSubgroup.Gamma0_mem` states it
as a congruence in `ZMod N`; this is the same fact with the congruence already discharged into
`(N : ℤ) ∣ A 1 0`, which is the form a proof needs whenever it wants to name the quotient.

It holds at every level, `N = 0` included, where both sides say `A 1 0 = 0`. -/
theorem mem_Gamma0_iff_dvd {N : ℕ} {A : SL(2, ℤ)} : A ∈ Gamma0 N ↔ (N : ℤ) ∣ A 1 0 :=
  Gamma0_mem.trans (ZMod.intCast_zmod_eq_zero_iff_dvd _ N)

/-- A matrix of `Γ₀(L)`, for `N * M ∣ L` and `M * M ∣ L`, has lower-left entry `M * M * c` with
`N ∣ M * c`.

It holds for every `M`, `M = 0` included, where `M * M ∣ L` forces `L = 0`. -/
theorem exists_eq_mul_mul_of_mem_Gamma0 {M N L : ℕ} (hNL : N * M ∣ L)
    (hML : M * M ∣ L) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 L) :
    ∃ c : ℤ, γ 1 0 = M * M * c ∧ (N : ℤ) ∣ M * c := by
  obtain ⟨x, hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  obtain ⟨y, rfl⟩ := hML
  refine ⟨y * x, by rw [hx]; push_cast; ring, ?_⟩
  have hNy : N ∣ M * y := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    have : M * N ∣ M * (M * y) := by simpa [mul_comm N M, mul_assoc] using hNL
    exact (Nat.mul_dvd_mul_iff_left hM).mp this
  have := (Int.natCast_dvd_natCast.mpr hNy).mul_right x
  push_cast at this
  simpa [mul_assoc] using this

/-- `Γ₀` is antitone in the level: if `M ∣ N` then `Γ₀(N) ≤ Γ₀(M)`. -/
theorem Gamma0_le_Gamma0_of_dvd {M N : ℕ} (h : M ∣ N) : Gamma0 N ≤ Gamma0 M := by
  intro A hA
  rw [Gamma0_mem] at hA ⊢
  simpa [map_intCast, map_one, map_zero] using congr_arg (ZMod.castHom h (ZMod M)) hA

/-- **`Γ₁(N)` is the fibre of `Gamma0Map` over `1`.** A matrix lies in `Γ₁(N)` exactly when it
lies in `Γ₀(N)` and its lower-right entry is `1` modulo `N`; the congruence `a ≡ 1` that
`CongruenceSubgroup.Gamma1_mem` also asks for is then forced by the determinant. This is the
form in which membership is checked whenever a construction produces a `Γ₀(N)` matrix and
controls only its lower-right entry. -/
theorem mem_Gamma1_iff {γ : SL(2, ℤ)} :
    γ ∈ Gamma1 N ↔ γ ∈ Gamma0 N ∧ ((γ 1 1 : ℤ) : ZMod N) = 1 :=
  ⟨fun h ↦ ⟨Gamma1_in_Gamma0 N h, (Gamma1_mem N γ).mp h |>.2.1⟩,
    fun ⟨h₀, h₁⟩ ↦ (Gamma1_mem N γ).mpr ((Gamma1_to_Gamma0_mem ⟨γ, h₀⟩).mp h₁)⟩

/-- **`Γ₁(N)` membership is exactly two divisibilities on the lower row**, `(N : ℤ) ∣ c` and
`(N : ℤ) ∣ d - 1`: `mem_Gamma1_iff` with both conditions read in `ℤ`, as `mem_Gamma0_iff_dvd` reads
`Gamma0_mem`. The congruence `a ≡ 1` is forced by the determinant, so it is omitted. Integer
divisibilities are the form an explicitly constructed matrix has; `mem_Gamma1_of_dvd_lowerRow` is
the unbundled `mpr`. -/
theorem mem_Gamma1_iff_dvd_lowerRow {γ : SL(2, ℤ)} :
    γ ∈ Gamma1 N ↔ (N : ℤ) ∣ γ 1 0 ∧ (N : ℤ) ∣ γ 1 1 - 1 :=
  mem_Gamma1_iff.trans <| mem_Gamma0_iff_dvd.and <| eq_comm.trans <| by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_one]

/-- **`Γ₁(N)` membership from two divisibilities on the lower row**, the `mpr` direction of
`mem_Gamma1_iff_dvd_lowerRow` with the conjunction unbundled — the shape a construction that has
just built an explicit matrix wants to apply. When the two divisibilities arrive as one conjunction,
pass it to `mem_Gamma1_iff_dvd_lowerRow.mpr` directly rather than destructuring it. -/
theorem mem_Gamma1_of_dvd_lowerRow {γ : SL(2, ℤ)} (h10 : (N : ℤ) ∣ γ 1 0)
    (h11 : (N : ℤ) ∣ γ 1 1 - 1) : γ ∈ Gamma1 N :=
  mem_Gamma1_iff_dvd_lowerRow.mpr ⟨h10, h11⟩

/-- **Two matrices lie in one right coset of `Γ₁(N)` exactly when their lower rows agree modulo
`N`**: `A * B⁻¹ ∈ Γ₁(N)` if and only if `(N : ℤ) ∣ c_A - c_B` and `(N : ℤ) ∣ d_A - d_B`. So the
right cosets `Γ₁(N) \ SL(2, ℤ)` are read off from lower rows modulo `N`; at `B = 1` this is
`mem_Gamma1_iff_dvd_lowerRow`. -/
theorem mul_inv_mem_Gamma1_iff_dvd_sub {A B : SL(2, ℤ)} :
    A * B⁻¹ ∈ Gamma1 N ↔ (N : ℤ) ∣ A 1 0 - B 1 0 ∧ (N : ℤ) ∣ A 1 1 - B 1 1 := by
  have hB := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one B
  have h10 : (A * B⁻¹) 1 0 = A 1 0 * B 1 1 - A 1 1 * B 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    ring
  have h11 : (A * B⁻¹) 1 1 = -(A 1 0 * B 0 1) + A 1 1 * B 0 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  rw [mem_Gamma1_iff_dvd_lowerRow, h10, h11]
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨⟨x * B 0 0 + y * B 1 0, ?_⟩, ⟨x * B 0 1 + y * B 1 1, ?_⟩⟩
    · linear_combination B 0 0 * hx + B 1 0 * hy - A 1 0 * hB
    · linear_combination B 0 1 * hx + B 1 1 * hy - A 1 1 * hB
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨⟨x * B 1 1 - y * B 1 0, ?_⟩, ⟨y * B 0 0 - x * B 0 1, ?_⟩⟩
    · linear_combination B 1 1 * hx - B 1 0 * hy
    · linear_combination B 0 0 * hy - B 0 1 * hx + hB

/-- If `σ ∈ SL₂(ℤ)` carries an integral matrix that is `!![1, *; 0, *]` modulo `N` to another
such matrix, then `σ ∈ Γ₁(N)`: the first column of `σ B = B'` gives `σ₀₀ ≡ 1` and `σ₁₀ ≡ 0`,
and the determinant then gives `σ₁₁ ≡ 1`. -/
theorem mem_Gamma1_of_mul_eq {σ : SL(2, ℤ)} {B B' : Matrix (Fin 2) (Fin 2) ℤ}
    (hσB : (σ : Matrix (Fin 2) (Fin 2) ℤ) * B = B')
    (hB00 : ((B 0 0 : ℤ) : ZMod N) = 1) (hB10 : ((B 1 0 : ℤ) : ZMod N) = 0)
    (hB'00 : ((B' 0 0 : ℤ) : ZMod N) = 1) (hB'10 : ((B' 1 0 : ℤ) : ZMod N) = 0) :
    σ ∈ Gamma1 N := by
  have e00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ ((M 0 0 : ℤ) : ZMod N)) hσB
  have e10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ ((M 1 0 : ℤ) : ZMod N)) hσB
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e00 e10
  push_cast at e00 e10
  rw [hB00, hB10, hB'00] at e00
  rw [hB00, hB10, hB'10] at e10
  have hσdet := congrArg (Int.cast : ℤ → ZMod N) σ.fin_two_mul_sub_mul_eq_one
  push_cast at hσdet
  have hσ00 : ((σ 0 0 : ℤ) : ZMod N) = 1 := by simpa using e00
  have hσ10 : ((σ 1 0 : ℤ) : ZMod N) = 0 := by simpa using e10
  exact (Gamma1_mem N σ).mpr ⟨hσ00, by simpa [hσ00, hσ10] using hσdet, hσ10⟩

/-- **The diagonal entries of a `Γ₀(M)` matrix are mutually inverse modulo `M`**: the determinant
identity `ad - bc = 1` with the `bc` term killed by `M ∣ c`. It refines
`CongruenceSubgroup.isUnit_intCast_apply_zero_zero_of_mem_Gamma0` by naming the inverse. -/
theorem intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0 {M : ℕ}
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) :
    ((γ 0 0 : ℤ) : ZMod M) * ((γ 1 1 : ℤ) : ZMod M) = 1 := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 :=
    Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
  have h := congrArg (Int.cast : ℤ → ZMod M) hdet
  push_cast at h
  rw [Gamma0_mem.mp hγ] at h
  linear_combination h

/-- The upper-left entry of a `Γ₀(N)` matrix is a unit modulo `N`: the determinant is one
and the lower-left entry vanishes modulo `N`, so `ad ≡ 1`. -/
theorem isUnit_intCast_apply_zero_zero_of_mem_Gamma0 {N : ℕ} {σ : SL(2, ℤ)} (hσ : σ ∈ Gamma0 N) :
    IsUnit ((σ.1 0 0 : ℤ) : ZMod N) := by
  have h10 : ((σ.1 1 0 : ℤ) : ZMod N) = 0 := Gamma0_mem.mp hσ
  have hdet : σ.1 0 0 * σ.1 1 1 - σ.1 0 1 * σ.1 1 0 = 1 :=
    Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one σ
  have hcast := congrArg (fun z : ℤ ↦ (z : ZMod N)) hdet
  push_cast at hcast
  rw [h10, mul_zero, sub_zero] at hcast
  exact IsUnit.of_mul_eq_one _ hcast

/-- **The first column of a `Γ₀(N)` matrix collapses under a natural-number shear**:
`a + j c ≡ a` modulo `N` for every `j : ℕ`, because `c ≡ 0`. Stated with the casts already
distributed, since that — not the cast of the sum — is the `simp` normal form. -/
@[simp] theorem intCast_apply_zero_zero_add_natCast_mul_apply_one_zero_of_mem_Gamma0 {N : ℕ}
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (j : ℕ) :
    ((γ 0 0 : ℤ) : ZMod N) + (j : ZMod N) * ((γ 1 0 : ℤ) : ZMod N) = ((γ 0 0 : ℤ) : ZMod N) := by
  rw [Gamma0_mem.mp hγ, mul_zero, add_zero]

/-- **The sheared entry is still a unit**, for every `j : ℕ`: it *is* the upper-left entry modulo
`N`, which `isUnit_intCast_apply_zero_zero_of_mem_Gamma0` knows to be a unit. -/
theorem isUnit_intCast_apply_zero_zero_add_natCast_mul_apply_one_zero_of_mem_Gamma0 {N : ℕ}
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (j : ℕ) :
    IsUnit (((γ 0 0 + (j : ℕ) * γ 1 0 : ℤ) : ZMod N)) := by
  have h : ((γ 0 0 + (j : ℕ) * γ 1 0 : ℤ) : ZMod N) = ((γ 0 0 : ℤ) : ZMod N) := by
    push_cast
    exact intCast_apply_zero_zero_add_natCast_mul_apply_one_zero_of_mem_Gamma0 hγ j
  rw [h]
  exact isUnit_intCast_apply_zero_zero_of_mem_Gamma0 hγ


/-! ## The index of `Γ₀(pᵏ)`

The coset representatives of `Γ₀(p)` in `SL₂(ℤ)` are `TʲS` for `0 ≤ j < p` together with the
identity, giving `[SL₂(ℤ) : Γ₀(p)] = p + 1`; the relative index of `Γ₀(p^(k+1))` in `Γ₀(pᵏ)`
is `p` via lower-unitriangular representatives, and the tower multiplies to
`[SL₂(ℤ) : Γ₀(pᵏ)] = p^(k-1)(p + 1)` for prime `p` and `k ≥ 1` — the degree count of
Shimura, Theorem 3.24. -/

section BaseCase

open ModularGroup

private lemma TjS_00 (j : ℤ) : (T ^ j * S).1 0 0 = j := by
  simp [coe_T_zpow, coe_S]

private lemma TjS_10 (j : ℤ) : (T ^ j * S).1 1 0 = 1 := by
  simp [coe_S]

private lemma TjS_inv_10 (j : ℤ) : ((T ^ j * S)⁻¹).1 1 0 = -1 := by
  rw [inv_apply_one_zero, TjS_10]

private lemma TjS_inv_11 (j : ℤ) : ((T ^ j * S)⁻¹).1 1 1 = j := by
  rw [inv_apply_one_one, TjS_00]


private lemma TjS_inv_mul_10 (j : ℤ) (σ : SL(2, ℤ)) :
    ((T ^ j * S)⁻¹ * σ).1 1 0 = j * σ.1 1 0 - σ.1 0 0 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [TjS_inv_10, TjS_inv_11]
  ring

private lemma rep_diff_10 (i j : ℤ) :
    ((T ^ j * S)⁻¹ * (T ^ i * S)).1 1 0 = j - i := by
  rw [TjS_inv_mul_10, TjS_10, TjS_00]
  ring

variable (p : ℕ) (hp : Nat.Prime p)
include hp

private def Gamma0Rep (j : Fin (p + 1)) : SL(2, ℤ) :=
  if j.val < p then T ^ (j.val : ℤ) * S else 1

private lemma Gamma0_prime_index_inj :
    Function.Injective (fun j : Fin (p + 1) ↦ QuotientGroup.mk (Gamma0Rep p j) :
      Fin (p + 1) → SL(2, ℤ) ⧸ (Gamma0 p)) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hf
  rw [QuotientGroup.eq, Gamma0_mem] at hf
  simp only [Gamma0Rep] at hf
  split_ifs at hf with h1 h2
  · rw [rep_diff_10, ZMod.intCast_zmod_eq_zero_iff_dvd] at hf
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hf (by omega)
    exact Fin.mk_eq_mk.mpr (by omega)
  · rw [mul_one, TjS_inv_10] at hf
    exact absurd hf (by norm_num)
  · rw [inv_one, one_mul, TjS_10] at hf
    exact absurd hf (by norm_num)
  · exact Fin.mk_eq_mk.mpr (by omega)

private lemma Gamma0_prime_index_surj :
    Function.Surjective (fun j : Fin (p + 1) ↦ QuotientGroup.mk (Gamma0Rep p j) :
      Fin (p + 1) → SL(2, ℤ) ⧸ (Gamma0 p)) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro x
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
  by_cases h : ((σ.1 1 0 : ℤ) : ZMod p) = 0
  · refine ⟨⟨p, p.lt_succ_self⟩, ?_⟩
    rw [QuotientGroup.eq, Gamma0_mem]
    simpa [Gamma0Rep] using h
  · have hunit : IsUnit ((σ.1 1 0 : ℤ) : ZMod p) := by
      have : Fact (Nat.Prime p) := ⟨hp⟩
      obtain ⟨j, hj⟩ : ∃ j : ZMod p, j * ((σ.1 1 0 : ℤ) : ZMod p) = 1 :=
        Finite.surjective_of_injective (mul_left_injective₀ h) 1
      exact IsUnit.of_mul_eq_one _ (by rwa [mul_comm] at hj)
    obtain ⟨j₀, hj₀⟩ := ZMod.exists_dvd_sub_val_mul p (σ.1 0 0) (σ.1 1 0) hunit
    refine ⟨⟨j₀.val, Nat.lt_succ_of_lt (ZMod.val_lt j₀)⟩, ?_⟩
    rw [QuotientGroup.eq, mem_Gamma0_iff_dvd]
    simp only [Gamma0Rep, ZMod.val_lt j₀, ite_true]
    rwa [TjS_inv_mul_10, dvd_sub_comm]

/-- `[SL₂(ℤ) : Γ₀(p)] = p + 1` for prime `p`. -/
theorem Gamma0_prime_index : (Gamma0 p).index = p + 1 :=
  Nat.card_eq_of_equiv_fin (Equiv.ofBijective _
    ⟨Gamma0_prime_index_inj p hp, Gamma0_prime_index_surj p hp⟩).symm

end BaseCase

/-- The upper-triangular subgroup `Γ₀(0)` has infinite index, represented by zero in `ℕ`. -/
@[simp]
theorem Gamma0_zero_index : (Gamma0 0).index = 0 := by
  by_contra h
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (Gamma0 0).index
  have hdvd := Subgroup.index_dvd_of_le (Gamma0_le_Gamma0_of_dvd (dvd_zero p))
  rw [Gamma0_prime_index p hp] at hdvd
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hdvd
  omega

section InductiveStep

variable (p : ℕ)

private def lowerTriRep (k : ℕ) (c : Fin p) : SL(2, ℤ) :=
  ⟨!![1, 0; (c : ℤ) * (p : ℤ) ^ k, 1], by simp [det_fin_two_of]⟩

private lemma lowerTriRep_mem_Gamma0 (k : ℕ) (c : Fin p) :
    lowerTriRep p k c ∈ Gamma0 (p ^ k) := by
  rw [Gamma0_mem]
  have hentry : ((lowerTriRep p k c) 1 0 : ℤ) = (c : ℤ) * ((p ^ k : ℕ) : ℤ) := by
    simp [lowerTriRep]
  rw [hentry, Int.cast_mul]
  exact mul_eq_zero_of_right _ (by exact_mod_cast ZMod.natCast_self (p ^ k))

private lemma lowerTriRep_diff_entry (k : ℕ) (c₁ c₂ : Fin p) :
    ((lowerTriRep p k c₁)⁻¹ * lowerTriRep p k c₂).1 1 0 =
    ((c₂ : ℤ) - (c₁ : ℤ)) * (p : ℤ) ^ k := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [inv_apply_one_zero, inv_apply_one_one]
  simp [lowerTriRep]
  ring

private lemma lowerTriRep_inv_mul_10 (k : ℕ) (c : Fin p) (σ : SL(2, ℤ)) :
    ((lowerTriRep p k c)⁻¹ * σ).1 1 0 = σ.1 1 0 - (c : ℤ) * (p : ℤ) ^ k * σ.1 0 0 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [inv_apply_one_zero, inv_apply_one_one]
  simp [lowerTriRep]
  ring

private def relindexRep (k : ℕ) (c : Fin p) : ↥(Gamma0 (p ^ k)) :=
  ⟨lowerTriRep p k c, lowerTriRep_mem_Gamma0 p k c⟩

variable (hp : 0 < p)
include hp

private lemma Gamma0_relindex_step_inj (k : ℕ) :
    Function.Injective (fun c : Fin p ↦
      (QuotientGroup.mk (relindexRep p k c) :
        ↥(Gamma0 (p ^ k)) ⧸ (Gamma0 (p ^ (k + 1))).subgroupOf (Gamma0 (p ^ k)))) := by
  intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hf
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_Gamma0_iff_dvd] at hf
  simp only [relindexRep, InvMemClass.coe_inv, MulMemClass.coe_mul] at hf
  rw [lowerTriRep_diff_entry p, Nat.cast_pow, pow_succ,
    mul_comm ((↑c₂ : ℤ) - ↑c₁) ((p : ℤ) ^ k),
    mul_dvd_mul_iff_left (pow_ne_zero k (Int.natCast_ne_zero.mpr hp.ne'))] at hf
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hf (by omega)
  exact Fin.mk_eq_mk.mpr (by omega)

private lemma Gamma0_relindex_step_surj (k : ℕ) (hk : 0 < k) :
    Function.Surjective (fun c : Fin p ↦
      (QuotientGroup.mk (relindexRep p k c) :
        ↥(Gamma0 (p ^ k)) ⧸ (Gamma0 (p ^ (k + 1))).subgroupOf (Gamma0 (p ^ k)))) := by
  have : NeZero p := ⟨hp.ne'⟩
  intro x
  obtain ⟨⟨σ, hσ_K⟩, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨q, hq⟩ : (↑(p ^ k) : ℤ) ∣ σ.1 1 0 := by
    rwa [← mem_Gamma0_iff_dvd]
  push_cast at hq
  have h00_unit : IsUnit ((σ.1 0 0 : ℤ) : ZMod p) :=
    isUnit_intCast_apply_zero_zero_of_mem_Gamma0
      (mem_Gamma0_iff_dvd.mpr (hq ▸ dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') q))
  obtain ⟨c₀, hc₀⟩ := ZMod.exists_dvd_sub_val_mul p q (σ.1 0 0) h00_unit
  refine ⟨⟨c₀.val, ZMod.val_lt c₀⟩, ?_⟩
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simp only [relindexRep, InvMemClass.coe_inv, MulMemClass.coe_mul]
  rw [mem_Gamma0_iff_dvd, lowerTriRep_inv_mul_10, hq, pow_succ]
  push_cast
  calc (p : ℤ) ^ k * (p : ℤ)
      ∣ (p : ℤ) ^ k * (q - ↑c₀.val * σ.1 0 0) := mul_dvd_mul_left _ hc₀
    _ = (p : ℤ) ^ k * q - ↑c₀.val * (p : ℤ) ^ k * σ.1 0 0 := by ring

/-- `[Γ₀(pᵏ) : Γ₀(p^(k+1))] = p` for any positive base `p` and `k ≥ 1`. -/
theorem Gamma0_relIndex_pow_succ (k : ℕ) (hk : 0 < k) :
    (Gamma0 (p ^ (k + 1))).relIndex (Gamma0 (p ^ k)) = p :=
  Nat.card_eq_of_equiv_fin (Equiv.ofBijective _
    ⟨Gamma0_relindex_step_inj p hp k, Gamma0_relindex_step_surj p hp k hk⟩).symm

end InductiveStep

/-- `[SL₂(ℤ) : Γ₀(pᵏ)] = p^(k-1) * (p + 1)` for prime `p` and `k ≥ 1`. -/
theorem Gamma0_prime_power_index (p : ℕ) (hp : Nat.Prime p) (k : ℕ) (hk : 0 < k) :
    (Gamma0 (p ^ k)).index = p ^ (k - 1) * (p + 1) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using Gamma0_prime_index p hp
  | succ m hm ih =>
    rw [Nat.add_sub_cancel,
      ← Subgroup.relIndex_mul_index (Gamma0_le_Gamma0_of_dvd (pow_dvd_pow p m.le_succ)),
      Gamma0_relIndex_pow_succ p hp.pos m hm, ih, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hm]

/-! ### The Chinese-remainder decomposition `Γ(gcd a b) = Γ(a) ⊔ Γ(b)` -/

/-- Entries of a `Γ(N)` matrix agree with the identity's modulo `N`. -/
private lemma intCast_apply_modEq_one_of_mem_Gamma (N : ℕ) (γ : SL(2, ℤ))
    (hγ : γ ∈ Gamma N) (i j : Fin 2) :
    ((1 : SL(2, ℤ)) i j : ℤ) ≡ (γ i j : ℤ) [ZMOD (N : ℤ)] := by
  rw [Gamma_mem'] at hγ
  have h := congr_fun₂ (congr_arg Subtype.val hγ) i j
  simp only [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.SpecialLinearGroup.coe_one, Int.coe_castRingHom] at h
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa [Matrix.one_apply] using h.symm

/-- A lift chosen modulo `lcm a b` reduces correctly modulo any divisor of it. -/
private lemma map_apply_of_dvd_lcm {a b : ℕ}
    (M : Matrix (Fin 2) (Fin 2) ℤ) (β : SL(2, ℤ))
    (hβ : (↑(Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (Nat.lcm a b))) β) :
        Matrix (Fin 2) (Fin 2) (ZMod (Nat.lcm a b))) =
      M.map (Int.castRingHom (ZMod (Nat.lcm a b))))
    {m : ℕ} (hm : m ∣ Nat.lcm a b) (i j : Fin 2) :
    (↑(Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m)) β) :
        Matrix (Fin 2) (Fin 2) (ZMod m)) i j = ((M i j : ℤ) : ZMod m) := by
  have hentry : (((β : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod (Nat.lcm a b)) =
      ((M i j : ℤ) : ZMod (Nat.lcm a b)) := by
    have := congr_fun₂ hβ i j
    simpa only [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
      Matrix.map_apply, Int.coe_castRingHom] using this
  have := congr_arg (ZMod.castHom hm (ZMod m)) hentry
  simpa only [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
    Int.coe_castRingHom, map_intCast] using this

/-- **A `2 × 2` integer matrix congruent to the identity modulo `a` and to a matrix of
`SL(2, ℤ)` modulo `b` has determinant congruent to `1` modulo `lcm a b`.** -/
private lemma det_fin_two_modEq_one_lcm {a b : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ} {γ : SL(2, ℤ)}
    (hMa : ∀ i j, M i j ≡ ((1 : SL(2, ℤ)) i j : ℤ) [ZMOD (a : ℤ)])
    (hMb : ∀ i j, M i j ≡ (γ i j : ℤ) [ZMOD (b : ℤ)]) :
    M 0 0 * M 1 1 - M 0 1 * M 1 0 ≡ 1 [ZMOD ↑(Nat.lcm a b)] := by
  -- reduction is a ring map, so it carries determinants to determinants (`RingHom.map_det`),
  -- and every matrix of `SL(2, ℤ)` has determinant `1`; the two moduli then differ only in
  -- which matrix `M` is compared against
  have key : ∀ (n : ℕ) (g : SL(2, ℤ)), (∀ i j, M i j ≡ (g i j : ℤ) [ZMOD (n : ℤ)]) →
      M 0 0 * M 1 1 - M 0 1 * M 1 0 ≡ 1 [ZMOD (n : ℤ)] := by
    intro n g hM
    have hmap : (Int.castRingHom (ZMod n)).mapMatrix M =
        (Int.castRingHom (ZMod n)).mapMatrix (g : Matrix (Fin 2) (Fin 2) ℤ) := by
      ext i j
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hM i j)
    have hdet := congr_arg Matrix.det hmap
    rw [← RingHom.map_det, ← RingHom.map_det, g.prop] at hdet
    rw [← ZMod.intCast_eq_intCast_iff, ← Matrix.det_fin_two]
    simpa using hdet
  -- `Int.modEq_and_modEq_iff_modEq_lcm` is stated for `Int.lcm`, so the `Nat.lcm` modulus
  -- has to be renamed before it applies.
  have hlcm : (↑(Nat.lcm a b) : ℤ) = ↑(Int.lcm (a : ℤ) (b : ℤ)) := by simp [Int.lcm, Nat.lcm]
  rw [hlcm, ← Int.modEq_and_modEq_iff_modEq_lcm]
  exact ⟨key a 1 hMa, key b γ hMb⟩

/-- **A lift realising `M` modulo `lcm a b` splits `γ` across the two levels.** If `β` reduces
to `M` modulo `lcm a b`, and `M` is congruent to the identity modulo `a` and to `γ` modulo `b`,
then `β ∈ Γ(a)` and `β⁻¹γ ∈ Γ(b)`. -/
private lemma mem_Gamma_and_inv_mul_mem_Gamma_of_map_eq {a b : ℕ}
    {M : Matrix (Fin 2) (Fin 2) ℤ} {β γ : SL(2, ℤ)}
    (hβ : (↑(Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (Nat.lcm a b))) β) :
        Matrix (Fin 2) (Fin 2) (ZMod (Nat.lcm a b))) =
      M.map (Int.castRingHom (ZMod (Nat.lcm a b))))
    (hMa : ∀ i j, M i j ≡ ((1 : SL(2, ℤ)) i j : ℤ) [ZMOD (a : ℤ)])
    (hMb : ∀ i j, M i j ≡ (γ i j : ℤ) [ZMOD (b : ℤ)]) :
    β ∈ Gamma a ∧ β⁻¹ * γ ∈ Gamma b := by
  have hzM : ∀ i j : Fin 2,
      (M i j : ZMod a) = ((1 : SL(2, ℤ)) i j : ZMod a) ∧
      (M i j : ZMod b) = (γ i j : ZMod b) := fun i j =>
    ⟨(ZMod.intCast_eq_intCast_iff _ _ _).mpr (hMa i j),
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hMb i j)⟩
  refine ⟨?_, ?_⟩
  · rw [Gamma_mem']
    ext i j
    rw [map_apply_of_dvd_lcm M β hβ (Nat.dvd_lcm_left a b) i j, (hzM i j).1]
    simp [Matrix.one_apply]
  · rw [Gamma_mem', map_mul, map_inv]
    have hβ_b : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod b)) β =
        Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod b)) γ := by
      ext i j
      rw [map_apply_of_dvd_lcm M β hβ (Nat.dvd_lcm_right a b) i j, (hzM i j).2]
      simp
    rw [hβ_b]
    exact inv_mul_cancel _

/-- **The Chinese remainder theorem lifts a matrix of `Γ(gcd a b)` simultaneously.** For
`γ ∈ Γ(gcd a b)` there is an integer matrix congruent to the identity modulo `a` and to `γ`
modulo `b`. -/
private lemma exists_matrix_modEq_one_modEq_of_mem_Gamma_gcd {a b : ℕ} {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma (Nat.gcd a b)) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ i j, M i j ≡ ((1 : SL(2, ℤ)) i j : ℤ) [ZMOD (a : ℤ)]) ∧
        ∀ i j, M i j ≡ (γ i j : ℤ) [ZMOD (b : ℤ)] := by
  have hcompat : ∀ i j : Fin 2,
      ((1 : SL(2, ℤ)) i j : ℤ) ≡ (γ i j : ℤ) [ZMOD ↑(Int.gcd (a : ℤ) (b : ℤ))] := by
    -- `Int.gcd` of two casts is the `Nat.gcd` of the naturals; the two spellings of the
    -- modulus are equal but not syntactically interchangeable.
    have hgcd : (↑(Int.gcd (a : ℤ) (b : ℤ)) : ℤ) = ↑(Nat.gcd a b) := by simp [Int.gcd]
    rw [hgcd]
    exact intCast_apply_modEq_one_of_mem_Gamma _ γ hγ
  choose z hza hzb using fun i j => Int.exists_modEq_and_modEq_of_modEq_gcd (hcompat i j)
  exact ⟨Matrix.of z, hza, hzb⟩

/-- **Shimura, Lemma 3.28.** `Γ(gcd a b) = Γ(a) ⊔ Γ(b)`: the join of two principal congruence
subgroups is the principal congruence subgroup of the gcd.

The inclusion `⊇` is antitonicity. For `⊆`, lift `γ ∈ Γ(gcd a b)` entrywise: its entries agree
with the identity's modulo `gcd a b`, so the Chinese remainder theorem supplies a matrix `M`
congruent to `1` modulo `a` and to `γ` modulo `b`. Strong approximation
(`map_intCast_zmod_surjective`) realises `M mod lcm a b` by an actual `β ∈ SL₂(ℤ)`, and then
`β ∈ Γ(a)` while `β⁻¹γ ∈ Γ(b)`, so `γ = β · (β⁻¹γ)`. -/
theorem Gamma_gcd_eq_sup (a b : ℕ) : Gamma (Nat.gcd a b) = Gamma a ⊔ Gamma b := by
  -- a zero level contributes `Γ(0) = ⊥` and drops out of both sides
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Gamma_zero_bot]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [Gamma_zero_bot]
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero (Nat.lcm a b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  refine le_antisymm ?_ (sup_le (Gamma_le_Gamma_of_dvd (Nat.gcd_dvd_left a b))
    (Gamma_le_Gamma_of_dvd (Nat.gcd_dvd_right a b)))
  have : (Gamma a).Normal := Gamma_normal a
  intro γ hγ
  rw [Subgroup.mem_sup_of_normal_left]
  obtain ⟨M, hMa, hMb⟩ := exists_matrix_modEq_one_modEq_of_mem_Gamma_gcd hγ
  have hM_det : (M.map (Int.castRingHom (ZMod (Nat.lcm a b)))).det = 1 := by
    simp only [Matrix.det_fin_two, Matrix.map_apply, Int.coe_castRingHom]
    have h := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (det_fin_two_modEq_one_lcm hMa hMb)
    push_cast at h ⊢
    exact_mod_cast h
  obtain ⟨β, hβ⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective
    ⟨M.map (Int.castRingHom (ZMod (Nat.lcm a b))), hM_det⟩
  obtain ⟨hβ_a, hβ_b⟩ :=
    mem_Gamma_and_inv_mul_mem_Gamma_of_map_eq (congr_arg Subtype.val hβ) hMa hMb
  exact ⟨β, hβ_a, β⁻¹ * γ, hβ_b, by group⟩

/-- **Strong approximation along a coprime level.** For coprime `d` and `d'`, the principal
congruence subgroup `Γ(d')` still surjects onto `SL₂(ℤ/dℤ)`: imposing a congruence condition at
`d'` costs nothing at `d`. -/
theorem exists_mem_Gamma_map_intCast_zmod_eq {d d' : ℕ} (hcop : Nat.Coprime d d')
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod d)) :
    ∃ γ ∈ Gamma d', Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod d)) γ = A := by
  -- the two-modulus lift at `(A, 1)`: the second component says exactly `γ ∈ Γ(d')`
  obtain ⟨γ, hγ⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_prod_surjective hcop (A, 1)
  rw [MonoidHom.prod_apply, Prod.mk.injEq] at hγ
  exact ⟨γ, Gamma_mem'.mpr hγ.2, hγ.1⟩

/-! ### Entry congruences in `Γ₀` -/

/-- **The level hypothesis of the factorisation at a divided level.** For `δ ∈ Γ₀(N / p)` with
`p ∣ N`, `N = p (N / p)` divides `p δ₁₀`, because `N / p ∣ δ₁₀`. -/
theorem intCast_mul_apply_one_zero_eq_zero_of_mem_Gamma0_div {p N : ℕ} (hpN : p ∣ N) {δ : SL(2, ℤ)}
    (hδ : δ ∈ Gamma0 (N / p)) : (((p : ℤ) * δ 1 0 : ℤ) : ZMod N) = 0 := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ?_
  have hpNp : (N : ℤ) = (p : ℤ) * ((N / p : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hpN).symm
  rw [hpNp]
  exact mul_dvd_mul_left _ (mem_Gamma0_iff_dvd.mp hδ)

/-- **The entry equation reads as a congruence at any level where `c` vanishes.** If a
factorisation gives `α 1 1 = δ 1 1 - δ 1 0 * k`, then modulo a level `M` with `δ ∈ Γ₀(M)` the
lower-right entry of `α` is that of `δ`. -/
theorem intCast_apply_one_one_eq_of_mem_Gamma0_of_eq {M : ℕ} {δ α : SL(2, ℤ)} (hδ : δ ∈ Gamma0 M)
    {k : ℤ} (h : (α 1 1 : ℤ) = δ 1 1 - δ 1 0 * k) :
    ((α 1 1 : ℤ) : ZMod M) = ((δ 1 1 : ℤ) : ZMod M) := by
  rw [h]
  push_cast
  rw [Gamma0_mem.mp hδ]
  ring
/-- **`Γ(lcm a b) = Γ(a) ⊓ Γ(b)`**: a matrix is congruent to the identity modulo two levels
exactly when it is modulo their least common multiple. -/
theorem Gamma_lcm_eq_inf (a b : ℕ) : Gamma (Nat.lcm a b) = Gamma a ⊓ Gamma b := by
  refine le_antisymm (le_inf (Gamma_le_Gamma_of_dvd (Nat.dvd_lcm_left a b))
    (Gamma_le_Gamma_of_dvd (Nat.dvd_lcm_right a b))) fun γ hγ ↦ ?_
  obtain ⟨ha, hb⟩ := Subgroup.mem_inf.mp hγ
  rw [Gamma_mem] at ha hb ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using ZMod.intCast_lcm_eq_of_eq_of_eq (y := 1) (by simpa using ha.1) (by simpa using hb.1)
  · simpa using ZMod.intCast_lcm_eq_of_eq_of_eq (y := 0) (by simpa using ha.2.1)
      (by simpa using hb.2.1)
  · simpa using ZMod.intCast_lcm_eq_of_eq_of_eq (y := 0) (by simpa using ha.2.2.1)
      (by simpa using hb.2.2.1)
  · simpa using ZMod.intCast_lcm_eq_of_eq_of_eq (y := 1) (by simpa using ha.2.2.2)
      (by simpa using hb.2.2.2)

/-- **`Γ(a b) = Γ(a) ⊓ Γ(b)` for coprime `a` and `b`**: `Gamma_lcm_eq_inf` at coprime levels. -/
theorem Gamma_mul_eq_inf_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    Gamma (a * b) = Gamma a ⊓ Gamma b := by
  rw [← hab.lcm_eq_mul, Gamma_lcm_eq_inf]

/-- **`Γ₀(lcm a b) = Γ₀(a) ⊓ Γ₀(b)`**: the lower-left entry is divisible by `lcm a b` exactly
when it is divisible by both `a` and `b`. -/
theorem Gamma0_lcm_eq_inf (a b : ℕ) : Gamma0 (Nat.lcm a b) = Gamma0 a ⊓ Gamma0 b := by
  ext γ
  simp only [Subgroup.mem_inf, mem_Gamma0_iff_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]

/-- **`Γ₀(a b) = Γ₀(a) ⊓ Γ₀(b)` for coprime `a` and `b`**: `Gamma0_lcm_eq_inf` at coprime
levels. -/
theorem Gamma0_mul_eq_inf_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    Gamma0 (a * b) = Gamma0 a ⊓ Gamma0 b := by
  rw [← hab.lcm_eq_mul, Gamma0_lcm_eq_inf]

/-! ### The index of `Γ₀(N)` at every level -/

/-- At level one every matrix lies in `Γ₀(1)`. -/
@[simp]
theorem Gamma0_one_top : Gamma0 1 = ⊤ :=
  eq_top_iff.mpr fun γ _ ↦ mem_Gamma0_iff_dvd.mpr (by simp)

/-- For coprime levels `a` and `b`, `Γ₀(a)` has the same index in `Γ₀(b)` as in `SL₂(ℤ)`:
`[Γ₀(b) : Γ₀(a) ⊓ Γ₀(b)] = [SL₂(ℤ) : Γ₀(a)]`. -/
theorem Gamma0_relIndex_Gamma0_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    (Gamma0 a).relIndex (Gamma0 b) = (Gamma0 a).index := by
  -- a zero level forces the other level to be `1`, where `Γ₀(1) = ⊤`
  rcases eq_or_ne a 0 with rfl | ha
  · obtain rfl := Nat.coprime_zero_left _ |>.mp hab
    simp
  have : NeZero a := ⟨ha⟩
  have : (Gamma b).Normal := Gamma_normal b
  -- `Γ(a) ⊔ Γ(b) = Γ(1) = ⊤` and `Γ(a) ≤ Γ₀(a)`, so `Γ₀(a)` and `Γ(b)` generate everything
  have hsup : Gamma0 a ⊔ Gamma b = ⊤ := top_unique <| by
    rw [← Gamma_one_top, ← hab.gcd_eq_one, Gamma_gcd_eq_sup]
    exact sup_le_sup_right (Gamma_le_Gamma0 a) _
  have hΓ : (Gamma0 a).relIndex (Gamma b) = (Gamma0 a).index := by
    rw [← Subgroup.relIndex_sup_of_le_normalizer Subgroup.le_normalizer_of_normal, hsup,
      Subgroup.relIndex_top_right]
  have hne : (Gamma0 a).relIndex ⊤ ≠ 0 := by
    rw [Subgroup.relIndex_top_right]
    exact Subgroup.FiniteIndex.index_ne_zero
  refine le_antisymm ?_ ?_
  · rw [← Subgroup.relIndex_top_right]
    exact Subgroup.relIndex_le_of_le_right le_top hne
  · rw [← hΓ]
    exact Subgroup.relIndex_le_of_le_right (Gamma_le_Gamma0 b)
      (Subgroup.relIndex_ne_zero_trans hne (by simp))

/-- **The index of `Γ₀` is multiplicative in the level.** For coprime `a` and `b`,
`[SL₂(ℤ) : Γ₀(a b)] = [SL₂(ℤ) : Γ₀(a)] · [SL₂(ℤ) : Γ₀(b)]`. -/
theorem Gamma0_index_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    (Gamma0 (a * b)).index = (Gamma0 a).index * (Gamma0 b).index := by
  rw [Gamma0_mul_eq_inf_of_coprime hab, Subgroup.index_inf,
    Gamma0_relIndex_Gamma0_of_coprime hab]

/-- **The index of `Γ₀(N)`**, as a product over the prime factorization of the level:
`[SL₂(ℤ) : Γ₀(N)] = ∏_{pᵏ ∥ N} p^(k-1) (p + 1)` for `N ≠ 0`.

The proof is adapted from Mathlib's `Nat.totient_eq_prod_factorization`. -/
theorem Gamma0_index_eq_prod_factorization {N : ℕ} (hN : N ≠ 0) :
    (Gamma0 N).index = N.factorization.prod fun p k ↦ p ^ (k - 1) * (p + 1) := by
  rw [Nat.multiplicative_factorization (fun n ↦ (Gamma0 n).index)
    (fun _ _ ↦ Gamma0_index_mul_of_coprime) (by simp) hN]
  refine Finsupp.prod_congr fun p hp ↦ ?_
  exact Gamma0_prime_power_index p (Nat.prime_of_mem_primeFactors hp) _
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))

/-- **Dedekind's formula for the index of `Γ₀(N)`**:
`[SL₂(ℤ) : Γ₀(N)] = N ∏_{p ∣ N} (1 + 1/p)`, with the denominators cleared.

At level zero both sides vanish, since `Γ₀(0)` has infinite index.
The proof is adapted from Mathlib's `Nat.totient_mul_prod_primeFactors`. -/
theorem Gamma0_index_mul_prod_primeFactors {N : ℕ} :
    (Gamma0 N).index * ∏ p ∈ N.primeFactors, p = N * ∏ p ∈ N.primeFactors, (p + 1) := by
  by_cases hN : N = 0
  · simp [hN]
  rw [Gamma0_index_eq_prod_factorization hN]
  conv_rhs => arg 1; rw [← Nat.prod_factorization_pow_eq_self hN]
  simp only [Nat.prod_primeFactors_prod_factorization, ← Finsupp.prod_mul]
  refine Finsupp.prod_congr (M := ℕ) (N := ℕ) fun p hp ↦ ?_
  rw [Finsupp.mem_support_iff, ← zero_lt_iff] at hp
  rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hp]

end CongruenceSubgroup
