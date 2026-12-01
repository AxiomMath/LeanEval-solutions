module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.MS.LieC.Rank

/-!
# Large elementary abelian subgroups of `PGL_d(K)`: group-theoretic lemmas

Central-extension commutator computations used to bound the degree of an alternating group
embedded in `PGL_d(K)`.
-/

@[expose] public section

namespace NikolovSegal.MS.PSL.IsoCount

section GroupLemmas

variable {G : Type*} [Group G]

/-- The commutator `[a s, b t]` of two elements is unchanged by multiplying them by central
elements `s`, `t`. -/
theorem central_conj_mul (a b s t : G) (hs : s ∈ Subgroup.center G) (ht : t ∈ Subgroup.center G) :
    (a * s) * (b * t) * (a * s)⁻¹ * (b * t)⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  have key : ∀ z ∈ Subgroup.center G, (∀ x y : G, x * (z * y) = z * (x * y)) ∧
      ∀ x : G, x * z = z * x := fun z hz =>
    ⟨fun x y => by rw [← mul_assoc, Subgroup.mem_center_iff.mp hz x, mul_assoc],
      fun x => Subgroup.mem_center_iff.mp hz x⟩
  obtain ⟨s1, s2⟩ := key s hs
  obtain ⟨t1, t2⟩ := key t ht
  obtain ⟨si1, si2⟩ := key s⁻¹ (Subgroup.inv_mem _ hs)
  obtain ⟨ti1, ti2⟩ := key t⁻¹ (Subgroup.inv_mem _ ht)
  simp only [mul_inv_rev, mul_assoc]
  simp only [s1]
  simp only [si1]
  simp only [inv_mul_cancel_left, mul_inv_cancel_left]
  simp only [t1]
  simp only [ti1]
  simp only [inv_mul_cancel_left, mul_inv_cancel_left]

/-- Commutators of lifts: if `X ^ ℓ` is central (`ℓ` odd), `[X, W]` is central, and some `Y`
inverts `X` and centralizes `W` modulo the center, then `X` and `W` commute. -/
theorem commute_of_inv_conj (X W Y s t : G) {ℓ : ℕ} (hℓ : Odd ℓ)
    (hX : X ^ ℓ ∈ Subgroup.center G) (hc : X * W * X⁻¹ * W⁻¹ ∈ Subgroup.center G)
    (hs : s ∈ Subgroup.center G) (ht : t ∈ Subgroup.center G)
    (hYX : Y * X * Y⁻¹ = X⁻¹ * s) (hYW : Y * W * Y⁻¹ = W * t) : X * W = W * X := by
  set l := X * W * X⁻¹ * W⁻¹ with hl
  have hcen := Subgroup.mem_center_iff.mp hc
  have h3 : Y * l * Y⁻¹ = l := by rw [hcen Y, mul_inv_cancel_right]
  have h4 : Y * l * Y⁻¹ = X⁻¹ * W * X * W⁻¹ := by
    have : Y * l * Y⁻¹ = (Y * X * Y⁻¹) * (Y * W * Y⁻¹) * (Y * X * Y⁻¹)⁻¹ * (Y * W * Y⁻¹)⁻¹ := by
      rw [hl]; group
    rw [this, hYX, hYW, central_conj_mul _ _ _ _ hs ht]; group
  have h5 : l = l⁻¹ := by
    calc l = X * l * X⁻¹ := by rw [hcen X, mul_inv_cancel_right]
      _ = X * (X⁻¹ * W * X * W⁻¹) * X⁻¹ := by rw [← h4, h3]
      _ = l⁻¹ := by rw [hl]; group
  have h6 : l * l = 1 := by
    nth_rewrite 2 [h5]
    exact mul_inv_cancel l
  have h7 : ∀ n : ℕ, X ^ n * W = l ^ n * (W * X ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hlc : ∀ k : ℕ, X * l ^ k = l ^ k * X := fun k =>
        (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hc k) X)
      have hXW : X * W = l * (W * X) := by rw [hl]; group
      calc X ^ (n + 1) * W = X * (X ^ n * W) := by rw [pow_succ', mul_assoc]
        _ = X * (l ^ n * (W * X ^ n)) := by rw [ih]
        _ = l ^ n * (X * W) * X ^ n := by rw [← mul_assoc, ← mul_assoc, hlc]; group
        _ = l ^ (n + 1) * (W * X ^ (n + 1)) := by
          rw [hXW, pow_succ, pow_succ']; group
  have h8 : l ^ ℓ = 1 := by
    have := h7 ℓ
    rw [← Subgroup.mem_center_iff.mp hX W] at this
    have h9 : l ^ ℓ * (W * X ^ ℓ) = 1 * (W * X ^ ℓ) := by rw [one_mul]; exact this.symm
    exact mul_right_cancel h9
  obtain ⟨n, rfl⟩ := hℓ
  have h10 : l ^ (2 * n + 1) = l := by
    rw [pow_succ, pow_mul, sq, h6, one_pow, one_mul]
  have : l = 1 := by rw [← h10, h8]
  have h11 : X * W * X⁻¹ * W⁻¹ = 1 := this
  calc X * W = X * W * X⁻¹ * W⁻¹ * (W * X) := by group
    _ = W * X := by rw [h11, one_mul]

end GroupLemmas

section Rank

/-- The elementary abelian group `(ℤ/ℓ)^k`, written multiplicatively. -/
abbrev EA (ℓ k : ℕ) : Type := ∀ _ : Fin k, Multiplicative (ZMod ℓ)

/-- Every element of `EA ℓ k` has order dividing `ℓ`. -/
theorem EA_pow_eq_one {ℓ k : ℕ} (a : EA ℓ k) : a ^ ℓ = 1 := by
  funext i
  show (a i) ^ ℓ = 1
  rw [← ofAdd_toAdd (a i), ← ofAdd_nsmul]
  simp

/-- The elementary abelian group `EA ℓ k` has cardinality `ℓ ^ k`. -/
theorem card_EA (ℓ k : ℕ) [NeZero ℓ] : Nat.card (EA ℓ k) = ℓ ^ k := by
  rw [Nat.card_pi]
  simp [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod ℓ) ≃ ZMod ℓ), Nat.card_zmod]

/-- **Rank bound.**  An injective homomorphism `(ℤ/ℓ)^k → GL_d(K)`, `ℓ` prime `≠ char K`,
forces `k ≤ d`. -/
theorem rank_le_of_hom {K : Type*} [Field K] {d k ℓ : ℕ} [Fact ℓ.Prime] (hK : (ℓ : K) ≠ 0)
    (Θ : EA ℓ k →* Matrix.GeneralLinearGroup (Fin d) K) (hinj : Function.Injective Θ) :
    k ≤ d := by
  haveI : Finite Θ.range := Finite.of_surjective _ Θ.rangeRestrict_surjective
  have hcomm : IsMulCommutative Θ.range := ⟨⟨by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    apply Subtype.ext
    show Θ a * Θ b = Θ b * Θ a
    rw [← map_mul, ← map_mul, mul_comm]⟩⟩
  have hexp : ∀ x ∈ Θ.range, x ^ ℓ = 1 := by
    rintro _ ⟨a, rfl⟩
    rw [← map_pow, EA_pow_eq_one, map_one]
  have h1 := NikolovSegal.MS.LieC.card_le_pow_of_exponent (Fact.out : ℓ.Prime) hK Θ.range hcomm hexp
  have h2 : Nat.card (EA ℓ k) ≤ Nat.card Θ.range :=
    Nat.card_le_card_of_injective (Θ.rangeRestrict) (by
      intro a b h; exact hinj (congrArg Subtype.val h))
  rw [card_EA] at h2
  exact (Nat.pow_le_pow_iff_right (Fact.out : ℓ.Prime).one_lt).mp (h2.trans h1)

/-- Commuting elements `Z i` with `Z i ^ ℓ = 1` define a homomorphism `EA ℓ k →* G` sending the
`i`-th basis element to `Z i`. -/
theorem exists_hom_EA {G : Type*} [Group G] {k ℓ : ℕ} [NeZero ℓ] (Z : Fin k → G)
    (hZ : ∀ i, Z i ^ ℓ = 1) (hc : ∀ i j, Commute (Z i) (Z j)) :
    ∃ Θ : EA ℓ k →* G, ∀ i x, Θ (Pi.mulSingle i x) = Z i ^ (Multiplicative.toAdd x).val := by
  have hpow : ∀ (z : G), z ^ ℓ = 1 → ∀ n : ℕ, z ^ (n % ℓ) = z ^ n := by
    intro z hz n
    have ho : orderOf z ∣ ℓ := orderOf_dvd_of_pow_eq_one hz
    rw [← pow_mod_orderOf z n, ← pow_mod_orderOf z (n % ℓ), Nat.mod_mod_of_dvd _ ho]
  let ψ : ∀ i : Fin k, Multiplicative (ZMod ℓ) →* G := fun i =>
    MonoidHom.mk' (fun a => Z i ^ (Multiplicative.toAdd a).val) (by
      intro a b
      show Z i ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val = _
      rw [ZMod.val_add, hpow _ (hZ i), pow_add])
  refine ⟨MonoidHom.noncommPiCoprod ψ ?_, fun i x => ?_⟩
  · intro i j hij x y
    exact ((hc i j).pow_pow _ _)
  · exact MonoidHom.noncommPiCoprod_mulSingle ψ _ x

end Rank

section Core

open Matrix in
/-- **Core rank bound** over an algebraically closed field: `k` independent order-`ℓ` elements
`ε i` of `PGL_d(L)`, each inverted by some `g i` centralizing the others, force `k ≤ d`. -/
theorem core_rank_le {L : Type*} [Field L] [IsAlgClosed L] {d k ℓ : ℕ} [Fact ℓ.Prime]
    (hodd : Odd ℓ) (hL : (ℓ : L) ≠ 0)
    (φ : EA ℓ k →* (GL (Fin d) L ⧸ Subgroup.center (GL (Fin d) L)))
    (hφ : Function.Injective φ) (g : Fin k → (GL (Fin d) L ⧸ Subgroup.center (GL (Fin d) L)))
    (hg1 : ∀ i, g i * φ (Pi.mulSingle i (Multiplicative.ofAdd 1)) * (g i)⁻¹ =
      (φ (Pi.mulSingle i (Multiplicative.ofAdd 1)))⁻¹)
    (hg2 : ∀ i j, j ≠ i → g i * φ (Pi.mulSingle j (Multiplicative.ofAdd 1)) * (g i)⁻¹ =
      φ (Pi.mulSingle j (Multiplicative.ofAdd 1))) : k ≤ d := by
  classical
  have hℓpos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  haveI : NeZero ℓ := ⟨hℓpos.ne'⟩
  set ε : Fin k → (GL (Fin d) L ⧸ Subgroup.center (GL (Fin d) L)) :=
    fun i => φ (Pi.mulSingle i (Multiplicative.ofAdd 1)) with hε
  let mk := QuotientGroup.mk' (Subgroup.center (GL (Fin d) L))
  have cen : ∀ c : GL (Fin d) L, mk c = 1 → c ∈ Subgroup.center (GL (Fin d) L) :=
    fun c h => (QuotientGroup.eq_one_iff c).mp h
  choose X hX using fun i => QuotientGroup.mk_surjective (ε i)
  choose Y hY using fun i => QuotientGroup.mk_surjective (g i)
  have hXm : ∀ i, mk (X i) = ε i := hX
  have hYm : ∀ i, mk (Y i) = g i := hY
  have hXl : ∀ i, X i ^ ℓ ∈ Subgroup.center (GL (Fin d) L) := fun i => by
    apply cen
    have : mk (X i) = ε i := hX i
    rw [map_pow, this, hε]
    show (φ _) ^ ℓ = 1
    rw [← map_pow, EA_pow_eq_one, map_one]
  have hXc : ∀ i j, X i * X j * (X i)⁻¹ * (X j)⁻¹ ∈ Subgroup.center (GL (Fin d) L) := fun i j => by
    apply cen
    simp only [map_mul, map_inv]
    have h1 : mk (X i) = ε i := hX i
    have h2 : mk (X j) = ε j := hX j
    rw [h1, h2]
    have : ε i * ε j = ε j * ε i := by
      simp only [hε]; rw [← map_mul, ← map_mul, mul_comm]
    calc ε i * ε j * (ε i)⁻¹ * (ε j)⁻¹ = ε j * ε i * (ε i)⁻¹ * (ε j)⁻¹ := by rw [this]
      _ = 1 := by group
  have hXcomm : ∀ i j, X i * X j = X j * X i := fun i j => by
    by_cases hij : i = j
    · rw [hij]
    · refine commute_of_inv_conj (X i) (X j) (Y i) (X i * (Y i * X i * (Y i)⁻¹))
        ((X j)⁻¹ * (Y i * X j * (Y i)⁻¹)) hodd (hXl i) (hXc i j) ?_ ?_ ?_ ?_
      · apply cen
        simp only [map_mul, map_inv]
        rw [hXm i, hYm i]
        have := hg1 i
        simp only [hε] at this ⊢
        rw [this]; group
      · apply cen
        simp only [map_mul, map_inv]
        rw [hXm j, hYm i]
        have := hg2 i j (Ne.symm hij)
        simp only [hε] at this ⊢
        rw [this]; group
      · group
      · group
  have hdec : ∀ i, ∃ Z c : GL (Fin d) L, c ∈ Subgroup.center (GL (Fin d) L) ∧ X i = Z * c ∧
      Z ^ ℓ = 1 := by
    intro i
    have h := hXl i
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at h
    obtain ⟨u, hu⟩ := h
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (u : L) hℓpos
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_pow hℓpos.ne'] at ha
      exact u.ne_zero ha.symm
    let ua := Units.mk0 a ha0
    have hua : ua ^ ℓ = u := Units.ext (by simpa [ua] using ha)
    have hcc : Matrix.GeneralLinearGroup.scalar (Fin d) ua ∈ Subgroup.center (GL (Fin d) L) := by
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨ua, rfl⟩
    refine ⟨X i * (Matrix.GeneralLinearGroup.scalar (Fin d) ua)⁻¹,
      Matrix.GeneralLinearGroup.scalar (Fin d) ua, hcc, by group, ?_⟩
    have hcom : Commute (X i) (Matrix.GeneralLinearGroup.scalar (Fin d) ua)⁻¹ :=
      Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hcc) (X i)
    rw [hcom.mul_pow, inv_pow, ← map_pow, hua, hu]
    exact mul_inv_cancel _
  choose Z c hc hXZ hZl using hdec
  have hZcomm : ∀ i j, Commute (Z i) (Z j) := fun i j => by
    have h1 : Z i * Z j * (Z i)⁻¹ * (Z j)⁻¹ = 1 := by
      rw [← central_conj_mul (Z i) (Z j) (c i) (c j) (hc i) (hc j), ← hXZ i, ← hXZ j,
        hXcomm i j]
      group
    show Z i * Z j = Z j * Z i
    calc Z i * Z j = Z i * Z j * (Z i)⁻¹ * (Z j)⁻¹ * (Z j * Z i) := by group
      _ = Z j * Z i := by rw [h1, one_mul]
  obtain ⟨Θ, hΘ⟩ := exists_hom_EA Z hZl hZcomm
  have hmkZ : ∀ i, mk (Z i) = ε i := fun i => by
    have h1 : mk (c i) = 1 := (QuotientGroup.eq_one_iff _).mpr (hc i)
    rw [← hXm i, hXZ i, map_mul, h1, mul_one]
  have hcomp : mk.comp Θ = φ := MonoidHom.pi_ext fun i x => by
    show mk (Θ (Pi.mulSingle i x)) = φ (Pi.mulSingle i x)
    rw [hΘ, map_pow, hmkZ]
    have hx : (Multiplicative.ofAdd (1 : ZMod ℓ)) ^ (Multiplicative.toAdd x).val = x := by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
    simp only [hε]
    rw [← map_pow, ← Pi.mulSingle_pow, hx]
  exact rank_le_of_hom hL Θ (fun a b h => hφ (by
    rw [← hcomp]; show mk (Θ a) = mk (Θ b); rw [h]))

section BaseChange

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {d : ℕ}

/-- The map `glMap` on general linear groups induced by a field extension is injective. -/
theorem glMap_injective :
    Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin d) (algebraMap K L)) := by
  intro a b h
  apply Units.ext
  have := congrArg Units.val h
  exact Matrix.map_injective (algebraMap K L).injective this

/-- Base change `PGL_d(K) → PGL_d(L)`. -/
noncomputable def pglMap :
    (GL (Fin d) K ⧸ Subgroup.center (GL (Fin d) K)) →*
      (GL (Fin d) L ⧸ Subgroup.center (GL (Fin d) L)) :=
  QuotientGroup.map _ _ (Matrix.GeneralLinearGroup.map (algebraMap K L)) (by
    intro z hz
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz ⊢
    obtain ⟨u, rfl⟩ := hz
    exact ⟨Units.map (algebraMap K L : K →* L) u, (Matrix.GeneralLinearGroup.map_scalar _ u).symm⟩)

/-- The induced map `pglMap` on projective general linear groups is injective. -/
theorem pglMap_injective : Function.Injective (pglMap (K := K) (L := L) (d := d)) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have h1 : (Matrix.GeneralLinearGroup.map (algebraMap K L) g :
      GL (Fin d) L ⧸ Subgroup.center (GL (Fin d) L)) = 1 := hx
  rw [QuotientGroup.eq_one_iff] at h1
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
  intro N
  apply glMap_injective (K := K) (L := L)
  rw [map_mul, map_mul]
  exact Subgroup.mem_center_iff.mp h1 _

end BaseChange

/-- **Rank bound in `PGL_d(K)`.**  `k` independent order-`ℓ` elements of `PGL_d(K)`
(`ℓ` an odd prime `≠ char K`) forming an elementary abelian group `(ℤ/ℓ)^k`, each of whose
generators is inverted by an element centralizing the other generators, force `k ≤ d`. -/
theorem rank_le_of_pgl {K : Type*} [Field K] {d k ℓ : ℕ} [Fact ℓ.Prime]
    (hodd : Odd ℓ) (hK : (ℓ : K) ≠ 0)
    (φ : EA ℓ k →* (GL (Fin d) K ⧸ Subgroup.center (GL (Fin d) K)))
    (hφ : Function.Injective φ) (g : Fin k → (GL (Fin d) K ⧸ Subgroup.center (GL (Fin d) K)))
    (hg1 : ∀ i, g i * φ (Pi.mulSingle i (Multiplicative.ofAdd 1)) * (g i)⁻¹ =
      (φ (Pi.mulSingle i (Multiplicative.ofAdd 1)))⁻¹)
    (hg2 : ∀ i j, j ≠ i → g i * φ (Pi.mulSingle j (Multiplicative.ofAdd 1)) * (g i)⁻¹ =
      φ (Pi.mulSingle j (Multiplicative.ofAdd 1))) : k ≤ d := by
  let L := AlgebraicClosure K
  have hL : (ℓ : L) ≠ 0 := by
    intro h
    apply hK
    apply (algebraMap K L).injective
    rw [map_natCast, map_zero]; exact h
  refine core_rank_le hodd hL ((pglMap (K := K) (L := L)).comp φ)
    (pglMap_injective.comp hφ) (fun i => pglMap (g i)) (fun i => ?_) (fun i j hij => ?_)
  · simp only [MonoidHom.comp_apply]
    rw [← map_mul, ← map_inv, ← map_mul, hg1 i, map_inv]
  · simp only [MonoidHom.comp_apply]
    rw [← map_mul, ← map_inv, ← map_mul, hg2 i j hij]


end Core


section Perms

open Equiv

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F] {k : ℕ}

/-- The permutation `(a, b) ↦ (a, b + v a)` of `Fin k × F`. -/
def shiftPerm (v : ∀ _ : Fin k, Multiplicative F) : Perm (Fin k × F) where
  toFun p := (p.1, p.2 + Multiplicative.toAdd (v p.1))
  invFun p := (p.1, p.2 - Multiplicative.toAdd (v p.1))
  left_inv p := by simp
  right_inv p := by simp

/-- `(Multiplicative F)^k` acts on `Fin k × F` by block translations. -/
def shiftHom (F : Type*) [Field F] [DecidableEq F] [Fintype F] (k : ℕ) :
    (∀ _ : Fin k, Multiplicative F) →* Perm (Fin k × F) :=
  MonoidHom.mk' shiftPerm (by
    intro v w
    ext p
    · simp [shiftPerm]
    · simp only [shiftPerm]; simp; abel)

/-- Value of `shiftHom` on a pair `(i, a)`. -/
theorem shiftHom_apply (v : ∀ _ : Fin k, Multiplicative F) (p : Fin k × F) :
    shiftHom F k v p = (p.1, p.2 + Multiplicative.toAdd (v p.1)) := rfl

/-- Value of the inverse of `shiftHom v` on a pair `(i, a)`. -/
theorem shiftHom_inv_apply (v : ∀ _ : Fin k, Multiplicative F) (p : Fin k × F) :
    (shiftHom F k v)⁻¹ p = (p.1, p.2 - Multiplicative.toAdd (v p.1)) := rfl

/-- Value of the symmetric inverse of `shiftHom v` on a pair `(i, a)`. -/
theorem shiftHom_symm_apply (v : ∀ _ : Fin k, Multiplicative F) (p : Fin k × F) :
    (shiftHom F k v).symm p = (p.1, p.2 - Multiplicative.toAdd (v p.1)) := rfl

/-- `shiftHom F k` is injective. -/
theorem shiftHom_injective : Function.Injective (shiftHom F k) := by
  rw [injective_iff_map_eq_one]
  intro v hv
  funext a
  have := congrArg (fun σ : Perm (Fin k × F) => (σ (a, 0)).2) hv
  simpa [shiftHom_apply] using this

/-- In odd characteristic the permutation induced by `shiftHom v` is even. -/
theorem sign_shiftHom (h2 : (2 : F) ≠ 0) (v : ∀ _ : Fin k, Multiplicative F) :
    Perm.sign (shiftHom F k v) = 1 := by
  let w : ∀ _ : Fin k, Multiplicative F := fun a =>
    Multiplicative.ofAdd (Multiplicative.toAdd (v a) / 2)
  have : v = w ^ 2 := by
    funext a
    show v a = (w a) ^ 2
    simp only [w]
    rw [← ofAdd_nsmul]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, nsmul_eq_mul]
    field_simp
    simp
  rw [this, map_pow, map_pow]
  exact Int.units_pow_two _

/-- Multiply the `i`-th block coordinate by a nonzero scalar. -/
def scalePerm (i : Fin k) (c : F) (hc : c ≠ 0) : Perm (Fin k × F) where
  toFun p := (p.1, if p.1 = i then c * p.2 else p.2)
  invFun p := (p.1, if p.1 = i then c⁻¹ * p.2 else p.2)
  left_inv := by
    rintro ⟨a, b⟩
    by_cases h : a = i <;> simp [h, hc]
  right_inv := by
    rintro ⟨a, b⟩
    by_cases h : a = i <;> simp [h, hc]

/-- Multiplicativity of the scaling permutations `scalePerm` in the scalar. -/
theorem scalePerm_mul (i : Fin k) (c c' c'' : F) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hc'' : c'' ≠ 0) (h : c * c' = c'') :
    scalePerm i c hc * scalePerm i c' hc' = scalePerm i c'' hc'' := by
  subst h
  ext p
  · simp [scalePerm]
  · by_cases h : p.1 = i <;> simp [scalePerm, h, mul_assoc]

/-- `-1 ≠ 0` in a field. -/
theorem negOne_ne_zero : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero

/-- If `-1` is a square, the permutation `scalePerm i (-1)` is even. -/
theorem sign_scalePerm_neg_one (hI : ∃ I : F, I * I = -1) (i : Fin k) :
    Perm.sign (scalePerm i (-1 : F) negOne_ne_zero) = 1 := by
  obtain ⟨I, hI⟩ := hI
  have hI0 : I ≠ 0 := by
    rintro rfl
    have h : (-1 : F) = 0 := by simpa using hI.symm
    exact negOne_ne_zero h
  rw [← scalePerm_mul i I I _ hI0 hI0 _ hI, map_mul]
  exact Int.units_mul_self _

/-- Commutation of a scaling permutation with a shift in the same coordinate. -/
theorem scale_shift_same (i : Fin k) :
    scalePerm i (-1 : F) negOne_ne_zero *
      shiftHom F k (Pi.mulSingle i (Multiplicative.ofAdd 1)) =
    (shiftHom F k (Pi.mulSingle i (Multiplicative.ofAdd 1)))⁻¹ *
      scalePerm i (-1 : F) negOne_ne_zero := by
  ext ⟨a, b⟩
  · by_cases h : a = i <;> simp [scalePerm, shiftHom_apply, shiftHom_inv_apply, shiftHom_symm_apply,
      Pi.mulSingle_apply, h]
  · by_cases h : a = i <;> simp [scalePerm, shiftHom_apply, shiftHom_inv_apply, shiftHom_symm_apply,
      Pi.mulSingle_apply, h] <;> ring

/-- Commutation of a scaling permutation with a shift in a different coordinate. -/
theorem scale_shift_diff (i j : Fin k) (h : j ≠ i) :
    scalePerm i (-1 : F) negOne_ne_zero *
      shiftHom F k (Pi.mulSingle j (Multiplicative.ofAdd 1)) =
    shiftHom F k (Pi.mulSingle j (Multiplicative.ofAdd 1)) *
      scalePerm i (-1 : F) negOne_ne_zero := by
  ext ⟨a, b⟩
  · simp [scalePerm, shiftHom_apply]
  · by_cases h' : a = i
    · subst h'; simp [scalePerm, shiftHom_apply, Pi.mulSingle_apply, h]
    · simp [scalePerm, shiftHom_apply, Pi.mulSingle_apply, h']

/-- Negate the `i`-th block coordinate. -/
def negPerm (F : Type*) [Field F] [DecidableEq F] [Fintype F] {k : ℕ} (i : Fin k) :
    Perm (Fin k × F) := scalePerm i (-1 : F) negOne_ne_zero

/-- If `-1` is a square, the negation permutation `negPerm i` is even. -/
theorem sign_negPerm (hI : ∃ I : F, I * I = -1) (i : Fin k) :
    Perm.sign (negPerm F i) = 1 := sign_scalePerm_neg_one hI i

/-- Commutation of a negation permutation with a shift in the same coordinate. -/
theorem negPerm_shift_same (i : Fin k) :
    negPerm F i * shiftHom F k (Pi.mulSingle i (Multiplicative.ofAdd 1)) =
    (shiftHom F k (Pi.mulSingle i (Multiplicative.ofAdd 1)))⁻¹ * negPerm F i :=
  scale_shift_same i

/-- Commutation of a negation permutation with a shift in a different coordinate. -/
theorem negPerm_shift_diff (i j : Fin k) (h : j ≠ i) :
    negPerm F i * shiftHom F k (Pi.mulSingle j (Multiplicative.ofAdd 1)) =
    shiftHom F k (Pi.mulSingle j (Multiplicative.ofAdd 1)) * negPerm F i :=
  scale_shift_diff i j h

end Perms

section Alt

variable {ℓ k : ℕ} [Fact ℓ.Prime]

/-- `2 ≠ 0` in `ZMod ℓ` for odd `ℓ`. -/
theorem two_ne_zero_zmod (hodd : Odd ℓ) : (2 : ZMod ℓ) ≠ 0 := by
  intro h
  have h1 : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h1
  have := (Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) Nat.prime_two).mp h1
  subst this
  exact absurd hodd (by decide)

/-- `(ℤ/ℓ)^k ↪ A_m` for `ℓ k ≤ m` with the inversion relations. -/
theorem exists_ea_alt {m : ℕ} (hodd : Odd ℓ) (hI : ∃ I : ZMod ℓ, I * I = -1) (hm : ℓ * k ≤ m) :
    ∃ (Φ : EA ℓ k →* alternatingGroup (Fin m)) (g : Fin k → alternatingGroup (Fin m)),
      Function.Injective Φ ∧
      (∀ i, g i * Φ (Pi.mulSingle i (Multiplicative.ofAdd 1)) * (g i)⁻¹ =
        (Φ (Pi.mulSingle i (Multiplicative.ofAdd 1)))⁻¹) ∧
      (∀ i j, j ≠ i → g i * Φ (Pi.mulSingle j (Multiplicative.ofAdd 1)) * (g i)⁻¹ =
        Φ (Pi.mulSingle j (Multiplicative.ofAdd 1))) := by
  classical
  haveI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨ι⟩ : Nonempty (Fin k × ZMod ℓ ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]; linarith)
  let e : Fin k × ZMod ℓ ≃ Set.range ι := Equiv.ofInjective ι ι.injective
  let Ψ : Equiv.Perm (Fin k × ZMod ℓ) →* Equiv.Perm (Fin m) := Equiv.Perm.extendDomainHom e
  have hΨ : Function.Injective Ψ := Equiv.Perm.extendDomainHom_injective e
  have hsign : ∀ σ, Equiv.Perm.sign (Ψ σ) = Equiv.Perm.sign σ := fun σ =>
    Equiv.Perm.sign_extendDomain σ e
  let Φ0 : EA ℓ k →* Equiv.Perm (Fin m) := Ψ.comp (shiftHom (ZMod ℓ) k)
  have hΦ0 : ∀ v, Φ0 v ∈ alternatingGroup (Fin m) := fun v => by
    rw [Equiv.Perm.mem_alternatingGroup]
    show Equiv.Perm.sign (Ψ (shiftHom (ZMod ℓ) k v)) = 1
    rw [hsign, sign_shiftHom (two_ne_zero_zmod hodd)]
  have hn : ∀ i, Ψ (negPerm (ZMod ℓ) i) ∈ alternatingGroup (Fin m) :=
    fun i => by
      rw [Equiv.Perm.mem_alternatingGroup, hsign, sign_negPerm hI]
  refine ⟨Φ0.codRestrict (alternatingGroup (Fin m)) hΦ0,
    fun i => ⟨Ψ (negPerm (ZMod ℓ) i), hn i⟩, ?_, fun i => ?_,
    fun i j hij => ?_⟩
  · intro a b h
    exact shiftHom_injective (hΨ (congrArg Subtype.val h))
  · apply Subtype.ext
    show Ψ (negPerm (ZMod ℓ) i) * Ψ (shiftHom (ZMod ℓ) k (Pi.mulSingle i (Multiplicative.ofAdd 1)))
      * (Ψ (negPerm (ZMod ℓ) i))⁻¹
          = (Ψ (shiftHom (ZMod ℓ) k (Pi.mulSingle i (Multiplicative.ofAdd 1))))⁻¹
    rw [mul_inv_eq_iff_eq_mul, ← map_mul, ← map_inv, ← map_mul, negPerm_shift_same]
  · apply Subtype.ext
    show Ψ (negPerm (ZMod ℓ) i) * Ψ (shiftHom (ZMod ℓ) k (Pi.mulSingle j (Multiplicative.ofAdd 1)))
      * (Ψ (negPerm (ZMod ℓ) i))⁻¹
          = Ψ (shiftHom (ZMod ℓ) k (Pi.mulSingle j (Multiplicative.ofAdd 1)))
    rw [mul_inv_eq_iff_eq_mul, ← map_mul, ← map_mul, negPerm_shift_diff i j hij]

/-- Degree bound for a prime `ℓ ≡ 1 (mod 4)`, `ℓ ≠ char K`: `m < ℓ (d+1)`. -/
theorem alt_degree_lt_of_prime {K : Type*} [Field K] {d m ℓ : ℕ} [Fact ℓ.Prime] (hodd : Odd ℓ)
    (hI : ∃ I : ZMod ℓ, I * I = -1) (hK : (ℓ : K) ≠ 0)
    (f : alternatingGroup (Fin m) →* (GL (Fin d) K ⧸ Subgroup.center (GL (Fin d) K)))
    (hf : Function.Injective f) : m < ℓ * (d + 1) := by
  have hℓ : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  obtain ⟨Φ, g, hΦ, h1, h2⟩ := exists_ea_alt (k := m / ℓ) (m := m) hodd hI (Nat.mul_div_le m ℓ)
  have hk : m / ℓ ≤ d := by
    refine rank_le_of_pgl hodd hK (f.comp Φ) (hf.comp hΦ) (fun i => f (g i)) (fun i => ?_)
      (fun i j hij => ?_)
    · simp only [MonoidHom.comp_apply]
      rw [← map_mul, ← map_inv, ← map_mul, h1 i, map_inv]
    · simp only [MonoidHom.comp_apply]
      rw [← map_mul, ← map_inv, ← map_mul, h2 i j hij]
  calc m < ℓ * (m / ℓ + 1) := by
        have := Nat.lt_mul_div_succ m hℓ
        exact this
    _ ≤ ℓ * (d + 1) := Nat.mul_le_mul_left _ (by omega)

end Alt


section Final

/-- **Alternating groups in `PGL_d(K)`**: `A_m ↪ PGL_d(K)` forces `m < 13 (d + 1)`. -/
theorem alternating_degree_lt {K : Type*} [Field K] [Fintype K] {d m : ℕ}
    (f : alternatingGroup (Fin m) →* (GL (Fin d) K ⧸ Subgroup.center (GL (Fin d) K)))
    (hf : Function.Injective f) : m < 13 * (d + 1) := by
  haveI h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI h13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hp : (ringChar K).Prime := CharP.char_is_prime K _
  by_cases h : ((5 : ℕ) : K) = 0
  · have hd : ringChar K ∣ 5 := (ringChar.spec K 5).mp h
    have hp5 : ringChar K = 5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hd
    have h13K : ((13 : ℕ) : K) ≠ 0 := by
      intro h'
      have := (ringChar.spec K 13).mp h'
      rw [hp5] at this
      omega
    exact alt_degree_lt_of_prime (ℓ := 13) (by decide) ⟨5, by decide +revert⟩ h13K f hf
  · exact (alt_degree_lt_of_prime (ℓ := 5) (by decide) ⟨2, by decide +revert⟩ h f hf).trans_le
      (Nat.mul_le_mul_right _ (by norm_num))

end Final

end NikolovSegal.MS.PSL.IsoCount
