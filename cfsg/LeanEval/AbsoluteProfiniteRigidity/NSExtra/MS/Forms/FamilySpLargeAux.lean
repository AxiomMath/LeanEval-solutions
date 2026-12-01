module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.FamilySpBasic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Sp.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Order of `Sp_{2n}(K)`: a lower bound (auxiliary for `FamilySpLarge`)

`BLUEPRINT-MSForms.md` §4 (`LargeSimple` for `Ŝ = StatedSp n K`).

The big cell `{l(S) d(a) u(T)}` (`S`, `T` symmetric, `a ∈ GL_n(K)`) injects into `StatedSp n K`,
giving `|K|^(2n²) ≤ |Sp_{2n}(K)|` (`pow_le_card_sp`).  Also bounds the scalars, the factorial
`(2n)! < 2^(2n²-1)` and shows the projective group is noncommutative.  Used by `FamilySpLarge`.

**References.** Order of `Sp_{2n}(q)`: Kleidman–Liebeck Table 2.1.C; Bruhat decomposition (Taylor Ch. 8).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.Quasisimple.Width.Sp

variable {n : ℕ} {K : Type} [Field K]

/-- The symmetric matrix attached to a function on `Sym2 (Fin n)`. -/
def symOfFun (f : Sym2 (Fin n) → K) : Matrix (Fin n) (Fin n) K := fun i j => f s(i, j)

/-- The matrix `symOfFun f` is symmetric. -/
theorem symOfFun_transpose (f : Sym2 (Fin n) → K) : (symOfFun f)ᵀ = symOfFun f := by
  ext i j; simp [symOfFun, Sym2.eq_swap]

/-- `symOfFun` is injective. -/
theorem symOfFun_injective : Function.Injective (symOfFun (n := n) (K := K)) := by
  intro f g h
  funext z
  induction z using Sym2.ind with
  | _ i j => exact congrFun (congrFun h i) j

/-- The big cell map. -/
def bigCell (x : (Sym2 (Fin n) → K) × GL (Fin n) K × (Sym2 (Fin n) → K)) : StatedSp n K :=
  lSp (symOfFun x.1) (symOfFun_transpose _) * dSp x.2.1 * uSp (symOfFun x.2.2) (symOfFun_transpose _)

/-- The big cell map `(S, a, T) ↦ l(S) d(a) u(T)` is injective. -/
theorem bigCell_injective : Function.Injective (bigCell (n := n) (K := K)) := by
  rintro ⟨f, a, g⟩ ⟨f', a', g'⟩ h
  have h1 := congrArg mat h
  simp only [bigCell, mat_mul, mat_lSp, mat_uSp, mat_dSp, fromBlocks_multiply] at h1
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, zero_add, add_zero,
    fromBlocks_inj] at h1
  obtain ⟨e1, e2, e3, -⟩ := h1
  have ha : a = a' := Units.ext e1
  subst ha
  have hg : symOfFun g = symOfFun g' := by
    have := congrArg (fun M => ((a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * M) e2
    simpa [← Matrix.mul_assoc, GL_inv_mul] using this
  have hf : symOfFun f = symOfFun f' := by
    have := congrArg (fun M => M * ((a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) e3
    simpa [Matrix.mul_assoc, GL_mul_inv] using this
  rw [symOfFun_injective hf, symOfFun_injective hg]

/-- The number of unordered pairs in `Fin n` (with repetition) satisfies `2 · #Sym2 = n (n + 1)`. -/
theorem card_symFun : 2 * Nat.card (Sym2 (Fin n)) = n * (n + 1) := by
  rw [Nat.card_eq_fintype_card, Sym2.card, Fintype.card_fin, Nat.choose_two_right]
  have h : 2 ∣ (n + 1) * (n + 1 - 1) := by
    simpa [mul_comm] using (Nat.even_mul_succ_self n).two_dvd
  rw [Nat.mul_div_cancel' h]; simp [mul_comm]

/-- Lower bound for `|GL_n(K)|`: `|K|^(n²) ≤ 2^n |GL_n(K)|`. -/
theorem pow_sq_le_card_GL [Fintype K] :
    Nat.card K ^ (n * n) ≤ 2 ^ n * Nat.card (GL (Fin n) K) := by
  rw [Matrix.card_GL_field, ← Nat.card_eq_fintype_card]
  have h2 : (2 : ℕ) ^ n = ∏ _i : Fin n, 2 := by simp
  have h1 : Nat.card K ^ (n * n) = ∏ _i : Fin n, Nat.card K ^ n := by simp [pow_mul]
  rw [h1, h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun i _ => ?_
  have hq : 2 ≤ Nat.card K := by
    have := Finite.one_lt_card (α := K)
    omega
  have hi : Nat.card K ^ (i : ℕ) * 2 ≤ Nat.card K ^ n := by
    calc Nat.card K ^ (i : ℕ) * 2 ≤ Nat.card K ^ (i : ℕ) * Nat.card K :=
          Nat.mul_le_mul_left _ hq
      _ = Nat.card K ^ ((i : ℕ) + 1) := (pow_succ _ _).symm
      _ ≤ Nat.card K ^ n := Nat.pow_le_pow_right (by omega) i.2
  omega


/-- Lower bound `|K|^(2 n²) ≤ |Sp_{2n}(K)|` for finite `K`, via the injective big cell map. -/
theorem pow_le_card_sp [Fintype K] :
    Nat.card K ^ (2 * (n * n)) ≤ Nat.card (StatedSp n K) := by
  have hq : 2 ≤ Nat.card K := by
    have := Finite.one_lt_card (α := K)
    omega
  have hinj := Nat.card_le_card_of_injective _ (bigCell_injective (n := n) (K := K))
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun] at hinj
  have hc := card_symFun (n := n)
  set c := Nat.card (Sym2 (Fin n))
  have hG := pow_sq_le_card_GL (n := n) (K := K)
  have h2n : 2 ^ n ≤ Nat.card K ^ n := Nat.pow_le_pow_left hq n
  have hpos : 0 < 2 ^ n := by positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc 2 ^ n * Nat.card K ^ (2 * (n * n)) ≤ Nat.card K ^ n * Nat.card K ^ (2 * (n * n)) :=
        Nat.mul_le_mul_right _ h2n
    _ = Nat.card K ^ (c + c) * Nat.card K ^ (n * n) := by
        rw [← pow_add, ← pow_add]; congr 1; nlinarith
    _ ≤ Nat.card K ^ (c + c) * (2 ^ n * Nat.card (GL (Fin n) K)) :=
        Nat.mul_le_mul_left _ hG
    _ = 2 ^ n * (Nat.card K ^ c * Nat.card (GL (Fin n) K) * Nat.card K ^ c) := by
        rw [pow_add]; ring
    _ ≤ 2 ^ n * Nat.card (StatedSp n K) := Nat.mul_le_mul_left _ (le_of_eq_of_le (by ring) hinj)

/-- The scalars in `Sp_{2n}(K)` number at most `|K|`. -/
theorem card_scalars_le [Fintype K] :
    Nat.card ((StatedScalars (Fin n ⊕ Fin n) K).subgroupOf (StatedSp n K)) ≤ Nat.card K := by
  have h1 : Nat.card ((StatedScalars (Fin n ⊕ Fin n) K).subgroupOf (StatedSp n K)) ≤
      Nat.card (StatedScalars (Fin n ⊕ Fin n) K) := by
    refine Nat.card_le_card_of_injective
      (fun x => ⟨x.1.1, x.2⟩) ?_
    intro x y h
    have := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext this)
  have h2 : Nat.card (StatedScalars (Fin n ⊕ Fin n) K) ≤ Nat.card Kˣ := by
    refine Nat.card_le_card_of_surjective
      ((Matrix.GeneralLinearGroup.scalar (Fin n ⊕ Fin n) (R := K)).rangeRestrict) ?_
    exact MonoidHom.rangeRestrict_surjective _
  have h3 : Nat.card Kˣ ≤ Nat.card K := by
    rw [Nat.card_units]; omega
  omega

/-- `|K|^(2n²) ≤ |K| · |PSp_{2n}(K)|`. -/
theorem pow_le_card_psp [Fintype K] :
    Nat.card K ^ (2 * (n * n)) ≤ Nat.card K * Nat.card (StatedProj (StatedSp n K)) := by
  refine (pow_le_card_sp (n := n) (K := K)).trans ?_
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup
    ((StatedScalars (Fin n ⊕ Fin n) K).subgroupOf (StatedSp n K))]
  rw [mul_comm (Nat.card K)]
  exact Nat.mul_le_mul le_rfl (card_scalars_le (n := n) (K := K))


/-- A simple group with a proper subgroup of index `k` has order at most `k!`. -/
theorem card_le_factorial_index {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) : Nat.card S ≤ (H.index).factorial := by
  classical
  haveI : Fintype S := Fintype.ofFinite S
  haveI : Fintype (S ⧸ H) := Fintype.ofFinite _
  let φ := MulAction.toPermHom S (S ⧸ H)
  have hker : φ.ker = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker with h | h
    · exact h
    · exfalso
      apply hH
      rw [eq_top_iff]
      intro g _
      have hg : g ∈ φ.ker := by rw [h]; trivial
      have := congrArg (fun p => p (QuotientGroup.mk (1 : S) : S ⧸ H)) (MonoidHom.mem_ker.mp hg)
      simp only [φ, MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.coe_one,
        id_eq] at this
      have h2 : (g • (QuotientGroup.mk (1 : S) : S ⧸ H)) = QuotientGroup.mk g := by
        rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
      rw [h2, QuotientGroup.eq] at this
      simpa using this
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card (α := Equiv.Perm (S ⧸ H)), Fintype.card_perm] at this
  rwa [Subgroup.index, Nat.card_eq_fintype_card (α := S ⧸ H)]

/-- For `n ≥ 3`, `(2n)! < 2^(2n² - 1)`. -/
theorem two_mul_factorial_lt (n : ℕ) (hn : 3 ≤ n) : (2 * n).factorial < 2 ^ (2 * (n * n) - 1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h1 : (2 * (m + 1)).factorial = (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    have h3 := Nat.lt_two_pow_self (n := m + 1)
    have h4 : 2 * m + 1 < 2 ^ (m + 1) * 2 := by
      have := Nat.lt_two_pow_self (n := m); rw [pow_succ]; omega
    have h5 : (2 * m + 2) * (2 * m + 1) < 2 ^ (4 * m + 2) := by
      calc (2 * m + 2) * (2 * m + 1) < 2 ^ (m + 1) * 2 * (2 ^ (m + 1) * 2) := by
            apply Nat.mul_lt_mul'' <;> omega
        _ = 2 ^ (2 * m + 4) := by ring
        _ ≤ 2 ^ (4 * m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : 2 * ((m + 1) * (m + 1)) - 1 = (2 * (m * m) - 1) + (4 * m + 2) := by
      have : 1 ≤ m * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
      zify [show 1 ≤ 2 * (m * m) by omega, show 1 ≤ 2 * ((m + 1) * (m + 1)) by nlinarith]
      ring
    rw [h1, e, pow_add]
    calc (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial)
        = ((2 * m + 2) * (2 * m + 1)) * (2 * m).factorial := by ring
      _ < 2 ^ (4 * m + 2) * 2 ^ (2 * (m * m) - 1) := by
          apply Nat.mul_lt_mul'' h5 ih
      _ = 2 ^ (2 * (m * m) - 1) * 2 ^ (4 * m + 2) := mul_comm _ _


/-- For `n ≥ 1`, the projective group `StatedProj (Sp_{2n}(K))` is not commutative. -/
theorem statedSp_not_comm (hn : 1 ≤ n) :
    ¬ IsMulCommutative (StatedProj (StatedSp n K)) := by
  intro hc
  set i : Fin n := ⟨0, hn⟩
  have hE : (Matrix.single i i (1 : K))ᵀ = Matrix.single i i 1 := by simp
  set E : Matrix (Fin n) (Fin n) K := Matrix.single i i 1
  have hcomm := hc.is_comm.comm (QuotientGroup.mk (uSp E hE) : StatedProj (StatedSp n K))
    (QuotientGroup.mk (lSp E hE))
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    at hcomm
  obtain ⟨c, hcc⟩ := hcomm
  have key : (((uSp E hE * lSp E hE : StatedSp n K) : GL (Fin n ⊕ Fin n) K)) *
      Matrix.GeneralLinearGroup.scalar (Fin n ⊕ Fin n) c =
      ((lSp E hE * uSp E hE : StatedSp n K) : GL (Fin n ⊕ Fin n) K) := by
    rw [hcc]; exact mul_inv_cancel_left _ _
  have hM := congrArg (fun x : GL (Fin n ⊕ Fin n) K => (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)) key
  simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar] at hM
  change mat (uSp E hE * lSp E hE) * _ = mat (lSp E hE * uSp E hE) at hM
  rw [mat_mul, mat_mul, mat_uSp, mat_lSp, fromBlocks_multiply, fromBlocks_multiply] at hM
  have e1 := congrFun (congrFun hM (Sum.inl i)) (Sum.inr i)
  have e2 := congrFun (congrFun hM (Sum.inl i)) (Sum.inl i)
  simp [Matrix.mul_apply, E, Matrix.single_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.fromBlocks] at e1 e2
  rw [e1] at e2
  simp at e2

end NikolovSegal.MS.Forms
