module

public import Mathlib
public import CFSG.Open.StatedDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.MaxClassDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.MaxClassCongr
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.OrbitBound
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.LinearCharacters

/-!
# Helper facts for the unitary minimal-index bound
-/

@[expose] public section

namespace RandomGeneration

/-- In a field of `q ^ 2` elements there are two distinct elements of norm `-1`. -/
theorem exists_two_norm_neg_one (K : Type*) [Field K] [Fintype K] (q : ℕ)
    (hq : Fintype.card K = q ^ 2) (hq2 : 2 ≤ q) :
    ∃ t s : K, t ^ (q + 1) = -1 ∧ s ^ (q + 1) = -1 ∧ s ≠ t := by
  classical
  let f : Kˣ →* Kˣ := powMonoidHom (q + 1)
  have hid : (q + 1) * (q - 1) = q ^ 2 - 1 := by
    have : q ^ 2 = (q + 1) * (q - 1) + 1 := by
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    omega
  have hcard : Nat.card Kˣ = q ^ 2 - 1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, hq]
  have h1 := Subgroup.card_ker_mul_card_range f
  have hker : Nat.card f.ker ≤ q + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have := IsCyclic.card_pow_eq_one_le (α := Kˣ) (n := q + 1) (by omega)
    convert this using 2
    ext x; simp [f]
  set S2 : Finset Kˣ := Finset.univ.filter (fun a : Kˣ => a ^ (q - 1) = 1) with hS2
  have hS2c : S2.card ≤ q - 1 := IsCyclic.card_pow_eq_one_le (α := Kˣ) (n := q - 1) (by omega)
  have hsub : (f.range : Set Kˣ).toFinset ⊆ S2 := by
    intro y hy
    simp only [Set.mem_toFinset, SetLike.mem_coe, MonoidHom.mem_range] at hy
    obtain ⟨x, rfl⟩ := hy
    simp only [hS2, Finset.mem_filter, Finset.mem_univ, true_and, f, powMonoidHom_apply]
    rw [← pow_mul, hid, ← hq, ← Nat.card_eq_fintype_card, ← Nat.card_units]
    exact pow_card_eq_one'
  have hrc : Nat.card f.range = (f.range : Set Kˣ).toFinset.card := Nat.card_eq_card_toFinset _
  have hrle : Nat.card f.range ≤ q - 1 := hrc ▸ (Finset.card_le_card hsub).trans hS2c
  have hprod : Nat.card f.ker * Nat.card f.range = (q + 1) * (q - 1) := by
    rw [h1, hcard, hid]
  have hkeq : Nat.card f.ker = q + 1 := by
    by_contra hne
    have h : Nat.card f.ker < q + 1 := lt_of_le_of_ne hker hne
    have : 0 < q - 1 := by omega
    nlinarith
  have hreq : Nat.card f.range = q - 1 := by
    have : 0 < q + 1 := by omega
    rw [hkeq] at hprod
    exact Nat.eq_of_mul_eq_mul_left this hprod
  have hS : (f.range : Set Kˣ).toFinset = S2 :=
    Finset.eq_of_subset_of_card_le hsub (by rw [← hrc, hreq]; exact hS2c.trans' le_rfl |>.trans le_rfl)
  have hm1 : (-1 : Kˣ) ∈ S2 := by
    simp only [hS2, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Nat.even_or_odd q with he | ho
    · have h2 : ringChar K = 2 := by
        rw [FiniteField.even_card_iff_char_two, hq]
        exact Nat.even_iff.mp (Nat.even_pow.2 ⟨he, by norm_num⟩)
      haveI : CharP K 2 := h2 ▸ ringChar.charP K
      have : (-1 : Kˣ) = 1 := Units.ext (by simpa using CharTwo.neg_eq (1 : K))
      rw [this]; exact one_pow _
    · exact Even.neg_one_pow (by obtain ⟨r, hr⟩ := ho; exact ⟨r, by omega⟩)
  rw [← hS] at hm1
  simp only [Set.mem_toFinset, SetLike.mem_coe, MonoidHom.mem_range] at hm1
  obtain ⟨x, hx⟩ := hm1
  have hnt : Nontrivial f.ker := by
    rw [← Finite.one_lt_card_iff_nontrivial, hkeq]; omega
  obtain ⟨ζ, hζ⟩ := exists_ne (1 : f.ker)
  have hζk : (ζ : Kˣ) ^ (q + 1) = 1 := ζ.2
  refine ⟨(x : K), ((ζ : Kˣ) * x : Kˣ), ?_, ?_, ?_⟩
  · have := congrArg (fun u : Kˣ => (u : K)) hx
    simpa [f] using this
  · have := congrArg (fun u : Kˣ => (u : K)) hx
    have h2 : ((ζ : Kˣ) * x) ^ (q + 1) = -1 := by
      rw [mul_pow, hζk, one_mul]; simpa [f] using hx
    simpa using congrArg (fun u : Kˣ => (u : K)) h2
  · intro h
    apply hζ
    have : (ζ : Kˣ) * x = x := Units.ext (by simpa using h)
    exact Subtype.ext (mul_right_cancel (this.trans (one_mul x).symm))

section Adjoint

variable {K : Type*} [Field K] (σ : K →+* K)

/-- The `σ`-adjoint (conjugate transpose with respect to `σ`) of a matrix. -/
def adj {ι κ : Type*} (A : Matrix ι κ K) : Matrix κ ι K := (A.map σ).transpose

variable {σ}

theorem adj_mul {ι κ μ : Type*} [Fintype κ] (A : Matrix ι κ K) (B : Matrix κ μ K) :
    adj σ (A * B) = adj σ B * adj σ A := by
  unfold adj
  rw [Matrix.map_mul, Matrix.transpose_mul]

theorem adj_one {ι : Type*} [DecidableEq ι] : adj σ (1 : Matrix ι ι K) = 1 := by
  unfold adj
  rw [Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one]

theorem adj_adj (hσ : ∀ x, σ (σ x) = x) {ι κ : Type*} (A : Matrix ι κ K) :
    adj σ (adj σ A) = A := by
  ext i j; simp [adj, hσ]

theorem adj_smul {ι κ : Type*} (c : K) (A : Matrix ι κ K) :
    adj σ (c • A) = σ c • adj σ A := by
  ext i j; simp [adj]

theorem adj_zero {ι κ : Type*} : adj σ (0 : Matrix ι κ K) = 0 := by
  ext i j; simp [adj]

theorem adj_add {ι κ : Type*} (A B : Matrix ι κ K) :
    adj σ (A + B) = adj σ A + adj σ B := by
  ext i j; simp [adj]

theorem adj_neg {ι κ : Type*} (A : Matrix ι κ K) : adj σ (-A) = - adj σ A := by
  ext i j; simp [adj]

theorem adj_fromBlocks {a b : Type*} (A : Matrix a a K) (B : Matrix a b K)
    (C : Matrix b a K) (D : Matrix b b K) :
    adj σ (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (adj σ A) (adj σ C) (adj σ B) (adj σ D) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [adj, Matrix.fromBlocks]

end Adjoint

section Witt

variable {K : Type*} [Field K] {σ : K →+* K}
variable (κ ε : Type*) [Fintype κ] [DecidableEq κ] [Fintype ε] [DecidableEq ε]

/-- The hyperbolic form on `κ ⊕ κ`. -/
def J0 : Matrix (κ ⊕ κ) (κ ⊕ κ) K := Matrix.fromBlocks 0 1 1 0

/-- The hermitian form in Witt coordinates: hyperbolic planes plus the identity on `ε`. -/
def Jmat : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K := Matrix.fromBlocks (J0 κ) 0 0 1

variable {κ ε}

theorem adj_J0 : adj σ (J0 κ : Matrix _ _ K) = J0 κ := by
  simp [J0, adj_fromBlocks, adj_zero, adj_one]

theorem J0_mul_self : (J0 κ : Matrix _ _ K) * J0 κ = 1 := by
  simp [J0, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

theorem adj_Jmat : adj σ (Jmat κ ε : Matrix _ _ K) = Jmat κ ε := by
  simp [Jmat, adj_fromBlocks, adj_zero, adj_one, adj_J0]

theorem Jmat_mul_self : (Jmat κ ε : Matrix _ _ K) * Jmat κ ε = 1 := by
  simp [Jmat, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one, J0_mul_self]

/-- A change of basis from the standard orthonormal basis to a Witt basis. -/
theorem exists_witt_basis (hσ : ∀ x, σ (σ x) = x) (t s : K) (ht : σ t * t = -1)
    (hs : σ s * s = -1) (hne : s ≠ t) :
    ∃ P : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K, adj σ P * P = Jmat κ ε := by
  have ht0 : σ t ≠ 0 := fun h => by simp [h] at ht
  have hc : 1 + σ t * s ≠ 0 := by
    intro h
    apply hne
    have : σ t * (s - t) = 0 := by linear_combination h - ht
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ht0
    · exact sub_eq_zero.1 h
  set c := (1 + σ t * s)⁻¹ with hcdef
  have hc1 : c * (1 + σ t * s) = 1 := inv_mul_cancel₀ hc
  refine ⟨Matrix.fromBlocks (Matrix.fromBlocks 1 (c • 1) (t • 1) ((c * s) • 1)) 0 0 1, ?_⟩
  simp only [Jmat, J0, adj_fromBlocks, adj_zero, adj_one, adj_smul, Matrix.fromBlocks_multiply]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one, one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← add_smul, map_mul]
  have e1 : 1 + t * σ t = 0 := by linear_combination ht
  have e2 : c + c * s * σ t = 1 := by linear_combination hc1
  have e3 : σ c + t * (σ c * σ s) = 1 := by
    have := congrArg σ hc1
    simp only [map_mul, map_add, map_one, hσ] at this
    linear_combination this
  have e4 : c * σ c + c * s * (σ c * σ s) = 0 := by linear_combination (c * σ c) * hs
  have e1' : (1 : Matrix κ κ K) + (t * σ t) • 1 = 0 := by
    calc (1 : Matrix κ κ K) + (t * σ t) • 1 = (1 + t * σ t) • 1 := by rw [add_smul, one_smul]
      _ = 0 := by rw [e1, zero_smul]
  rw [e1', e2, e3, e4]
  simp [J0]

end Witt

section Membership

variable {K : Type*} [Field K] {σ : K →+* K}
variable {κ ε : Type*} [Fintype κ] [DecidableEq κ] [Fintype ε] [DecidableEq ε]

/-- The inverse of the change of basis `P` (with `adj σ P * P = Jmat`). -/
theorem witt_inv_mul (hσ : ∀ x, σ (σ x) = x)
    {P : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K} (hP : adj σ P * P = Jmat κ ε) :
    (Jmat κ ε * adj σ P) * P = 1 := by
  rw [Matrix.mul_assoc, hP, Jmat_mul_self]

theorem witt_mul_inv (hσ : ∀ x, σ (σ x) = x)
    {P : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K} (hP : adj σ P * P = Jmat κ ε) :
    P * (Jmat κ ε * adj σ P) = 1 :=
  mul_eq_one_comm.1 (witt_inv_mul hσ hP)

/-- Conjugating a `Jmat`-unitary matrix to the standard form. -/
theorem adj_conj_mul (hσ : ∀ x, σ (σ x) = x)
    {P : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K} (hP : adj σ P * P = Jmat κ ε)
    {Y : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K} (hY : adj σ Y * Jmat κ ε * Y = Jmat κ ε) :
    adj σ (P * Y * (Jmat κ ε * adj σ P)) * (P * Y * (Jmat κ ε * adj σ P)) = 1 := by
  have h1 : adj σ (P * Y * (Jmat κ ε * adj σ P)) =
      P * Jmat κ ε * adj σ Y * adj σ P := by
    rw [adj_mul, adj_mul, adj_mul, adj_adj hσ, adj_Jmat]
    simp only [Matrix.mul_assoc]
  rw [h1]
  calc P * Jmat κ ε * adj σ Y * adj σ P * (P * Y * (Jmat κ ε * adj σ P))
      = P * Jmat κ ε * adj σ Y * (adj σ P * P) * Y * (Jmat κ ε * adj σ P) := by
        simp only [Matrix.mul_assoc]
    _ = P * Jmat κ ε * (adj σ Y * Jmat κ ε * Y) * (Jmat κ ε * adj σ P) := by
        rw [hP]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hY]
        calc P * Jmat κ ε * Jmat κ ε * (Jmat κ ε * adj σ P)
            = P * (Jmat κ ε * Jmat κ ε) * (Jmat κ ε * adj σ P) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [Jmat_mul_self, Matrix.mul_one]; exact witt_mul_inv hσ hP

theorem det_conj (hσ : ∀ x, σ (σ x) = x)
    {P : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K} (hP : adj σ P * P = Jmat κ ε)
    (Y : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K) :
    (P * Y * (Jmat κ ε * adj σ P)).det = Y.det := by
  have h := congrArg Matrix.det (witt_mul_inv hσ hP)
  rw [Matrix.det_mul, Matrix.det_one] at h
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm (P.det * Y.det)]
  rw [← mul_assoc, mul_comm _ (P.det), h, one_mul]

end Membership

section Membership2

variable {K : Type} [Field K] {σ : K →+* K}
variable {κ ε : Type*} [Fintype κ] [DecidableEq κ] [Fintype ε] [DecidableEq ε]

theorem reindex_adj_mul {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (e : ι ≃ ι') (X : Matrix ι ι K) :
    adj σ (Matrix.reindex e e X) * Matrix.reindex e e X = Matrix.reindex e e (adj σ X * X) := by
  ext i j
  simp [adj, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    ← Equiv.sum_comp e]

/-- Elements of the model group obtained by conjugating `Jmat`-unitary matrices of determinant `1`
from Witt coordinates. -/
theorem mem_statedSU_of_witt {n q : ℕ} (hqσ : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (e : ((κ ⊕ κ) ⊕ ε) ≃ Fin n)
    {P : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K} (hP : adj σ P * P = Jmat κ ε)
    {Y : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K} (hY : adj σ Y * Jmat κ ε * Y = Jmat κ ε)
    (hdet : Y.det = 1) (g : GL (Fin n) K)
    (hg : (g : Matrix (Fin n) (Fin n) K) =
      Matrix.reindex e e (P * Y * (Jmat κ ε * adj σ P))) :
    g ∈ CFSG.Open.StatedSU n q K := by
  unfold CFSG.Open.StatedSU
  apply Subgroup.subset_closure
  refine ⟨?_, ?_⟩
  · rw [hg, Matrix.det_reindex_self, det_conj hσ hP, hdet]
  · have hf : (fun x : K => x ^ q) = σ := funext fun x => (hqσ x).symm
    have := reindex_adj_mul (σ := σ) e (P * Y * (Jmat κ ε * adj σ P))
    rw [adj_conj_mul hσ hP hY] at this
    rw [hg, hf]
    simpa [adj] using this

end Membership2

section Transfer

variable {K : Type} [Field K] (σ : K →+* K)
variable (κ ε : Type) [Fintype κ] [DecidableEq κ] [Fintype ε] [DecidableEq ε]

theorem jmat_unitary_inv {A B : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K} (hAB : A * B = 1)
    (h : adj σ A * Jmat κ ε * A = Jmat κ ε) : adj σ B * Jmat κ ε * B = Jmat κ ε := by
  have h1 : adj σ B * adj σ A = 1 := by rw [← adj_mul, hAB, adj_one]
  calc adj σ B * Jmat κ ε * B = adj σ B * (adj σ A * Jmat κ ε * A) * B := by rw [h]
    _ = (adj σ B * adj σ A) * Jmat κ ε * (A * B) := by simp only [Matrix.mul_assoc]
    _ = Jmat κ ε := by rw [h1, hAB]; simp

theorem jmat_unitary_mul {A B : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K}
    (hA : adj σ A * Jmat κ ε * A = Jmat κ ε) (hB : adj σ B * Jmat κ ε * B = Jmat κ ε) :
    adj σ (A * B) * Jmat κ ε * (A * B) = Jmat κ ε := by
  calc adj σ (A * B) * Jmat κ ε * (A * B)
      = adj σ B * (adj σ A * Jmat κ ε * A) * B := by rw [adj_mul]; simp only [Matrix.mul_assoc]
    _ = Jmat κ ε := by rw [hA, hB]

/-- The special unitary group of the form `Jmat κ ε`, as a subgroup of `GL`. -/
def UJ : Subgroup (GL ((κ ⊕ κ) ⊕ ε) K) where
  carrier := {u | adj σ (u : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K) * Jmat κ ε *
      (u : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K) = Jmat κ ε ∧
    (u : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K).det = 1}
  one_mem' := by simp [adj_one]
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact ⟨by simpa using jmat_unitary_mul σ κ ε ha1 hb1, by simp [Matrix.det_mul, ha2, hb2]⟩
  inv_mem' := by
    rintro a ⟨ha1, ha2⟩
    have hAB : (a : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K) *
        ((a⁻¹ : GL ((κ ⊕ κ) ⊕ ε) K) : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    refine ⟨jmat_unitary_inv σ κ ε hAB ha1, ?_⟩
    have h2 := congrArg Matrix.det hAB
    rw [Matrix.det_mul, ha2, one_mul, Matrix.det_one] at h2
    exact h2

end Transfer

section Proj

variable {K : Type} [Field K] {σ : K →+* K}
variable {κ ε : Type} [Fintype κ] [DecidableEq κ] [Fintype ε] [DecidableEq ε]

/-- Data identifying `Jmat`-unitary matrices with the standard unitary group of `Fin n`:
a change of basis `P` with `P^* P = Jmat` and a reindexing. -/
structure WittSetup (σ : K →+* K) (n q : ℕ) (κ ε : Type) [Fintype κ] [DecidableEq κ]
    [Fintype ε] [DecidableEq ε] where
  hσ : ∀ x, σ (σ x) = x
  hqσ : ∀ x, σ x = x ^ q
  e : ((κ ⊕ κ) ⊕ ε) ≃ Fin n
  P : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K
  hP : adj σ P * P = Jmat κ ε

variable {n q : ℕ} (W : WittSetup σ n q κ ε)

/-- The change-of-basis matrix as a unit. -/
def WittSetup.unit : GL ((κ ⊕ κ) ⊕ ε) K :=
  ⟨W.P, Jmat κ ε * adj σ W.P, witt_mul_inv W.hσ W.hP, witt_inv_mul W.hσ W.hP⟩

/-- Transport from Witt coordinates to the standard coordinates `Fin n`. -/
def WittSetup.toGL : GL ((κ ⊕ κ) ⊕ ε) K →* GL (Fin n) K :=
  (Units.map (MonoidHomClass.toMonoidHom (Matrix.reindexAlgEquiv K K W.e))).comp
    (MulAut.conj W.unit).toMonoidHom

theorem WittSetup.toGL_val (u : GL ((κ ⊕ κ) ⊕ ε) K) :
    ((W.toGL u : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      Matrix.reindex W.e W.e (W.P * (u : Matrix _ _ K) * (Jmat κ ε * adj σ W.P)) := by
  simp only [WittSetup.toGL, WittSetup.unit, MonoidHom.coe_comp, Function.comp_apply,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Units.coe_map, Units.val_mul,
    MonoidHom.coe_coe, Units.val_inv_eq_inv_val]
  rfl

theorem WittSetup.toGL_mem (u : UJ σ κ ε) : W.toGL u ∈ CFSG.Open.StatedSU n q K :=
  mem_statedSU_of_witt W.hqσ W.hσ W.e W.hP u.2.1 u.2.2 _ (W.toGL_val u)

/-- The transport homomorphism from the Witt-coordinate special unitary group to the projective
model group. -/
def WittSetup.toProj : UJ σ κ ε →* CFSG.Open.StatedProj (CFSG.Open.StatedSU n q K) :=
  (QuotientGroup.mk' _).comp
    (((W.toGL).comp (UJ σ κ ε).subtype).codRestrict (CFSG.Open.StatedSU n q K) W.toGL_mem)

end Proj

section Families

variable {K : Type} [Field K] {σ : K →+* K}
variable {κ ε : Type} [Fintype κ] [DecidableEq κ] [Fintype ε] [DecidableEq ε]

variable (κ ε) in
/-- The Siegel unipotent element attached to a matrix `H`, in Witt coordinates. -/
def sieg (H : Matrix κ κ K) : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K :=
  Matrix.fromBlocks (Matrix.fromBlocks 1 H 0 1) 0 0 1

/-- The inverse of a unit matrix, as a matrix (kept opaque to `simp`). -/
def ginv (B : GL κ K) : Matrix κ κ K := ((B⁻¹ : GL κ K) : Matrix κ κ K)

theorem mul_ginv (B : GL κ K) : (B : Matrix κ κ K) * ginv B = 1 := by
  rw [ginv, ← Units.val_mul, mul_inv_cancel, Units.val_one]

theorem ginv_mul (B : GL κ K) : ginv B * (B : Matrix κ κ K) = 1 := by
  rw [ginv, ← Units.val_mul, inv_mul_cancel, Units.val_one]

theorem ginv_mul_ginv (B B' : GL κ K) : ginv (B * B') = ginv B' * ginv B := by
  simp [ginv]

theorem ginv_one : ginv (1 : GL κ K) = 1 := by simp [ginv]

theorem det_ginv (B : GL κ K) : (ginv B).det = ((B : Matrix κ κ K).det)⁻¹ := by
  have h := congrArg Matrix.det (mul_ginv B)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact eq_inv_of_mul_eq_one_right h |>.symm.symm

theorem adj_mul_adj_ginv (B : GL κ K) : adj σ (B : Matrix κ κ K) * adj σ (ginv B) = 1 := by
  rw [← adj_mul, ginv_mul, adj_one]

variable (σ ε) in
/-- The Levi element attached to `B ∈ GL κ K` (acting by `B` on the isotropic subspace and by
`B^{-*}` on its dual), with a scalar `μ` on the anisotropic part. -/
def levMat (B : GL κ K) (μ : K) : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K :=
  Matrix.fromBlocks (Matrix.fromBlocks (B : Matrix κ κ K) 0 0
    (adj σ (ginv B))) 0 0 (μ • 1)

theorem sieg_zero : sieg κ ε (0 : Matrix κ κ K) = 1 := by
  simp [sieg, Matrix.fromBlocks_one]

theorem sieg_add (H H' : Matrix κ κ K) :
    sieg κ ε H * sieg κ ε H' = sieg κ ε (H + H') := by
  simp [sieg, Matrix.fromBlocks_multiply]
  exact add_comm _ _

theorem sieg_unitary {H : Matrix κ κ K} (hH : adj σ H = -H) :
    adj σ (sieg κ ε H) * Jmat κ ε * sieg κ ε H = Jmat κ ε := by
  simp [sieg, Jmat, J0, adj_fromBlocks, adj_zero, adj_one, hH, Matrix.fromBlocks_multiply]

theorem det_sieg (H : Matrix κ κ K) : (sieg κ ε H).det = 1 := by
  simp [sieg, Matrix.det_fromBlocks_zero₂₁]

theorem levMat_mul (B B' : GL κ K) (μ μ' : K) :
    levMat σ ε B μ * levMat σ ε B' μ' = levMat σ ε (B * B') (μ * μ') := by
  simp only [levMat, Matrix.fromBlocks_multiply, Units.val_mul, ginv_mul_ginv, adj_mul]
  simp [Matrix.smul_mul, smul_smul, mul_comm]

theorem levMat_one : levMat σ ε (1 : GL κ K) 1 = 1 := by
  simp [levMat, ginv_one, adj_one, Matrix.fromBlocks_one]

theorem levMat_unitary (hσ : ∀ x, σ (σ x) = x) (B : GL κ K) {μ : K} (hμ : σ μ * μ = 1) :
    adj σ (levMat σ ε B μ) * Jmat κ ε * levMat σ ε B μ = Jmat κ ε := by
  have hμ' : μ * σ μ = 1 := by rw [mul_comm]; exact hμ
  simp [levMat, hμ', Jmat, J0, adj_fromBlocks, adj_zero, adj_one, adj_adj hσ, adj_mul_adj_ginv,
    ginv_mul, Matrix.fromBlocks_multiply, Matrix.smul_mul, smul_smul, hμ, adj_smul]

theorem det_levMat (B : GL κ K) (μ : K) :
    (levMat σ ε B μ).det = (B : Matrix κ κ K).det * σ ((B : Matrix κ κ K).det)⁻¹ *
      μ ^ Fintype.card ε := by
  have h : (adj σ (ginv B)).det = σ ((B : Matrix κ κ K).det)⁻¹ := by
    rw [adj, Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_ginv, map_inv₀]
  simp [levMat, Matrix.det_fromBlocks_zero₂₁, h, Matrix.det_smul]

theorem levMat_sieg (B : GL κ K) (μ : K) {H H' : Matrix κ κ K}
    (h : H' = (B : Matrix κ κ K) * H * adj σ (B : Matrix κ κ K)) :
    levMat σ ε B μ * sieg κ ε H = sieg κ ε H' * levMat σ ε B μ := by
  have : H' * adj σ (ginv B) = (B : Matrix κ κ K) * H := by
    rw [h, Matrix.mul_assoc, Matrix.mul_assoc, adj_mul_adj_ginv, Matrix.mul_one]
  simp [levMat, sieg, Matrix.fromBlocks_multiply, this]

end Families

section Units

variable {K : Type} [Field K] {σ : K →+* K}
variable {κ ε : Type} [Fintype κ] [DecidableEq κ] [Fintype ε] [DecidableEq ε]

/-- The Siegel unipotent element, as an element of `UJ`. -/
def siegUnit (H : Matrix κ κ K) (hH : adj σ H = -H) : UJ σ κ ε :=
  ⟨⟨sieg κ ε H, sieg κ ε (-H), by rw [sieg_add, add_neg_cancel, sieg_zero],
    by rw [sieg_add, neg_add_cancel, sieg_zero]⟩, sieg_unitary hH, det_sieg H⟩

@[simp] theorem siegUnit_val (H : Matrix κ κ K) (hH : adj σ H = -H) :
    (((siegUnit H hH : UJ σ κ ε) : GL ((κ ⊕ κ) ⊕ ε) K) :
      Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K) = sieg κ ε H := rfl

/-- The Levi element, as an element of `UJ`. -/
def levUnit (hσ : ∀ x, σ (σ x) = x) (B : GL κ K) (μ : K) (hμ : σ μ * μ = 1)
    (hdet : (B : Matrix κ κ K).det * σ ((B : Matrix κ κ K).det)⁻¹ * μ ^ Fintype.card ε = 1) :
    UJ σ κ ε :=
  have hμ0 : μ ≠ 0 := fun h => by simp [h] at hμ
  ⟨⟨levMat σ ε B μ, levMat σ ε B⁻¹ μ⁻¹,
    by rw [levMat_mul, mul_inv_cancel, mul_inv_cancel₀ hμ0, levMat_one],
    by rw [levMat_mul, inv_mul_cancel, inv_mul_cancel₀ hμ0, levMat_one]⟩,
    levMat_unitary hσ B hμ, by rw [det_levMat]; exact hdet⟩

@[simp] theorem levUnit_val (hσ : ∀ x, σ (σ x) = x) (B : GL κ K) (μ : K) (hμ : σ μ * μ = 1)
    (hdet : (B : Matrix κ κ K).det * σ ((B : Matrix κ κ K).det)⁻¹ * μ ^ Fintype.card ε = 1) :
    (((levUnit hσ B μ hμ hdet : UJ σ κ ε) : GL ((κ ⊕ κ) ⊕ ε) K) :
      Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K) = levMat σ ε B μ := rfl

/-- The additive family of Siegel elements, as a homomorphism into `UJ`. -/
def siegHom {V : Type*} [AddCommGroup V] (S : V →+ Matrix κ κ K)
    (hS : ∀ x, adj σ (S x) = -S x) : Multiplicative V →* UJ σ κ ε where
  toFun x := siegUnit (S (Multiplicative.toAdd x)) (hS _)
  map_one' := by
    apply Subtype.ext; apply Units.ext
    simp [sieg_zero]
  map_mul' x y := by
    apply Subtype.ext; apply Units.ext
    simp [sieg_add]

end Units

section Kernel

variable {K : Type} [Field K] {σ : K →+* K}
variable {κ ε : Type} [Fintype κ] [DecidableEq κ] [Fintype ε] [DecidableEq ε]
variable {n q : ℕ} (W : WittSetup σ n q κ ε)

/-- An element of `UJ` mapping to the identity of the projective group is a scalar matrix. -/
theorem WittSetup.eq_smul_one_of_toProj_eq_one {u : UJ σ κ ε} (hu : W.toProj u = 1) :
    ∃ c : K, ((u : GL ((κ ⊕ κ) ⊕ ε) K) : Matrix ((κ ⊕ κ) ⊕ ε) ((κ ⊕ κ) ⊕ ε) K) = c • 1 := by
  have h1 := (QuotientGroup.eq_one_iff _).1 hu
  rw [Subgroup.mem_subgroupOf] at h1
  obtain ⟨c, hc⟩ := h1
  have h2 : (((Matrix.GeneralLinearGroup.scalar (Fin n)) c : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = Matrix.reindex W.e W.e (W.P *
        ((u : GL ((κ ⊕ κ) ⊕ ε) K) : Matrix _ _ K) * (Jmat κ ε * adj σ W.P)) := by
    rw [← W.toGL_val]
    exact congrArg (fun g : GL (Fin n) K => (g : Matrix (Fin n) (Fin n) K)) hc
  have h3 : Matrix.reindex W.e W.e (W.P * ((u : GL ((κ ⊕ κ) ⊕ ε) K) : Matrix _ _ K) *
      (Jmat κ ε * adj σ W.P)) = Matrix.reindex W.e W.e ((c : K) • 1) := by
    rw [← h2]
    simp [Matrix.GeneralLinearGroup.scalar, Matrix.reindex_apply, Matrix.submatrix_smul,
      Matrix.smul_one_eq_diagonal]
  have h4 := (Matrix.reindex W.e W.e).injective h3
  refine ⟨c, ?_⟩
  have hQP := witt_inv_mul W.hσ W.hP
  calc ((u : GL ((κ ⊕ κ) ⊕ ε) K) : Matrix _ _ K)
      = ((Jmat κ ε * adj σ W.P) * W.P) * ((u : GL ((κ ⊕ κ) ⊕ ε) K) : Matrix _ _ K) *
          ((Jmat κ ε * adj σ W.P) * W.P) := by rw [hQP]; simp
    _ = (Jmat κ ε * adj σ W.P) * (W.P * ((u : GL ((κ ⊕ κ) ⊕ ε) K) : Matrix _ _ K) *
          (Jmat κ ε * adj σ W.P)) * W.P := by simp only [Matrix.mul_assoc]
    _ = (c : K) • 1 := by
        rw [h4, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQP]

/-- The Siegel family is injective in the projective group. -/
theorem WittSetup.toProj_siegHom_injective (W : WittSetup σ n q κ ε) {V : Type*} [AddCommGroup V]
    (S : V →+ Matrix κ κ K) (hS : ∀ x, adj σ (S x) = -S x) (hinj : Function.Injective S) :
    Function.Injective (W.toProj.comp (siegHom S hS)) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨c, hc⟩ := W.eq_smul_one_of_toProj_eq_one hx
  have h0 : S (Multiplicative.toAdd x) = 0 := by
    ext i j
    have := congrFun (congrFun hc (Sum.inl (Sum.inl i))) (Sum.inl (Sum.inr j))
    simpa [siegHom, siegUnit, sieg, Matrix.fromBlocks, Matrix.smul_apply] using this
  have : Multiplicative.toAdd x = 0 := hinj (h0.trans (map_zero S).symm)
  exact Multiplicative.toAdd.injective this

end Kernel

section Family

open Matrix CFSG.Open

variable {K : Type} [Field K] [Fintype K] {σ : K →+* K}
variable {κ ε : Type} [Fintype κ] [DecidableEq κ] [Fintype ε] [DecidableEq ε]
variable {n q : ℕ}

theorem levUnit_mul_siegUnit (hσ : ∀ x, σ (σ x) = x) (B : GL κ K) (μ : K) (hμ : σ μ * μ = 1)
    (hdet : (B : Matrix κ κ K).det * σ ((B : Matrix κ κ K).det)⁻¹ * μ ^ Fintype.card ε = 1)
    (H H' : Matrix κ κ K) (hH : adj σ H = -H) (hH' : adj σ H' = -H')
    (h : H' = (B : Matrix κ κ K) * H * adj σ (B : Matrix κ κ K)) :
    levUnit hσ B μ hμ hdet * siegUnit H hH = (siegUnit H' hH' : UJ σ κ ε) *
      levUnit hσ B μ hμ hdet := by
  apply Subtype.ext; apply Units.ext
  exact levMat_sieg B μ h

/-- Generic Landazuri–Seitz step for `PSU_n(K)`: an injective additive family `S` of
skew-hermitian matrices gives an elementary abelian subgroup `Z` of the projective unitary group,
and a family `M` of invertible matrices realised by Levi elements gives `N + 1 ≤ m` whenever
every nonzero vector has `N` images `c₀ ᵥ* T`, `T ∈ M`. -/
theorem succ_le_minMaxIndex_of_family_U (W : WittSetup σ n q κ ε)
    [IsSimpleGroup (StatedProj (StatedSU n q K))]
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : (ι → K) →+ Matrix κ κ K) (hS : ∀ x, adj σ (S x) = -S x)
    (hinj : Function.Injective S) (M : Set (Matrix ι ι K))
    (hM : ∀ T ∈ M, IsUnit T ∧ ∃ (B : GL κ K) (μ : K) (hμ : σ μ * μ = 1)
      (_ : (B : Matrix κ κ K).det * σ ((B : Matrix κ κ K).det)⁻¹ * μ ^ Fintype.card ε = 1),
      ∀ x, (B : Matrix κ κ K) * S x * adj σ (B : Matrix κ κ K) = S (T *ᵥ x))
    (N : ℕ) (hN : ∀ c₀ : ι → K, c₀ ≠ 0 → N ≤ {c | ∃ T ∈ M, c = c₀ ᵥ* T}.ncard) :
    N + 1 ≤ minMaxIndex (StatedProj (StatedSU n q K)) := by
  classical
  set φ : Multiplicative (ι → K) →* StatedProj (StatedSU n q K) :=
    W.toProj.comp (siegHom S hS) with hφdef
  have hφ : Function.Injective φ := WittSetup.toProj_siegHom_injective W S hS hinj
  apply le_minMaxIndex_of_faithful
  intro Ω _ _ _
  refine le_card_of_character_orbits (ringChar K) φ.range (Subgroup.normalizer (φ.range : Set _))
    ?_ ?_ ?_ le_rfl N ?_
  · intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h1 : φ (Multiplicative.ofAdd (fun _ : ι => (1 : K))) = 1 := by
      have : φ (Multiplicative.ofAdd (fun _ : ι => (1 : K))) ∈ φ.range := ⟨_, rfl⟩
      rw [h] at this
      simpa using this
    have h2 := hφ (h1.trans (map_one φ).symm)
    have := congrFun (Multiplicative.ofAdd.injective h2) i
    simp at this
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  · rintro _ ⟨a, rfl⟩
    rw [← map_pow]
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective a
    have : (Multiplicative.ofAdd x) ^ ringChar K = 1 := by
      rw [← ofAdd_nsmul]
      have : ringChar K • x = 0 := by
        funext i
        simp [← Nat.cast_smul_eq_nsmul K]
      rw [this]; rfl
    rw [this, map_one]
  · intro χ hχ
    obtain ⟨c₀, hc₀, hle⟩ := ncard_orbit_le_ncard_conjugates φ hφ M (fun T hT => by
      obtain ⟨hu, B, μ, hμ, hdet, hB⟩ := hM T hT
      refine ⟨hu, W.toProj (levUnit W.hσ B μ hμ hdet), fun x => ?_⟩
      have hcomm := levUnit_mul_siegUnit W.hσ B μ hμ hdet (S x) (S (T *ᵥ x)) (hS x)
        (hS _) (hB x).symm
      rw [mul_inv_eq_iff_eq_mul]
      simp only [hφdef, MonoidHom.comp_apply, siegHom, MonoidHom.coe_mk, OneHom.coe_mk,
        toAdd_ofAdd]
      rw [← map_mul, ← map_mul, hcomm]) χ hχ
    exact (hN c₀ hc₀).trans hle

end Family

end RandomGeneration
