module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic

/-!
# The corpus models (node `wOm-stated`)

`StatedOmega (StatedQuadOdd n K)`, `StatedOmega (StatedQuadPlus n K)`, `StatedOmega (StatedQuadMinus n K b c)`
and their projective versions have commutator width `≤ omC |K|` for `n ≥ 3` / `n ≥ 4`.
Reindexing: `Odd`: `Fin n ⊕ Fin n ⊕ Unit ≃ (Fin n ⊕ Unit) ⊕ Fin n`, `M₀ = (1)`;
`Minus`: `Fin (n-1) ⊕ Fin (n-1) ⊕ Fin 2`, `M₀ = [[1,b],[0,c]]`;
`Plus` (n = m+1): `Fin n ≃ Fin m ⊕ Unit`, `V₀ = ⟨e_m, f_m⟩ = Fin 2`, `M₀ = [[0,1],[0,0]]`.
-/

public section

namespace NikolovSegal.Quasisimple.Width.Om

open Matrix CFSG.Open NikolovSegal.Quasisimple

variable {K : Type} [Field K]

theorem statedOmega_Qf {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (M₀ : Matrix κ κ K) :
    StatedOmega (Qf M₀ : (OI m κ → K) → K) = OmG m M₀ := by
  unfold StatedOmega OmG
  have h : Subgroup.closure {A : GL (OI m κ) K | ∀ v, Qf M₀ (Matrix.mulVec (A : Matrix (OI m κ) (OI m κ) K) v) = Qf M₀ v} = OG m M₀ :=
    (OG m M₀).closure_eq
  rw [h]

theorem statedOmega_reindex {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (e : ι₁ ≃ ι₂) {Q₁ : (ι₁ → K) → K} {Q₂ : (ι₂ → K) → K}
    (h : ∀ v, Q₂ v = Q₁ (fun i => v (e i))) :
    Nonempty (StatedOmega Q₁ ≃* StatedOmega Q₂) := by
  let φ : GL ι₁ K ≃* GL ι₂ K := Units.mapEquiv (Matrix.reindexAlgEquiv K K e).toMulEquiv
  have hφ : ∀ A : GL ι₁ K, ((φ A : GL ι₂ K) : Matrix ι₂ ι₂ K) = Matrix.reindex e e (A : Matrix ι₁ ι₁ K) :=
    fun A => rfl
  have hmv : ∀ (A : GL ι₁ K) (v : ι₂ → K),
      (fun i => (((φ A : GL ι₂ K) : Matrix ι₂ ι₂ K) *ᵥ v) (e i)) = (A : Matrix ι₁ ι₁ K) *ᵥ (fun i => v (e i)) := by
    intro A v
    funext i
    simp only [Matrix.mulVec, dotProduct, hφ, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e]
    simp
  have key : ∀ A : GL ι₁ K, (∀ v, Q₂ (((φ A : GL ι₂ K) : Matrix ι₂ ι₂ K) *ᵥ v) = Q₂ v) ↔
      (∀ v, Q₁ ((A : Matrix ι₁ ι₁ K) *ᵥ v) = Q₁ v) := by
    intro A
    constructor
    · intro hA u
      have := hA (fun i => u (e.symm i))
      rw [h, h, hmv] at this
      simpa using this
    · intro hA v
      rw [h, h, hmv]
      exact hA _
  have hS : φ '' {A : GL ι₁ K | ∀ v, Q₁ (Matrix.mulVec (A : Matrix ι₁ ι₁ K) v) = Q₁ v} =
      {B : GL ι₂ K | ∀ v, Q₂ (Matrix.mulVec (B : Matrix ι₂ ι₂ K) v) = Q₂ v} := by
    ext B
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact (key A).2 hA
    · intro hB
      refine ⟨φ.symm B, ?_, by simp⟩
      apply (key _).1
      simpa using hB
  have hmap : (StatedOmega Q₁).map φ.toMonoidHom = StatedOmega Q₂ := by
    unfold StatedOmega
    rw [Subgroup.map_commutator, MonoidHom.map_closure]
    congr 2
  exact ⟨((StatedOmega Q₁).equivMapOfInjective φ.toMonoidHom φ.injective).trans
    (MulEquiv.subgroupCongr hmap)⟩

/-- The width bound: `19 + |K|^64`. -/
@[expose] def omC (q : ℕ) : ℕ := 19 + q ^ 64

theorem commWidthLE_OmG [Finite K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (M₀ : Matrix κ κ K) (hnd : (M₀ + M₀ᵀ).det ≠ 0) (hκ : Nonempty κ) (hc : Fintype.card κ ≤ 2)
    (hm : 3 ≤ m) : CommWidthLE (OmG m M₀) (omC (Nat.card K)) := by
  intro g
  have h := om_isCommProd M₀ hnd hκ hm g
  have hK : 1 ≤ Nat.card K := Nat.card_pos
  have : Nat.card K ^ ((6 + Fintype.card κ) ^ 2) ≤ Nat.card K ^ 64 :=
    Nat.pow_le_pow_right hK (by nlinarith)
  exact (IsCommProd.mono (by unfold omC; omega) h)

theorem commWidthLE_statedProj {ι : Type} [Fintype ι] [DecidableEq ι] (H : Subgroup (GL ι K))
    {δ : ℕ} (h : CommWidthLE H δ) : CommWidthLE (StatedProj H) δ := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact IsCommProd.map (QuotientGroup.mk' _) (h g)

/-- `Fin n ⊕ Fin n ⊕ κ ≃ (Fin n ⊕ κ) ⊕ Fin n`. -/
@[expose] def eXYZ (n : ℕ) (κ : Type) : (Fin n ⊕ Fin n ⊕ κ) ≃ OI n κ where
  toFun x := match x with
    | .inl i => .inl (.inl i)
    | .inr (.inl i) => .inr i
    | .inr (.inr u) => .inl (.inr u)
  invFun y := match y with
    | .inl (.inl i) => .inl i
    | .inl (.inr u) => .inr (.inr u)
    | .inr i => .inr (.inl i)
  left_inv := by rintro (i | i | u) <;> rfl
  right_inv := by rintro ((i | u) | i) <;> rfl

theorem om_odd_commWidth [Finite K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 3 ≤ n) :
    CommWidthLE (StatedOmega (StatedQuadOdd n K)) (omC (Nat.card K)) := by
  let M₀ : Matrix Unit Unit K := Matrix.of fun _ _ => 1
  have hnd : (M₀ + M₀ᵀ).det ≠ 0 := by
    have : M₀ + M₀ᵀ = Matrix.of fun _ _ => (2 : K) := by ext; simp [M₀]; norm_num
    rw [this, Matrix.det_unique]; simpa using h2
  obtain ⟨φ⟩ := statedOmega_reindex (K := K) (eXYZ n Unit) (Q₁ := StatedQuadOdd n K)
    (Q₂ := (Qf M₀ : (OI n Unit → K) → K)) (by
      intro v
      simp [Qf, StatedQuadOdd, eXYZ, vx, vy, vz, M₀, dotProduct, Matrix.mulVec, sq])
  have := commWidthLE_OmG M₀ hnd ⟨()⟩ (by simp) hn
  rw [← statedOmega_Qf] at this
  exact CommWidthLE.of_mulEquiv φ.symm this

theorem om_minus_commWidth [Finite K] {n : ℕ} (hn : 4 ≤ n) {b c : K}
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    CommWidthLE (StatedOmega (StatedQuadMinus n K b c)) (omC (Nat.card K)) := by
  let M₀ : Matrix (Fin 2) (Fin 2) K := !![1, b; 0, c]
  have hnd : (M₀ + M₀ᵀ).det ≠ 0 := by
    have : (M₀ + M₀ᵀ).det = 4 * c - b ^ 2 := by
      simp [M₀, Matrix.det_fin_two]; ring
    rw [this]
    intro h0
    by_cases h2 : (2 : K) = 0
    · have hb : b ^ 2 = 0 := by
        have h4 : (4 : K) = 0 := by linear_combination (2 : K) * h2
        have : b ^ 2 = 4 * c := by linear_combination -h0
        rw [this, h4, zero_mul]
      have hb0 : b = 0 := pow_eq_zero_iff (two_ne_zero' ℕ) |>.1 hb
      have hchar : ringChar K = 2 := by
        obtain ⟨p, hp⟩ := CharP.exists K
        have hpp : p.Prime := CharP.char_is_prime K p
        have hdvd : p ∣ 2 := by
          rw [← CharP.cast_eq_zero_iff K p]; simpa using h2
        have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 hdvd
        rw [ringChar.eq K p]
        exact hp2
      obtain ⟨t, ht⟩ := FiniteField.isSquare_of_char_two hchar c
      apply hirr t
      subst hb0
      linear_combination ht + t ^ 2 * h2
    · have h2' : (2 : K) ≠ 0 := h2
      apply hirr (-b / 2)
      field_simp
      linear_combination h0
  obtain ⟨φ⟩ := statedOmega_reindex (K := K) (eXYZ (n - 1) (Fin 2)) (Q₁ := StatedQuadMinus n K b c)
    (Q₂ := (Qf M₀ : (OI (n - 1) (Fin 2) → K) → K)) (by
      intro v
      simp [Qf, StatedQuadMinus, CFSG.MatrixModel.minusQuadCore, eXYZ, vx, vy, vz, M₀, dotProduct,
        Matrix.mulVec, Fin.sum_univ_two]
      ring)
  have := commWidthLE_OmG M₀ hnd ⟨0⟩ (by simp) (by omega : 3 ≤ n - 1)
  rw [← statedOmega_Qf] at this
  exact CommWidthLE.of_mulEquiv φ.symm this

/-- `Fin (m+1) ⊕ Fin (m+1) ≃ (Fin m ⊕ Fin 2) ⊕ Fin m` (last hyperbolic pair becomes `V₀`). -/
@[expose] def ePlus (m : ℕ) : (Fin (m + 1) ⊕ Fin (m + 1)) ≃ OI m (Fin 2) where
  toFun x := match x with
    | .inl i => Fin.lastCases (.inl (.inr 0)) (fun j => .inl (.inl j)) i
    | .inr i => Fin.lastCases (.inl (.inr 1)) (fun j => .inr j) i
  invFun y := match y with
    | .inl (.inl j) => .inl (Fin.castSucc j)
    | .inl (.inr z) => if z = 0 then .inl (Fin.last m) else .inr (Fin.last m)
    | .inr j => .inr (Fin.castSucc j)
  left_inv := by
    rintro (i | i) <;> induction i using Fin.lastCases <;> simp
  right_inv := by
    rintro ((j | z) | j)
    · simp
    · fin_cases z <;> simp
    · simp

theorem om_plus_commWidth [Finite K] {n : ℕ} (hn : 4 ≤ n) :
    CommWidthLE (StatedOmega (StatedQuadPlus n K)) (omC (Nat.card K)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let M₀ : Matrix (Fin 2) (Fin 2) K := !![0, 1; 0, 0]
  have hnd : (M₀ + M₀ᵀ).det ≠ 0 := by
    simp [M₀, Matrix.det_fin_two]
  obtain ⟨φ⟩ := statedOmega_reindex (K := K) (ePlus m) (Q₁ := StatedQuadPlus (m + 1) K)
    (Q₂ := (Qf M₀ : (OI m (Fin 2) → K) → K)) (by
      intro v
      simp only [Qf, StatedQuadPlus, CFSG.MatrixModel.plusQuadCore, vx, vy, vz, M₀, dotProduct,
        Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_castSucc]
      simp [ePlus]
      done)
  have := commWidthLE_OmG M₀ hnd ⟨0⟩ (by simp) (by omega : 3 ≤ m)
  rw [← statedOmega_Qf] at this
  exact CommWidthLE.of_mulEquiv φ.symm this

theorem pom_odd_commWidth [Finite K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 3 ≤ n) :
    CommWidthLE (StatedProj (StatedOmega (StatedQuadOdd n K))) (omC (Nat.card K)) :=
  commWidthLE_statedProj _ (om_odd_commWidth h2 hn)

theorem pom_plus_commWidth [Finite K] {n : ℕ} (hn : 4 ≤ n) :
    CommWidthLE (StatedProj (StatedOmega (StatedQuadPlus n K))) (omC (Nat.card K)) :=
  commWidthLE_statedProj _ (om_plus_commWidth hn)

theorem pom_minus_commWidth [Finite K] {n : ℕ} (hn : 4 ≤ n) {b c : K}
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    CommWidthLE (StatedProj (StatedOmega (StatedQuadMinus n K b c))) (omC (Nat.card K)) :=
  commWidthLE_statedProj _ (om_minus_commWidth hn hirr)

end NikolovSegal.Quasisimple.Width.Om
