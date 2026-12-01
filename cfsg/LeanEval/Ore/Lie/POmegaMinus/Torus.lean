module

public import LeanEval.Ore.Lie.POmegaMinus.Embed
public import LeanEval.Ore.Lie.POmegaMinus.Tri
public import LeanEval.Ore.Lie.POmegaMinus.Perm
public import LeanEval.Ore.Lie.POmegaMinus.TorusParams

/-!
# The regular torus element of Ω⁻ (membership in Ω via a commutator in the isometry group)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.LeanEval.Ore.Tri

variable {m : ℕ} {K : Type} [Field K]

/-- The involution swapping `eᵢ ↔ fᵢ` and fixing the anisotropic plane. -/
@[expose] def sw (m : ℕ) : Idx m → Idx m
  | .inl i => .inr (.inl i)
  | .inr (.inl i) => .inl i
  | .inr (.inr j) => .inr (.inr j)

theorem sw_sw (k : Idx m) : sw m (sw m k) = k := by
  rcases k with i | i | j <;> rfl

/-- Diagonal entries `(sᵢ, sᵢ⁻¹, 1)` on `(eᵢ, fᵢ, w)`. -/
@[expose] def daOf (s : Fin m → Kˣ) : Idx m → Kˣ
  | .inl i => s i
  | .inr (.inl i) => (s i)⁻¹
  | .inr (.inr _) => 1

theorem daOf_sw_inv (s : Fin m → Kˣ) (k : Idx m) : (daOf s (sw m k))⁻¹ = daOf s k := by
  rcases k with i | i | j <;> simp [daOf, sw]

theorem Q_diag (b c : K) (s : Fin m → Kˣ) (v : Idx m → K) :
    Q m K b c ((diagonal fun k => (daOf s k : K)) *ᵥ v) = Q m K b c v := by
  simp only [Q, CFSG.MatrixModel.minusQuadCore, mulVec_diagonal, daOf, Units.val_one, one_mul]
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (s i : K) * ((s i)⁻¹ : Kˣ) = 1 := by simp
  calc (s i : K) * v (.inl i) * (((s i)⁻¹ : Kˣ) * v (.inr (.inl i)))
      = ((s i : K) * ((s i)⁻¹ : Kˣ)) * (v (.inl i) * v (.inr (.inl i))) := by ring
    _ = _ := by rw [this, one_mul]

theorem Q_perm (b c : K) (v : Idx m → K) :
    Q m K b c ((permMat (sw m) : Matrix (Idx m) (Idx m) K) *ᵥ v) = Q m K b c v := by
  simp only [Q, CFSG.MatrixModel.minusQuadCore, permMat_mulVec, sw]
  congr 3
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem diag_mem_iso (b c : K) (s : Fin m → Kˣ) :
    (diagGL (daOf s) : GL (Idx m) K) ∈ Iso m K b c :=
  Subgroup.subset_closure fun v => by
    simpa [coe_diagGL] using Q_diag b c s v

theorem perm_mem_iso (b c : K) :
    (permGL sw_sw : GL (Idx m) K) ∈ Iso m K b c :=
  Subgroup.subset_closure fun v => by
    simpa [coe_permGL] using Q_perm b c v

theorem diag_sq_eq_comm (s : Fin m → Kˣ) :
    (diagGL (fun k => daOf s k * daOf s k) : GL (Idx m) K) =
      diagGL (daOf s) * permGL sw_sw * (diagGL (daOf s))⁻¹ * (permGL sw_sw)⁻¹ := by
  refine Units.ext ?_
  simp only [Units.val_mul, coe_diagGL, coe_diagGL_inv, permGL_inv, coe_permGL]
  rw [mul_assoc, mul_assoc, ← mul_assoc (permMat (sw m)), permMat_mul_diag_mul sw_sw,
    diagonal_mul_diagonal]
  congr 1
  funext k
  rw [daOf_sw_inv]

/-- The squared torus element lies in `Ω`. -/
theorem diag_sq_mem_omega (b c : K) (s : Fin m → Kˣ) :
    (diagGL (fun k => daOf s k * daOf s k) : GL (Idx m) K) ∈ OmegaM m K b c := by
  rw [diag_sq_eq_comm, omega_eq]
  exact Subgroup.commutator_mem_commutator (diag_mem_iso b c s) (perm_mem_iso b c)

/-- The anisotropic-plane indices. -/
@[expose] def midSet (m : ℕ) : Set (Idx m) := {k | ∃ j, k = .inr (.inr j)}

theorem torus_sep (s : Fin m → Kˣ) (P1 : ∀ i, s i * s i ≠ 1)
    (P2 : Function.Injective fun i => s i * s i) (P3 : ∀ i j, (s i * s i) * (s j * s j) ≠ 1) :
    ∀ i j : Idx m, i ≠ j → ¬(i ∈ midSet m ∧ j ∈ midSet m) →
      (fun k => daOf s k * daOf s k) i ≠ (fun k => daOf s k * daOf s k) j := by
  have key : ∀ i : Fin m, (s i)⁻¹ * (s i)⁻¹ = (s i * s i)⁻¹ := fun i => by group
  intro i j hne hM h
  simp only [daOf] at h
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp only [daOf] at h
  · exact hne (by rw [P2 h])
  · rw [key] at h
    exact P3 i j (by rw [h]; group)
  · exact P1 i (by simpa using h)
  · rw [key] at h
    exact P3 j i (by rw [← h]; group)
  · rw [key, key, _root_.inv_inj] at h
    exact hne (by rw [P2 h])
  · rw [key] at h
    exact P1 i (inv_eq_one.1 (by simpa using h))
  · exact P1 j (by simpa using h.symm)
  · rw [key] at h
    exact P1 j (inv_eq_one.1 (by simpa using h.symm))
  · exact hM ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem torus_params (m : ℕ) (K : Type) [Field K] [Finite K] (hq : 4 * m + 2 ≤ Nat.card K) :
    ∃ s : Fin m → Kˣ, (∀ i, s i * s i ≠ 1) ∧ (Function.Injective fun i => s i * s i) ∧
      ∀ i j, (s i * s i) * (s j * s j) ≠ 1 := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  have hk : 4 * m + 1 ≤ Fintype.card Kˣ := by
    rw [Fintype.card_units]
    have : Nat.card K = Fintype.card K := Nat.card_eq_fintype_card
    omega
  obtain ⟨T, hT, hsq, hne, hinv⟩ := exists_square_set m hk
  let e : T ≃ Fin m := T.equivFinOfCardEq hT
  let s : Fin m → Kˣ := fun i => Classical.choose (hsq (e.symm i).1 (e.symm i).2)
  have hs : ∀ i, (e.symm i).1 = s i ^ 2 := fun i => Classical.choose_spec (hsq (e.symm i).1 (e.symm i).2)
  have ht : ∀ i, s i * s i = (e.symm i).1 := fun i => by rw [hs, pow_two]
  refine ⟨s, fun i => ?_, fun i j hij => ?_, fun i j h => ?_⟩
  · rw [ht]; exact (hne _ (e.symm i).2).1
  · simp only [ht] at hij
    exact e.symm.injective (Subtype.ext hij)
  · simp only [ht] at h
    have h' : (e.symm i).1 = ((e.symm j).1)⁻¹ := eq_inv_of_mul_eq_one_left h
    exact hinv _ (e.symm j).2 (h' ▸ (e.symm i).2)

end CFSG.LeanEval.Ore.OmegaMinus
