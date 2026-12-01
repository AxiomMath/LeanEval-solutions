module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.Sp4Aux
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Sur
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.Act
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.Core

/-!
# `Sp_4`: the Levi `SL_2` is covered by four `sur_a` blocks
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.C

open Matrix CFSG.Open NikolovSegal.Quasisimple.Width.Sp
open NikolovSegal.Quasisimple.LargeField.A (CoverSet)
open scoped MatrixGroups

variable {K : Type} [Field K]

theorem sp_prodFin_additive {G : Type*} [Group G] (f : K → G) (hmul : ∀ a b, f (a + b) = f a * f b)
    {L : ℕ} (a : Fin L → K) : prodFin (fun i => f (a i)) = f (∑ i, a i) := by
  have h0 : f 0 = 1 := by
    have := hmul 0 0
    rw [add_zero] at this
    exact (mul_eq_left.mp this.symm)
  induction L with
  | zero => simp [prodFin, h0]
  | succ L ih =>
    simp only [prodFin, List.ofFn_succ, List.prod_cons] at ih ⊢
    rw [ih (fun i => a i.succ), Fin.sum_univ_succ, hmul]

/-- A one-parameter additive family covered by one `sur_a`. -/
theorem sp_cover_additive {n : ℕ} [Finite K] (hK : 2 < Nat.card K) (f : K → StatedSp n K)
    (hmul : ∀ a b, f (a + b) = f a * f b)
    (hact : ∀ l : Kˣ, ∃ c : StatedSp n K, ∀ (μ : Kˣ) (σ : K ≃+* K) (t : K),
      (MulAut.conj c * spStd n K μ σ) (f t) = f ((l : K) * σ t))
    (μ : Fin 4 → Kˣ) (σ : Fin 4 → (K ≃+* K)) :
    ∃ c : Fin 4 → StatedSp n K, CoverSet (Set.range f) Set.univ
      (fun i => MulAut.conj (c i) * spStd n K (μ i) (σ i)) := by
  have h0 : f 0 = 1 := by
    have := hmul 0 0
    rw [add_zero] at this
    exact (mul_eq_left.mp this.symm)
  have hinv : ∀ t, (f t)⁻¹ = f (-t) := fun t => by
    rw [inv_eq_iff_mul_eq_one, ← hmul, add_neg_cancel, h0]
  obtain ⟨lam, hlam, hsur⟩ := sur_a (F := K) (M := 4) (c := 1) (by norm_num) (by omega) σ
    (fun _ => 1) (fun _ => one_ne_zero) (fun _ => 1) (fun _ => ⟨one_pos, le_rfl⟩)
  choose c hc using fun i => hact (Units.mk0 (lam i) (hlam i))
  refine ⟨c, ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨t, ht⟩ := hsur y
  refine ⟨fun i => f (t i), fun _ => trivial, ?_⟩
  have : ∀ i, twComm (MulAut.conj (c i) * spStd n K (μ i) (σ i)) (f (t i)) =
      f (lam i * σ i (t i) - t i) := by
    intro i
    rw [twComm, hc i, hinv, ← hmul]
    congr 1; simp [sub_eq_add_neg, add_comm]
  simp only [this]
  rw [sp_prodFin_additive f hmul, ht]
  simp

theorem sp_slFld_xSL (σ : K ≃+* K) (t : K) : A.slFld σ (xSL t) = xSL (σ t) := by
  apply Subtype.ext
  ext i j
  rw [A.slFld_apply]
  fin_cases i <;> fin_cases j <;> simp [xSL_val]

theorem sp_slFld_ySL (σ : K ≃+* K) (t : K) : A.slFld σ (ySL t) = ySL (σ t) := by
  apply Subtype.ext
  ext i j
  rw [A.slFld_apply]
  fin_cases i <;> fin_cases j <;> simp [ySL_val]

theorem sp_conj_levi (D : GL (Fin 2) K) (a b : SL(2, K))
    (h : D * Matrix.SpecialLinearGroup.toGL a * D⁻¹ = Matrix.SpecialLinearGroup.toGL b) :
    MulAut.conj (dSp D) (leviSL 2 K a) = leviSL 2 K b := by
  simp only [leviSL, MonoidHom.comp_apply, MulAut.conj_apply]
  rw [← map_inv, ← map_mul, ← map_mul, h]

theorem sp_levi_x (hn : 0 < 2) (l : Kˣ) (t : K) :
    MulAut.conj (dSp (diagGL (⟨0, hn⟩ : Fin 2) l)) (leviSL 2 K (xSL t)) = leviSL 2 K (xSL (l * t)) := by
  apply sp_conj_levi
  apply Units.ext
  simp only [Units.val_mul]
  have : ((diagGL (⟨0, hn⟩ : Fin 2) l)⁻¹ : GL (Fin 2) K) = diagGL (⟨0, hn⟩ : Fin 2) l⁻¹ := by
    apply Units.ext; rfl
  rw [this]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagGL, xSL_val, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.diagonal_apply, Function.update, Matrix.SpecialLinearGroup.toGL]

theorem sp_levi_y (hn : 1 < 2) (l : Kˣ) (t : K) :
    MulAut.conj (dSp (diagGL (⟨1, hn⟩ : Fin 2) l)) (leviSL 2 K (ySL t)) = leviSL 2 K (ySL (l * t)) := by
  apply sp_conj_levi
  apply Units.ext
  simp only [Units.val_mul]
  have : ((diagGL (⟨1, hn⟩ : Fin 2) l)⁻¹ : GL (Fin 2) K) = diagGL (⟨1, hn⟩ : Fin 2) l⁻¹ := by
    apply Units.ext; rfl
  rw [this]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagGL, ySL_val, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.diagonal_apply, Function.update, Matrix.SpecialLinearGroup.toGL]

theorem sp4_cover_x [Finite K] (hK : 2 < Nat.card K) :
    SpCov 2 K (Set.range fun t => leviSL 2 K (xSL t)) 4 := by
  intro μ σ
  refine sp_cover_additive hK _ (fun a b => by rw [xSL_add, map_mul]) (fun l => ?_) μ σ
  refine ⟨dSp (diagGL (⟨0, by omega⟩ : Fin 2) l), fun μ σ t => ?_⟩
  rw [MulAut.mul_apply, sp_spStd_leviSL, sp_slFld_xSL, sp_levi_x]

theorem sp4_cover_y [Finite K] (hK : 2 < Nat.card K) :
    SpCov 2 K (Set.range fun t => leviSL 2 K (ySL t)) 4 := by
  intro μ σ
  refine sp_cover_additive hK _ (fun a b => by rw [ySL_add, map_mul]) (fun l => ?_) μ σ
  refine ⟨dSp (diagGL (⟨1, by omega⟩ : Fin 2) l), fun μ σ t => ?_⟩
  rw [MulAut.mul_apply, sp_spStd_leviSL, sp_slFld_ySL, sp_levi_y]

theorem SpCov.anti {n : ℕ} {S S' : Set (StatedSp n K)} {L : ℕ} (h : SpCov n K S L)
    (hS : S' ⊆ S) : SpCov n K S' L := fun μ σ => by
  obtain ⟨c, hc⟩ := h μ σ
  exact ⟨c, hc.mono hS subset_rfl⟩

theorem spCov_blocks {n : ℕ} {N B : ℕ} (S : Fin N → Set (StatedSp n K))
    (hS : ∀ k, SpCov n K (S k) B) :
    SpCov n K {g | ∃ s : Fin N → StatedSp n K, (∀ k, s k ∈ S k) ∧ g = prodFin s} (N * B) := by
  intro μ σ
  let P : Fin N → Fin B → Fin (N * B) := fun k j => finProdFinEquiv (k, j)
  choose c hc using fun k => hS k (fun j => μ (P k j)) (fun j => σ (P k j))
  refine ⟨fun idx => c (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2, ?_⟩
  rintro g ⟨s, hs, rfl⟩
  obtain ⟨x, hx, hx'⟩ := CoverSet.blocks (fun k => hc k) s hs
  refine ⟨x, hx, ?_⟩
  rw [hx']
  simp only [Equiv.symm_apply_apply]
  have hP : ∀ i, P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 = i := fun i => by
    simp only [P]; exact finProdFinEquiv.apply_symm_apply i
  congr 1
  funext i
  simp only [hP]

theorem sp4_cover_levi [Finite K] (hK : 2 < Nat.card K) :
    SpCov 2 K (Set.range (leviSL 2 K)) (4 * 4) := by
  have h := spCov_blocks (n := 2) (B := 4)
    ![Set.range fun t => leviSL 2 K (ySL t), Set.range fun t => leviSL 2 K (xSL t),
      Set.range fun t => leviSL 2 K (ySL t), Set.range fun t => leviSL 2 K (xSL t)]
    (fun k => by fin_cases k <;> first | exact sp4_cover_x hK | exact sp4_cover_y hK)
  refine h.anti ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨a, b, c, d, rfl⟩ := sl2_dec g
  refine ⟨![leviSL 2 K (ySL a), leviSL 2 K (xSL b), leviSL 2 K (ySL c), leviSL 2 K (xSL d)],
    fun k => by fin_cases k <;> exact ⟨_, rfl⟩, ?_⟩
  simp [prodFin, List.ofFn_succ, map_mul, mul_assoc]

end NikolovSegal.Quasisimple.LargeField.C
