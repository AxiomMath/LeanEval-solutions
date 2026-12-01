module

public import LeanEval.Ore.Lie.POmegaMinus.Base.Norm
public import LeanEval.Ore.Lie.POmegaMinus.Base.Gen
public import LeanEval.Ore.Lie.POmegaMinus.Form

/-!
# B1: `ρ(SL₂(F))` is transitive on hyperbolic pairs of singular vectors.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus.Base

open Matrix

variable {K : Type} [Field K] [Finite K] (b c : K) [Fact (Irreducible (fp b c))]

/-- the standard hyperbolic pair -/
@[expose] def e0 : Idx 1 → K := Pi.single (.inl 0) 1
@[expose] def f0 : Idx 1 → K := Pi.single (.inr (.inl 0)) 1

theorem Phi_e0 : Phi b c (e0 : Idx 1 → K) = !![1, 0; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Phi, wv, e0, Pi.single_apply]

theorem Phi_f0 : Phi b c (f0 : Idx 1 → K) = !![0, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Phi, wv, f0, Pi.single_apply]

theorem algQ (v : Idx 1 → K) :
    algebraMap K (F b c) (Q 1 K b c v) =
      algebraMap K _ (v (.inl 0)) * algebraMap K _ (v (.inr (.inl 0))) +
        wv b c (v (.inr (.inr 0))) (v (.inr (.inr 1))) * sg b c (wv b c (v (.inr (.inr 0))) (v (.inr (.inr 1)))) := by
  have h := det_Phi b c v
  rw [Matrix.det_fin_two] at h
  simp only [Phi, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at h
  linear_combination h

theorem sg_eq_zero {p : F b c} (h : sg b c p = 0) : p = 0 := by
  have := sg_sg b c p
  rw [h, map_zero] at this
  exact this.symm

theorem wv_eq_zero {z0 z1 : K} (h : wv b c z0 z1 = 0) : z0 = 0 ∧ z1 = 0 := by
  have := coord_unique b c z0 (-z1) (by simpa [wv, sub_eq_add_neg] using h)
  exact ⟨this.1, neg_eq_zero.1 this.2⟩

theorem exists_A_e (v : Idx 1 → K) (hv : Q 1 K b c v = 0) (hne : v ≠ 0) :
    ∃ A : SpecialLinearGroup (Fin 2) (F b c), act b c A e0 = v := by
  have hQ := algQ b c v
  rw [hv, map_zero] at hQ
  set X := algebraMap K (F b c) (v (.inl 0)) with hX
  set Y := algebraMap K (F b c) (v (.inr (.inl 0))) with hY
  set W := wv b c (v (.inr (.inr 0))) (v (.inr (.inr 1))) with hW
  have hP : Phi b c v = !![X, W; sg b c W, -Y] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Phi, hX, hY, hW]
  by_cases hx : v (.inl 0) = 0
  · have hX0 : X = 0 := by rw [hX, hx, map_zero]
    have hW0 : W = 0 := by
      rw [hX0, zero_mul, zero_add] at hQ
      rcases mul_eq_zero.1 hQ.symm with h | h
      · exact h
      · exact sg_eq_zero b c h
    have hy : v (.inr (.inl 0)) ≠ 0 := by
      intro hy0
      apply hne
      obtain ⟨h0, h1⟩ := wv_eq_zero b c hW0
      ext i
      rcases i with ⟨i⟩ | ⟨i⟩ | ⟨i⟩
      · fin_cases i; simpa using hx
      · fin_cases i; simpa using hy0
      · fin_cases i
        · simpa using h0
        · simpa using h1
    obtain ⟨g, hg⟩ := exists_norm b c (-v (.inr (.inl 0)))
    have hg0 : g ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hg
      have : v (.inr (.inl 0)) = 0 := by
        have := alg_inj b c (by simpa using hg.symm : algebraMap K (F b c) (-v (.inr (.inl 0))) = algebraMap K (F b c) 0)
        simpa using this
      exact hy this
    have hdet : (!![0, -g⁻¹; g, 0] : Matrix (Fin 2) (Fin 2) (F b c)).det = 1 := by
      rw [det_fin_two]; simp; field_simp
    let A : SpecialLinearGroup (Fin 2) (F b c) := ⟨!![0, -g⁻¹; g, 0], hdet⟩
    have hA : (A : Matrix (Fin 2) (Fin 2) (F b c)) = !![0, -g⁻¹; g, 0] := rfl
    refine ⟨A, ?_⟩
    apply Phi_inj b c
    rw [act_spec, hA, Phi_e0, hP, hX0, hW0]
    ext i j
    have hg' : g * sg b c g = -Y := by rw [hg]; simp [hY]
    fin_cases i <;> fin_cases j <;> simp [ct, Matrix.mul_apply, Fin.sum_univ_two, hg']
  · have hX0 : X ≠ 0 := by simpa [hX] using hx
    obtain ⟨a, ha⟩ := exists_norm b c (v (.inl 0))
    rw [← hX] at ha
    have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at ha; exact hX0 ha.symm
    have hsa : sg b c a ≠ 0 := fun h => ha0 (sg_eq_zero b c h)
    have hdet : (!![a, 0; sg b c W / sg b c a, a⁻¹] : Matrix (Fin 2) (Fin 2) (F b c)).det = 1 := by
      rw [det_fin_two]; simp; field_simp
    let A : SpecialLinearGroup (Fin 2) (F b c) := ⟨!![a, 0; sg b c W / sg b c a, a⁻¹], hdet⟩
    have hA : (A : Matrix (Fin 2) (Fin 2) (F b c)) = !![a, 0; sg b c W / sg b c a, a⁻¹] := rfl
    refine ⟨A, ?_⟩
    apply Phi_inj b c
    rw [act_spec, hA, Phi_e0, hP]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ct, Matrix.mul_apply, Fin.sum_univ_two, sg_sg]
    · exact ha
    · field_simp
    · field_simp
    · field_simp
      linear_combination (-1 : F b c) * hQ + Y * ha

theorem act_inv_act (A : SpecialLinearGroup (Fin 2) (F b c)) (v : Idx 1 → K) :
    act b c A⁻¹ (act b c A v) = v := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (A : SpecialLinearGroup (Fin 2) (F b c)) (v : Idx 1 → K) :
    act b c A (act b c A⁻¹ v) = v := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem Bf_act (A : SpecialLinearGroup (Fin 2) (F b c)) (v w : Idx 1 → K) :
    Bf b c (act b c A v) (act b c A w) = Bf b c v w := by
  have h1 := Q_add (b := b) (c := c) (m := 1) v w
  have h2 := Q_add (b := b) (c := c) (m := 1) (act b c A v) (act b c A w)
  rw [← act_add, Q_act, Q_act, Q_act] at h2
  linear_combination h1 - h2

theorem Bf_e0 (w : Idx 1 → K) : Bf b c (e0 : Idx 1 → K) w = w (.inr (.inl 0)) := by
  simp [Bf, e0, Pi.single_apply]

/-- the upper unipotent `[[1,s],[0,1]]`. -/
@[expose] noncomputable def uni (s : F b c) : SpecialLinearGroup (Fin 2) (F b c) := ⟨!![1, s; 0, 1], by simp [det_fin_two]⟩

theorem act_uni_e0 (s : F b c) : act b c (uni b c s) e0 = e0 := by
  apply Phi_inj b c
  have hA : ((uni b c s : SpecialLinearGroup (Fin 2) (F b c)) : Matrix (Fin 2) (Fin 2) (F b c)) = !![1, s; 0, 1] := rfl
  rw [act_spec, hA, Phi_e0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ct, Matrix.mul_apply, Fin.sum_univ_two]

theorem Phi_act_uni_f0 (s : F b c) :
    Phi b c (act b c (uni b c s) f0) = !![-(s * sg b c s), -s; -(sg b c s), -1] := by
  have hA : ((uni b c s : SpecialLinearGroup (Fin 2) (F b c)) : Matrix (Fin 2) (Fin 2) (F b c)) = !![1, s; 0, 1] := rfl
  rw [act_spec, hA, Phi_f0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ct, Matrix.mul_apply, Fin.sum_univ_two]

theorem exists_A_pair (e f : Idx 1 → K) (he : Q 1 K b c e = 0) (hf : Q 1 K b c f = 0)
    (hef : Bf b c e f = 1) :
    ∃ A : SpecialLinearGroup (Fin 2) (F b c), act b c A e0 = e ∧ act b c A f0 = f := by
  have hne : e ≠ 0 := by
    rintro rfl
    have : Bf b c (0 : Idx 1 → K) f = 0 := by simp [Bf]
    rw [this] at hef; exact zero_ne_one hef
  obtain ⟨A0, rfl⟩ := exists_A_e b c e he hne
  set f' := act b c A0⁻¹ f with hf'
  have hQf' : Q 1 K b c f' = 0 := by rw [hf', Q_act, hf]
  have hB : Bf b c e0 f' = 1 := by
    have := Bf_act b c A0⁻¹ (act b c A0 e0) f
    rw [act_inv_act] at this
    rw [this, hef]
  rw [Bf_e0] at hB
  have hQ := algQ b c f'
  rw [hQf', map_zero, hB, map_one, mul_one] at hQ
  simp only [AdjoinRoot.algebraMap_eq] at hQ
  set W := wv b c (f' (.inr (.inr 0))) (f' (.inr (.inr 1))) with hW
  refine ⟨A0 * uni b c (-W), ?_, ?_⟩
  · rw [act_mul, act_uni_e0]
  · rw [act_mul]
    have : act b c (uni b c (-W)) f0 = f' := by
      apply Phi_inj b c
      rw [Phi_act_uni_f0]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Phi, hB, ← hW]
      linear_combination hQ
    rw [this, hf', act_act_inv]

end CFSG.LeanEval.Ore.OmegaMinus.Base
