module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Sp.Torus
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.PSL

/-!
# The Levi factor `d(GL_n)` has width ≤ 22 (node `wSp-levi`)

`a = a₀ · diag(det a, 1, …, 1)` with `a₀ ∈ SL_n`; `d|_{SL_n}` is a homomorphism `SL_n → Sp` so
`sl_isCommProd_sixteen` gives 16; the torus part gives 6.
-/

public section

namespace NikolovSegal.Quasisimple.Width.Sp

open Matrix CFSG.Open

variable {n : ℕ} {K : Type} [Field K]

theorem det_diagGL (i : Fin n) (δ : Kˣ) :
    ((diagGL i δ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = δ := by
  show (diagonal (Function.update (1 : Fin n → K) i (δ : K))).det = δ
  rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp

theorem isCommProd_dSp [Finite K] (hn : 3 ≤ n) (a : GL (Fin n) K) : IsCommProd 22 (dSp a) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let δ : Kˣ := Matrix.GeneralLinearGroup.det a
  let t : GL (Fin n) K := diagGL i0 δ
  have hdett : ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = δ := det_diagGL i0 δ
  let a0 : GL (Fin n) K := a * t⁻¹
  have hdeta : ((a : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = δ :=
    Matrix.GeneralLinearGroup.val_det_apply a
  have hdet0 : ((a0 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = 1 := by
    have h1 : ((a0 * t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det =
        ((a : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det := by simp [a0]
    rw [Units.val_mul, det_mul, hdett, hdeta] at h1
    exact mul_right_cancel₀ δ.ne_zero (by rw [h1, one_mul])
  let s : SpecialLinearGroup (Fin n) K := ⟨(a0 : Matrix (Fin n) (Fin n) K), hdet0⟩
  have h16 := IsCommProd.map (dSp.comp Matrix.SpecialLinearGroup.toGL) (sl_isCommProd_sixteen hn s)
  have hs : (dSp.comp Matrix.SpecialLinearGroup.toGL) s = dSp a0 := by
    show dSp (Matrix.SpecialLinearGroup.toGL s) = dSp a0
    congr 1
    exact Units.ext rfl
  have h5 := isCommProd_dSp_diagGL (SingerOK.of_three hn) i0 δ
  have ha : dSp a = dSp a0 * dSp t := by
    rw [← map_mul]; congr 1; simp [a0]
  rw [ha]
  rw [hs] at h16
  exact (h16.mul h5).mono (by norm_num)

end NikolovSegal.Quasisimple.Width.Sp
