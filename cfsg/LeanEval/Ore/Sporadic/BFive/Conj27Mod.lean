module

public import LeanEval.Ore.Sporadic.B3B.H5Main
public import LeanEval.Ore.Sporadic.B3B.NineS2

/-!
# Order-27 elements of `B`: the finite model computations in `Mod = V ⋊ S`

`A9 ∈ S` acts on `V = 𝔽₃⁸` as a single Jordan block (size 8), so `V / im (A9 - 1) ≅ 𝔽₃`, given by the
functional `lam`.  For a lift `g` of `⟨u, A9⟩` one has `g ^ 9 = t ^ (2 * lam u ^ 2)` (`Yn_A9`), the
classes `lam u = ±1` of `Mod` fuse to the single class of `⟨u0, A9⟩` (`exists_conj_u0`).
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

theorem A9_val : ((A9 : GL (Fin 8) (ZMod 3)) : Mat8) = toMat A9D := A9_rep.2.symm

theorem A9inv_val : (((A9⁻¹ : S) : GL (Fin 8) (ZMod 3)) : Mat8) = toMat A9iD := by
  rw [← A9i_eq]; exact A9i_rep.2.symm

theorem act_A9 (v : V) : act A9 v = toMat A9D *ᵥ v := by unfold act; rw [A9_val]

theorem act_A9inv (v : V) : act A9⁻¹ v = toMat A9iD *ᵥ v := by unfold act; rw [A9inv_val]

/-- the functional with kernel `im (A9 - 1)` -/
@[expose] def lamV : V := ![1, 0, 0, 2, 1, 2, 1, 1]
@[expose] def lam (u : V) : ZMod 3 := lamV ⬝ᵥ u
/-- representative vector with `lam u0 = 1` -/
@[expose] def u0 : V := ![0, 0, 0, 0, 0, 0, 0, 1]
/-- right inverse of `1 - A9` on `ker lam` -/
@[expose] def Rm : Mat8 := !![1, 0, 1, 2, 1, 2, 2, 0; 0, 1, 1, 2, 1, 2, 2, 0; 2, 1, 1, 2, 2, 0, 0, 0;
  0, 2, 0, 0, 0, 1, 0, 0; 0, 1, 2, 1, 0, 2, 1, 0; 0, 0, 2, 1, 2, 1, 1, 0; 2, 2, 2, 0, 2, 2, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0]
/-- a vector fixed by `A9` -/
@[expose] def zK : V := ![1, 2, 1, 1, 2, 0, 0, 1]

theorem lam_neg (u : V) : lam (-u) = - lam u := by simp [lam]

theorem lam_u0 : lam u0 = 1 := by decide +kernel

theorem Rm_mat : (1 - toMat A9D) * Rm = 1 - Matrix.vecMulVec u0 lamV := by decide +kernel

theorem Rm_spec (u : V) (h : lam u = 1) :
    u + Rm *ᵥ (u0 - u) - toMat A9D *ᵥ (Rm *ᵥ (u0 - u)) = u0 := by
  have h1 : (1 - toMat A9D) *ᵥ (Rm *ᵥ (u0 - u)) = u0 - u := by
    rw [Matrix.mulVec_mulVec, Rm_mat, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.vecMulVec_mulVec]
    have : lamV ⬝ᵥ (u0 - u) = 0 := by
      rw [dotProduct_sub]
      have e : lamV ⬝ᵥ u0 = 1 := lam_u0
      have e2 : lamV ⬝ᵥ u = 1 := h
      rw [e, e2]; simp
    simp [this]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
  calc u + Rm *ᵥ (u0 - u) - toMat A9D *ᵥ (Rm *ᵥ (u0 - u))
      = u + (Rm *ᵥ (u0 - u) - toMat A9D *ᵥ (Rm *ᵥ (u0 - u))) := by abel
    _ = u0 := by rw [h1]; abel

theorem zK_fixed : toMat A9D *ᵥ zK = zK := by decide +kernel

/-- the iterates `(iota X⁻¹)`-products giving `(s * φ y) ^ n = s ^ n * φ (Yn X n y)` -/
@[expose] def Yn (X : Mod) : ℕ → Heis frmA → Heis frmA
  | 0, _ => 1
  | n + 1, y => iota X⁻¹ (Yn X n y) * y

theorem iota_inv_A9 (x : Heis frmA) :
    iota (⟨0, A9⟩ : Mod)⁻¹ x = ⟨toMat A9iD *ᵥ x.v, x.a⟩ := by
  rw [Mod.inv_def, iota_apply]
  simp only [act_zero, neg_zero, Om_zero_left, add_zero]
  rw [act_A9inv]

/-- the computable iteration for `y = ⟨v, 0⟩` -/
@[expose] def YP (v : V) : ℕ → V × ZMod 3
  | 0 => (0, 0)
  | n + 1 => (toMat A9iD *ᵥ (YP v n).1 + v, (YP v n).2 + 2 * Om (toMat A9iD *ᵥ (YP v n).1) v)

theorem Yn_YP (v : V) (n : ℕ) :
    Yn ⟨0, A9⟩ n ⟨v, 0⟩ = ⟨(YP v n).1, (YP v n).2⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Yn, ih, iota_inv_A9]
    refine Heis.ext ?_ ?_ <;> simp [Heis.mul_def, frmA_B, YP]

/-- matrix form of the iteration -/
@[expose] def Lm (M : Mat8) : ℕ → Mat8
  | 0 => 0
  | n + 1 => M * Lm M n + 1

@[expose] def Pm (M : Mat8) : ℕ → Mat8
  | 0 => 0
  | n + 1 => Pm M n + (M * Lm M n)ᵀ * frm + (M * Lm M n)ᵀ * frm

theorem YP_eq (v : V) (n : ℕ) :
    YP v n = (Lm (toMat A9iD) n *ᵥ v, v ⬝ᵥ (Pm (toMat A9iD) n *ᵥ v)) := by
  induction n with
  | zero => simp [YP, Lm, Pm]
  | succ n ih =>
    simp only [YP, ih, Lm, Pm]
    refine Prod.ext ?_ ?_
    · simp [Matrix.add_mulVec, Matrix.mulVec_mulVec]
    · simp only [Matrix.add_mulVec, dotProduct_add, Matrix.mulVec_mulVec, Om, ← Matrix.mulVec_mulVec]
      have e : v ⬝ᵥ ((toMat A9iD * Lm (toMat A9iD) n)ᵀ *ᵥ (frm *ᵥ v)) =
          (toMat A9iD *ᵥ (Lm (toMat A9iD) n *ᵥ v)) ⬝ᵥ (frm *ᵥ v) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec_mulVec] at e ⊢
      rw [e]; ring

theorem Lm9 : Lm (toMat A9iD) 9 = 0 := by decide +kernel

/-- the quadratic form `2 * lam (A v) ^ 2` as a matrix -/
@[expose] def Ee : Mat8 := Matrix.vecMulVec (lamV ᵥ* toMat A9D) (lamV ᵥ* toMat A9D)

theorem Pm9_skew : (Pm (toMat A9iD) 9 - Ee - Ee) + (Pm (toMat A9iD) 9 - Ee - Ee)ᵀ = 0 := by
  decide +kernel

theorem quad_zero {D : Mat8} (h : D + Dᵀ = 0) (v : V) : v ⬝ᵥ (D *ᵥ v) = 0 := by
  have e : v ⬝ᵥ (Dᵀ *ᵥ v) = v ⬝ᵥ (D *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have h2 : v ⬝ᵥ (D *ᵥ v) + v ⬝ᵥ (Dᵀ *ᵥ v) = 0 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, h, Matrix.zero_mulVec, dotProduct_zero]
  rw [e] at h2
  have : (2 : ZMod 3) * (v ⬝ᵥ (D *ᵥ v)) = 0 := by rw [two_mul]; exact h2
  have h3 : (2 : ZMod 3) * ((2 : ZMod 3) * (v ⬝ᵥ (D *ᵥ v))) = v ⬝ᵥ (D *ᵥ v) := by
    rw [← mul_assoc]; 
    have : (2 : ZMod 3) * 2 = 1 := by decide
    rw [this, one_mul]
  rw [← h3, this, mul_zero]

theorem Ee_quad (v : V) : v ⬝ᵥ (Ee *ᵥ v) = lam (toMat A9D *ᵥ v) ^ 2 := by
  unfold Ee lam
  rw [Matrix.vecMulVec_mulVec, dotProduct_smul, ← Matrix.dotProduct_mulVec,
    Matrix.dotProduct_mulVec]
  simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
  rw [sq, dotProduct_comm v]

theorem Yn_A9 (v : V) :
    Yn ⟨0, A9⟩ 9 ⟨v, 0⟩ = Heis.cen (2 * lam (toMat A9D *ᵥ v) ^ 2) := by
  rw [Yn_YP, YP_eq, Lm9]
  refine Heis.ext (by simp [Heis.cen]) ?_
  show v ⬝ᵥ (Pm (toMat A9iD) 9 *ᵥ v) = 2 * lam (toMat A9D *ᵥ v) ^ 2
  have h := quad_zero Pm9_skew v
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub, Ee_quad] at h
  have : v ⬝ᵥ (Pm (toMat A9iD) 9 *ᵥ v) = 2 * lam (toMat A9D *ᵥ v) ^ 2 := by
    linear_combination h
  exact this

theorem negOne_comm (A : S) : negOne * A * negOne⁻¹ = A := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  apply Units.ext
  simp [negOne_val]

/-- all vectors with `lam u = ±1` give `Mod`-conjugate elements `⟨u, A9⟩` -/
theorem exists_conj_u0 (u : V) (h : lam u = 1 ∨ lam u = 2) :
    ∃ m : Mod, m * ⟨u, A9⟩ * m⁻¹ = ⟨u0, A9⟩ := by
  have key : ∀ w : V, lam w = 1 → ∃ m : Mod, m * ⟨w, A9⟩ * m⁻¹ = ⟨u0, A9⟩ := by
    intro w hw
    refine ⟨Mod.tr (Rm *ᵥ (u0 - w)), ?_⟩
    rw [Mod.conj_tr, act_A9]
    have := Rm_spec w hw
    rw [this]
  rcases h with h | h
  · exact key u h
  · have h' : lam (-u) = 1 := by rw [lam_neg, h]; decide
    obtain ⟨m, hm⟩ := key (-u) h'
    refine ⟨m * Mod.emb negOne, ?_⟩
    have e : Mod.emb negOne * ⟨u, A9⟩ * (Mod.emb negOne)⁻¹ = ⟨-u, A9⟩ := by
      rw [Mod.conj_emb, negOne_comm, act_negOne]
    calc m * Mod.emb negOne * ⟨u, A9⟩ * (m * Mod.emb negOne)⁻¹
        = m * (Mod.emb negOne * ⟨u, A9⟩ * (Mod.emb negOne)⁻¹) * m⁻¹ := by group
      _ = _ := by rw [e, hm]

end CFSG.LeanEval.Ore.B3B
