module

public import LeanEval.Ore.Lie.ExcResidue.F4Four.Theta
public import LeanEval.Ore.Lie.ExcResidue.F4Four.Omega
public import LeanEval.Ore.Lie.ExcResidue.TorusPiDiagE8

/-!
# F4(4), piece (d): `real_F4four`

`ω π(c) ω⁻¹ = π(θ c)` for `c ∈ LSub w`, from the inverter `ω` (`Omega.lean`) and `θ` (`Theta.lean`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Four

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall CFSG.LeanEval.Ore.ExcResidue CFSG.LeanEval.Ore.ExcResidue.Q2Bit
  CFSG.LeanEval.Ore.ExcResidue.F4Three

open scoped Matrix

variable {K : Type} [Field K]

section torus

/-- `x(t) y(-t⁻¹) x(t)` in `SL₃` on the simple pair `(i, i+1)` -/
@[expose] def Wt3 (i : Fin 2) (t : Kˣ) : Matrix.SpecialLinearGroup (Fin 3) K :=
  Matrix.SpecialLinearGroup.transvection (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) (t : K) *
  Matrix.SpecialLinearGroup.transvection (show i.succ ≠ i.castSucc from Fin.castSucc_lt_succ.ne')
    (-((t⁻¹ : Kˣ) : K)) *
  Matrix.SpecialLinearGroup.transvection (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) (t : K)

@[expose] def hSL3 (i : Fin 2) (t : Kˣ) : Matrix.SpecialLinearGroup (Fin 3) K := Wt3 i t * Wt3 i (-1)

@[expose] def Wt2 (t : Kˣ) : Matrix.SpecialLinearGroup (Fin 2) K :=
  Matrix.SpecialLinearGroup.transvection (show (0 : Fin 1).castSucc ≠ (0 : Fin 1).succ from Fin.castSucc_lt_succ.ne) (t : K) *
  Matrix.SpecialLinearGroup.transvection (show (0 : Fin 1).succ ≠ (0 : Fin 1).castSucc from Fin.castSucc_lt_succ.ne')
    (-((t⁻¹ : Kˣ) : K)) *
  Matrix.SpecialLinearGroup.transvection (show (0 : Fin 1).castSucc ≠ (0 : Fin 1).succ from Fin.castSucc_lt_succ.ne) (t : K)

@[expose] def hSL2 (t : Kˣ) : Matrix.SpecialLinearGroup (Fin 2) K := Wt2 t * Wt2 (-1)

theorem hSL3_zero (t : Kˣ) : (hSL3 0 t : Matrix (Fin 3) (Fin 3) K) = Matrix.diagonal ![(t : K), ((t⁻¹ : Kˣ) : K), 1] := by
  have h : (t : K) * ((t⁻¹ : Kˣ) : K) = 1 := by rw [← Units.val_mul]; simp
  have h' : ((t⁻¹ : Kˣ) : K) * (t : K) = 1 := by rw [mul_comm]; exact h
  simp only [hSL3, Wt3, Matrix.SpecialLinearGroup.coe_mul]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [hSL3, Wt3, Matrix.SpecialLinearGroup.transvection, Matrix.transvection, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.single_apply, Matrix.diagonal_apply, Matrix.SpecialLinearGroup.coe_mul, h, h']

theorem hSL3_one (t : Kˣ) : (hSL3 1 t : Matrix (Fin 3) (Fin 3) K) = Matrix.diagonal ![1, (t : K), ((t⁻¹ : Kˣ) : K)] := by
  have h : (t : K) * ((t⁻¹ : Kˣ) : K) = 1 := by rw [← Units.val_mul]; simp
  have h' : ((t⁻¹ : Kˣ) : K) * (t : K) = 1 := by rw [mul_comm]; exact h
  simp only [hSL3, Wt3, Matrix.SpecialLinearGroup.coe_mul]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.SpecialLinearGroup.transvection, Matrix.transvection, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.single_apply, Matrix.diagonal_apply, h, h']

theorem hSL2_val (t : Kˣ) : (hSL2 t : Matrix (Fin 2) (Fin 2) K) = Matrix.diagonal ![(t : K), ((t⁻¹ : Kˣ) : K)] := by
  have h : (t : K) * ((t⁻¹ : Kˣ) : K) = 1 := by rw [← Units.val_mul]; simp
  have h' : ((t⁻¹ : Kˣ) : K) * (t : K) = 1 := by rw [mul_comm]; exact h
  simp only [hSL2, Wt2, Matrix.SpecialLinearGroup.coe_mul]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.SpecialLinearGroup.transvection, Matrix.transvection, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single_apply, Matrix.diagonal_apply, h, h']

theorem diag3_eq (w : Kˣ) : diag3 w = hSL3 0 w * hSL3 1 w := by
  refine Subtype.ext ?_
  rw [Matrix.SpecialLinearGroup.coe_mul, hSL3_zero, hSL3_one, Matrix.diagonal_mul_diagonal]
  show Matrix.diagonal _ = _
  congr 1
  ext i; fin_cases i <;> simp

theorem diag2_eq (w : Kˣ) : diag2 w = hSL2 (w⁻¹) := by
  refine Subtype.ext ?_
  rw [hSL2_val]
  simp [diag2]

section rho

variable {ρ : G1 K →* ModGL Tag.F4 K} (hN : NormG1K ρ)

include hN

theorem rho_Wt3 (i : Fin 2) (t : Kˣ) : ρ (Wt3 i t, 1) = weylElt Tag.F4 K (nodeF4A2 i) t := by
  have e : ((Wt3 i t : Matrix.SpecialLinearGroup (Fin 3) K), (1 : Matrix.SpecialLinearGroup (Fin 2) K)) =
      (Matrix.SpecialLinearGroup.transvection (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) (t : K), 1) *
      (Matrix.SpecialLinearGroup.transvection (show i.succ ≠ i.castSucc from Fin.castSucc_lt_succ.ne')
        (-((t⁻¹ : Kˣ) : K)), 1) *
      (Matrix.SpecialLinearGroup.transvection (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) (t : K), 1) := by
    simp [Wt3]
  rw [e, map_mul, map_mul, hN.1 i, hN.2.1 i, weylElt_eq_xyx']

theorem rho_hSL3 (i : Fin 2) (t : Kˣ) : ρ (hSL3 i t, 1) = torusElt Tag.F4 K (nodeF4A2 i) t := by
  have e : ((hSL3 i t : Matrix.SpecialLinearGroup (Fin 3) K), (1 : Matrix.SpecialLinearGroup (Fin 2) K)) =
      (Wt3 i t, 1) * (Wt3 i (-1), 1) := by simp [hSL3]
  rw [e, map_mul, rho_Wt3 hN, rho_Wt3 hN]; rfl

theorem rho_Wt2 (t : Kˣ) : ρ (1, Wt2 t) = weylElt Tag.F4 K (nodeF4A1 0) t := by
  have e : ((1 : Matrix.SpecialLinearGroup (Fin 3) K), (Wt2 t : Matrix.SpecialLinearGroup (Fin 2) K)) =
      (1, Matrix.SpecialLinearGroup.transvection (show (0 : Fin 1).castSucc ≠ (0 : Fin 1).succ from Fin.castSucc_lt_succ.ne) (t : K)) *
      (1, Matrix.SpecialLinearGroup.transvection (show (0 : Fin 1).succ ≠ (0 : Fin 1).castSucc from Fin.castSucc_lt_succ.ne')
        (-((t⁻¹ : Kˣ) : K))) *
      (1, Matrix.SpecialLinearGroup.transvection (show (0 : Fin 1).castSucc ≠ (0 : Fin 1).succ from Fin.castSucc_lt_succ.ne) (t : K)) := by
    simp [Wt2]
  rw [e, map_mul, map_mul, hN.2.2.1 0, hN.2.2.2 0, weylElt_eq_xyx']

theorem rho_hSL2 (t : Kˣ) : ρ (1, hSL2 t) = torusElt Tag.F4 K (nodeF4A1 0) t := by
  have e : ((1 : Matrix.SpecialLinearGroup (Fin 3) K), (hSL2 t : Matrix.SpecialLinearGroup (Fin 2) K)) =
      (1, Wt2 t) * (1, Wt2 (-1)) := by simp [hSL2]
  rw [e, map_mul, rho_Wt2 hN, rho_Wt2 hN]; rfl

/-- `ρ(g₁) = t₀(w) t₁(w) t₃(w⁻¹)` -/
theorem rho_g1 (w : Kˣ) : ρ (g1 w) = torusElt Tag.F4 K 0 w * torusElt Tag.F4 K 1 w *
    torusElt Tag.F4 K 3 (w⁻¹) := by
  have e : g1 w = (hSL3 0 w, 1) * (hSL3 1 w, 1) * (1, hSL2 (w⁻¹)) := by
    simp [g1, diag3_eq, diag2_eq]
  rw [e, map_mul, map_mul, rho_hSL3 hN, rho_hSL3 hN, rho_hSL2 hN]
  rfl

end rho

end torus

section flip

@[expose] def flipSLhom : Matrix.SpecialLinearGroup (Fin 3) K →* Matrix.SpecialLinearGroup (Fin 3) K :=
  MonoidHom.mk' flipSL (by
    intro A B
    refine Subtype.ext ?_
    show Wm * (((A * B)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)ᵀ * Wm = _
    rw [mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
    exact Wm_conj_mul _ _)

theorem flipSL_tv [CharP K 2] (i j : Fin 3) (hij : i ≠ j) (c : K) :
    flipSL (Matrix.SpecialLinearGroup.transvection hij c) =
      Matrix.SpecialLinearGroup.transvection (show Fin.rev j ≠ Fin.rev i from
        fun e => hij (Fin.rev_injective e).symm) c := by
  refine Subtype.ext ?_
  show Wm * (((Matrix.SpecialLinearGroup.transvection hij c)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) K) :
    Matrix (Fin 3) (Fin 3) K)ᵀ * Wm = _
  rw [Matrix.SpecialLinearGroup.transvection_inv, CharTwo.neg_eq]
  fin_cases i <;> fin_cases j <;> simp at hij <;>
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Wm, Matrix.SpecialLinearGroup.transvection, Matrix.transvection, Matrix.single_apply,
        Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply, Fin.rev, Matrix.vecMul, dotProduct, Matrix.add_apply]

variable {ρ : G1 K →* ModGL Tag.F4 K}

end flip

section main

variable [Finite K] [CharP K 2] (w : Kˣ)

theorem real_of_omega (hw3 : w ^ 3 = 1) {π : LSub w →* ModGL Tag.F4 K}
    (hN : NormG1K (π.comp ((incG1 (K := K)).codRestrict (LSub w)
        fun A => Subgroup.subset_closure (Or.inl ⟨A, rfl⟩))))
    (hT : TwoHomSpec nodeF4A2 nodeF4A1 (π.comp ((incG1 (K := K)).codRestrict (LSub w)
        fun A => Subgroup.subset_closure (Or.inl ⟨A, rfl⟩))))
    (hz : π ⟨zD w, Subgroup.subset_closure (Or.inr rfl)⟩ = torusElt Tag.F4 K 2 w)
    (ω : ModGL Tag.F4 K)
    (ω1 : ∀ i k : Fin 3, i ≠ k → ∀ c : K,
      ω * pinnedX Tag.F4 K (pathRoot nodeF4A2 i k) c * ω⁻¹ =
        pinnedX Tag.F4 K (pathRoot nodeF4A2 (Fin.rev k) (Fin.rev i)) c)
    (ω2 : ∀ i k : Fin 2, i ≠ k → ∀ c : K,
      ω * pinnedX Tag.F4 K (pathRoot nodeF4A1 i k) c * ω⁻¹ = pinnedX Tag.F4 K (pathRoot nodeF4A1 i k) c)
    (ω3 : ∀ w : Kˣ, ω * torusElt Tag.F4 K 2 w * ω⁻¹ =
      torusElt Tag.F4 K 0 (w ^ (-2 : ℤ)) * torusElt Tag.F4 K 1 (w ^ (-2 : ℤ)) *
        torusElt Tag.F4 K 2 w⁻¹ * torusElt Tag.F4 K 3 w⁻¹) (c : LSub w) :
    ω * π c * ω⁻¹ = π ⟨theta (c : Amb K), theta_mem w hw3 c c.2⟩ := by
  obtain ⟨ε₁, ε₂, π₁, π₂, h₁, h₂, hρ⟩ := hT
  have f1 : ∀ A, ω * π₁ A * ω⁻¹ = π₁ (flipSL A) := by
    have key : (MulAut.conj ω).toMonoidHom.comp π₁ = π₁.comp flipSLhom := by
      refine MonoidHom.eq_of_eqOn_dense
        (CFSG.ClassicalGroups.SpecialLinear.closure_transvection_eq_top (ι := Fin 3) (K := K)) ?_
      rintro _ ⟨i, j, hij, c, rfl⟩
      simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        MulAut.conj_apply]
      show _ = π₁ (flipSL _)
      rw [flipSL_tv i j hij c, h₁.2 i j hij, h₁.2 (Fin.rev j) (Fin.rev i),
        cast_eq_one_of_sign (h₁.1 i j), cast_eq_one_of_sign (h₁.1 (Fin.rev j) (Fin.rev i)),
        one_mul, ω1 i j hij]
    intro A
    have := DFunLike.congr_fun key A
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      MulAut.conj_apply] at this
    exact this
  have f2 : ∀ B, ω * π₂ B * ω⁻¹ = π₂ B := by
    have key : (MulAut.conj ω).toMonoidHom.comp π₂ = π₂ := by
      refine MonoidHom.eq_of_eqOn_dense
        (CFSG.ClassicalGroups.SpecialLinear.closure_transvection_eq_top (ι := Fin 2) (K := K)) ?_
      rintro _ ⟨i, j, hij, c, rfl⟩
      simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        MulAut.conj_apply]
      rw [h₂.2 i j hij, cast_eq_one_of_sign (h₂.1 i j), one_mul, ω2 i j hij]
    intro B
    have := DFunLike.congr_fun key B
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      MulAut.conj_apply] at this
    exact this
  let Th : LSub w →* LSub w :=
    MonoidHom.mk' (fun c : LSub w => (⟨theta (c : Amb K), theta_mem w hw3 c c.2⟩ : LSub w))
      (fun a b => Subtype.ext (map_mul theta (a : Amb K) (b : Amb K)))
  have hdense : Subgroup.closure ((Subtype.val : LSub w → Amb K) ⁻¹'
      (Set.range (incG1 (K := K)) ∪ {zD w})) = ⊤ := Subgroup.closure_closure_coe_preimage
  have key : (MulAut.conj ω).toMonoidHom.comp π = π.comp Th := by
    refine MonoidHom.eq_of_eqOn_dense hdense ?_
    rintro ⟨x, hx⟩ hxs
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      MulAut.conj_apply]
    rcases (show x ∈ Set.range (incG1 (K := K)) ∪ {zD w} from hxs) with ⟨P, rfl⟩ | h
    · obtain ⟨A, B⟩ := P
      have e1 : π ⟨incG1 (A, B), hx⟩ = π₁ A * π₂ B := hρ A B
      have e0 : Th ⟨incG1 (A, B), hx⟩ =
          ⟨incG1 (flipSL A, B), Subgroup.subset_closure (Or.inl ⟨_, rfl⟩)⟩ :=
        Subtype.ext (theta_incG1 _)
      have e2 : π (Th ⟨incG1 (A, B), hx⟩) = π₁ (flipSL A) * π₂ B := by
        rw [e0]; exact hρ _ _
      rw [e1, e2]
      calc ω * (π₁ A * π₂ B) * ω⁻¹ = (ω * π₁ A * ω⁻¹) * (ω * π₂ B * ω⁻¹) := by group
        _ = _ := by rw [f1, f2]
    · have hxz : x = zD w := h
      subst hxz
      have hinv : w⁻¹ = w ^ 2 := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ']; exact hw3
      obtain ⟨u1, -, -, -, -⟩ := wz_units w hw3
      have hz2 : (⟨zD w, hx⟩ : LSub w) = ⟨zD w, Subgroup.subset_closure (Or.inr rfl)⟩ := rfl
      have e0 : Th ⟨zD w, hx⟩ = ⟨incG1 (g1 w), Subgroup.subset_closure (Or.inl ⟨_, rfl⟩)⟩ *
          ⟨zD w, Subgroup.subset_closure (Or.inr rfl)⟩ ^ 2 := Subtype.ext (theta_zD w hw3)
      have e1 : π ⟨incG1 (g1 w), Subgroup.subset_closure (Or.inl ⟨_, rfl⟩)⟩ =
          torusElt Tag.F4 K 0 w * torusElt Tag.F4 K 1 w * torusElt Tag.F4 K 3 (w⁻¹) := rho_g1 hN w
      rw [hz2, e0, map_mul, map_pow, e1, hz, torus_pow w 2, ω3 w, u1, hinv]
      have hc := torusElt_mul_comm (τ := Tag.F4) (R := K) 2 3 (w ^ 2) (w ^ 2)
      simp only [mul_assoc, hc]
  have := DFunLike.congr_fun key c
  simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    MulAut.conj_apply] at this
  exact this

/-- **(d)** the inverter `ω = ṅ_{omegaWord}` acts on `LSub w` through `θ`. -/
theorem real_F4four_theta (hw3 : w ^ 3 = 1) {π : LSub w →* ModGL Tag.F4 K}
    (hN : NormG1K (π.comp ((incG1 (K := K)).codRestrict (LSub w)
        fun A => Subgroup.subset_closure (Or.inl ⟨A, rfl⟩))))
    (hT : TwoHomSpec nodeF4A2 nodeF4A1 (π.comp ((incG1 (K := K)).codRestrict (LSub w)
        fun A => Subgroup.subset_closure (Or.inl ⟨A, rfl⟩))))
    (hz : π ⟨zD w, Subgroup.subset_closure (Or.inr rfl)⟩ = torusElt Tag.F4 K 2 w) :
    ∀ c : LSub w, ∃ h : theta (c : Amb K) ∈ LSub w,
      nWord Tag.F4 K omegaWord * π c * (nWord Tag.F4 K omegaWord)⁻¹ = π ⟨theta (c : Amb K), h⟩ := by
  intro c
  refine ⟨theta_mem w hw3 c c.2, real_of_omega w hw3 hN hT hz _ ?_ ?_ ?_ c⟩
  · intro i k hik c
    rw [omega_conj_pinnedX (pathRoot_isRoot isPath_F4A2 hik) c, img_A2 i k hik]
  · intro i k hik c
    rw [omega_conj_pinnedX (pathRoot_isRoot isPath_F4A1 hik) c, img_A1 i k hik]
  · intro w
    exact omega_torus w

end main

end CFSG.LeanEval.Ore.ExcResidue.F4Four
