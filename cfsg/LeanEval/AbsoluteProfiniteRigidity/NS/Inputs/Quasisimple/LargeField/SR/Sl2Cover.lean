module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.Sl2Field
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.Layer
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.G2SL2

/-!
# Node `lf-SR-sl2-cover`: `SL₂(K)` is `StdCover`ed by `5·4` field automorphisms

`SL₂ = U V U V U` (`sr_five`), each block (`u(t)`, resp. `W`-conjugate) is a single scalar layer:
`(conj H(r) · σ) u(t) = u(r² σ t)`; `sr_scalar_layer` with `M = 4`, `c = 2`, `e = 2`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open CFSG.LieType.Chevalley NikolovSegal.Quasisimple NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.E

variable {K : Type} [Field K] [Finite K]

theorem sr_uSL_mul (s t : K) : uSL s * uSL t = uSL (s + t) :=
  SL2_ext (by simp [coe_uSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
    (by simp [coe_uSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
    (by simp [coe_uSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
    (by simp [coe_uSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)

theorem sr_uSL_inv (s : K) : (uSL s)⁻¹ = uSL (-s) := by
  rw [inv_eq_iff_mul_eq_one, sr_uSL_mul, add_neg_cancel, sr_uSL_zero]

theorem sr_prod_uSL : ∀ {n : ℕ} (a : Fin n → K), prodFin (fun i => uSL (a i)) = uSL (∑ i, a i)
  | 0, a => by simp [prodFin, sr_uSL_zero]
  | n + 1, a => by
    have h := sr_prod_uSL (fun i : Fin n => a i.succ)
    simp only [prodFin, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ] at h ⊢
    rw [h, sr_uSL_mul]

theorem sr_HSL_conj (r : Kˣ) (s : K) : HSL r * uSL s * (HSL r)⁻¹ = uSL ((r : K) ^ 2 * s) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [coe_HSL, coe_uSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two] <;> field_simp

theorem sr_sl2Field_uSL (σ : K ≃+* K) (s : K) : sl2Field σ (uSL s) = uSL (σ s) :=
  SL2_ext (by simp [sl2Field_apply, coe_uSL]) (by simp [sl2Field_apply, coe_uSL])
    (by simp [sl2Field_apply, coe_uSL]) (by simp [sl2Field_apply, coe_uSL])

theorem sr_sl2_ublk (h6 : 2 * (2 + 1) < Nat.card K) :
    StdCover (Set.range (uSL (K := K))) (Set.range (sl2Field (K := K))) 4 := by
  intro γ hγ
  choose σ hσ using hγ
  obtain ⟨s, hs⟩ := sr_scalar_layer (M := 4) (c := 2) (by norm_num) h6 σ (fun _ => 2)
    (fun _ => ⟨by norm_num, le_rfl⟩) (fun _ r => (r : K) ^ 2)
    (fun _ lam h0 => ⟨Units.mk0 lam h0, rfl⟩)
  refine ⟨fun l => HSL (s l), ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨t, ht⟩ := hs y
  refine ⟨fun l => uSL (t l), fun _ => Set.mem_univ _, ?_⟩
  have h2 : (prodFin fun l => twComm (MulAut.conj (HSL (s l)) * γ l) (uSL (t l))) =
      prodFin fun l => uSL (((s l : Kˣ) : K) ^ 2 * σ l (t l) - t l) := by
    refine congrArg prodFin (funext fun l => ?_)
    rw [← hσ l]
    show (uSL (t l))⁻¹ * (HSL (s l) * sl2Field (σ l) (uSL (t l)) * (HSL (s l))⁻¹) = _
    rw [sr_sl2Field_uSL, sr_HSL_conj, sr_uSL_inv, sr_uSL_mul]
    congr 1; ring
  rw [h2, sr_prod_uSL, ← ht]

theorem sr_sl2_stdCover (h6 : 2 * (2 + 1) < Nat.card K) :
    StdCover (Set.univ : Set (SL2 K)) (Set.range (sl2Field (K := K))) (5 * 4) := by
  have hU := sr_sl2_ublk h6
  have hV : StdCover (MulAut.conj WSL '' Set.range (uSL (K := K))) (Set.range (sl2Field (K := K))) 4 :=
    hU.conj WSL
  have h := StdCover.prod (𝒜 := Set.range (sl2Field (K := K))) (N := 5) (L := 4)
    ![Set.range (uSL (K := K)), MulAut.conj WSL '' Set.range (uSL (K := K)),
      Set.range (uSL (K := K)), MulAut.conj WSL '' Set.range (uSL (K := K)),
      Set.range (uSL (K := K))]
    (fun j => by
      fin_cases j
      · exact hU
      · exact hV
      · exact hU
      · exact hV
      · exact hU)
  refine h.mono_set ?_
  intro g _
  obtain ⟨x₁, c₂, x₃, c₄, x₅, rfl⟩ := sr_five g
  refine ⟨![uSL x₁, vSL c₂, uSL x₃, vSL c₄, uSL x₅], ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨_, rfl⟩
    · exact ⟨uSL (-c₂), by simp [sr_vSL_eq_conj, MulAut.conj_apply]⟩
    · exact ⟨_, rfl⟩
    · exact ⟨uSL (-c₄), by simp [sr_vSL_eq_conj, MulAut.conj_apply]⟩
    · exact ⟨_, rfl⟩
  · simp [prodFin, List.ofFn_succ, mul_assoc]

end NikolovSegal.Quasisimple.LargeField.SR
