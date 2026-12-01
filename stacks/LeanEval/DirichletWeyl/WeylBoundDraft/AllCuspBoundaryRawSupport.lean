module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteFiberNorm
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspBoundaryFrame
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteTotalMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspBoundaryRawSupport
open Classical Complex Matrix Matrix.SpecialLinearGroup AllCuspLogPackets AllCuspCellCode
open AllCuspFiniteRowKernel AllCuspBoundaryFrame FiniteTopRowAction
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Right multiplication permutes every finite residue row, including imprimitive rows. -/
def rowEquiv (g : SL(2,ZMod q)) : (ZMod q×ZMod q) ≃ (ZMod q×ZMod q) where
  toFun := rowMul g
  invFun := rowMul g⁻¹
  left_inv v := by rw [rowMul_mul,mul_inv_cancel,rowMul_one]
  right_inv v := by rw [rowMul_mul,inv_mul_cancel,rowMul_one]

lemma raw_eq (j : SingularCusp χ) (x : ZMod q×ZMod q) :
    raw χ j x=rowKernel χ j j
      (rowMul (reduce q (RationalCuspAtlas.matrix j.val)) x).1
      (rowMul (reduce q (RationalCuspAtlas.matrix j.val)) x).2 := by
  simp [raw,BinaryLatticeAction.act,rowMul,add_comm]

/-- The literal original boundary row has magnitude q/width at every nonzero residue. -/
lemma norm_of_ne_zero (j : SingularCusp χ) (x : ZMod q×ZMod q) (hx : raw χ j x≠0) :
    ‖raw χ j x‖=(q:ℝ)/(width χ j:ℝ) := by
  rw [raw_eq] at hx ⊢
  exact AllCuspFiniteFiberNorm.norm_of_ne_zero χ j _ _ hx

lemma norm_eq_indicator (j : SingularCusp χ) (x : ZMod q×ZMod q) :
    ‖raw χ j x‖=if raw χ j x≠0 then (q:ℝ)/(width χ j:ℝ) else 0 := by
  by_cases hx : raw χ j x=0
  · simp [hx]
  · rw [ite_eq_left hx,norm_of_ne_zero χ j x hx]

/-- The total absolute mass counts the actual finite upper-triangular group. -/
lemma sum_norm (j : SingularCusp χ) :
    (∑ x : ZMod q×ZMod q,‖raw χ j x‖)=(q:ℝ)*(Nat.totient q:ℝ) := by
  simp_rw [raw_eq]
  rw [show (∑ x : ZMod q×ZMod q,
      ‖rowKernel χ j j (rowMul (reduce q (RationalCuspAtlas.matrix j.val)) x).1
        (rowMul (reduce q (RationalCuspAtlas.matrix j.val)) x).2‖)=
      ∑ x : ZMod q×ZMod q,‖rowKernel χ j j x.1 x.2‖ from
    (rowEquiv (reduce q (RationalCuspAtlas.matrix j.val))).sum_comp
      (fun x=>‖rowKernel χ j j x.1 x.2‖)]
  rw [Fintype.sum_prod_type]
  simp_rw [AllCuspFiniteFiberNorm.norm_eq_sum]
  have he := (AllCuspFiniteTotalMass.rowsEquiv (q:=q)).sum_comp
    (fun A : SL(2,ZMod q)=>‖finiteWeight χ (conjugateFinite χ j j A.val)‖)
  simp only [Fintype.sum_sigma] at he
  change (∑ c : ZMod q,∑ d : ZMod q,∑ p : FiniteTopRows.Row c d,
    ‖finiteWeight χ (conjugateFinite χ j j !![p.val.1,p.val.2;c,d])‖)=_ at he
  rw [he]
  let L := reduce q (RationalCuspAtlas.matrix j.val)
  let R := reduce q (RationalCuspAtlas.matrix j.val)⁻¹
  change (∑ A : SL(2,ZMod q),‖finiteWeight χ (L*A*R).val‖)=_
  exact (Equiv.sum_comp (Equiv.mulLeft L)
    (fun A : SL(2,ZMod q)=>‖finiteWeight χ (A*R).val‖)).trans
      ((Equiv.sum_comp (Equiv.mulRight R)
        (fun A : SL(2,ZMod q)=>‖finiteWeight χ A.val‖)).trans
          (FiniteBorelMass.sum_norm_weight χ))

/-- Exact support cardinality for every original singular cusp, including level one. -/
lemma card_support (j : SingularCusp χ) :
    (Finset.univ.filter fun x : ZMod q×ZMod q=>raw χ j x≠0).card=
      (width χ j:ℕ)*Nat.totient q := by
  have h := sum_norm χ j
  simp_rw [norm_eq_indicator] at h
  rw [←Finset.sum_filter] at h
  simp only [Finset.sum_const,nsmul_eq_mul] at h
  have hw : (width χ j:ℝ)≠0 := by exact_mod_cast (width χ j).ne_zero
  have hq : (q:ℝ)≠0 := by exact_mod_cast NeZero.ne q
  rw [←mul_div_assoc,div_eq_iff hw] at h
  have he : ((Finset.univ.filter fun x : ZMod q×ZMod q=>raw χ j x≠0).card:ℝ)=
      (width χ j:ℝ)*(Nat.totient q:ℝ) := by
    apply mul_right_cancel₀ hq
    rw [h]
    ring
  exact_mod_cast he

/-- Exact squared norm of the original, unprojected cusp boundary row. -/
lemma sum_norm_sq (j : SingularCusp χ) :
    (∑ x : ZMod q×ZMod q,‖raw χ j x‖^2)=
      (q:ℝ)^2*(Nat.totient q:ℝ)/(width χ j:ℝ) := by
  have he (x : ZMod q×ZMod q) :
      ‖raw χ j x‖^2=((q:ℝ)/(width χ j:ℝ))*‖raw χ j x‖ := by
    by_cases hx : raw χ j x=0
    · simp [hx]
    · rw [norm_of_ne_zero χ j x hx,pow_two]
  simp_rw [he]
  rw [←Finset.mul_sum,sum_norm]
  ring

end DirichletWeylBound.AllCuspBoundaryRawSupport
