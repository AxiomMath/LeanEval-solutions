module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteRowKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimitiveResidueRows

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPrimitiveRows
open Complex AllCuspLogPackets AllCuspCellCode AllCuspFiniteCells AllCuspMellinSeries
open AllCuspFiniteRowKernel KloostermanCosets
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The genuine primitive integral bottom-row sum in a fixed positive c-cell. -/
def rowSum (i j : SingularCusp χ) (c : ℕ+) : ℂ :=
  ∑ d : PrimitiveResidueRows.Row c ⟨q,NeZero.pos q⟩,rowKernel χ i j (c:ZMod q) (d.val.val:ZMod q)

lemma rowSum_eq (i j : SingularCusp χ) (c : ℕ+) :
    rowSum χ i j c=∑ u : (ZMod c)ˣ,∑ r : ZMod q,
      rowKernel χ i j (c:ZMod q) ((c:ZMod q)*r+(lowerRight u:ZMod q)) := by
  have H := PrimitiveResidueRows.sum_primitive_rows c ⟨q,NeZero.pos q⟩
    (fun d : ℕ=>rowKernel χ i j (c:ZMod q) (d:ZMod q))
  unfold rowSum
  rw [←H]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro r hr
  change ZMod q at r
  simp only [Nat.cast_add,Nat.cast_mul,lowerRight,Int.cast_natCast]
  congr 1
  change ((u:ZMod c).val:ZMod q)+(c:ZMod q)*(r.val:ZMod q)=
    (c:ZMod q)*r+((u:ZMod c).val:ZMod q)
  rw [show (r.val:ZMod q)=r from ZMod.natCast_zmod_val r,add_comm]

lemma cellSum_eq_rows (i j : SingularCusp χ) (c : ℕ+) :
    (q:ℂ)^2*cellSum χ i j c=((width χ j:ℂ)*(width χ i:ℂ))*rowSum χ i j c := by
  rw [rowSum_eq]
  exact cellSum_eq_rowKernel χ i j c

/-- Exact level/width multiplicity before the primitive-row Dirichlet series. -/
def multiplicity (i j : SingularCusp χ) : ℂ := (width χ j:ℂ)*(width χ i:ℂ)/(q:ℂ)^2

lemma cellSum_eq_mul_rows (i j : SingularCusp χ) (c : ℕ+) :
    cellSum χ i j c=multiplicity χ i j*rowSum χ i j c := by
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  apply (mul_left_cancel₀ (pow_ne_zero 2 hq))
  rw [cellSum_eq_rows]
  unfold multiplicity
  field_simp

/-- Actual primitive-row Dirichlet series, interpreted only on its proved convergence region. -/
def series (i j : SingularCusp χ) (s : ℂ) : ℂ :=
  ∑' c : ℕ+,rowSum χ i j c*(c:ℂ)^(-(2*s))

lemma series_eq_cells (i j : SingularCusp χ) (s : ℂ) :
    (∑' c : ℕ+,cellSum χ i j c*(c:ℂ)^(-(2*s)))=multiplicity χ i j*series χ i j s := by
  simp only [cellSum_eq_mul_rows,mul_assoc,tsum_mul_left,series]

/-- The true scattering matrix equals its primitive-row series on Re(s)>1, retaining all prefactors. -/
lemma scattering_eq_primitive_rows (i j : SingularCusp χ) {s : ℂ} (hs : 1 < s.re) :
    scattering χ i j s=(Real.sqrt Real.pi:ℂ)*Gamma (s-1/2)/Gamma s *
      ((scale χ i j:ℂ)^(-(2*s))*(multiplicity χ i j*series χ i j s)) := by
  rw [scattering_eq_cells χ i j hs,series_eq_cells]

end DirichletWeylBound.AllCuspPrimitiveRows
