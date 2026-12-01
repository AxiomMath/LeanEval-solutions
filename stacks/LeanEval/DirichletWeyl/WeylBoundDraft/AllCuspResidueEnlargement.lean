module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspArithmeticWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePeriodicSums

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspResidueEnlargement
open Classical AllCuspLogPackets AllCuspCellCode AllCuspFiniteCells AllCuspArithmeticWeight
open KloostermanCosets
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma summand_width_shift (i j : SingularCusp χ) {c : ℕ} [NeZero c] (u : (ZMod c)ˣ)
    (l r n m : ℤ) :
    summand χ i j u (l+(width χ j:ℤ)*n) (r+(width χ i:ℤ)*m)=summand χ i j u l r := by
  unfold summand
  rw [show translation (l+(width χ j:ℤ)*n)*(cellRepresentative u).val*
      translation (r+(width χ i:ℤ)*m)=
      translation ((width χ j:ℤ)*n)*(translation l*(cellRepresentative u).val*translation r)*
        translation ((width χ i:ℤ)*m) by
    rw [add_comm l,CuspCellResidues.translation_add,CuspCellResidues.translation_add]
    group]
  exact weight_width_translate χ i j _ n m

lemma summand_left_period (i j : SingularCusp χ) {c : ℕ} [NeZero c] (u : (ZMod c)ˣ)
    (r : ℤ) (n : ℕ) :
    summand χ i j u (n+(width χ j:ℕ)) r=summand χ i j u n r := by
  simpa only [mul_one,mul_zero,add_zero,Nat.cast_add] using summand_width_shift χ i j u n r 1 0

lemma summand_right_period (i j : SingularCusp χ) {c : ℕ} [NeZero c] (u : (ZMod c)ˣ)
    (l : ℤ) (n : ℕ) :
    summand χ i j u l (n+(width χ i:ℕ))=summand χ i j u l n := by
  simpa only [mul_one,mul_zero,add_zero,Nat.cast_add] using summand_width_shift χ i j u l n 0 1

/-- Exact period enlargement for the left cusp residue, including its multiplicity. -/
lemma left_sum_enlargement (i j : SingularCusp χ) {c : ℕ} [NeZero c] (u : (ZMod c)ˣ) (r : ℤ) :
    (width χ j:ℂ)*(∑ l : ZMod q,summand χ i j u l.val r)=
      (q:ℂ)*(∑ l : ZMod (width χ j),summand χ i j u l.val r) := by
  simpa only [nsmul_eq_mul] using FinitePeriodicSums.period_sum_identity (width χ j) q
    (width_dvd_level χ j) (fun n=>summand χ i j u n r) (summand_left_period χ i j u r)

lemma right_sum_enlargement (i j : SingularCusp χ) {c : ℕ} [NeZero c] (u : (ZMod c)ˣ) (l : ℤ) :
    (width χ i:ℂ)*(∑ r : ZMod q,summand χ i j u l r.val)=
      (q:ℂ)*(∑ r : ZMod (width χ i),summand χ i j u l r.val) := by
  simpa only [nsmul_eq_mul] using FinitePeriodicSums.period_sum_identity (width χ i) q
    (width_dvd_level χ i) (fun n=>summand χ i j u l n) (summand_right_period χ i j u l)

/-- The full-level residue sum has exactly the two width-index multiplicities. -/
theorem cellSum_full_level (i j : SingularCusp χ) (c : ℕ+) :
    (q:ℂ)^2*cellSum χ i j c=
      ((width χ j:ℂ)*(width χ i:ℂ)) *
        ∑ u : (ZMod c)ˣ,∑ l : ZMod q,∑ r : ZMod q,summand χ i j u l.val r.val := by
  rw [cellSum_eq_sum_translations,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  calc
    (q:ℂ)^2 * (∑ l : ZMod (width χ j),∑ r : ZMod (width χ i),summand χ i j u l.val r.val) =
        (q:ℂ)*∑ r : ZMod (width χ i),(q:ℂ)*∑ l : ZMod (width χ j),summand χ i j u l.val r.val := by
      rw [Finset.sum_comm,←Finset.mul_sum]
      ring
    _ = (q:ℂ)*∑ r : ZMod (width χ i),(width χ j:ℂ)*∑ l : ZMod q,summand χ i j u l.val r.val := by
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      exact (left_sum_enlargement χ i j u r.val).symm
    _ = (width χ j:ℂ)*∑ l : ZMod q,(q:ℂ)*∑ r : ZMod (width χ i),summand χ i j u l.val r.val := by
      rw [←Finset.mul_sum,Finset.sum_comm,←Finset.mul_sum]
      ring
    _ = (width χ j:ℂ)*∑ l : ZMod q,(width χ i:ℂ)*∑ r : ZMod q,summand χ i j u l.val r.val := by
      congr 1
      apply Finset.sum_congr rfl
      intro l hl
      exact (right_sum_enlargement χ i j u l.val).symm
    _ = _ := by rw [←Finset.mul_sum]; ring

end DirichletWeylBound.AllCuspResidueEnlargement
