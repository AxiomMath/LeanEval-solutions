module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteRowParity
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspOrbitTransport

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspLeadingRow
open Classical OnePoint Complex Matrix.SpecialLinearGroup AllCuspLogPackets AllCuspFiniteRowKernel
open AllCuspCellCode AllCuspArithmeticWeight AllCuspAdmissibleCells KloostermanCosets
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma translation_transport (i j : SingularCusp χ) (n : ℤ) :
    mapGL ℝ (conjugate χ i j (translation n)) • CuspStabilizer.cusp (RationalCuspAtlas.matrix i.val)=
      CuspStabilizer.cusp (RationalCuspAtlas.matrix j.val) := by
  have ht : mapGL ℝ (translation n) • (∞ : OnePoint ℝ)=∞ :=
    (CuspStabilizer.infinity_iff _).mpr rfl
  simp only [conjugate,CuspStabilizer.cusp,map_mul,map_inv,mul_smul,inv_smul_smul,ht]

lemma weight_translation_ne (i j : SingularCusp χ) (hij : i≠j) (n : ℤ) :
    weight χ (conjugate χ i j (translation n))=0 := by
  apply ite_eq_right
  intro h
  exact hij (AllCuspOrbitTransport.atlas_eq_of_transport χ i j ⟨_,h⟩ (translation_transport χ i j n))

lemma weight_translation_self (i : SingularCusp χ) (n : ℤ) :
    weight χ (conjugate χ i i (translation n))=if (width χ i:ℤ)∣n then 1 else 0 := by
  have hm : conjugate χ i i (translation n) ∈ CongruenceSubgroup.Gamma0 q ↔ (width χ i:ℤ)∣n :=
    CuspWidthArithmetic.conjugate_mem_iff q (RationalCuspAtlas.matrix i.val) n
  by_cases hn : (width χ i:ℤ)∣n
  · let b : CongruenceSubgroup.Gamma0 q := ⟨_,hm.mpr hn⟩
    have hb : b ∈ CuspStabilizer.stabilizer q (RationalCuspAtlas.matrix i.val) :=
      translation_transport χ i i n
    rw [ite_eq_left hn]
    change weight χ b.val=1
    rw [weight_gamma,EffectiveNebentypus.character_projection]
    exact i.property b hb
  · exact (ite_eq_right (mt hm.mp hn)).trans (ite_eq_right hn).symm

lemma translation_period (i : SingularCusp χ) (n : ℕ) :
    weight χ (conjugate χ i i (translation (n+(width χ i:ℕ))))=
      weight χ (conjugate χ i i (translation n)) := by
  rw [weight_translation_self,weight_translation_self]
  congr 1
  simp only [dvd_add_left (dvd_refl (width χ i:ℤ))]

lemma width_divides_val_iff (i : SingularCusp χ) (l : ZMod (width χ i)) :
    (width χ i:ℤ)∣(l.val:ℤ) ↔ l=0 := by
  constructor
  · intro h
    have hn : (width χ i:ℕ)∣l.val := by exact_mod_cast h
    have hz : l.val=0 := Nat.eq_zero_of_dvd_of_lt hn (ZMod.val_lt l)
    have he := ZMod.natCast_zmod_val l
    rw [hz,Nat.cast_zero] at he
    exact he.symm
  · rintro rfl
    simp

lemma sum_width_translation (i : SingularCusp χ) :
    (∑ l : ZMod (width χ i),weight χ (conjugate χ i i (translation l.val)))=1 := by
  simp only [weight_translation_self,width_divides_val_iff]
  simp

/-- The exact incoming finite row coefficient, with its genuine level-to-width multiplicity. -/
lemma rowKernel_zero_one (i j : SingularCusp χ) :
    (width χ i:ℂ)*rowKernel χ i j 0 1=if i=j then (q:ℂ) else 0 := by
  classical
  have he := sum_top_translation χ i j (1 : SL(2,ℤ))
  have h0 : (1 : SL(2,ℤ)) 1 0=0 := rfl
  have h1 : (1 : SL(2,ℤ)) 1 1=1 := rfl
  simp only [mul_one,h0,h1,Int.cast_zero,Int.cast_one] at he
  by_cases hij : i=j
  · subst j
    rw [ite_eq_left rfl,←he]
    have h := FinitePeriodicSums.period_sum_identity (width χ i) q (width_dvd_level χ i)
      (fun n=>weight χ (conjugate χ i i (translation n))) (translation_period χ i)
    simpa only [nsmul_eq_mul,sum_width_translation,mul_one] using h
  · rw [ite_eq_right hij,←he]
    simp only [weight_translation_ne χ i j hij,Finset.sum_const_zero,mul_zero]

end DirichletWeylBound.AllCuspLeadingRow
