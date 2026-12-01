module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspStabilizer
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaPrincipalDomain

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalCuspTranslations
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup KloostermanCosets CuspWidthArithmetic
open HyperbolicQuotient TernaryThetaPrincipalDomain
open scoped MatrixGroups

lemma conjugate_mem (N : ℕ) (σ g : SL(2,ℤ)) :
    σ*g*σ⁻¹ ∈ Gamma N ↔ g ∈ Gamma N := by
  constructor
  · intro h
    have hh := (Gamma_normal N).conj_mem _ h σ⁻¹
    simpa only [inv_inv,mul_assoc,inv_mul_cancel_left,mul_inv_cancel_right,inv_mul_cancel,mul_one] using hh
  · intro h
    exact (Gamma_normal N).conj_mem g h σ

lemma translation_mem (N : ℕ) (n : ℤ) :
    translation n ∈ Gamma N ↔ (N:ℤ) ∣ n := by
  rw [CongruenceSubgroup.Gamma_mem]
  simp [translation,ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma conjugateTranslation_mem (N : ℕ) (σ : SL(2,ℤ)) (n : ℤ) :
    conjugateTranslation σ n ∈ Gamma N ↔ (N:ℤ) ∣ n := by
  rw [conjugateTranslation,conjugate_mem,translation_mem]

lemma neg_conjugateTranslation_dvd (N : ℕ) (σ : SL(2,ℤ)) (n : ℤ)
    (h : -conjugateTranslation σ n ∈ Gamma N) : (N:ℤ) ∣ n := by
  have hh : -translation n ∈ Gamma N := by
    apply (conjugate_mem N σ (-translation n)).mp
    simpa only [conjugateTranslation,mul_neg,neg_mul] using h
  have hn := (Gamma_mem.mp hh).2.1
  change ((-n:ℤ):ZMod N)=0 at hn
  exact dvd_neg.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn)

/-- Principal level has cusp period N, before passing to the effective central quotient. -/
def generator (N : ℕ) (σ : SL(2,ℤ)) : Gamma N :=
  ⟨conjugateTranslation σ (N:ℤ),(conjugateTranslation_mem N σ _).mpr dvd_rfl⟩

lemma generator_zpow (N : ℕ) (σ : SL(2,ℤ)) (n : ℤ) :
    ((generator N σ)^n).val = conjugateTranslation σ ((N:ℤ)*n) := by
  change (conjugateTranslation σ (N:ℤ))^n = _
  simp only [conjugateTranslation,translation_eq_T_zpow,conj_zpow,_root_.zpow_mul]

lemma fixes_shape (N : ℕ) (σ : SL(2,ℤ)) (g : Gamma N) :
    mapGL ℝ g.val • CuspStabilizer.cusp σ = CuspStabilizer.cusp σ ↔
      ∃ n : ℤ, g.val=((generator N σ)^n).val ∨ g.val= -((generator N σ)^n).val := by
  rw [CuspStabilizer.fixes_iff]
  constructor
  · rintro ⟨n,hn|hn⟩
    · have hd := (conjugateTranslation_mem N σ n).mp (hn ▸ g.property)
      obtain ⟨k,rfl⟩ := hd
      exact ⟨k,Or.inl (hn.trans (generator_zpow N σ k).symm)⟩
    · have hd := neg_conjugateTranslation_dvd N σ n (hn ▸ g.property)
      obtain ⟨k,rfl⟩ := hd
      exact ⟨k,Or.inr (hn.trans (congrArg Neg.neg (generator_zpow N σ k)).symm)⟩
  · rintro ⟨n,hn|hn⟩
    · exact ⟨(N:ℤ)*n,Or.inl (hn.trans (generator_zpow N σ n))⟩
    · exact ⟨(N:ℤ)*n,Or.inr (hn.trans (congrArg Neg.neg (generator_zpow N σ n)))⟩

end DirichletWeylBound.PrincipalCuspTranslations
