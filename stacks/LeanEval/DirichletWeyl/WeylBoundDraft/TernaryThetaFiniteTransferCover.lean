module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualThetaFiniteRationalTransfer
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaFiniteTransferCover
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open TernaryThetaEffectiveOrbits TernaryThetaRationalSplitConjugacy
open scoped MatrixGroups
variable {q : ℕ}

/-- Explicit integral numerator of twice the actual rational conjugator. -/
def numerator (w : Fiber (q*q) 0 1) : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j=>if j=0 then 2*integral w i 0 else 2*integral w i 1-parity w*integral w i 0

lemma numerator_map (w : Fiber (q*q) 0 1) :
    (numerator w).map (Int.cast : ℤ→ℚ)=(2:ℚ) • (rational w : Matrix (Fin 2) (Fin 2) ℚ) := by
  ext i j
  exact (twice_entry w i j).symm

lemma inverse_numerator_map (w : Fiber (q*q) 0 1) :
    (numerator w).adjugate.map (Int.cast : ℤ→ℚ)=(2:ℚ) • (((rational w)⁻¹ : SL(2,ℚ)) : Matrix (Fin 2) (Fin 2) ℚ) := by
  change (Int.castRingHom ℚ).mapMatrix (numerator w).adjugate=_
  rw [RingHom.map_adjugate]
  change ((numerator w).map (Int.cast:ℤ→ℚ)).adjugate=_
  rw [numerator_map,Matrix.adjugate_smul]
  simp only [Fintype.card_fin,Nat.reduceSub,pow_one,Matrix.SpecialLinearGroup.coe_inv]

lemma map_nsmul (N : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (N • A).map (Int.cast:ℤ→ℚ)=(N:ℚ) • A.map (Int.cast:ℤ→ℚ) := by
  ext i j
  change ((N • (A i j):ℤ):ℚ)=(N:ℚ)*(A i j:ℚ)
  simp

/-- Exact matrix form of a principal congruence element. -/
lemma gamma_form (N : ℕ) (x : SL(2,ℤ)) (hx : x∈Gamma N) :
    ∃k : Matrix (Fin 2) (Fin 2) ℤ,(x : Matrix (Fin 2) (Fin 2) ℤ)=1+N • k := by
  have h : (x : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ→ZMod N)=1 := by
    have h := congrArg (fun g : SL(2,ZMod N)=>(g : Matrix (Fin 2) (Fin 2) (ZMod N))) (Gamma_mem'.mp hx)
    exact h
  refine ⟨fun i j=>((x : Matrix (Fin 2) (Fin 2) ℤ)-1) i j/N,?_⟩
  rw [←sub_eq_iff_eq_add']
  ext i j
  change ((x : Matrix (Fin 2) (Fin 2) ℤ)-1) i j=
    (N:ℤ)*(((x : Matrix (Fin 2) (Fin 2) ℤ)-1) i j/(N:ℤ))
  apply (Int.mul_ediv_cancel_of_dvd ?_).symm
  rw [←Matrix.map_one Int.cast (by simp) (by simp),←sub_eq_zero,
    ←Matrix.map_sub _ (by simp)] at h
  simpa only [Matrix.zero_apply,Matrix.map_apply,ZMod.intCast_zmod_eq_zero_iff_dvd]
    using congr_fun₂ h i j

/-- Clearing both true half-integral factors yields an integral principal-congruence conjugate. -/
lemma conjugate_gamma (w : Fiber (q*q) 0 1) (M : ℕ) (x : SL(2,ℤ))
    (hx : x∈Gamma (4*M)) :
    ∃ y : SL(2,ℤ),y∈Gamma M ∧
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) y=
        rational w*Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) x*(rational w)⁻¹ := by
  obtain ⟨k,hk⟩ := gamma_form (4*M) x hx
  let B : Matrix (Fin 2) (Fin 2) ℤ := 1+M • (numerator w*k*(numerator w).adjugate)
  have hp : (rational w : Matrix (Fin 2) (Fin 2) ℚ)*(((rational w)⁻¹ : SL(2,ℚ)) : Matrix (Fin 2) (Fin 2) ℚ)=1 := by
    rw [←Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel,Matrix.SpecialLinearGroup.coe_one]
  have hB : B.map (Int.cast:ℤ→ℚ)=
      (rational w : Matrix (Fin 2) (Fin 2) ℚ)*(x : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast:ℤ→ℚ)*(((rational w)⁻¹ : SL(2,ℚ)) : Matrix (Fin 2) (Fin 2) ℚ) := by
    simp only [B,Matrix.map_add _ Int.cast_add,Matrix.map_one _ Int.cast_zero Int.cast_one,
      hk,map_nsmul,Matrix.map_mul_intCast,
      numerator_map,inverse_numerator_map,mul_add,mul_one,add_mul,hp,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    congr 1
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    module
  have hd : B.det=1 := by
    have h := congrArg Matrix.det hB
    simp only [Matrix.det_mul,←Int.cast_det,Matrix.SpecialLinearGroup.det_coe,one_mul,mul_one] at h
    exact_mod_cast h
  let y : SL(2,ℤ) := ⟨B,hd⟩
  refine ⟨y,?_,?_⟩
  · apply Gamma_mem'.mpr
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change ((B i j:ℤ):ZMod M)=(1:Matrix (Fin 2) (Fin 2) (ZMod M)) i j
    change ((((1:Matrix (Fin 2) (Fin 2) ℤ) i j)+M •
      ((numerator w*k*(numerator w).adjugate) i j):ℤ):ZMod M)=_
    simp [Matrix.one_apply]
  · apply Matrix.SpecialLinearGroup.ext
    intro i j
    exact congr_fun₂ hB i j

lemma real_int_map (g : SL(2,ℤ)) :
    Matrix.SpecialLinearGroup.map (Rat.castHom ℝ)
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) g)=
        Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g := by
  ext i j
  simp [Matrix.SpecialLinearGroup.map_apply_coe]

lemma conjugate_real (w : Fiber (q*q) 0 1) (M : ℕ) (x : SL(2,ℤ))
    (hx : x∈Gamma (4*M)) :
    ∃ y : SL(2,ℤ),y∈Gamma M ∧
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) y=
        real w*Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) x*(real w)⁻¹ := by
  obtain ⟨y,hy,he⟩ := conjugate_gamma w M x hx
  refine ⟨y,hy,?_⟩
  have h := congrArg (Matrix.SpecialLinearGroup.map (Rat.castHom ℝ)) he
  simpa only [map_mul,map_inv,real_int_map,real] using h

/-- The actual rational translate descends to the explicit level-four-times cover. -/
lemma pullback_invariant (w : Fiber (q*q) 0 1) (M : ℕ) (F : UpperHalfPlane→ℂ)
    (hF : ∀y : Gamma M,∀z : UpperHalfPlane,F (y • z)=F z)
    (x : Gamma (4*M)) (z : UpperHalfPlane) :
    F (real w • (x • z))=F (real w • z) := by
  obtain ⟨y,hy,he⟩ := conjugate_real w M x.val x.property
  have hm : Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) y*real w=
      real w*Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) x.val := by
    rw [he]
    simp only [mul_assoc,inv_mul_cancel,mul_one]
  have hz : real w • (x • z)=(⟨y,hy⟩:Gamma M) • (real w • z) := by
    change real w • (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) x.val • z)=
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) y • (real w • z)
    rw [←mul_smul,←mul_smul,hm]
  rw [hz,hF]

variable [NeZero q]

lemma transfer_invariant (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane→ℂ)
    (hF : ∀y : Gamma (q*q),∀z : UpperHalfPlane,F (y • z)=F z)
    (x : Gamma (4*(q*q))) (z : UpperHalfPlane) :
    TernaryThetaFiniteRationalTransfer.transfer χ F (x • z)=
      TernaryThetaFiniteRationalTransfer.transfer χ F z := by
  simp only [TernaryThetaFiniteRationalTransfer.transfer,pullback_invariant _ _ F hF x z]

variable (χ : DirichletCharacter ℂ q)
  (u : AutomorphicLaplacian.Domain (EffectiveNebentypus.character χ) (EffectiveNebentypus.norm_character χ))
  (lam : ℝ)
  (he : AutomorphicLaplacian.laplacian (EffectiveNebentypus.character χ)
    (EffectiveNebentypus.norm_character χ) u=(lam:ℂ) • u.val)

lemma actual_integral_invariant (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (x : Gamma (4*(q*q))) (z : UpperHalfPlane) :
    ActualThetaFiniteRationalTransfer.source χ u lam he (x • z)=
      ActualThetaFiniteRationalTransfer.source χ u lam he z := by
  apply transfer_invariant
  intro y z
  exact ClassicalTwistCuspidal.level χ u lam he hc
    ⟨y.val,(Gamma_mem.mp y.property).2.2.1⟩ z

lemma actual_invariant (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (g : TernaryThetaPrincipalDomain.group (4*(q*q))) (z : UpperHalfPlane) :
    ActualThetaFiniteRationalTransfer.source χ u lam he (g • z)=
      ActualThetaFiniteRationalTransfer.source χ u lam he z := by
  obtain ⟨x,rfl⟩ := TernaryThetaEffectiveOrbits.projection_surjective (4*(q*q)) g
  exact actual_integral_invariant χ u lam he hc x z

end DirichletWeylBound.TernaryThetaFiniteTransferCover
