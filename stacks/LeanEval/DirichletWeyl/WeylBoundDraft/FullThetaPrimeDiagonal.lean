module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeResidue

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullThetaPrimeDiagonal
open Matrix CongruenceSubgroup TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant
open TernaryThetaAffineSourceDual TernaryThetaAffineSourceAction
open FullThetaPrimeScalar FullThetaPrimeResidue
variable (p N : ℕ) (h : p.Coprime (2*N))

def level : ℤ := 8*(N:ℤ)^2

include h in
lemma good_level : IsCoprime (p:ℤ) ((level N)^2) := by
  have h2 := h.of_dvd_right (dvd_mul_right 2 N)
  have hN := h.of_dvd_right (dvd_mul_left N 2)
  have hc : p.Coprime (8*N^2) := by
    convert h2.mul_right (h2.mul_right (h2.mul_right (hN.pow_right 2))) using 1
    ring
  convert (hc.cast : IsCoprime (p:ℤ) ((8*N^2:ℕ):ℤ)).pow_right (n:=2) using 1
  all_goals first | (norm_cast; done) | (simp only [level]; push_cast; ring)

include h in
lemma exists_coeff : ∃d : ℤ×ℤ,(p:ℤ)*d.1+(level N)^2*d.2=1 := by
  obtain ⟨a,b,he⟩ := good_level p N h
  exact ⟨(a,b),by linear_combination he⟩

def coeff : ℤ×ℤ := Classical.choose (exists_coeff p N h)

lemma coeff_spec : (p:ℤ)*(coeff p N h).1+(level N)^2*(coeff p N h).2=1 :=
  Classical.choose_spec (exists_coeff p N h)

/-- A concrete integral determinant-one lift of diag(p,p⁻¹) modulo the discriminant. -/
def matrix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![(p:ℤ),-(level N)*(coeff p N h).2;level N,(coeff p N h).1],by
    simp only [Matrix.det_fin_two_of]
    linear_combination coeff_spec p N h⟩

/-- The lift lies in the ORIGINAL Gamma0(N), not an auxiliary source group. -/
def gamma : Gamma0 N := ⟨matrix p N h,by
  apply Gamma0_mem.mpr
  change ((level N:ℤ):ZMod N)=0
  simp [level]⟩

lemma gamma_lower [NeZero N] : TernaryThetaAffineSourceLattice.lower (gamma p N h)=8*(N:ℤ) := by
  have hN : (N:ℤ)≠0 := by exact_mod_cast NeZero.ne N
  apply mul_left_cancel₀ hN
  rw [TernaryThetaAffineSourceLattice.lower_mul]
  change level N=(N:ℤ)*(8*(N:ℤ))
  simp [level,pow_two,mul_assoc,mul_comm]

lemma action_diagonal [NeZero N] (v : Fin 3→ℤ) :
    residue (width N) (period N) (action (gamma p N h) v)=
      residue (width N) (period N) ![v 0,(p:ℤ)^2*v 1,(coeff p N h).1^2*v 2] := by
  let d := (coeff p N h).1
  let b := (coeff p N h).2
  have he : action (gamma p N h) v=![v 0,(p:ℤ)^2*v 1,d^2*v 2]+scale (width N) (period N)
      ![-2*(level N)*b*v 0-2*(N:ℤ)*b*d*v 2-2*(p:ℤ)*v 1,
        2*(p:ℤ)*(N:ℤ)*b*v 0-(4*(N:ℤ)^2*b)^2*v 2,2*d*v 0-16*(N:ℤ)^2*v 1] := by
    have hc:=coeff_spec p N h
    ext i
    fin_cases i <;> simp only [action,gamma_lower]
    all_goals simp [gamma,matrix,scale,width,period,d,b,level] at ⊢ hc
    · linear_combination (v 0)*hc
    · ring
    · ring
  rw [he,map_add]
  rw [(residue_zero_iff _ _ _).mpr ⟨_,rfl⟩,add_zero]

lemma level_mod : (level N:ZMod (period N))=0 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  refine ⟨2*(N:ℤ),?_⟩
  simp [level,period,pow_two,mul_assoc,mul_comm,mul_left_comm]

lemma coeff_mod : (p:ZMod (period N))*((coeff p N h).1:ZMod (period N))=1 := by
  have he:=congrArg (fun x : ℤ=>(x:ZMod (period N))) (coeff_spec p N h)
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_one,level_mod,zero_pow (by norm_num : (2:ℕ)≠0),zero_mul,add_zero] using he

lemma coeff_inverse : ((coeff p N h).1:ZMod (period N))=(p:ZMod (period N))⁻¹ := by
  exact (ZMod.inv_eq_of_mul_eq_one (period N) p _ (coeff_mod p N h)).symm

/-- The square of the determinant-p diagonal action is realized by the actual source group. -/
lemma act_gamma [NeZero N] (r : Residues (width N) (period N)) :
    act (gamma p N h) r=(delta p N h).symm ((delta p N h).symm r) := by
  obtain ⟨v,rfl⟩ := residue_surjective (width N) (period N) r
  rw [act_residue,action_diagonal]
  simp [residue,delta,unitMul,ZMod.unitOfCoprime,coeff_inverse,pow_two,mul_assoc]

end DirichletWeylBound.FullThetaPrimeDiagonal
