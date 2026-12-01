module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineCoordinates

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.AffinePrimeSupport

/-- A genuine finite family of affine supports in the unchanged trace-zero lattice. -/
def Supported (N : ℕ) (r : ZMod (2*N)) (v : Fin 3→ℤ) : Prop :=
  (2:ℤ)∣v 1 ∧ ((2*N:ℕ):ℤ)∣v 2 ∧ (v 0:ZMod (2*N))=r

abbrev Fiber (N : ℕ) (r : ZMod (2*N)) := {v : Fin 3→ℤ // Supported N r v}

lemma supported_one (N : ℕ) (v : Fin 3→ℤ) :
    Supported N 1 v ↔ AffineSplitSelector.selected N v := by
  have h0:=ZMod.intCast_zmod_eq_zero_iff_dvd (v 0-1) (2*N)
  simp only [Int.cast_sub,Int.cast_one,sub_eq_zero,Nat.cast_mul,Nat.cast_ofNat] at h0
  simp only [Supported,AffineSplitSelector.selected,Nat.cast_mul,Nat.cast_ofNat]
  exact and_congr_right (fun _=>and_congr_right (fun _=>h0))

lemma lower_dvd {N : ℕ} {r : ZMod (2*N)} {v : Fin 3→ℤ} (hv : Supported N r v) : (N:ℤ)∣v 2 := by
  have h : (N:ℤ)∣((2*N:ℕ):ℤ) := by exact_mod_cast dvd_mul_left N 2
  exact h.trans hv.2.1

/-- Multiplication by the genuine residue unit p, including its exact inverse. -/
def residuePerm {N : ℕ} (p : ℕ) (h : p.Coprime (2*N)) : Equiv.Perm (ZMod (2*N)) where
  toFun r := (ZMod.unitOfCoprime p h : ZMod (2*N))*r
  invFun r := ((ZMod.unitOfCoprime p h)⁻¹ : (ZMod (2*N))ˣ)*r
  left_inv r := by simp only [←mul_assoc,Units.inv_mul,one_mul]
  right_inv r := by simp only [←mul_assoc,Units.mul_inv,one_mul]

lemma residuePerm_apply {N : ℕ} (p : ℕ) (h : p.Coprime (2*N)) (r : ZMod (2*N)) :
    residuePerm p h r=(p:ZMod (2*N))*r := rfl

lemma supported_scale {N : ℕ} (p : ℕ) (h : p.Coprime (2*N)) (r : ZMod (2*N)) (v : Fin 3→ℤ) :
    Supported N (residuePerm p h r) ((p:ℤ) • v) ↔ Supported N r v := by
  have h2 : IsCoprime (2:ℤ) (p:ℤ) := (h.of_dvd_right (dvd_mul_right 2 N)).symm.cast
  have hN : IsCoprime ((2*N:ℕ):ℤ) (p:ℤ) := h.symm.cast
  simp only [Supported,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast]
  rw [h2.dvd_mul_left_iff,hN.dvd_mul_left_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  change residuePerm p h (v 0:ZMod (2*N))=residuePerm p h r ↔ _
  exact (residuePerm p h).injective.eq_iff

lemma scale_nonzero {N : ℕ} (p : ℕ) (h : p.Coprime (2*N)) : (p:ℤ)≠0 := by
  intro hz
  have hp : p=0 := by exact_mod_cast hz
  subst p
  norm_num at h

/-- Actual multiplication of the integral lattice vectors, landing in the moved residue. -/
def scale {N : ℕ} (p : ℕ) (h : p.Coprime (2*N)) {r : ZMod (2*N)} (v : Fiber N r) :
    Fiber N (residuePerm p h r) := ⟨(p:ℤ) • v.val,(supported_scale p h r v.val).mpr v.property⟩

lemma scale_injective {N : ℕ} (p : ℕ) (h : p.Coprime (2*N)) (r : ZMod (2*N)) :
    Function.Injective (scale p h (r:=r)) := by
  intro v w he
  apply Subtype.ext
  funext j
  exact mul_left_cancel₀ (scale_nonzero p h) (congrArg (fun u : Fiber N (residuePerm p h r)=>u.val j) he)

lemma scale_range {N : ℕ} (p : ℕ) (h : p.Coprime (2*N)) (r : ZMod (2*N))
    (u : Fiber N (residuePerm p h r)) :
    u∈Set.range (scale p h (r:=r)) ↔ ∀ j,(p:ℤ)∣u.val j := by
  constructor
  · rintro ⟨v,rfl⟩ j
    exact ⟨v.val j,rfl⟩
  · intro hu
    choose w hw using hu
    have he : u.val=(p:ℤ) • w := funext hw
    have hs : Supported N r w := (supported_scale p h r w).mp (he ▸ u.property)
    exact ⟨⟨w,hs⟩,Subtype.ext he.symm⟩

/-- Integral unipotent inverse-conjugation in physical trace-zero coordinates. -/
def shear (s : ℤ) (v : Fin 3→ℤ) : Fin 3→ℤ :=
  ![v 0-s*v 2,v 1+2*s*v 0-s^2*v 2,v 2]

lemma shear_inverse (s : ℤ) (v : Fin 3→ℤ) : shear (-s) (shear s v)=v := by
  ext j
  fin_cases j <;> simp [shear]
  ring

lemma supported_shear {N : ℕ} (r : ZMod (2*N)) (s : ℤ) (v : Fin 3→ℤ)
    (hv : Supported N r v) : Supported N r (shear s v) := by
  have hc2 : (2:ℤ)∣v 2 := (by exact_mod_cast dvd_mul_right 2 N : (2:ℤ)∣((2*N:ℕ):ℤ)).trans hv.2.1
  have hc0 : (v 2:ZMod (2*N))=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hv.2.1
  refine ⟨?_,hv.2.1,?_⟩
  · change (2:ℤ)∣v 1+2*s*v 0-s^2*v 2
    exact dvd_sub (dvd_add hv.1 (dvd_mul_of_dvd_left (dvd_mul_right 2 s) _))
      (dvd_mul_of_dvd_right hc2 _)
  · change ((v 0-s*v 2:ℤ):ZMod (2*N))=r
    simp only [Int.cast_sub,Int.cast_mul,hc0,mul_zero,sub_zero,hv.2.2]

lemma supported_shear_iff {N : ℕ} (r : ZMod (2*N)) (s : ℤ) (v : Fin 3→ℤ) :
    Supported N r (shear s v) ↔ Supported N r v := by
  refine ⟨fun h=>?_,supported_shear r s v⟩
  simpa only [shear_inverse] using supported_shear r (-s) (shear s v) h

/-- The two diagonal enlarged-lattice maps. -/
def diagonalUpper (p : ℕ) (v : Fin 3→ℤ) : Fin 3→ℤ := ![(p:ℤ)*v 0,(p:ℤ)^2*v 1,v 2]
def diagonalLower (p : ℕ) (v : Fin 3→ℤ) : Fin 3→ℤ := ![(p:ℤ)*v 0,v 1,(p:ℤ)^2*v 2]

lemma supported_diagonalUpper {N : ℕ} (p : ℕ) (h : p.Coprime (2*N)) (r : ZMod (2*N)) (v : Fin 3→ℤ) :
    Supported N (residuePerm p h r) (diagonalUpper p v) ↔ Supported N r v := by
  have h2 : IsCoprime (2:ℤ) ((p:ℤ)^2) := (h.of_dvd_right (dvd_mul_right 2 N)).symm.cast.pow_right
  simp only [Supported,diagonalUpper,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,Int.cast_mul,Int.cast_natCast,h2.dvd_mul_left_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  change residuePerm p h (v 0:ZMod (2*N))=residuePerm p h r ↔ _
  exact (residuePerm p h).injective.eq_iff

lemma supported_diagonalLower {N : ℕ} (p : ℕ) (h : p.Coprime (2*N)) (r : ZMod (2*N)) (v : Fin 3→ℤ) :
    Supported N (residuePerm p h r) (diagonalLower p v) ↔ Supported N r v := by
  have hN : IsCoprime ((2*N:ℕ):ℤ) ((p:ℤ)^2) := h.symm.cast.pow_right
  simp only [Supported,diagonalLower,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,Int.cast_mul,Int.cast_natCast,hN.dvd_mul_left_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  change residuePerm p h (v 0:ZMod (2*N))=residuePerm p h r ↔ _
  exact (residuePerm p h).injective.eq_iff

/-- The entire original affine selector is precisely the residue-one fiber. -/
def originalEquiv (N : ℕ) : Fiber N 1 ≃ TernaryThetaAffineCoordinates.Selected N where
  toFun v := ⟨⟨v.val,lower_dvd v.property⟩,(supported_one N v.val).mp v.property⟩
  invFun v := ⟨v.val.val,(supported_one N v.val.val).mpr v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end DirichletWeylBound.AffinePrimeSupport
