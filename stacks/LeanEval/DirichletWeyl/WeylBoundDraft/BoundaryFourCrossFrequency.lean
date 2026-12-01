module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryRamanujan
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryTwoAdic
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterModFour
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumCRT
public import LeanEval.DirichletWeyl.WeylBoundDraft.SignedDivisorUnits

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryFourCrossFrequency
open Complex CompleteCharacterSumCRT
variable {m : ℕ}

lemma ramanujan_unit (u : (ZMod 4)ˣ) (k : ZMod 4) :
    BoundaryFourierSums.ramanujan ((u:ZMod 4)*k)=BoundaryFourierSums.ramanujan k := by
  rcases CharacterModFour.units_eq u with rfl|rfl
  · simp only [Units.val_one,one_mul]
  · simp only [Units.val_neg,Units.val_one,neg_one_mul]
    rw [BoundaryRamanujan.four,BoundaryRamanujan.four]
    simp only [neg_eq_iff_eq_neg,neg_zero,show -(2:ZMod 4)=2 by decide +kernel]

lemma odd_product (h : (4:ℕ).Coprime m) {n : ℤ} (hn : ¬(2:ℤ)∣n) :
    ¬(2:ℤ)∣n*(m:ℤ) := by
  apply (BoundaryTwoAdic.unit_iff _).mp
  have hnu := (BoundaryTwoAdic.unit_iff n).mpr hn
  have hmu : IsUnit (m : ZMod 4) := (ZMod.isUnit_iff_coprime _ _).mpr h.symm
  simpa only [Int.cast_mul,Int.cast_natCast] using hnu.mul hmu

def twoUnit (h : (4:ℕ).Coprime m) : (ZMod m)ˣ :=
  ZMod.unitOfCoprime 2 (Nat.Coprime.of_dvd_left (by norm_num : 2∣4) h)

lemma twoUnit_coe (h : (4:ℕ).Coprime m) : (twoUnit h : ZMod m)=2 := rfl

lemma frequency_four (h : (4:ℕ).Coprime m) (k : ℤ) :
    (↑(rightCrossUnit h)⁻¹ : ZMod m)*(-(4*k : ℤ):ZMod m)=-(k:ZMod m) := by
  simp only [Int.cast_mul,Int.cast_ofNat,mul_neg]
  rw [←show (rightCrossUnit h : ZMod m)=4 from rightCrossUnit_coe h]
  rw [←mul_assoc,(rightCrossUnit h).inv_mul,one_mul]

lemma frequency_two (h : (4:ℕ).Coprime m) (k : ℤ) :
    (↑(rightCrossUnit h)⁻¹ : ZMod m)*(-(2*k : ℤ):ZMod m)=
      (↑(twoUnit h)⁻¹ : ZMod m)*(-(k:ZMod m)) := by
  have hu : rightCrossUnit h=twoUnit h*twoUnit h := by
    apply Units.ext
    simp only [Units.val_mul,rightCrossUnit_coe,twoUnit_coe]
    norm_num
  rw [hu,mul_inv_rev]
  simp only [Units.val_mul,Int.cast_mul,Int.cast_ofNat,mul_neg]
  rw [←twoUnit_coe h]
  simp only [mul_assoc,←mul_assoc (↑(twoUnit h)⁻¹ : ZMod m) (↑(twoUnit h) : ZMod m),
    (twoUnit h).inv_mul,one_mul]

lemma ramanujan_odd {k : ℤ} (hk : ¬(2:ℤ)∣k) :
    BoundaryFourierSums.ramanujan (-(k:ZMod 4))/4=0 := by
  rw [BoundaryRamanujan.four_int]
  have h4 : ¬(4:ℤ)∣k := fun h=>hk ((by norm_num : (2:ℤ)∣4).trans h)
  simp only [hk,h4,ite_false]

lemma ramanujan_twice_odd {k : ℤ} (hk : ¬(2:ℤ)∣k) :
    BoundaryFourierSums.ramanujan (-(2*k:ℤ):ZMod 4)/4=(-1/2:ℂ) := by
  have h4 : ¬(4:ℤ)∣2*k := by omega
  have h := BoundaryRamanujan.four_int (2*k)
  simpa only [h4,dvd_mul_right,ite_false,ite_true] using h

end DirichletWeylBound.BoundaryFourCrossFrequency
