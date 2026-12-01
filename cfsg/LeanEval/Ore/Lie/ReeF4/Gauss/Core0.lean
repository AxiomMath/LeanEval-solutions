module

public import LeanEval.Ore.Lie.ReeF4.Gauss.Rad0
public import LeanEval.Ore.Lie.ReeF4.Gauss.RankOneSL2
public import CFSG.LocalAnalysis.SectionRank.LargeRee.Torus
public import LeanEval.Ore.Lie.GaussAbstract.Single

/-!
# ²F₄, orbit 0: the root-group maps `x₀, y₀, tor₀` as additive / multiplicative maps
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LieType.Ree.ReeTag CFSG.LieType.Ree.LargeReeInvolution CFSG.LeanEval.Ore.Ree4
  CFSG.SectionRank.LargeRee

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

section SL2

variable {F : Type} [Field F]

theorem uSL_add' (a b : F) : (uSL (a + b) : SL2 F) = uSL a * uSL b :=
  Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_uSL, Matrix.mul_apply, Fin.sum_univ_two, add_comm])

theorem vSL_add' (a b : F) : (vSL (a + b) : SL2 F) = vSL a * vSL b :=
  Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_vSL, Matrix.mul_apply, Fin.sum_univ_two, add_comm])

theorem uSL_zero' : (uSL (0 : F) : SL2 F) = 1 :=
  Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [coe_uSL])

theorem vSL_zero' : (vSL (0 : F) : SL2 F) = 1 :=
  Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [coe_vSL])

end SL2

theorem sigma_add (a b : K) : largeReeSigma m (a + b) = largeReeSigma m a + largeReeSigma m b := by
  simp only [← sigmaHom_apply, map_add]

variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

/-- `x₀ a = ucElt (single 0 a)`. -/
@[expose] def x0 (a : K) : reeFixed ReeTag.F4 K m := ucElt hK (Pi.single 0 a)

theorem x0_val (a : K) :
    (((x0 hK a : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)
      = largeReeA1Hom K m (uSL (largeReeSigma m a)) := by
  rw [x0, ucElt_val hK, sylowVec_single_zero, sylowA_eq hK]

theorem x0_add (a b : K) : x0 hK (a + b) = x0 hK a * x0 hK b := by
  apply reeFixedEmb_injective (K := K) (a := m)
  change (((x0 hK (a + b) : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :
    ModGL ReeTag.F4.tag K) = ((x0 hK a * x0 hK b : reeFixed ReeTag.F4 K m) :
    adjointGroup ReeTag.F4.tag K)
  simp only [Subgroup.coe_mul, x0_val, sigma_add, uSL_add', map_mul]

theorem x0_zero : x0 hK (0 : K) = (1 : reeFixed ReeTag.F4 K m) := by
  have := ucElt_zero hK (m := m) (K := K)
  rw [x0]
  rw [show (Pi.single 0 (0 : K) : Fin 12 → K) = 0 from Pi.single_zero _]
  exact this

/-- `y₀ c = reeF4Y c`. -/
@[expose] def y0 (c : K) : reeFixed ReeTag.F4 K m := reeF4Y hK c

theorem y0_add (a b : K) : y0 hK (a + b) = y0 hK a * y0 hK b := by
  apply reeFixedEmb_injective (K := K) (a := m)
  change (((y0 hK (a + b) : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :
    ModGL ReeTag.F4.tag K) = ((y0 hK a * y0 hK b : reeFixed ReeTag.F4 K m) :
    adjointGroup ReeTag.F4.tag K)
  simp only [Subgroup.coe_mul, y0, reeF4Y_val hK, sigma_add, vSL_add', map_mul]

theorem y0_zero : y0 hK (0 : K) = (1 : reeFixed ReeTag.F4 K m) := by
  apply reeFixedEmb_injective (K := K) (a := m)
  change (((y0 hK 0 : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :
    ModGL ReeTag.F4.tag K) = 1
  rw [y0, reeF4Y_val hK]
  have : largeReeSigma m (0 : K) = 0 := by simp [largeReeSigma, zero_pow]
  rw [this, vSL_zero', map_one]

/-- `σ` on units. -/
@[expose] def sigmaUnitHom (m : ℕ) (K : Type) [Field K] [CharP K ReeTag.F4.prime] : Kˣ →* Kˣ :=
  Units.map (sigmaHom m K).toMonoidHom

/-- `tor₀ u = reeTorus (fi 0) (σ u)`. -/
@[expose] def tor0 : Kˣ →* reeFixed ReeTag.F4 K m :=
  (reeTorusHom m hK fi_zero_mem_longSet).comp (sigmaUnitHom m K)

theorem tor0_val (u : Kˣ) :
    (((tor0 hK u : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)
      = largeReeA1Hom K m (HSL (sigmaUnitHom m K u)) := by
  rw [largeReeA1Hom_HSL]
  change ((ReeTag.F4.reeTorus m (fi 0) (sigmaUnitHom m K u) : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) = _
  rw [ReeTag.reeTorus]
  rw [Subgroup.coe_mul]
  have hp : ReeTag.F4.perm (fi 0) = largeReeI4 := perm_fi_zero
  have hu : (sigmaUnitHom m K u) ^ ReeTag.F4.prime ^ m =
      Units.map (largeReeRhoHom K m).toMonoidHom (sigmaUnitHom m K u) := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_coe, largeReeRhoHom_apply]
    rfl
  rw [hp, hu]
  rfl

theorem tor0_mem (u : Kˣ) : tor0 hK u ∈ reeTorusPart ReeTag.F4 K m :=
  reeTorusSub_le_reeTorusPart hK fi_zero_mem_longSet ⟨sigmaUnitHom m K u, rfl⟩

theorem rank_one0 (b c : K) (h : 1 + b * c ≠ 0) :
    x0 hK b * y0 hK c = y0 hK (c / (1 + b * c)) * tor0 hK (Units.mk0 _ h) *
      x0 hK (b / (1 + b * c)) := by
  obtain ⟨H, hH, hid⟩ := rank_one_sl2_explicit (m := m) hK
  have e : H (Units.mk0 _ h) = tor0 hK (Units.mk0 _ h) := by
    apply reeFixedEmb_injective (K := K) (a := m)
    change (((H _ : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)
      = ((tor0 hK _ : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K)
    rw [(hH _).2, tor0_val hK]
    rfl
  have := hid b c h
  rw [e] at this
  exact this

end CFSG.LeanEval.Ore
