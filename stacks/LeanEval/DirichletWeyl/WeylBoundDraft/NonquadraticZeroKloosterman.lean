module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanPoisson

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NonquadraticZeroKloosterman
open Complex CompleteCharacterSum KloostermanPoisson
variable {q r : ℕ} [NeZero q] [NeZero r]

/-- The actual zero-zero Kloosterman sum vanishes when the squared character is nonprincipal. -/
theorem vanishes (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1) :
    twistedKloosterman (r:=r) χ 0 0=0 := by
  classical
  obtain ⟨b,hb⟩ := MulChar.ne_one_iff.mp hχ
  simp only [MulChar.pow_apply_coe] at hb
  obtain ⟨a,ha⟩ := ZMod.unitsMap_surjective (dvd_mul_right q r) b
  have hn : χ (toModulus q r (a : ZMod (q*r)))^2≠1 := by
    have he := congrArg (fun u : (ZMod q)ˣ => χ (u:ZMod q)^2) ha
    simpa only [ZMod.unitsMap,Units.coe_map,MonoidHom.coe_coe,CompleteCharacterSum.toModulus] using
      ne_of_eq_of_ne he hb
  simp only [twistedKloosterman,zero_mul,add_zero,AddChar.map_zero_eq_one,mul_one]
  apply eq_zero_of_mul_eq_self_left hn
  calc
    _ = ∑y : (ZMod (q*r))ˣ,χ (toModulus q r ((a*y : (ZMod (q*r))ˣ):ZMod (q*r)))^2 := by
      simp only [Finset.mul_sum,Units.val_mul,map_mul,mul_pow]
    _ = _ := Equiv.sum_comp (Equiv.mulLeft a) (fun y : (ZMod (q*r))ˣ => χ (toModulus q r (y:ZMod (q*r)))^2)

end DirichletWeylBound.NonquadraticZeroKloosterman
