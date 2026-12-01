module

public import LeanEval.Ore.Sporadic.M3B.Syl.HcScan

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

@[expose] def W0W : List ℕ := [0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2]
@[expose] def U0W : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2]
@[expose] def W0P : ℕ := 21430172304640009445180044650404757872169564687942774358356178422176973396876352738088863018181567623893782930074400595988883070914713988055378374696376737124288384752321977341721900038236358128354733748501048285656177522685878922646208076385186443698703456298008651709411469033312141936058504105197698
@[expose] def U0P : ℕ := 42860344367908081456004483315923454974956662065255527436500331608749099068569185234916039996655756481268879325411473776352294357205149455031737219511759479649711307300517612751935925703193166936233216562378062916089096650740425856383503447160609885270784464715864830488543600873277456324412059139719425
@[expose] def NEGP : ℕ := 42860344287450692837937001979711227618709671260694814376886351599195057299846629610948299240620964363612381670500734962919426371554114930479808728956726242788718370638129744959727336227463737036060395248795199417285874160960978944317969288278950525983455607817297565726443776626972194720465259822317570

theorem W0P_eq : (pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letM0 invM0 W0W).1 = W0P := by
  decide +kernel
theorem U0P_eq : (pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letM0 invM0 U0W).1 = U0P := by
  decide +kernel
theorem NEGP_eq : cM 128 (-1 : Matrix (Fin 12) (Fin 12) (ZMod 3)) = NEGP := by decide +kernel

/-- the class certificate of an involution `NF(v)`: `NF(v) = -1`, or `NF(v) * h = h * w0`, or `... = h * u0` -/
@[expose] def clsChk (v cls : ℕ) (h : List ℕ) : Bool :=
  h.all (fun c => decide (c / 2 < 3)) &&
  (if cls = 0 then (pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letMT invMT (preW 14 0 v)).1 == NEGP
   else if cls = 4 then
     mmA 128 3 12 (pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letMT invMT (preW 14 0 v)).1 12
       (pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letM0 invM0 h).1 ==
     mmA 128 3 12 (pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letM0 invM0 h).1 12 W0P
   else
     mmA 128 3 12 (pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letMT invMT (preW 14 0 v)).1 12
       (pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letM0 invM0 h).1 ==
     mmA 128 3 12 (pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letM0 invM0 h).1 12 U0P)

end CFSG.LeanEval.Ore.M3B
