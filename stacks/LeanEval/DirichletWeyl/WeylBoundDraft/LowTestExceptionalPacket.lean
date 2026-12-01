module
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestPacketCore

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LowTestExceptionalPacket
open Complex Set

/-- Real Gamma-product along the imaginary spectral axis. -/
def gammaProduct (ν : ℝ) : ℝ :=
  Real.Gamma (3/2-ν)*Real.Gamma (3/2+ν)/Real.pi

lemma product_eq (ν : ℝ) : LowTestGammaProduct.product (I*(ν:ℂ))=(gammaProduct ν:ℂ) := by
  have hp : (3:ℂ)/2+I*(I*(ν:ℂ))=((3/2-ν:ℝ):ℂ) := by push_cast; rw [←mul_assoc,I_mul_I]; ring
  have hm : (3:ℂ)/2-I*(I*(ν:ℂ))=((3/2+ν:ℝ):ℂ) := by push_cast; rw [←mul_assoc,I_mul_I]; ring
  rw [LowTestGammaProduct.product,hp,hm]
  simp only [gammaProduct,Complex.Gamma_ofReal,ofReal_div,ofReal_mul]

lemma positive {ν : ℝ} (hν : |ν|<3/2) : 0<gammaProduct ν := by
  apply div_pos _ Real.pi_pos
  apply mul_pos <;> apply Real.Gamma_pos_of_pos
  · linarith [(abs_lt.mp hν).2]
  · linarith [(abs_lt.mp hν).1]

lemma continuousOn_product : ContinuousOn gammaProduct (Ioo (-((3:ℝ)/2)) (3/2)) := by
  apply ContinuousOn.div_const
  apply ContinuousOn.mul
  · exact Real.differentiableOn_Gamma_Ioi.continuousOn.comp (by fun_prop)
      (fun ν hν => by change 0<3/2-ν; linarith [hν.2])
  · exact Real.differentiableOn_Gamma_Ioi.continuousOn.comp (by fun_prop)
      (fun ν hν => by change 0<3/2+ν; linarith [hν.1])

lemma root_eq_sqrt {ν : ℝ} (hν : |ν|<3/2) :
    LowTestHolomorphicRoot.root (I*(ν:ℂ))=(Real.sqrt (gammaProduct ν):ℂ) := by
  let D : Set ℝ := Ioo (-((3:ℝ)/2)) (3/2)
  have hmem (s : ℝ) (hs : s∈D) : I*(s:ℂ)∈LowTestGammaProduct.strip := by
    change |(I*(s:ℂ)).im|<3/2
    simpa using abs_lt.mpr hs
  have hc : ContinuousOn (fun s : ℝ => LowTestHolomorphicRoot.root (I*(s:ℂ))) D :=
    LowTestHolomorphicRoot.continuousOn.comp (by fun_prop) hmem
  have hc' : ContinuousOn (fun s : ℝ => (Real.sqrt (gammaProduct s):ℂ)) D :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn continuousOn_product)
  have hp (s : ℝ) (hs : s∈D) : 0<gammaProduct s := positive (abs_lt.mpr hs)
  have hs (s : ℝ) (hs : s∈D) :
      LowTestHolomorphicRoot.root (I*(s:ℂ))^2=(Real.sqrt (gammaProduct s):ℂ)^2 := by
    rw [LowTestHolomorphicRoot.square (hmem s hs),product_eq,←ofReal_pow,Real.sq_sqrt (hp s hs).le]
  have h0 : gammaProduct 0=1/4 := by
    apply Complex.ofReal_injective
    rw [←product_eq]
    simpa using LowTestGammaProduct.zero
  have he : LowTestHolomorphicRoot.root (I*((0:ℝ):ℂ))=(Real.sqrt (gammaProduct 0):ℂ) := by
    rw [ofReal_zero,mul_zero,LowTestHolomorphicRoot.zero,h0]
    have h4 : Real.sqrt (4:ℝ)=2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]
    norm_num [h4]
  exact HolomorphicSquareRoot.eqOn_of_sq_eq (convex_Ioo _ _).isPreconnected hc hc'
    (fun s hs => ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hp s hs)).ne') hs
    (by constructor <;> norm_num) he (abs_lt.mp hν)

lemma packet_eq (T : ℝ) {ν : ℝ} (hν : |ν|<3/2) :
    LowTestSquareRootPacket.packet T (I*(ν:ℂ))=
      ((Real.exp (ν^2/(2*T^2))*Real.sqrt (gammaProduct ν)/T:ℝ):ℂ) := by
  rw [LowTestSquareRootPacket.packet,root_eq_sqrt hν]
  have he : -(I*(ν:ℂ))^2/(2*(T:ℂ)^2)=((ν^2/(2*T^2):ℝ):ℂ) := by
    push_cast;rw [mul_pow,I_sq];ring
  rw [he,←Complex.ofReal_exp]
  push_cast
  rfl

lemma packet_im (T : ℝ) {ν : ℝ} (hν : |ν|<3/2) :
    (LowTestSquareRootPacket.packet T (I*(ν:ℂ))).im=0 := by rw [packet_eq T hν]; rfl
lemma packet_re_pos {T ν : ℝ} (hT : 0<T) (hν : |ν|<3/2) :
    0<(LowTestSquareRootPacket.packet T (I*(ν:ℂ))).re := by
  rw [packet_eq T hν,ofReal_re]
  exact div_pos (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (positive hν))) hT

lemma norm_packet_sq (T : ℝ) {ν : ℝ} (hν : |ν|<3/2) :
    ‖LowTestSquareRootPacket.packet T (I*(ν:ℂ))‖^2=
      Real.exp ((ν/T)^2)*gammaProduct ν/T^2 := by
  rw [packet_eq T hν,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,mul_pow,
    Real.sq_sqrt (positive hν).le,←Real.exp_nat_mul]
  congr 2
  push_cast
  ring

lemma cos_pos {ν : ℝ} (hν : |ν|<1/2) : 0<Real.cos (Real.pi*ν) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [(abs_lt.mp hν).1,(abs_lt.mp hν).2,Real.pi_pos]

/-- Euler reflection and both recurrence factors give the exact exceptional density. -/
lemma gammaProduct_eq {ν : ℝ} (hν : |ν|<1/2) :
    gammaProduct ν=(1/4-ν^2)/Real.cos (Real.pi*ν) := by
  have hp : 1/2-ν≠0 := ne_of_gt (by linarith [(abs_lt.mp hν).2])
  have hm : 1/2+ν≠0 := ne_of_gt (by linarith [(abs_lt.mp hν).1])
  have hr := Real.Gamma_mul_Gamma_one_sub (1/2-ν)
  have hs : Real.sin (Real.pi*(1/2-ν))=Real.cos (Real.pi*ν) := by
    rw [show Real.pi*(1/2-ν)=Real.pi/2-Real.pi*ν by ring,Real.sin_pi_div_two_sub]
  rw [show 1-(1/2-ν)=1/2+ν by ring,hs] at hr
  rw [gammaProduct,show 3/2-ν=(1/2-ν)+1 by ring,show 3/2+ν=(1/2+ν)+1 by ring,
    Real.Gamma_add_one hp,Real.Gamma_add_one hm]
  calc
    _ = ((1/2-ν)*(1/2+ν))*(Real.Gamma (1/2-ν)*Real.Gamma (1/2+ν))/Real.pi := by ring
    _ = _ := by rw [hr]; field_simp; ring

end DirichletWeylBound.LowTestExceptionalPacket
