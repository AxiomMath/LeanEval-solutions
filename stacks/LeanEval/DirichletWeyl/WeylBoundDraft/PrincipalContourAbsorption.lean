module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalContourRadius
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.PrincipalContourAbsorption
open Real

lemma large {Q E C S P z w T G a D : ℝ} (hQ : 0<Q) (hC : 0≤C) (hS : 0≤S)
    (hP : 0≤P) (hz : 0≤z) (hw : 0≤w) (hT : 0<T) (ha : 0≤a)
    (hG : 0≤G) (hD : 0≤D) (hzQ : z≤Q^2) (hwG : w/T≤G) (haD : a≤D*Q^(-(E+2))) :
    C*z*S*P*w/T*a≤(C*D*G)*S*P*Q^(-E) := by
  have hp : Q^2*Q^(-(E+2))=Q^(-E) := by
    rw [←Real.rpow_natCast Q 2,←Real.rpow_add hQ]
    congr 1
    ring
  calc
    _ = (C*S*P)*(z*(w/T))*a := by ring
    _ ≤ (C*S*P)*(Q^2*G)*(D*Q^(-(E+2))) := by gcongr
    _ = (C*D*G)*S*P*(Q^2*Q^(-(E+2))) := by ring
    _ = _ := by rw [hp]

lemma small {Q E C S P z w T G Δ y V H θ : ℝ} (hQ : 1≤Q) (hθ : 0<θ)
    (hC : 0≤C) (hS : 0≤S) (hP : 0≤P) (hz : 0≤z) (hw : 0≤w) (hT : 0<T)
    (hG : 0≤G) (hΔ : 0≤Δ) (hy : 0≤y) (hV : 0≤V)
    (hzQ : z≤Q^2) (hwG : w/T≤G) (hΔQ : Δ≤Q) (hyV : y≤V) (hQH : Q^θ≤H) :
    C*z*S*P*Δ^14*w/T*y≤(C*G*V*H^(max 0 (E+16)/θ))*S*P*Q^(-E) := by
  have hQ0 : 0<Q := by linarith
  have hbounded := PrincipalContourRadius.bounded_conductor hQ hθ hQH (E+16)
  have hp : Q^16≤H^(max 0 (E+16)/θ)*Q^(-E) := by
    calc
      _ = Q^(E+16)*Q^(-E) := by rw [←Real.rpow_add hQ0];norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hbounded (by positivity)
  calc
    _ = (C*S*P)*(z*(w/T))*Δ^14*y := by ring
    _ ≤ (C*S*P)*(Q^2*G)*Q^14*V := by gcongr
    _ = (C*S*P*G*V)*Q^16 := by ring
    _ ≤ (C*S*P*G*V)*(H^(max 0 (E+16)/θ)*Q^(-E)) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

end DirichletWeylBound.PrincipalContourAbsorption
