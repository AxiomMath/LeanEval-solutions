module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryScalarProjection
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryPartialFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryScalarFourier
open Complex BoundaryScalarProjection
variable {q : ℕ} [NeZero q]

/-- Simultaneous scalar row covariance gives inverse frequency dilation under the genuine
negative horizontal Fourier transform. -/
lemma value (ψ : DirichletCharacter ℂ q) (K : ZMod q×ZMod q→ℂ)
    (hK : HasCharacter ψ K) (u : (ZMod q)ˣ) (c k : ZMod q) :
    BoundaryPartialFourier.value q (fun c d=>K (c,d)) ((u:ZMod q)*c)
      (((u⁻¹ : (ZMod q)ˣ):ZMod q)*k)=ψ u*BoundaryPartialFourier.value q (fun c d=>K (c,d)) c k := by
  unfold BoundaryPartialFourier.value
  rw [←u.mulLeft_bijective.sum_comp (fun d : ZMod q=>
    K ((u:ZMod q)*c,d)*ZMod.stdAddChar (-((((u⁻¹ : (ZMod q)ˣ):ZMod q)*k)*d)))]
  have hk (d : ZMod q) : (((u⁻¹ : (ZMod q)ˣ):ZMod q)*k)*((u:ZMod q)*d)=k*d := by
    calc _=(((u⁻¹ : (ZMod q)ˣ):ZMod q)*(u:ZMod q))*(k*d) := by ring
         _=_ := by rw [u.inv_mul,one_mul]
  change ∀ (v : (ZMod q)ˣ) (c d : ZMod q),K ((v:ZMod q)*c,(v:ZMod q)*d)=ψ v*K (c,d) at hK
  simp_rw [hk,hK,mul_assoc]
  rw [←Finset.mul_sum]
  ring

end DirichletWeylBound.BoundaryScalarFourier
