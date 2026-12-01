module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactMellinScaleEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SinhPrincipalHalfScale
open Real

lemma scalar {L D c : ℝ}(hL : 0<L)(hD : 1≤D)(hLD : L≤D)(hc : 0≤c)(hc2 : c≤1/2) :
    L^(1-c)+L^(1+c)≤Real.sqrt L*(2*D) := by
  have hD0 : 0<D := lt_of_lt_of_le zero_lt_one hD
  have hb {a : ℝ}(ha : 0≤a)(ha1 : a≤1) : L^a≤D := by
    exact (Real.rpow_le_rpow hL.le hLD ha).trans ((Real.rpow_le_rpow_of_exponent_le hD ha1).trans_eq (Real.rpow_one D))
  have hm : L^(1-c)=Real.sqrt L*L^(1/2-c) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hL]
    congr 1
    ring
  have hp : L^(1+c)=Real.sqrt L*L^(1/2+c) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hL]
    congr 1
    ring
  rw [hm,hp,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg L)
  linarith only [hb (by linarith only [hc2] : 0≤1/2-c) (by linarith only [hc] : 1/2-c≤1),
    hb (by linarith only [hc] : 0≤1/2+c) (by linarith only [hc2] : 1/2+c≤1)]

lemma product (L : Fin 4→ℝ){D c : ℝ}(hL : ∀i,0<L i)(hD : 1≤D)(hLD : ∀i,L i≤D)
    (hc : 0≤c)(hc2 : c≤1/2) :
    CompactMellinScaleEnvelope.scale L (1-c) (1+c)≤(2*D)^4*Real.sqrt (∏i,L i) := by
  unfold CompactMellinScaleEnvelope.scale
  calc
    _ ≤ ∏i,Real.sqrt (L i)*(2*D) := Finset.prod_le_prod₀
      (fun i _=>add_nonneg (Real.rpow_nonneg (hL i).le _) (Real.rpow_nonneg (hL i).le _))
      (fun i _=>scalar (hL i) hD (hLD i) hc hc2)
    _ = _ := by
      rw [Finset.prod_mul_distrib,←Real.sqrt_prod _ (fun i _=>(hL i).le)]
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      ring

end DirichletWeylBound.SinhPrincipalHalfScale
