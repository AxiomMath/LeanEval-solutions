module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinHeckeReality
public import LeanEval.DirichletWeyl.WeylBoundDraft.InducingPairAFE
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicAFEIndex
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedShortPacket

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.InducingCubicPacketDensity
open Complex CubicAFEIndex
open scoped ComplexConjugate
variable {q : ℕ}

/-- The literal four-index expression keeps the original character's Gamma weights. -/
def term (χ μ : DirichletCharacter ℂ q) (t : ℝ) (p : EisensteinAFE.CubicIndex q) : ℂ :=
  EisensteinHecke.coefficient q (χ*μ⁻¹) t (right p) *
    EisensteinHecke.coefficient q (χ*μ⁻¹) t (left p) / (denominator p : ℂ) *
      GL2AFEWeight.weight χ 1 t (firstArgument p) *
      GL2AFEWeight.weight χ 2 t (secondArgument p)

lemma term_eq (χ μ : DirichletCharacter ℂ q) (hμ : μ.Even) (t : ℝ)
    (p : EisensteinAFE.CubicIndex q) :
    term χ μ t p=EisensteinAFE.cubicTerm (χ*μ⁻¹) t p := by
  rw [EisensteinAFE.cubicTerm_eq]
  simp only [term,right,left,denominator,firstArgument,secondArgument,ofReal_mul,
    ofReal_natCast,InducingPairGamma.weight_eq χ μ hμ]

lemma summable [NeZero q] (χ μ : DirichletCharacter ℂ q) (hμ : μ.Even) (t : ℝ) :
    Summable (term χ μ t) := by
  exact (EisensteinAFE.summable_cubicTerm (χ*μ⁻¹) t).congr
    (fun p=>(term_eq χ μ hμ t p).symm)

/-- Joint convergence licenses the original four nested sums before applying the inducing AFE. -/
lemma tsum [NeZero q] (χ μ ν : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hpair : μ*ν=χ^2) (hlevel : μ.conductor*ν.conductor∣q) (hq : q≠1)
    (hμ : μ.Even) (t : ℝ) :
    (∑' p,term χ μ t p)=((‖(χ*μ⁻¹).LFunction (CompletedKernel.centralPoint t)‖^6:ℝ):ℂ)/4 := by
  have hs := summable χ μ hμ t
  have he := InducingPairAFE.norm_six_eq_series χ μ ν hχ hpair hlevel hq hμ t
  have hj : (∑' p,term χ μ t p)=
      ∑' d : {d : ℕ+ // d.val.Coprime q},∑' n1 : ℕ+,∑' n2 : ℕ+,∑' n3 : ℕ+,
        term χ μ t (d,n1,n2,n3) := by
    rw [hs.tsum_prod]
    simp_rw [(hs.prod_factor _).tsum_prod,((hs.prod_factor _).prod_factor _).tsum_prod]
  rw [hj]
  simp only [term,right,left,denominator,firstArgument,secondArgument,ofReal_mul,
    ofReal_natCast] at *
  linear_combination -he / 4

/-- The arithmetic 4/denominator and the conjugation have the original trace orientation. -/
def packetTerm (ρ : DirichletCharacter ℂ q) (C : ℂ) (P : ℕ→ℝ→ℝ→ℂ)
    (t : ℝ) (p : EisensteinAFE.CubicIndex q) : ℂ :=
  (4/(denominator p:ℂ)) *
    (conj (C*EisensteinHecke.coefficient q ρ t (left p)*P 2 (secondArgument p) t) *
      (C*EisensteinHecke.coefficient q ρ t (right p)*P 1 (firstArgument p) t))

lemma packetTerm_eq (χ μ : DirichletCharacter ℂ q) (C H : ℂ)
    (P : ℕ→ℝ→ℝ→ℂ) (t : ℝ) (p : EisensteinAFE.CubicIndex q)
    (hP : P 1 (firstArgument p) t*conj (P 2 (secondArgument p) t)=
      H*GL2AFEWeight.weight χ 1 t (firstArgument p)*
        GL2AFEWeight.weight χ 2 t (secondArgument p)/(Real.cosh (Real.pi*t):ℂ)) :
    packetTerm (χ*μ⁻¹) C P t p=
      (4*((‖C‖^2:ℝ):ℂ)*H/(Real.cosh (Real.pi*t):ℂ))*term χ μ t p := by
  have hC : conj C*C=((‖C‖^2:ℝ):ℂ) := by rw [mul_comm,Complex.mul_conj];simp [Complex.sq_norm]
  simp only [packetTerm,map_mul,EisensteinHeckeReality.coefficient]
  calc
    _ = (4/(denominator p:ℂ))*(conj C*C)*
      (EisensteinHecke.coefficient q (χ*μ⁻¹) t (right p)*
        EisensteinHecke.coefficient q (χ*μ⁻¹) t (left p))*
          (P 1 (firstArgument p) t*conj (P 2 (secondArgument p) t)) := by ring
    _ = _ := by rw [hC,hP];unfold term;ring

lemma summable_packetTerm [NeZero q] (χ μ : DirichletCharacter ℂ q) (hμ : μ.Even)
    (C H : ℂ) (P : ℕ→ℝ→ℝ→ℂ) (t : ℝ)
    (hP : ∀ p : EisensteinAFE.CubicIndex q,
      P 1 (firstArgument p) t*conj (P 2 (secondArgument p) t)=
      H*GL2AFEWeight.weight χ 1 t (firstArgument p)*
        GL2AFEWeight.weight χ 2 t (secondArgument p)/(Real.cosh (Real.pi*t):ℂ)) :
    Summable (packetTerm (χ*μ⁻¹) C P t) := by
  exact ((summable χ μ hμ t).mul_left
    (4*((‖C‖^2:ℝ):ℂ)*H/(Real.cosh (Real.pi*t):ℂ))).congr
      (fun p=>(packetTerm_eq χ μ C H P t p (hP p)).symm)

lemma packet_sum [NeZero q] (χ μ ν : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hpair : μ*ν=χ^2) (hlevel : μ.conductor*ν.conductor∣q) (hq : q≠1)
    (hμ : μ.Even) (C H : ℂ) (P : ℕ→ℝ→ℝ→ℂ) (t : ℝ)
    (hP : ∀ p : EisensteinAFE.CubicIndex q,
      P 1 (firstArgument p) t*conj (P 2 (secondArgument p) t)=
      H*GL2AFEWeight.weight χ 1 t (firstArgument p)*
        GL2AFEWeight.weight χ 2 t (secondArgument p)/(Real.cosh (Real.pi*t):ℂ)) :
    (∑' p,packetTerm (χ*μ⁻¹) C P t p)=
      ((‖C‖^2:ℝ):ℂ)/(Real.cosh (Real.pi*t):ℂ)*H*
        ((‖(χ*μ⁻¹).LFunction (CompletedKernel.centralPoint t)‖^6:ℝ):ℂ) := by
  simp_rw [packetTerm_eq χ μ C H P t _ (hP _)]
  rw [tsum_mul_left,tsum χ μ ν hχ hpair hlevel hq hμ t]
  ring

lemma low_sum [NeZero q] (χ μ ν : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hpair : μ*ν=χ^2) (hlevel : μ.conductor*ν.conductor∣q) (hq : q≠1)
    (hμ : μ.Even) (C : ℂ) (T t : ℝ) :
    (∑' p,packetTerm (χ*μ⁻¹) C (AFEWeightedLowPacket.packet T χ) t p)=
      ((‖C‖^2:ℝ):ℂ)/(Real.cosh (Real.pi*t):ℂ)*SpectralTest.lowTest T (t:ℂ)*
        ((‖(χ*μ⁻¹).LFunction (CompletedKernel.centralPoint t)‖^6:ℝ):ℂ) :=
  packet_sum χ μ ν hχ hpair hlevel hq hμ C _ _ t
    (fun p=>AFEWeightedLowPacket.product T χ 1 2 (secondArgument_pos p) t)

lemma short_sum [NeZero q] (χ μ ν : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hpair : μ*ν=χ^2) (hlevel : μ.conductor*ν.conductor∣q) (hq : q≠1)
    (hμ : μ.Even) (C : ℂ) (T Δ t : ℝ) :
    (∑' p,packetTerm (χ*μ⁻¹) C (AFEWeightedShortPacket.packet T Δ χ) t p)=
      ((‖C‖^2:ℝ):ℂ)/(Real.cosh (Real.pi*t):ℂ)*AdmissibleShortTest.test T Δ (t:ℂ)*
        ((‖(χ*μ⁻¹).LFunction (CompletedKernel.centralPoint t)‖^6:ℝ):ℂ) :=
  packet_sum χ μ ν hχ hpair hlevel hq hμ C _ _ t
    (fun p=>AFEWeightedShortPacket.product T Δ χ 1 2 (secondArgument_pos p) t)

end DirichletWeylBound.InducingCubicPacketDensity
