module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspBoundaryMatrix
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCompactSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactAngularFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspBoundarySpectral
open Classical Complex MeasureTheory CompactSmoothL2Tests CompactAngularFourier AllCuspLogPackets
open AllCuspCompactSynthesis
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The literal reflected entry of the genuine finite scattering matrix. -/
def reflected (i j : SingularCusp χ) (g h : space) (t : ℝ) : ℂ :=
  transform h t*conj (transform g (-t))*AllCuspBoundaryMatrix.matrix χ t i j

lemma reflected_ae_kernel (i j : SingularCusp χ) (g h : space) :
    reflected χ i j g h =ᵐ[volume] fun t=>
      AllCuspMeromorphicPacket.kernel χ i j (test g) (test h) ((1/2:ℂ)+I*(t:ℂ)) := by
  filter_upwards [volume.ae_ne (0:ℝ)] with t ht
  have he : (1/2:ℂ)+I*(t:ℂ)≠1/2 := by
    intro hh
    exact ht (by simpa using congrArg Complex.im hh)
  rw [reflected,AllCuspBoundaryMatrix.matrix,AllCuspBoundaryMatrix.patched_eq χ j i he,
    AllCuspMeromorphicPacket.kernel]
  change transform h t*conj (transform g (-t))*_=
    CompactReflectedLaplace.pair g.val h.val ((1/2:ℂ)+I*(t:ℂ))*_
  rw [critical_pair]

lemma integrable_reflected (i j : SingularCusp χ) (g h : space) :
    Integrable (reflected χ i j g h) := by
  have hk := AllCuspCriticalTransport.integrable_line χ i j (test g) (test h) (σ:=1/2)
    (by norm_num) (by norm_num)
  simp only [ofReal_div,ofReal_one,ofReal_ofNat] at hk
  exact hk.congr (reflected_ae_kernel χ i j g h).symm

lemma packet_gram (i j : SingularCusp χ) (g h : space) :
    inner ℂ (packetLinear χ i g) (packetLinear χ j h)=
      ((if i=j then (2*Real.pi)⁻¹ • ∫ t,transform h t*conj (transform g t) else 0)+
        (2*Real.pi)⁻¹ • ∫ t,reflected χ i j g h t)+
        AllCuspPacketPrincipalParts.residueCoefficient χ i j (test g) (test h) 1 := by
  rw [CompactAngularFourier.integral_pair,integral_congr_ae (reflected_ae_kernel χ i j g h)]
  exact AllCuspCriticalGram.gram_eq χ i j (test g) (test h)

/-- Full-index diagonal term on the actual angular Fourier amplitudes. -/
def diagonal (g h : SingularCusp χ→space) (t : ℝ) : ℂ :=
  ∑ i,transform (h i) t*conj (transform (g i) t)

/-- Full-index reflected matrix form, with row i,column j the actual j,i entry. -/
def scattering (g h : SingularCusp χ→space) (t : ℝ) : ℂ :=
  ∑ i,∑ j,reflected χ i j (g i) (h j) t

/-- Genuine total pole-one contribution of the original full-index compact packets. -/
def residue (g h : SingularCusp χ→space) : ℂ :=
  ∑ i,∑ j,AllCuspPacketPrincipalParts.residueCoefficient χ i j (test (g i)) (test (h j)) 1

lemma integrable_diagonal (g h : SingularCusp χ→space) : Integrable (diagonal χ g h) :=
  integrable_finsetSum _ (fun i _=>CompactAngularFourier.integrable_pair (g i) (h i))

lemma integrable_scattering (g h : SingularCusp χ→space) : Integrable (scattering χ g h) :=
  integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>integrable_reflected χ i j (g i) (h j)))

lemma integral_diagonal (g h : SingularCusp χ→space) :
    (∫ t,diagonal χ g h t)=∑ i,∫ t,transform (h i) t*conj (transform (g i) t) :=
  integral_finsetSum _ (fun i _=>CompactAngularFourier.integrable_pair (g i) (h i))

lemma integral_scattering (g h : SingularCusp χ→space) :
    (∫ t,scattering χ g h t)=∑ i,∑ j,∫ t,reflected χ i j (g i) (h j) t := by
  change (∫ t,∑ i,∑ j,reflected χ i j (g i) (h j) t)=_
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _
    (fun j _=>integrable_reflected χ i j (g i) (h j)))]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_finsetSum _ (fun j _=>integrable_reflected χ i j (g i) (h j))

/-- The original full-index synthesis Gram equals its actual matrix integral plus the genuine residue. -/
lemma synthesis_gram (g h : SingularCusp χ→space) :
    inner ℂ (synthesis χ g) (synthesis χ h)=
      (2*Real.pi)⁻¹ • (∫ t,diagonal χ g h t+scattering χ g h t) + residue χ g h := by
  rw [integral_add (integrable_diagonal χ g h) (integrable_scattering χ g h),smul_add,
    integral_diagonal,integral_scattering,residue]
  change inner ℂ (∑ i,packetLinear χ i (g i)) (∑ j,packetLinear χ j (h j))=_
  rw [sum_inner]
  simp only [inner_sum,packet_gram,Finset.sum_add_distrib,Finset.smul_sum,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end DirichletWeylBound.AllCuspBoundarySpectral
