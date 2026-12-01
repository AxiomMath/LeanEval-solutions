module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinGCDCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspEpsteinSpan
open Classical Complex UpperHalfPlane AllCuspLogPackets AllCuspCellCode AllCuspFiniteRowKernel
open BinaryPrimitiveMatrices BinaryPrimitiveAction AllCuspBoundaryBasis MultidimensionalPoisson
open BinaryEpsteinGCDCoefficient
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma value_representative (j : SingularCusp χ) (n : BinaryLatticeGCD.Primitive) :
    AllCuspBoundaryBasis.value χ j (representative n)=
      (width χ j:ℂ)/(q:ℂ)*rowKernel χ j j
        ((act (RationalCuspAtlas.matrix j.val) n).val 1:ZMod q)
        ((act (RationalCuspAtlas.matrix j.val) n).val 0:ZMod q) := by
  unfold AllCuspBoundaryBasis.value
  congr 1
  congr 1 <;> simp [representative_mul_bottom,act,add_comm]

lemma rowHeight_reindex (j : SingularCusp χ) (z : ℍ) (s : ℂ) :
    AllCuspPrimitiveCovariance.rowHeight χ j j ((RationalCuspAtlas.matrix j.val)⁻¹ • z) s=
      ∑' n : BinaryLatticeGCD.Primitive,
        rowKernel χ j j ((act (RationalCuspAtlas.matrix j.val) n).val 1:ZMod q)
          ((act (RationalCuspAtlas.matrix j.val) n).val 0:ZMod q)*((representative n • z).im:ℂ)^s := by
  unfold AllCuspPrimitiveCovariance.rowHeight
  rw [series_covariance]
  simp only [inv_inv]

lemma basis_series (j : SingularCusp χ) (z : ℍ) (s : ℂ) :
    (∑' n : BinaryLatticeGCD.Primitive,AllCuspBoundaryBasis.value χ j (representative n)*
      ((representative n • z).im:ℂ)^s)=
      (width χ j:ℂ)/(q:ℂ)*AllCuspPrimitiveCovariance.rowHeight χ j j
        ((RationalCuspAtlas.matrix j.val)⁻¹ • z) s := by
  simp only [value_representative,mul_assoc,tsum_mul_left,rowHeight_reindex]

lemma summable_basis_height (j : SingularCusp χ) (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    Summable (fun n : BinaryLatticeGCD.Primitive=>AllCuspBoundaryBasis.value χ j (representative n)*
      ((representative n • z).im:ℂ)^s) := by
  have h := BinaryPrimitiveContinuation.summable_height q
    (fun a=>rowKernel χ j j ((a 1).val:ZMod q) ((a 0).val:ZMod q))
    ((RationalCuspAtlas.matrix j.val)⁻¹ • z) hs
  simp only [BinaryThetaInversion.residue_cast] at h
  have ht := h.comp_injective (equivalence (RationalCuspAtlas.matrix j.val)).injective
  change Summable (fun n : BinaryLatticeGCD.Primitive=>
    rowKernel χ j j ((act (RationalCuspAtlas.matrix j.val) n).val 1:ZMod q)
      ((act (RationalCuspAtlas.matrix j.val) n).val 0:ZMod q)*
      ((representative (act (RationalCuspAtlas.matrix j.val) n) •
        ((RationalCuspAtlas.matrix j.val)⁻¹ • z)).im:ℂ)^s) at ht
  simp only [height_act,smul_inv_smul] at ht
  simpa only [value_representative,mul_assoc] using ht.mul_left ((width χ j:ℂ)/(q:ℂ))

/-- Actual finite singular-cusp expansion of the full weighted theta-Mellin function on its sharp
convergence half-plane. The coefficients are genuine periodic L-functions, not an assumed
scattering connection matrix. -/
lemma completed_eq_cusp_span (A : (Fin 2→Fin q)→ℂ)
    (heven : ∀ v,ringCoefficient q A (-v)=ringCoefficient q A v)
    (hA : ∀ (γ : CongruenceSubgroup.Gamma0 q) v,
      ringCoefficient q A (BinaryLatticeAction.act (reduce q γ.val) v)=
        ringCoefficient q A v*KloostermanCosets.nebentypus χ γ)
    (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    BinaryEpsteinContinuation.completed q A z s=(Real.pi:ℂ)^(-s)*Gamma s*(q:ℂ)^s*
      ∑ j : SingularCusp χ,
        PeriodicBoundaryFunction.value (ringCoefficient q A) s (RationalCuspAtlas.matrix j.val)⁻¹*
        ((width χ j:ℂ)/(q:ℂ)*AllCuspPrimitiveCovariance.rowHeight χ j j
          ((RationalCuspAtlas.matrix j.val)⁻¹ • z) s) := by
  rw [completed_eq_gcd_coefficient q A z hs]
  congr 1
  have he (n : BinaryLatticeGCD.Primitive) :=
    PeriodicBoundaryFunction.expansion χ (ringCoefficient q A) heven hA s (representative n)
  simp_rw [he,Finset.sum_mul,mul_assoc]
  rw [Summable.tsum_finsetSum (fun j _=>(summable_basis_height χ j z hs).mul_left
    (PeriodicBoundaryFunction.value (ringCoefficient q A) s (RationalCuspAtlas.matrix j.val)⁻¹))]
  simp only [tsum_mul_left,basis_series]

end DirichletWeylBound.AllCuspEpsteinSpan
