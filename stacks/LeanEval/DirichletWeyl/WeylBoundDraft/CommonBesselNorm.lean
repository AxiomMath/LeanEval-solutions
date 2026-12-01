module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonBesselGeometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CommonBesselNorm
open Complex MeasureTheory Set
open scoped ComplexConjugate
variable {κ : Type*} {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
  (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (φ : ℝ→ℂ)
  (hn : ∀i,0<n i) (hinj : Set.InjOn n (s:Set κ))
  (N : ℕ) (hN : 0<N) (hnN : ∀i,n i≤N) (hφ : Continuous φ)
  {l u : ℝ} (hl : 0<l) (hu : 0≤u) (hs : Function.support φ⊆Icc l u)

include hn hinj in
/-- The literal original finite Gram matrix of the character-twisted common seed. -/
theorem twisted_matrix_split :
    OriginalEisensteinFiniteGeometry.geometricMatrix χ s
      (fun i => a i*conj (χ (n i:ZMod q))) (fun i => (n i:ℤ))
      (fun i => PoincareBesselScaling.seed (n i) φ) (div_pos hl (show (0:ℝ)<N from by exact_mod_cast hN)) =
      (HyperbolicSeedDiagonal.mass φ:ℂ)*(∑i∈s,‖a i*conj (χ (n i:ZMod q))‖^2:ℝ)+
      CommonBesselGeometry.offDiagonal s (fun i => a i*conj (χ (n i:ZMod q))) n φ χ
        (div_pos hl (show (0:ℝ)<N from by exact_mod_cast hN)) :=
  CommonBesselGeometry.matrix_split s _ n φ χ _ (fun i _ => hn i) hinj

include hinj in
/-- Exact original Hilbert-space norm: the actual diagonal mass plus the real Kloosterman term. -/
theorem norm_sq_eq :
    ‖OriginalEisensteinFiniteGram.vector χ s (fun i => a i*conj (χ (n i:ZMod q)))
      (fun i => (n i:ℤ)) (fun i => PoincareBesselScaling.seed (n i) φ)
      (fun i => PoincareBesselScaling.continuous (n i) φ hφ)
      (div_pos hl (show (0:ℝ)<N from by exact_mod_cast hN))
      (fun i => PoincareBesselScaling.support_uniform (n i) N (hn i) (hnN i) φ hl hu hs)‖^2 =
      HyperbolicSeedDiagonal.mass φ*(∑i∈s,‖a i*conj (χ (n i:ZMod q))‖^2)+
      (CommonBesselGeometry.offDiagonal s (fun i => a i*conj (χ (n i:ZMod q))) n φ χ
        (div_pos hl (show (0:ℝ)<N from by exact_mod_cast hN))).re := by
  rw [OriginalEisensteinFiniteGeometry.norm_sq_eq,
    twisted_matrix_split χ s a n φ hn hinj N hN hl]
  simp only [add_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]

include hinj in
/-- The character contraction bounds the exact diagonal contribution at the original vector. -/
theorem norm_sq_le :
    ‖OriginalEisensteinFiniteGram.vector χ s (fun i => a i*conj (χ (n i:ZMod q)))
      (fun i => (n i:ℤ)) (fun i => PoincareBesselScaling.seed (n i) φ)
      (fun i => PoincareBesselScaling.continuous (n i) φ hφ)
      (div_pos hl (show (0:ℝ)<N from by exact_mod_cast hN))
      (fun i => PoincareBesselScaling.support_uniform (n i) N (hn i) (hnN i) φ hl hu hs)‖^2 ≤
      HyperbolicSeedDiagonal.mass φ*(∑i∈s,‖a i‖^2)+
      (CommonBesselGeometry.offDiagonal s (fun i => a i*conj (χ (n i:ZMod q))) n φ χ
        (div_pos hl (show (0:ℝ)<N from by exact_mod_cast hN))).re := by
  rw [norm_sq_eq χ s a n φ hn hinj N hN hnN hφ hl hu hs]
  exact add_le_add (CommonBesselGeometry.twisted_mass_le s a n φ χ) le_rfl

end DirichletWeylBound.CommonBesselNorm
