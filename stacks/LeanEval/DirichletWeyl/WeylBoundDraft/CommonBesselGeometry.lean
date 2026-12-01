module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveGramCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicSeedDiagonal
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareBesselScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEisensteinFiniteGeometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CommonBesselGeometry
open Complex MeasureTheory Set
open scoped ComplexConjugate

lemma diagonal_scale (n : ℕ) (hn : 0<n) (φ ψ : ℝ→ℂ) :
    (∫y in Ioi (0:ℝ),PoincareGram.diagonalKernel (PoincareBesselScaling.seed n φ)
      (PoincareBesselScaling.seed n ψ) y)=
      ∫y in Ioi (0:ℝ),PoincareGram.diagonalKernel φ ψ y := by
  exact HyperbolicSeedDiagonal.integral_scale (by exact_mod_cast hn) φ ψ

lemma diagonal_self (n : ℕ) (hn : 0<n) (φ : ℝ→ℂ) :
    (∫y in Ioi (0:ℝ),PoincareGram.diagonalKernel (PoincareBesselScaling.seed n φ)
      (PoincareBesselScaling.seed n φ) y)=(HyperbolicSeedDiagonal.mass φ:ℂ) := by
  rw [diagonal_scale n hn]
  exact HyperbolicSeedDiagonal.self_integral φ

variable {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (φ : ℝ→ℂ)

/-- The full positive-modulus term; both Fourier indices are retained, including equal indices. -/
def offDiagonal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {l : ℝ} (hl : 0<l) : ℂ :=
  ∑j∈s,∑i∈s,conj (a j)*a i*
    ∑C∈PoincareGram.levelCutoff q l l hl hl,
      PoincareGram.gramCoefficient χ (n i) (n j) ((PoincareFourier.levelModulusEquiv q).symm C)*
        ∫y in Ioi (0:ℝ),∫v : ℝ,PoincareGram.gramKernel (n i) (n j)
          (PoincareBesselScaling.seed (n i) φ) (PoincareBesselScaling.seed (n j) φ) (C.val:ℝ) y v

lemma finite_diagonal (hn : ∀i∈s,0<n i) (hinj : Set.InjOn n (s: Set κ)) :
    (∑j∈s,∑i∈s,conj (a j)*a i*
      (if (n i:ℤ)=(n j:ℤ) then ∫y in Ioi (0:ℝ),PoincareGram.diagonalKernel
        (PoincareBesselScaling.seed (n i) φ) (PoincareBesselScaling.seed (n j) φ) y else 0))=
      (HyperbolicSeedDiagonal.mass φ:ℂ)*(∑i∈s,‖a i‖^2:ℝ) := by
  classical
  rw [ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_eq_single j]
  · simp only [ite_true]
    rw [diagonal_self (n j) (hn j hj),mul_comm (conj (a j)) (a j),Complex.mul_conj']
    push_cast
    ring
  · intro i hi hij
    have hne : (n i:ℤ)≠(n j:ℤ) := by
      intro he
      exact hij (hinj hi hj (by exact_mod_cast he))
    simp [hne]
  · exact fun h => (h hj).elim

/-- Literal geometric decomposition, with no cancellation estimate in the positive-modulus term. -/
theorem matrix_split {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {l : ℝ} (hl : 0<l)
    (hn : ∀i∈s,0<n i) (hinj : Set.InjOn n (s: Set κ)) :
    OriginalEisensteinFiniteGeometry.geometricMatrix χ s a (fun i => (n i:ℤ))
      (fun i => PoincareBesselScaling.seed (n i) φ) hl =
      (HyperbolicSeedDiagonal.mass φ:ℂ)*(∑i∈s,‖a i‖^2:ℝ)+offDiagonal s a n φ χ hl := by
  unfold OriginalEisensteinFiniteGeometry.geometricMatrix offDiagonal
  simp_rw [mul_add,Finset.sum_add_distrib]
  rw [finite_diagonal s a n φ hn hinj]

/-- Twisting a coefficient by a Dirichlet character contracts its squared norm. -/
lemma twist_sq_le {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ) (k : ℕ) :
    ‖z*conj (χ (k:ZMod q))‖^2≤‖z‖^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [norm_mul,norm_conj]
  exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)

lemma twisted_mass_le {q : ℕ} (χ : DirichletCharacter ℂ q) :
    HyperbolicSeedDiagonal.mass φ*(∑i∈s,‖a i*conj (χ (n i:ZMod q))‖^2)≤
      HyperbolicSeedDiagonal.mass φ*(∑i∈s,‖a i‖^2) := by
  apply mul_le_mul_of_nonneg_left _ (HyperbolicSeedDiagonal.mass_nonneg φ)
  exact Finset.sum_le_sum fun i _ => twist_sq_le χ (a i) (n i)

lemma common_cutoff {q : ℕ} [NeZero q] {l : ℝ} (hl : 0<l) (N : ℕ) (hN : 0<N)
    (C : PoincareFourier.LevelModulus q)
    (hC : C∈PoincareGram.levelCutoff q (l/N) (l/N)
      (div_pos hl (by exact_mod_cast hN)) (div_pos hl (by exact_mod_cast hN))) :
    0<C.val ∧ q∣C.val ∧ (C.val:ℝ)≤(N:ℝ)/l := by
  refine ⟨C.property.1,C.property.2,?_⟩
  exact PositiveGramCutoff.common (Nat.cast_nonneg _) hl (by exact_mod_cast hN)
    ((PoincareGram.mem_levelCutoff _ _ C).mp hC)

lemma pair_cutoff {q : ℕ} [NeZero q] {l : ℝ} (hl : 0<l) (n m : ℕ) (hn : 0<n) (hm : 0<m)
    (C : PoincareFourier.LevelModulus q)
    (hC : C∈PoincareGram.levelCutoff q (l/n) (l/m)
      (div_pos hl (by exact_mod_cast hn)) (div_pos hl (by exact_mod_cast hm))) :
    0<C.val ∧ q∣C.val ∧ (C.val:ℝ)≤Real.sqrt ((n:ℝ)*m)/l := by
  refine ⟨C.property.1,C.property.2,?_⟩
  exact PositiveGramCutoff.pair (Nat.cast_nonneg _) hl
    (by exact_mod_cast hn) (by exact_mod_cast hm) ((PoincareGram.mem_levelCutoff _ _ C).mp hC)

/-- The actual scaled Gram kernel vanishes above its pair-dependent geometric-mean cutoff. -/
lemma kernel_zero_above_pair (n m : ℕ) (hn : 0<n) (hm : 0<m) (φ ψ : ℝ→ℂ) {l u w C : ℝ}
    (hl : 0<l) (hφ : Function.support φ⊆Icc l u) (hψ : Function.support ψ⊆Icc l w)
    (hC : 0<C) (hlarge : Real.sqrt ((n:ℝ)*m)/l<C) (y v : ℝ) :
    PoincareGram.gramKernel (n:ℤ) (m:ℤ) (PoincareBesselScaling.seed n φ)
      (PoincareBesselScaling.seed m ψ) C y v=0 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  apply PoincareGram.gramKernel_zero_large (n:ℤ) (m:ℤ) _ _ (div_pos hl hnR)
    (div_pos hl hmR) (PoincareBesselScaling.support n hn φ hφ)
    (PoincareGram.zero_below_support (PoincareBesselScaling.support m hm ψ hψ)) hC.ne'
  · by_contra h
    exact (not_le_of_gt hlarge) (PositiveGramCutoff.pair hC.le hl hnR hmR (le_of_not_gt h))

end DirichletWeylBound.CommonBesselGeometry
