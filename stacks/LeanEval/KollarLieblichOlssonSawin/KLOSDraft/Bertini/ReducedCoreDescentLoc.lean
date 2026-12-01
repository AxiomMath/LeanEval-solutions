module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedCoreQ

set_option maxSynthPendingDepth 3

/-!
# The generic hyperplane ring over a rational function field

Let `L = F(z)` be a field generated (as a field) by `F`-algebraically independent elements
`z : ι → L`, and `q` a power of the exponential characteristic of `F`.  Then
`(L ⊗_F R)/(∑ zᵢ^q ⊗ gᵢ)` is the localization of
`Q_q = R[Z]/(∑ Zᵢ^q gᵢ)` at the nonzero polynomials of `F[Z]`, so it is reduced by
`KLOS.nilpotent_quotient_annihilated_by_poly`.  We do not construct the localization isomorphism;
we only use the map `ψ : R[Z] → L ⊗_F R`, `Zᵢ ↦ zᵢ ⊗ 1`, which is injective (flatness of `R` over
`F`) and onto up to the units `b(z) ⊗ 1`, `b ≠ 0`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS

open scoped TensorProduct
open MvPolynomial

section

variable {F R L : Type*} [Field F] [CommRing R] [Algebra F R] [Field L] [Algebra F L]
  {ι : Type*} (z : ι → L)

/-- `R[Z] → L ⊗_F R`, `Zᵢ ↦ zᵢ ⊗ 1`. -/
def hyperplanePsi : MvPolynomial ι R →+* L ⊗[F] R :=
  eval₂Hom (Algebra.TensorProduct.includeRight (R := F) (A := L)).toRingHom
    (fun i => z i ⊗ₜ[F] (1 : R))

theorem hyperplanePsi_C (r : R) : hyperplanePsi (F := F) z (C r) = 1 ⊗ₜ r := by
  simp [hyperplanePsi]

theorem hyperplanePsi_map (s : MvPolynomial ι F) :
    hyperplanePsi (F := F) (R := R) z (map (algebraMap F R) s) = aeval z s ⊗ₜ 1 := by
  induction s using MvPolynomial.induction_on with
  | C a => simp [hyperplanePsi, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add p q hp hq => simp only [map_add, hp, hq, TensorProduct.add_tmul]
  | mul_X p i hp =>
    simp only [map_mul, map_X, hp]
    simp [hyperplanePsi]

theorem hyperplanePsi_algebraTensorAlgEquiv (u : R ⊗[F] MvPolynomial ι F) :
    hyperplanePsi (F := F) z (algebraTensorAlgEquiv F R u) =
      Algebra.TensorProduct.comm F R L
        (Algebra.TensorProduct.map (AlgHom.id F R) (aeval z) u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul r p =>
    rw [algebraTensorAlgEquiv_tmul, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
      hyperplanePsi_C, hyperplanePsi_map]
    simp
  | add a b ha hb => simp only [map_add, ha, hb]

theorem hyperplanePsi_injective (hz : AlgebraicIndependent F z) :
    Function.Injective (hyperplanePsi (F := F) (R := R) z) := by
  have hmap : Function.Injective (Algebra.TensorProduct.map (AlgHom.id F R) (aeval z)) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := R) (aeval z).toLinearMap hz
  intro c c' h
  obtain ⟨u, rfl⟩ := (algebraTensorAlgEquiv F R (σ := ι)).surjective c
  obtain ⟨u', rfl⟩ := (algebraTensorAlgEquiv F R (σ := ι)).surjective c'
  rw [hyperplanePsi_algebraTensorAlgEquiv, hyperplanePsi_algebraTensorAlgEquiv] at h
  rw [hmap ((Algebra.TensorProduct.comm F R L).injective h)]

theorem hyperplanePsi_exists_den
    (hgen : ∀ w : L, ∃ a b : MvPolynomial ι F, b ≠ 0 ∧ w * aeval z b = aeval z a)
    (y : L ⊗[F] R) :
    ∃ b : MvPolynomial ι F, b ≠ 0 ∧ ∃ c : MvPolynomial ι R,
      (aeval z b ⊗ₜ[F] (1 : R)) * y = hyperplanePsi z c := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | tmul w r =>
    obtain ⟨a, b, hb, h⟩ := hgen w
    refine ⟨b, hb, map (algebraMap F R) a * C r, ?_⟩
    rw [map_mul, hyperplanePsi_map, hyperplanePsi_C, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_comm, h]
    simp
  | add y y' hy hy' =>
    obtain ⟨b, hb, c, hc⟩ := hy
    obtain ⟨b', hb', c', hc'⟩ := hy'
    refine ⟨b * b', mul_ne_zero hb hb', map (algebraMap F R) b' * c + map (algebraMap F R) b * c',
      ?_⟩
    simp only [map_add, map_mul, hyperplanePsi_map, ← hc, ← hc']
    rw [← mul_one (1 : R), ← Algebra.TensorProduct.tmul_mul_tmul]
    ring_nf

end

theorem isReduced_hyperplane_of_generated
    {F : Type u} [Field F] [IsAlgClosed F] {R : Type u} [CommRing R] [Algebra F R]
    [Algebra.FiniteType F R] [IsReduced R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : ι → R) (j : ι) (hj : IsUnit (g j)) (hu : ChartUnramified F g j hj)
    (q : ℕ) (hq : ∃ e : ℕ, q = (ringExpChar F) ^ e)
    {L : Type*} [Field L] [Algebra F L] (z : ι → L) (hz : AlgebraicIndependent F z)
    (hgen : ∀ w : L, ∃ a b : MvPolynomial ι F, b ≠ 0 ∧ w * aeval z b = aeval z a) :
    IsReduced ((L ⊗[F] R) ⧸ Ideal.span {∑ i, (z i ^ q) ⊗ₜ[F] g i}) := by
  set ψ := hyperplanePsi (F := F) (R := R) z
  set T : MvPolynomial ι R := ∑ i, X i ^ q * C (g i)
  set t : L ⊗[F] R := ∑ i, (z i ^ q) ⊗ₜ[F] g i
  have hT : ψ T = t := by
    simp [ψ, T, t, hyperplanePsi, Algebra.TensorProduct.tmul_pow]
  have hunit : ∀ b : MvPolynomial ι F, b ≠ 0 → IsUnit (aeval z b ⊗ₜ[F] (1 : R)) := by
    intro b hb
    have h0 : aeval z b ≠ 0 := fun h => hb (hz.eq_zero_of_aeval_eq_zero b h)
    exact (h0.isUnit).map (Algebra.TensorProduct.includeLeft (R := F) (S := F) (B := R))
  rw [isReduced_iff]
  intro n ⟨m, hm⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective n
  obtain ⟨b, hb, c, hc⟩ := hyperplanePsi_exists_den z hgen y
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hm
  obtain ⟨w, hw⟩ := hm
  obtain ⟨b', hb', c', hc'⟩ := hyperplanePsi_exists_den z hgen w
  -- `b' c^m = b^m c' T` in `R[Z]`
  have key : map (algebraMap F R) b' * c ^ m = map (algebraMap F R) (b ^ m) * c' * T := by
    apply hyperplanePsi_injective z hz
    rw [map_mul, map_mul, map_mul, map_pow, ← hc, hyperplanePsi_map, hyperplanePsi_map, ← hc', hT,
      map_pow, mul_pow, ← hw]
    rw [Algebra.TensorProduct.tmul_pow, one_pow]
    ring
  set Q := MvPolynomial ι R ⧸ Ideal.span {T}
  have hnil : IsNilpotent (Ideal.Quotient.mk (Ideal.span {T}) (map (algebraMap F R) b' * c)) := by
    refine ⟨m + 1, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    refine ⟨map (algebraMap F R) (b' ^ m * b ^ m) * c * c', ?_⟩
    rw [mul_pow, pow_succ, pow_succ, map_mul, map_pow]
    linear_combination (-(map (algebraMap F R) b' ^ m * c)) * key
  obtain ⟨s, hs, hs'⟩ := nilpotent_quotient_annihilated_by_poly g j hj hu q hq _ hnil
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hs'
  obtain ⟨a, ha⟩ := hs'
  have h2 := congrArg ψ ha
  rw [map_mul, map_mul, map_mul, hT, ← hc, hyperplanePsi_map, hyperplanePsi_map] at h2
  have hu' : IsUnit (aeval z s ⊗ₜ[F] (1 : R) * (aeval z b' ⊗ₜ[F] (1 : R) *
      (aeval z b ⊗ₜ[F] (1 : R)))) :=
    (hunit s hs).mul ((hunit b' hb').mul (hunit b hb))
  have h3 : Ideal.Quotient.mk (Ideal.span {t}) (aeval z s ⊗ₜ[F] (1 : R) *
      (aeval z b' ⊗ₜ[F] (1 : R) * (aeval z b ⊗ₜ[F] (1 : R))) * y) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    exact ⟨ψ a, by rw [h2]; ring⟩
  rw [map_mul] at h3
  exact (hu'.map (Ideal.Quotient.mk (Ideal.span {t}))).mul_right_eq_zero.mp h3

end KLOS

end
