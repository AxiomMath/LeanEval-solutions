module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.SimProofs.Prescribed.Sections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaves
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.SectionDegree

set_option maxSynthPendingDepth 3

/-!
# Decomposition of `exists_ample_prime_with_prescribed_restriction` (book 8.5.17 (3) ⇒ (5))

The proof in `Recog.lean` is assembled (`KLOS.Lsim.exists_ample_prime_with_prescribed_restriction_aux`)
from three leaves:

* `exists_common_bundle` (Weil divisor classes ⟹ one ample line bundle `L` with sections of
  `L^{m₀ j}` vanishing exactly on `H₁` resp. `H₂`);
* `exists_vanishing_system` (Serre vanishing: `H⁰(L^m) → H⁰(Z₁) ⊕ H⁰(Z₂)` is onto for `m ≫ 0`, the
  linear system `V = k·t₀ + ker` is finite dimensional, mobile, of image dimension `≥ 2`);
* `zeroLocus_eq_zeroSetOf` (comparison of two definitions of the zero set of a section);

together with Bertini irreducibility (`KLOS.Bertini.bertini_irreducible`) and
`isDivSet_zeroSetOf`, `isAmpleDiv_of_ample_section`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

instance tpow_isInvertible (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (m : ℕ) :
    Stacks.Ample.IsInvertibleModule X (tpow X L m) :=
  Stacks.SheafOfModules.TensorPower.isInvertible_tensorPower _ _ _ _

/-- **Leaf A.** Two linearly similar ample `ℚ`-Cartier prime divisors are the zero sets of sections
of a common power `L^{m₀ j}` (all `j ≥ 1`) of one ample line bundle (`a H₁ ~ b H₂`, `Pic ↪ Cl` for
normal schemes, and `div(s_i) = e_i H_i`). -/
theorem exists_common_bundle (hX : NPVar X k f) (x₁ x₂ : CodimOne X)
    (h₁ : IsAmpleDiv (primeDiv x₁)) (h₂ : IsAmpleDiv (primeDiv x₂))
    (hsim : LinSimilar (primeDiv x₁) (primeDiv x₂)) :
    ∃ (L : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L),
      Scheme.Modules.IsAmple X L ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ j : ℕ, 1 ≤ j →
        ∃ u₁ u₂ : Γ(tpow X L (m₀ * j), ⊤),
          zeroSetOf (tpow X L (m₀ * j)) u₁ = closure {x₁.1} ∧
          zeroSetOf (tpow X L (m₀ * j)) u₂ = closure {x₂.1} := by
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : CompactSpace X := compactSpace_of_isProjectiveHom hX.proj
  letI := functionFieldAlgebra f
  have hκ := HP647.isConstantField_of_npVar hX
  obtain ⟨a, b, ha, hb, hab⟩ := exists_pos_linEquiv hκ x₁ x₂ hsim
  obtain ⟨m, E, hm, hE, hlin, -⟩ := BasisAmple.exists_basisAmple_aux (primeDiv x₁) h₁
  have hE' : IsBasisAmple X (a • E) := hE.smul ha
  have hloc := hE'.isLocPrincipal
  have hA1 : LinEquiv X (a • E) ((a * m) • primeDiv x₁) := by
    rw [mul_smul]; exact LinEquiv.nsmul a hlin
  have hA2 : LinEquiv X (a • E) ((m * b) • primeDiv x₂) := by
    refine hA1.trans ?_
    have := LinEquiv.nsmul m hab
    rwa [← mul_smul, ← mul_smul, mul_comm m a] at this
  refine ⟨OD (a • E), OD_isInvertibleModule hloc, od_isAmple hE', 1, le_rfl, fun j hj => ?_⟩
  obtain ⟨u₁, hu₁⟩ := exists_section_zeroSet hloc (1 * j) x₁ (c := (1 * j) * (a * m))
    (Nat.mul_pos (by omega) (Nat.mul_pos ha (by omega))) (by
      simpa only [mul_smul] using LinEquiv.nsmul (1 * j) hA1)
  obtain ⟨u₂, hu₂⟩ := exists_section_zeroSet hloc (1 * j) x₂ (c := (1 * j) * (m * b))
    (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hb)) (by
      simpa only [mul_smul] using LinEquiv.nsmul (1 * j) hA2)
  exact ⟨u₁, u₂, hu₁, hu₂⟩

/-- The two definitions of the zero set of a global section agree. -/
theorem zeroLocus_eq_zeroSetOf (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (s : Γ(M, ⊤)) :
    Bertini.zeroLocus M s = zeroSetOf M s := by
  ext x
  have := AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M s x
  simp only [Bertini.zeroLocus, zeroSetOf, Set.mem_compl_iff, this, not_not]
  rfl

/-- A nonzero section of an invertible module on an integral scheme does not vanish everywhere. -/
theorem zeroSetOf_ne_univ_of_ne_zero (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    zeroSetOf M s ≠ Set.univ := by
  have heval : (Scheme.Modules.sectionsTopEquiv M s).eval (op ⊤) = s := by
    have := Scheme.Modules.sectionsTopEquiv_val M s (op ⊤)
    simpa using this
  have h1 := AlgebraicGeometry.nonempty_nonvanishingLocus_of_eval_top_ne_zero M
    (Scheme.Modules.sectionsTopEquiv M s) (by rw [heval]; exact hs)
  rw [AlgebraicGeometry.nonvanishingLocus_eq_compl_supportSet_zeroScheme M _ (by rw [heval]; exact hs),
    heval] at h1
  obtain ⟨x, hx⟩ := h1
  intro huniv
  have := AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M s x
  have hx' : x ∈ Stacks.Ample.nonvanishingLocus M s := this.2 hx
  have : x ∈ zeroSetOf M s := huniv ▸ Set.mem_univ x
  exact this hx'
theorem isGeneral_linearForm_ne_zero {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (c : V →ₗ[k] k) (hc : c ≠ 0) :
    Bertini.IsGeneral (k := k) (V := V) (fun s => c s ≠ 0) := by
  classical
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, c s₀ ≠ 0 := by
    by_contra h
    exact hc (LinearMap.ext fun s => by simpa using not_exists.mp h s)
  have key : ∀ t : V, MvPolynomial.eval (Bertini.coords t)
      (∑ i, MvPolynomial.C (c (Module.finBasis k V i)) * MvPolynomial.X i) = c t := by
    intro t
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Bertini.coords]
    conv_rhs => rw [← (Module.finBasis k V).sum_repr t]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  refine ⟨∑ i, MvPolynomial.C (c (Module.finBasis k V i)) * MvPolynomial.X i, ?_, fun s hs => ?_⟩
  · intro h0
    have := key s₀
    rw [h0] at this
    exact hs₀ (by simpa using this.symm)
  · rwa [key] at hs

theorem exists_eq_closure_of_isDivSet_of_isIrreducible {D : Set X} (hD : IsDivSet X D)
    (hirr : IsIrreducible D) : ∃ x : CodimOne X, D = closure {x.1} := by
  classical
  obtain ⟨S, hS, rfl⟩ := hD
  obtain ⟨z, hz, hsub⟩ := isIrreducible_iff_sUnion_isClosed.1 hirr
    (hS.toFinset.image fun x => closure {x.1})
    (by
      intro z hz
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
      exact isClosed_closure)
    (by
      intro y hy
      obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 hy
      exact ⟨closure {x.1}, Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hS.mem_toFinset.2 hx, rfl⟩), hyx⟩)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
  exact ⟨x, Set.Subset.antisymm hsub (Set.subset_iUnion₂_of_subset x (hS.mem_toFinset.1 hx) le_rfl)⟩

end KLOS.Lsim

end
