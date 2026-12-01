module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Local

set_option maxSynthPendingDepth 3

/-!
# The local (chart) statement of Bertini smoothness for complete intersections
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.Bertini.SmoothCI

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- Coordinates of a tuple of members of the linear systems, w.r.t. the bases `finBasis`. -/
def coordsSigma {r : ℕ} {L : Fin r → X.Modules} (V : ∀ i, LinSys f (L i))
    [∀ i, FiniteDimensional k (V i)] (s : ∀ i, V i) :
    (Σ i : Fin r, Fin (Module.finrank k (V i))) → k :=
  fun p => (Module.finBasis k (V p.1)).repr (s p.1) p.2

theorem exists_poly_local {r : ℕ} (L : Fin r → X.Modules) [∀ i, IsInvertibleModule X (L i)]
    (V : ∀ i, LinSys f (L i)) [∀ i, FiniteDimensional k (V i)] (hV : ∀ i, IsBaseFree (V i))
    (Z : X.IdealSheafData) (hZ : Smooth (Z.subschemeι ≫ f)) (W : X.affineOpens)
    (e : ∀ i, Γ(L i, W.1) ≃ₗ[Γ(X, W.1)] Γ(X, W.1)) :
    ∃ F : MvPolynomial (Σ i : Fin r, Fin (Module.finrank k (V i))) k, F ≠ 0 ∧
      ∀ s : (∀ i, V i), MvPolynomial.eval (coordsSigma f V s) F ≠ 0 →
        RingHom.Smooth (chartMap f (cut Z L (fun i => sec (s i))) W) := by
  classical
  letI : Algebra k Γ(X, W.1) := (algW f W).toAlgebra
  let J := Z.ideal W
  haveI : Algebra.Smooth k (Γ(X, W.1) ⧸ J) :=
    (smooth_chartMap_iff f Z W).1 (smooth_chartMap_of_smooth f Z hZ W)
  let π : (Σ i : Fin r, Fin (Module.finrank k (V i))) → Fin r := Sigma.fst
  let b : (Σ i : Fin r, Fin (Module.finrank k (V i))) → Γ(X, W.1) ⧸ J := fun p =>
    Ideal.Quotient.mk J (chartFun (e p.1) (sec (Module.finBasis k (V p.1) p.2)))
  have hb : ∀ q : PrimeSpectrum (Γ(X, W.1) ⧸ J), ∀ i : Fin r, ∃ m, π m = i ∧ b m ∉ q.asIdeal := by
    intro q i
    obtain ⟨t, ht, hnot⟩ := exists_chartFun_notMem f (V i) (hV i) W (e i)
      (PrimeSpectrum.comap (Ideal.Quotient.mk J) q)
    by_contra hcon
    push Not at hcon
    apply hnot
    have h1 := chartFun_expand f (e i) (V i) ⟨t, ht⟩
    change chartFun (e i) t ∈ Ideal.comap (Ideal.Quotient.mk J) q.asIdeal
    rw [Ideal.mem_comap]
    have h2 : (Ideal.Quotient.mk J) (chartFun (e i) t) =
        ∑ m, algebraMap k (Γ(X, W.1) ⧸ J) ((Module.finBasis k (V i)).repr ⟨t, ht⟩ m) *
          b ⟨i, m⟩ := by
      have := congrArg (Ideal.Quotient.mk J) h1
      simp only [map_sum, map_mul] at this
      exact this
    rw [h2]
    exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (hcon ⟨i, m⟩ rfl)
  obtain ⟨F, hF0, hF⟩ := exists_ne_zero_smooth_cut (k := k) (Γ(X, W.1) ⧸ J) π b hb
  refine ⟨F, hF0, fun s hs => ?_⟩
  have h1 := hF (coordsSigma f V s) hs
  rw [smooth_chartMap_iff, cut_ideal L (fun i => sec (s i)) Z W e]
  apply smooth_quot_sup
  have hid : (Ideal.span (Set.range fun i => chartFun (e i) (sec (s i)))).map
      (Ideal.Quotient.mkₐ k J) = cutIdeal (Γ(X, W.1) ⧸ J) π b (coordsSigma f V s) := by
    rw [Ideal.map_span, ← Set.range_comp]
    unfold cutIdeal
    congr 1
    refine congrArg Set.range (funext fun i => ?_)
    simp only [Function.comp_apply]
    rw [chartFun_expand f (e i) (V i) (s i), sum_filter_sigma i
      (fun p => algebraMap k (Γ(X, W.1) ⧸ J) (coordsSigma f V s p) * b p)]
    simp only [map_sum, map_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rfl
  rw [hid]
  exact h1

end KLOS.Bertini.SmoothCI

end
