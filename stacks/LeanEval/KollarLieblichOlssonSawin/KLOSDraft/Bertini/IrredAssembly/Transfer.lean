module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Poly

set_option maxSynthPendingDepth 3

/-!
# Transfer of a generic condition along a semilinear surjection (helper for 10.1.15)

If `c : V → W` is additive, semilinear over `k → K` and has `K`-spanning image, then a nonzero
polynomial `FW` on `W` (in coordinates) yields a nonzero polynomial `F` on `V` with
`F(v) ≠ 0 → FW(c v) ≠ 0`.
-/

@[expose] public section

namespace KLOS.Bertini

open MvPolynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Infinite K]
  {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem exists_poly_of_semilinear_span (c : V → W) (hadd : ∀ v w, c (v + w) = c v + c w)
    (hsmul : ∀ (a : k) v, c (a • v) = algebraMap k K a • c v)
    (hspan : Submodule.span K (Set.range c) = ⊤)
    (FW : MvPolynomial (Fin (Module.finrank K W)) K) (hFW : FW ≠ 0) :
    ∃ F : MvPolynomial (Fin (Module.finrank k V)) k, F ≠ 0 ∧
      ∀ v : V, MvPolynomial.eval (coords (k := k) v) F ≠ 0 →
        MvPolynomial.eval (coords (k := K) (c v)) FW ≠ 0 := by
  classical
  set bV := Module.finBasis k V with hbV
  set bW := Module.finBasis K W with hbW
  have hc0 : c 0 = 0 := by
    have := hadd 0 0
    simpa using this
  have hcsum : ∀ v : V, c v = ∑ i, algebraMap k K (coords (k := k) v i) • c (bV i) := by
    intro v
    have hv : v = ∑ i, coords (k := k) v i • bV i := by
      conv_lhs => rw [← bV.sum_repr v]
      rfl
    conv_lhs => rw [hv]
    generalize (Finset.univ : Finset (Fin (Module.finrank k V))) = S
    induction S using Finset.induction_on with
    | empty => simpa using hc0
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, hsmul, ih]
  -- the matrix
  let M : Fin (Module.finrank K W) → Fin (Module.finrank k V) → K :=
    fun j i => coords (k := K) (c (bV i)) j
  have hcoord : ∀ v : V, ∀ j, coords (k := K) (c v) j =
      ∑ i, algebraMap k K (coords (k := k) v i) * M j i := by
    intro v j
    conv_lhs => rw [hcsum v]
    simp only [coords, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, M]
  -- surjectivity of the matrix
  have hsurj : ∀ y : Fin (Module.finrank K W) → K, ∃ x : Fin (Module.finrank k V) → K,
      ∀ j, ∑ i, M j i * x i = y j := by
    intro y
    set w : W := ∑ j, y j • bW j with hw
    have hwmem : w ∈ Submodule.span K (Set.range fun i => c (bV i)) := by
      have h1 : Submodule.span K (Set.range c) ≤ Submodule.span K (Set.range fun i => c (bV i)) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨v, rfl⟩
        rw [hcsum v]
        refine Submodule.sum_mem _ fun i _ => ?_
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      exact h1 (by rw [hspan]; trivial)
    obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hwmem
    refine ⟨x, fun j => ?_⟩
    have h := congrArg (fun z => coords (k := K) z j) hx
    have h1 : coords (k := K) w j = y j := by
      show (bW.repr w) j = y j
      rw [hw, bW.repr_sum_self]
    have h2 : coords (k := K) (∑ i, x i • c (bV i)) j = ∑ i, M j i * x i := by
      simp only [coords, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, M]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h2, h1] at h
    exact h
  -- the polynomial
  let ℓ : Fin (Module.finrank K W) → MvPolynomial (Fin (Module.finrank k V)) K :=
    fun j => ∑ i, MvPolynomial.C (M j i) * MvPolynomial.X i
  let P : MvPolynomial (Fin (Module.finrank k V)) K := MvPolynomial.bind₁ ℓ FW
  have hevalP : ∀ x : Fin (Module.finrank k V) → K,
      MvPolynomial.eval x P = MvPolynomial.eval (fun j => ∑ i, M j i * x i) FW := by
    intro x
    have := MvPolynomial.aeval_bind₁ (R := K) (S := K) x ℓ FW
    simpa [P, ℓ, MvPolynomial.coe_aeval_eq_eval] using this
  have hP : P ≠ 0 := by
    intro hP0
    obtain ⟨y, hy⟩ : ∃ y : Fin (Module.finrank K W) → K, MvPolynomial.eval y FW ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hFW (MvPolynomial.funext fun y => by simpa using hcon y)
    obtain ⟨x, hx⟩ := hsurj y
    have := hevalP x
    rw [hP0] at this
    have hx' : (fun j => ∑ i, M j i * x i) = y := funext hx
    rw [hx'] at this
    exact hy (by simpa using this.symm)
  obtain ⟨F, hF0, hF⟩ := exists_mvPolynomial_descent (k := k) P hP
  refine ⟨F, hF0, fun v hv => ?_⟩
  have h1 := hF (coords (k := k) v) hv
  rw [hevalP] at h1
  have : (fun j => ∑ i, M j i * algebraMap k K (coords (k := k) v i)) = coords (k := K) (c v) := by
    funext j
    rw [hcoord v j]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rwa [this] at h1

end KLOS.Bertini

end
