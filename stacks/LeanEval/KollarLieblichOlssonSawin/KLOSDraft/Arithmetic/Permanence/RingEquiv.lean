module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianDef

set_option maxSynthPendingDepth 3

/-!
# Hilbertian fields are invariant under field isomorphisms
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS

theorem isHilbertian_of_ringEquiv {k k' : Type*} [Field k] [Field k'] (e : k ≃+* k')
    (h : IsHilbertian k) : IsHilbertian k' := by
  intro f' hirr hdeg hsep
  -- transport the polynomial
  let φ : (Polynomial k)[X] ≃+* (Polynomial k')[X] :=
    Polynomial.mapEquiv (Polynomial.mapEquiv e)
  set f : (Polynomial k)[X] := φ.symm f' with hf
  have hff : φ f = f' := φ.apply_symm_apply f'
  have hirr_f : Irreducible f := by
    have : Irreducible (φ f) := hff ▸ hirr
    exact (MulEquiv.irreducible_iff (φ : (Polynomial k)[X] ≃* (Polynomial k')[X])).mp this
  have hdeg_f : 0 < f.natDegree := by
    have : f.natDegree = f'.natDegree := by
      rw [← hff]
      change f.natDegree = (f.map (Polynomial.mapEquiv e : Polynomial k →+* Polynomial k')).natDegree
      exact (Polynomial.natDegree_map_eq_of_injective (Polynomial.mapEquiv e).injective f).symm
    omega
  -- the map on rational functions
  have hmap : (nonZeroDivisors (Polynomial k)) ≤
      (nonZeroDivisors (Polynomial k')).comap (Polynomial.mapRingHom (e : k →+* k')) := by
    intro p hp
    simp only [Submonoid.mem_comap]
    exact mem_nonZeroDivisors_of_ne_zero
      (by simpa using (nonZeroDivisors.ne_zero hp))
  let ψ : RatFunc k →+* RatFunc k' := RatFunc.mapRingHom (Polynomial.mapRingHom (e : k →+* k')) hmap
  have hψ : ∀ p : Polynomial k, ψ (algebraMap _ _ p) =
      algebraMap _ _ (Polynomial.mapRingHom (e : k →+* k') p) := by
    intro p
    show RatFunc.map _ hmap (algebraMap _ _ p) = _
    rw [RatFunc.map_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
    simp
  have hsep_f : (f.map (algebraMap (Polynomial k) (RatFunc k))).Separable := by
    rw [← Polynomial.separable_map ψ]
    have : (f.map (algebraMap (Polynomial k) (RatFunc k))).map ψ =
        f'.map (algebraMap (Polynomial k') (RatFunc k')) := by
      rw [← hff, Polynomial.map_map]
      ext n
      simp [Polynomial.coeff_map, φ, hψ, ψ, Polynomial.mapEquiv]
    rw [this]; exact hsep
  have hinf := h f hirr_f hdeg_f hsep_f
  refine (hinf.image e.injective.injOn).mono ?_
  rintro _ ⟨a, ha, rfl⟩
  simp only [Set.mem_setOf_eq] at ha ⊢
  have : f'.map (Polynomial.evalRingHom (e a)) =
      (f.map (Polynomial.evalRingHom a)).map (e : k →+* k') := by
    rw [← hff, Polynomial.map_map]
    ext n
    simp [Polynomial.coeff_map, φ, Polynomial.mapEquiv]
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply (e : k →+* k') a
  rw [this]
  exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv e).toMulEquiv).mpr ha

end KLOS

end
