module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertN

set_option maxSynthPendingDepth 3

/-!
# Hilbert irreducibility in several variables

For a Hilbertian field `k` of characteristic `0`, an irreducible `f ∈ k[T₁,…,T_N][X]` of positive
degree in `X` and a nonzero `G ∈ k[T₁,…,T_N]`, there is `a ∈ kᴺ` with `G(a) ≠ 0` and `f(a, X)`
irreducible in `k[X]`.  This is the case `m = 1` of `IsHilbertSetN.exists_eval_ne_zero`, after
passing from `k[T][X]` to `k(T)[X]` by Gauss' lemma.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS

theorem hilbert_mv {k : Type*} [Field k] [CharZero k] (hk : IsHilbertian k) (N : ℕ)
    (f : (MvPolynomial (Fin N) k)[X]) (hf : Irreducible f) (hdeg : 0 < f.natDegree)
    (G : MvPolynomial (Fin N) k) (hG : G ≠ 0) :
    ∃ a : Fin N → k, MvPolynomial.eval a G ≠ 0 ∧
      Irreducible (f.map (MvPolynomial.eval a)) := by
  haveI : CharZero (FractionRing (MvPolynomial (Fin N) k)) :=
    (RingHom.charZero_iff (ϕ := (algebraMap (MvPolynomial (Fin N) k)
      (FractionRing (MvPolynomial (Fin N) k))).comp (algebraMap k (MvPolynomial (Fin N) k)))
      (by
        have h1 := IsFractionRing.injective (MvPolynomial (Fin N) k) (FractionRing (MvPolynomial (Fin N) k))
        exact h1.comp (algebraMap k (MvPolynomial (Fin N) k)).injective)).1
      inferInstance
  have hirr : Irreducible (f.map (algebraMap (MvPolynomial (Fin N) k)
      (FractionRing (MvPolynomial (Fin N) k)))) :=
    ((_root_.Irreducible.isPrimitive hf hdeg.ne').irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (MvPolynomial (Fin N) k))).1 hf
  have hH : Descent.IsHilbertSetN N
      {a : Fin N → k | Irreducible (f.map (MvPolynomial.eval a))} := by
    refine ⟨1, fun _ => f, 1, one_ne_zero, fun _ => ⟨hirr, hdeg, hirr.separable⟩, ?_⟩
    rintro a ⟨-, ha⟩
    exact ha 0
  obtain ⟨a, ha, ha0⟩ := hH.exists_eval_ne_zero hk hG
  exact ⟨a, ha0, ha⟩

end KLOS

end
