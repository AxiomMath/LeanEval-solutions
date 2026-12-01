module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs

set_option maxSynthPendingDepth 3

/-!
# `IsGeneral` can be tested in any basis
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Bertini

open MvPolynomial

theorem eval_aeval_aux {k : Type u} [Field k] {ι κ : Type*} (c : κ → k)
    (g : ι → MvPolynomial κ k) (F : MvPolynomial ι k) :
    MvPolynomial.eval c (aeval g F) = MvPolynomial.eval (fun i => MvPolynomial.eval c (g i)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, eval_X, hp]

theorem isGeneral_of_basis {k : Type u} [Field k] [Infinite k] {W : Type*} [AddCommGroup W]
    [Module k W] [FiniteDimensional k W] {ι : Type*} [Fintype ι] (b : Module.Basis ι k W)
    (P : W → Prop) (F : MvPolynomial ι k) (hF : F ≠ 0)
    (h : ∀ w, MvPolynomial.eval (fun i => b.repr w i) F ≠ 0 → P w) : IsGeneral (k := k) P := by
  classical
  let b2 := Module.finBasis k W
  let G : MvPolynomial (Fin (Module.finrank k W)) k :=
    aeval (fun i : ι => ∑ j, C (b.repr (b2 j) i) * X j) F
  have hG : ∀ w : W, MvPolynomial.eval (coords w) G = MvPolynomial.eval (fun i => b.repr w i) F := by
    intro w
    rw [eval_aeval_aux]
    have hfun : (fun i : ι => MvPolynomial.eval (coords w)
        (∑ j, C (b.repr (b2 j) i) * MvPolynomial.X j)) = fun i => b.repr w i := by
      funext i
      have : b.repr w i = ∑ j, coords w j * b.repr (b2 j) i := by
        calc b.repr w i = b.repr (∑ j, b2.repr w j • b2 j) i := by rw [b2.sum_repr]
          _ = _ := by
            simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
              Finsupp.smul_apply, smul_eq_mul, coords]
            rfl
      simpa [mul_comm] using this.symm
    rw [hfun]
  refine ⟨G, ?_, fun w hw => h w (by rw [← hG]; exact hw)⟩
  intro hG0
  have : ∃ c : ι → k, MvPolynomial.eval c F ≠ 0 := by
    by_contra hcon
    exact hF (MvPolynomial.funext fun c => by simpa using not_not.mp (not_exists.mp hcon c))
  obtain ⟨c, hc⟩ := this
  let w : W := ∑ i, c i • b i
  have hw : (fun i => b.repr w i) = c := by
    exact Module.Basis.repr_sum_self b c
  have := hG w
  rw [hG0, hw] at this
  simp at this
  exact hc this.symm

end KLOS.Bertini

end
