module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsm1
public import Mathlib.Algebra.Polynomial.Eval.Defs

set_option maxSynthPendingDepth 3

/-!
# The evaluation lemma from an evaluation functional on the graded ring (node `HT-3`)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Stacks.Ample

namespace KLOS.MordellWeil.Height.Asm

universe u v

variable {L : Type u} [Field L]

open KLOS.MordellWeil.Height.EmbedMult

theorem eval_smul_of_isHomogeneous {ι : Type*} (P : MvPolynomial ι L) {e : ℕ}
    (hP : P.IsHomogeneous e) (t : L) (x : ι → L) :
    MvPolynomial.eval (fun i => t * x i) P = t ^ e * MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h := hP (MvPolynomial.mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h' : ∑ i ∈ d.support, d i = e := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  rw [h']
  ring

/-- The data of an evaluation functional on the graded ring of sections at a rational point:
a multiplicative family of additive maps `Γ(ℒ^n) → L`, constant on `L`, and comparing with
`coordAt` up to nonzero constants. -/
structure EvalData {X : Scheme.{u}} (f : X ⟶ Spec (.of L)) (ℒ : X.Modules)
    [IsInvertibleModule X ℒ] (z : SpecL L ⟶ X) where
  ev : ∀ n : ℕ, Sec ℒ n → L
  ev_add : ∀ n u u', ev n (u + u') = ev n u + ev n u'
  ev_mul : ∀ a b (u : Sec ℒ a) (w : Sec ℒ b), ev (a + b) (smul ℒ u w) = ev a u * ev b w
  ev_one : ev 0 (one0 ℒ) = 1
  ev_alpha : ∀ r : L, ev 0 (sc0 ℒ (Stacks.Bertini.baseRingHom L f r)) = r
  coord : ∀ (n : ℕ) (φ : (Scheme.Modules.pullback z).obj (tensorPowModule X ℒ (n : ℤ)) ≅
      unitModule (SpecL L)), ∃ κ : L, κ ≠ 0 ∧ ∀ s : Γ(tensorPowModule X ℒ (n : ℤ), ⊤),
        coordAt z _ φ s = κ * ev n (Phi ℒ n s)

theorem exists_eval_coord_of_evalData {X : Scheme.{u}} (f : X ⟶ Spec (.of L)) (ℒ : X.Modules)
    [IsInvertibleModule X ℒ] (z : SpecL L ⟶ X) (D : EvalData f ℒ z) (a e : ℕ)
    (φ₁ : (Scheme.Modules.pullback z).obj (tensorPowModule X ℒ (a : ℤ)) ≅ unitModule (SpecL L))
    (φ₂ : (Scheme.Modules.pullback z).obj (tensorPowModule X ℒ ((e * a : ℕ) : ℤ)) ≅
      unitModule (SpecL L)) :
    ∃ c : L, c ≠ 0 ∧ ∀ {ι : Type v} (σ : ι → Γ(tensorPowModule X ℒ (a : ℤ), ⊤))
      (P : MvPolynomial ι L), P.IsHomogeneous e →
      ∀ F : Γ(tensorPowModule X ℒ ((e * a : ℕ) : ℤ), ⊤),
        DirectSum.of (fun n : ℕ => Sec ℒ n) (e * a) (Phi ℒ (e * a) F) =
          MvPolynomial.eval₂ (alphaHom ℒ (Stacks.Bertini.baseRingHom L f))
            (fun i => DirectSum.of (fun n : ℕ => Sec ℒ n) a (Phi ℒ a (σ i))) P →
        c * coordAt z _ φ₂ F = MvPolynomial.eval (fun i => coordAt z _ φ₁ (σ i)) P := by
  obtain ⟨κ₁, hκ₁, h₁⟩ := D.coord a φ₁
  obtain ⟨κ₂, hκ₂, h₂⟩ := D.coord (e * a) φ₂
  refine ⟨κ₁ ^ e / κ₂, div_ne_zero (pow_ne_zero _ hκ₁) hκ₂, ?_⟩
  intro ι σ P hP F h
  let Ev : GR ℒ →+* L := DirectSum.toSemiring (fun n => AddMonoidHom.mk' (D.ev n) (D.ev_add n))
    D.ev_one (fun {i j} ai aj => D.ev_mul i j ai aj)
  have hEv : ∀ n u, Ev (DirectSum.of (fun n : ℕ => Sec ℒ n) n u) = D.ev n u := fun n u =>
    DirectSum.toSemiring_of (fun n => AddMonoidHom.mk' (D.ev n) (D.ev_add n)) _ _ n u
  have h3 := congrArg Ev h
  rw [hEv, MvPolynomial.hom_eval₂] at h3
  have hα : Ev.comp (alphaHom ℒ (Stacks.Bertini.baseRingHom L f)) = RingHom.id L := by
    ext r
    exact (hEv 0 _).trans (D.ev_alpha r)
  rw [hα] at h3
  have h4 : MvPolynomial.eval (fun i => D.ev a (Phi ℒ a (σ i))) P = D.ev (e * a) (Phi ℒ (e * a) F) := by
    rw [h3]
    simp only [Function.comp_def, hEv]
    rfl
  rw [h₂, show (fun i => coordAt z _ φ₁ (σ i)) = fun i => κ₁ * D.ev a (Phi ℒ a (σ i)) from
    funext fun i => h₁ (σ i), eval_smul_of_isHomogeneous P hP, h4]
  field_simp

end KLOS.MordellWeil.Height.Asm

end
