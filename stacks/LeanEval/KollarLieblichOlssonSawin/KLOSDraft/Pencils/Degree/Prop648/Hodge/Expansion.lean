module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Expand3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Poly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Twist

set_option maxSynthPendingDepth 3

/-!
# Hodge leaf: `exists_expansion`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.P648.Hodge

attribute [local instance] Inv.isInvertible

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsProper f]

theorem exists_expansion_proof (d : ℕ) (hd1 : 1 ≤ d) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (H M : Inv X) (hH : Scheme.Modules.IsAmple X H.1) :
    ∃ (A : ℕ → Inv X) (P : Polynomial ℤ),
      (∃ m₀ : ℕ, ∀ m ≥ m₀, Scheme.Modules.IsAmple X (A m).1) ∧
      P.coeff d = inum f (d + 1) hdX.le (fam H M (d + 1) d) ∧
      P.coeff (d - 1) = d * inum f (d + 1) hdX.le (fam H M (d + 1) (d - 1)) ∧
      ∀ m : ℕ, inum f (d + 1) hdX.le (fam (A m) M (d + 1) d) = P.eval (m : ℤ) := by
  obtain ⟨n, hn⟩ := exists_threshold_tpow M H hH
  have hrec : ∀ m a h, a + h + 1 ≤ d + 1 →
      E f (d + 1) hdX.le (Am M H m) H M (a + 1) h =
        m * E f (d + 1) hdX.le (Am M H m) H M a (h + 1) + E f (d + 1) hdX.le (Am M H m) H M a h :=
    fun m a h hah => E_rec (f := f) (d + 1) hdX.le (Am M H m) H M (Hpow H m) m ⟨Iso.refl _⟩ rfl a h hah
  have h0 : ∀ m h, E f (d + 1) hdX.le (Am M H m) H M 0 h = inum f (d + 1) hdX.le (fam H M (d + 1) h) := by
    intro m h
    unfold E fam
    congr 1
    funext t
    simp [lab]
    split_ifs <;> rfl
  obtain ⟨P, hP, -, hc, hd⟩ := poly_induction (d + 1) (fun m a h => E f (d + 1) hdX.le (Am M H m) H M a h)
    (fun h => inum f (d + 1) hdX.le (fam H M (d + 1) h)) hrec h0 d 0 (by omega)
  refine ⟨Am M H, P, ⟨n, fun m hm => hn m hm⟩, by simpa using hc, ?_, ?_⟩
  · have := hd (d - 1) (by omega)
    rw [this]; simp
  · intro m
    rw [← hP m]
    unfold E fam
    congr 1
    funext t
    simp [lab]
    split_ifs <;> rfl

end KLOS.P648.Hodge

end
