module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceEval
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueAlg2

set_option maxSynthPendingDepth 3

/-!
# Glue, abstract form of `hfg` (node G6; see `blueprint/B-LNT-glue.md`)

For an abelian scheme `J` over a smooth domain `A` over an algebraically closed field `k` of
characteristic `0`, a maximal constant pair `(B, τ)`, and a homomorphism `ψ` from the sections into a
finitely generated group with `ψ y = 1 ⇒ y^n ∈ τB(k)`, plus finiteness of the `n`-torsion sections,
`𝒥(A) = τB(k) · ⟨G⟩` for a finite `G` (the shape of `hfg` in `traceData_of_maxConstantPair`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory TensorProduct KLOS.Neron.Spec

universe u

namespace KLOS.Descent.Glue

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

theorem constPtsMap_mul {X : Over (Spec (CommRingCat.of k))} [GrpObj X] {A₁ A₂ : Type u}
    [CommRing A₁] [Algebra k A₁] [CommRing A₂] [Algebra k A₂] (f : A₁ →ₐ[k] A₂)
    (a b : constPts X A₁) : constPtsMap f (a * b) = constPtsMap f a * constPtsMap f b := by
  unfold constPtsMap
  simp [Hom.mul_def, ← Category.assoc, comp_lift]

/-- `a ↦ τ(a)` as a group homomorphism `B(Ω) → 𝒥(Ω ⊗ A)`. -/
def traceHom {Ω : Type u} [Field Ω] [Algebra k Ω] (B : Over (Spec (CommRingCat.of k))) [GrpObj B]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (τ : (baseChangeFun k A).obj B ⟶ J) [IsMonHom τ] :
    constPts B Ω →* PtsAt J (baseChangeHom (k := k) (A := A) Ω) :=
  MonoidHom.mk' (traceAt B J τ) fun a b => by
    unfold traceAt
    rw [constPtsMap_mul, evalAt_mul_pt]

/-- **`hfg` from the Shioda–Tate data (abstract form).**

If `ψ : J(A) → Q` maps to a finitely generated group with `ker ψ ⊆ {y | yⁿ ∈ τB(k)}` and `J(A)` has finite `n`-torsion, then `J(A) = τB(k) · ⟨G⟩` with `G` finite (the Shioda–Tate step in the proof of the Lang–Néron theorem; Lang, *Fundamentals of Diophantine Geometry*, Ch. 6, Thm 2; Conrad, *Chow's `K/k`-image and `K/k`-trace, and the Lang–Néron theorem*, Enseign. Math. 52 (2006)). -/
theorem hfg_of_shiodaTate [IsAlgClosed k] [CharZero k] [IsDomain A] [Algebra.Smooth k A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J) (hτ : IsMaxConstantPair' J B τ)
    {Q : Type*} [CommGroup Q] [Group.FG Q] (ψ : Sections J →* Q) (n : ℕ) (hn : 0 < n)
    (hker : ∀ y : Sections J, ψ y = 1 →
      ∃ a : constPts B k, PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k) y ^ n =
        traceAt B J τ a)
    (htors : {g : Sections J | PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k) g ^ n = 1}.Finite) :
    ∃ G : Finset (Sections J), ∀ s : Sections J, ∃ a : constPts B k, ∃ g ∈ Subgroup.closure (G : Set _),
      PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k) s =
        traceAt B J τ a * PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k) g := by
  haveI := hτ.isConstantPair.isMonHom
  haveI := hτ.isConstantPair.abelianVariety
  exact exists_finset_of_descent (PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k))
    (traceHom (Ω := k) B J τ) ψ n hn
    (fun a => constPts_divisible B k a n hn)
    (fun q hq => by
      obtain ⟨g, hg⟩ := torsion_sections_descend k J q n hn hq
      exact ⟨g, hg.symm⟩)
    hker htors

end KLOS.Descent.Glue

end
