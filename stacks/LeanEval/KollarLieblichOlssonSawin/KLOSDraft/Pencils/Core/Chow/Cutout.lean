module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calculus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Assembly

set_option maxSynthPendingDepth 3

/-!
# N1: uniform cut-out and parametrisation (replacement of the Chow variety)

See `blueprint/B-chow.md` §N1 (sub-nodes N1.1–N1.6).  This node uses only the degree bound,
*not* the hypothesis on pairwise intersections.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- **N1.** Infinitely many prime divisors of `L`-degree `≤ N` admit a bounded family of
geometric components: there are `e ≥ 1` (depending only on `X, L, N`), `r`, and a pivot set such
that for the infinite set `J` of `y ∈ S` with these invariants, the reduced-row-echelon `r × M`
matrices describing `I_{Γ_y}(e) = {s ∈ H⁰(X_k̄, L^e) | s|Γ_y = 0}` (`Γ_y` a geometric component of
`D_y ⊗ k̄`, `M = h⁰(L^e)`) give the family `Family f d J`.  Proof: uniform cut-out (cone
construction, `k̄` infinite), Galois descent of the closed point `z_y ∈ 𝔸^m`, dimension of
`I_Γ(e)` constant on Galois orbits, pigeonhole on `(r, pivots)`, and `residueField_iso` from
`κ(Γ_y) = κ(D_y)` (the field of definition of `Γ_y` is the constant field of `D_y`). -/
theorem exists_family (hX : NPVar X k f) [IsProper f] (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L)
    {S : Set (CodimOne X)} (hS : S.Infinite) (N : ℤ)
    (hdeg : ∀ y ∈ S, degree k f d L y ≤ N) :
    ∃ J : Set (CodimOne X), J ⊆ S ∧ J.Infinite ∧ Nonempty (Family f d J) := by
  classical
  open N1 in
  obtain ⟨sc, hcut, hibc⟩ := exists_calculus hX d hdX L hL S N hdeg
  -- a geometric component `Γ y` of `D_y ⊗ k̄` and its chart `(π y, a y)` for every `y`
  have hΓex : ∀ y : CodimOne X, ∃ Γ : Set (N1.XA f (AlgebraicClosure k)),
      N1.IsComp (N1.divA f (AlgebraicClosure k) y.1) Γ :=
    fun y => N1.exists_comp hX d hdX _ y
  choose Γ hΓ using hΓex
  have hchart : ∀ y : CodimOne X, ∃ (π : Finset (Fin sc.M))
      (a : N1.Fr π → AlgebraicClosure k), sc.ideal _ (Γ y) =
        Submodule.span (AlgebraicClosure k) (Set.range (N1.row π a)) :=
    fun y => N1.exists_chart _
  choose π a ha using hchart
  -- pigeonhole on the pivot set
  have hfin : Finite (Finset (Fin sc.M)) := inferInstance
  obtain ⟨π0, hπ0⟩ : ∃ π0 : Finset (Fin sc.M), {y ∈ S | π y = π0}.Infinite := by
    by_contra hcon
    push Not at hcon
    apply hS
    have : S ⊆ ⋃ π0 : Finset (Fin sc.M), {y ∈ S | π y = π0} := fun y hy =>
      Set.mem_iUnion.2 ⟨π y, hy, rfl⟩
    exact (Set.finite_iUnion fun π0 => hcon π0).subset this
  set J : Set (CodimOne X) := {y ∈ S | π y = π0} with hJdef
  have hJS : J ⊆ S := fun y hy => hy.1
  have hchart' : ∀ y ∈ J, ∃ a' : N1.Fr π0 → AlgebraicClosure k, sc.ideal _ (Γ y) =
      Submodule.span (AlgebraicClosure k) (Set.range (N1.row π0 a')) := by
    intro y hy
    obtain ⟨-, hπy⟩ := hy
    rw [← hπy]
    exact ⟨a y, ha y⟩
  choose! a' ha' using hchart'
  refine ⟨J, hJS, hπ0, ?_⟩
  exact N1.SectionCalculus.nonempty_family sc hX d hdX J hπ0 (hcut.mono hJS) (hibc.mono hJS) π0
    (fun y => MvPolynomial.aeval (a' y)) Γ (fun y hy => hΓ y)
    (fun y hy => by simpa using ha' y hy)


end KLOS.Chow

end
