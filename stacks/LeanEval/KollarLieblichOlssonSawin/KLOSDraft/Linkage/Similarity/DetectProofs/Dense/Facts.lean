module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Neron
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Ci
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.Poly

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Skeleton for `exists_dense_curves_detect` (book 8.5.12, dense form)

* `Dense.pencil_infinite` (**leaf A**, the geometric heart: 8.4.7 + 8.5.11 + G5/G6): for a general
  surface `S = ⋂ Z(s'_j)` (from `ci_generic_good`) there is a pencil `σ + u τ` of sections of `A^{m₁}`
  (`σ` fixed, `τ` general) such that the curves `Z(σ + uτ) ∩ S` are good for an infinite set of `u`.
* `Dense.zdense_of_pencil_infinite` (**leaf B**, algebra): leaf A gives `IsZDense` of the good set.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- The family of line bundles `A^{m₁}, A^{m'₀}, …` of the curve statement. -/
def curveFam (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    {c : ℕ} (m₁ : ℕ) (m' : Fin c → ℕ) : Fin (c + 1) → X.Modules :=
  fun i => tpow X A ((Fin.cons m₁ m' : Fin (c + 1) → ℕ) i)

instance curveFam_isInvertible (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] {c : ℕ} (m₁ : ℕ) (m' : Fin c → ℕ)
    (i : Fin (c + 1)) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (curveFam A m₁ m' i) :=
  inferInstanceAs (SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tpow X A _))

namespace Dense

/-- Glue a section of `A^{m₁}` and sections `s'_j` of `A^{m'_j}` into a tuple of sections of `curveFam`. -/
def consSec (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    {c : ℕ} (m₁ : ℕ) (m' : Fin c → ℕ) (s₀ : Γ(tpow X A m₁, ⊤))
    (s' : ∀ j, Γ(tpow X A (m' j), ⊤)) : ∀ i, Γ(curveFam A m₁ m' i, ⊤) :=
  Fin.cases s₀ s'

/-- The set of good tuples (the set of the statement of `exists_dense_curves_detect`). -/
def GoodSet (f : X ⟶ Spec (.of k)) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] [IsIntegral X] [IsLocallyNoetherian X]
    {c : ℕ} (m₁ : ℕ) (m' : Fin c → ℕ) (xs : Finset (CodimOne X)) :
    Set (∀ i, Γ(curveFam A m₁ m' i, ⊤)) :=
  {s | IsIrreducible (ciSet (curveFam A m₁ m') s) ∧
    topologicalKrullDim (ciSet (curveFam A m₁ m') s) = 1 ∧
    ∀ x ∈ xs, DetectsLinSim (ciSet (curveFam A m₁ m') s) x}

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- Coordinates of a tuple of sections of `curveFam` with respect to bases `b`. -/
def coordFn (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    {c : ℕ} (m₁ : ℕ) (m' : Fin c → ℕ) (n : Fin (c + 1) → ℕ)
    (b : ∀ i, letI := kModule f (curveFam A m₁ m' i); Module.Basis (Fin (n i)) k Γ(curveFam A m₁ m' i, ⊤))
    (s : ∀ i, Γ(curveFam A m₁ m' i, ⊤)) : (Σ i : Fin (c + 1), Fin (n i)) → k :=
  fun ij => letI := kModule f (curveFam A m₁ m' ij.1); (b ij.1).repr (s ij.1) ij.2

/-- **Leaf B (algebra).**  Leaf A's pencil data gives Zariski density of the good set: for a nonzero
polynomial `P` in the coordinates of the product, pick `s' ∈ T` with `P(·, s') ≢ 0` (density of `T`),
then `τ ∈ G` with `P(σ + ·τ, s') ≢ 0` as a polynomial in `u` (generic `τ`), then `u` in the infinite
set avoiding its finitely many roots. -/
theorem zdense_of_pencil (hX : NPVar X k f) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    {c : ℕ} (m₁ : ℕ) (m' : Fin c → ℕ) (xs : Finset (CodimOne X))
    (T : Set (∀ j, Γ(tpow X A (m' j), ⊤)))
    (hT : IsZDense f (fun j : Fin c => tpow X A (m' j)) T)
    (hpen : ∀ s' ∈ T, ∃ σ : Γ(tpow X A m₁, ⊤),
          ∃ G : Set (∀ _ : Fin 1, Γ(tpow X A m₁, ⊤)),
            IsGeneric f (fun _ : Fin 1 => tpow X A m₁) G ∧
            ∀ τ ∈ G, {u : k | consSec A m₁ m' (σ + algebraMapΓ f u • τ 0) s' ∈
                GoodSet f A m₁ m' xs}.Infinite) :
    IsZDense f (curveFam A m₁ m') (GoodSet f A m₁ m' xs) := by
  intro n b P hP
  haveI := hX.charZero
  classical
  let e : (Fin (n 0)) ⊕ (Σ j : Fin c, Fin (n j.succ)) ≃ (Σ i : Fin (c + 1), Fin (n i)) :=
    { toFun := Sum.elim (fun a => ⟨0, a⟩) (fun w => ⟨w.1.succ, w.2⟩)
      invFun := fun w => Fin.cases (motive := fun i => Fin (n i) → _)
        (fun a => Sum.inl a) (fun j a => Sum.inr ⟨j, a⟩) w.1 w.2
      left_inv := by rintro (a | ⟨j, a⟩) <;> rfl
      right_inv := by
        rintro ⟨i, a⟩
        induction i using Fin.cases <;> rfl }
  set P' : MvPolynomial (Fin (n 0) ⊕ (Σ j : Fin c, Fin (n j.succ))) k :=
    MvPolynomial.rename e.symm P with hP'
  have hP'0 : P' ≠ 0 := fun h =>
    hP ((MvPolynomial.rename_injective _ e.symm.injective) (by simpa [hP'] using h))
  let D : Set ((Σ j : Fin c, Fin (n j.succ)) → k) :=
    {v | ∃ s' ∈ T, v = fun w => coordFn (f := f) A m₁ m' n b (consSec A m₁ m' 0 s') ⟨w.1.succ, w.2⟩}
  have hD : ∀ Q : MvPolynomial (Σ j : Fin c, Fin (n j.succ)) k, Q ≠ 0 →
      ∃ v ∈ D, MvPolynomial.eval v Q ≠ 0 := by
    intro Q hQ
    obtain ⟨s', hs', h⟩ := hT (fun j => n j.succ) (fun j => b j.succ) Q hQ
    exact ⟨_, ⟨s', hs', rfl⟩, h⟩
  obtain ⟨v, ⟨s', hs', rfl⟩, x, hx⟩ := DensePoly.exists_slice P' hP'0 D hD
  obtain ⟨σ, G, ⟨n', b', Pg, hPg, hGen⟩, hinf⟩ := hpen s' hs'
  set P1 := MvPolynomial.map (MvPolynomial.eval fun w : (Σ j : Fin c, Fin (n j.succ)) =>
      coordFn (f := f) A m₁ m' n b (consSec A m₁ m' 0 s') ⟨w.1.succ, w.2⟩)
      (MvPolynomial.sumAlgEquiv k _ _ P') with hP1
  have hP1e : ∀ y, MvPolynomial.eval y P1 = MvPolynomial.eval (Sum.elim y fun w :
      (Σ j : Fin c, Fin (n j.succ)) =>
        coordFn (f := f) A m₁ m' n b (consSec A m₁ m' 0 s') ⟨w.1.succ, w.2⟩) P' :=
    fun y => DensePoly.eval_map_sumAlgEquiv _ _ _
  letI : Module k Γ(tpow X A m₁, ⊤) := kModule f (tpow X A m₁)
  obtain ⟨τ, hτ1, hfin⟩ := DensePoly.exists_direction (V := Γ(tpow X A m₁, ⊤)) (n' := n')
    (b 0) b' P1 σ ⟨x, by rw [hP1e]; exact hx⟩ Pg hPg
  have hτG : τ ∈ G := hGen τ hτ1
  obtain ⟨u, hu1, hu2⟩ := ((hinf τ hτG).diff hfin).nonempty
  refine ⟨consSec A m₁ m' (σ + algebraMapΓ f u • τ 0) s', hu1, ?_⟩
  have hc : coordFn (f := f) A m₁ m' n b (consSec A m₁ m' (σ + algebraMapΓ f u • τ 0) s') =
      (Sum.elim (fun a => coordFn (f := f) A m₁ m' n b
          (consSec A m₁ m' (σ + algebraMapΓ f u • τ 0) s') ⟨0, a⟩)
        fun w : (Σ j : Fin c, Fin (n j.succ)) =>
          coordFn (f := f) A m₁ m' n b (consSec A m₁ m' 0 s') ⟨w.1.succ, w.2⟩) ∘ e.symm := by
    funext ij
    obtain ⟨w, rfl⟩ := e.surjective ij
    rcases w with a | ⟨j, a⟩ <;> rfl
  show MvPolynomial.eval (coordFn (f := f) A m₁ m' n b _) P ≠ 0
  rw [hc, ← MvPolynomial.eval_rename, ← hP1e]
  exact hu2

end Dense

end KLOS.Lsim

end
