module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.Projective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedGeometry
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVariety

set_option maxSynthPendingDepth 3

/-!
# Heights on the rational points of an abelian variety

Nodes `AV-poly` and `AV-ht` of `blueprint/B-MWheight.md`.

`AV-poly` (geometry): the `L`-points of an abelian variety `A/L` embed into `ℙ^N(L)` so that
doubling is given by quartic forms and `(x, y) ↦ ι(x+y) ⊗ ι(x-y)` by quadratic forms in the Segre
coordinates `ι(x) ⊗ ι(y)`, all without common zeros on the relevant zero locus.
`AV-ht` (formal, proved from `AV-poly` + a Weil height): the resulting quasi-quadratic height.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory MvPolynomial AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace KLOS.MordellWeil.Height

universe u

/-- The group `A(L)` of `L`-rational points of a group scheme `A` over `L`. -/
abbrev Pts (L : Type u) [Field L] (A : Over (Spec (.of L))) [GrpObj A] : Type u :=
  Additive (𝟙_ (Over (Spec (.of L))) ⟶ A)

/-- (AV-poly) **Polynomial description of `A(L)` and of its group law.**  Take `ℒ` symmetric ample
on `A` (`ℒ = 𝒩 ⊗ [-1]^*𝒩`, `StacksDraft…exists_isAmple_modules_of_isAbelianVariety`,
`isAmple_symmetrize`); the cube theorem (`hasTheoremOfTheCube`) gives `[2]^*ℒ ≅ ℒ⁴`
(`nonempty_zpowId_pullback_symmetrize_iso`) and `m^*ℒ ⊗ d^*ℒ ≅ p₁^*ℒ² ⊗ p₂^*ℒ²`
(`AV-par` from `pullbackPicardClass_cubeRelation`); replace `ℒ` by a power `ℒ^k`, `k ≫ 0`, that is
very ample with `Sym^4 H⁰(ℒ^k) ↠ H⁰(ℒ^{4k})` and `Sym^2 H⁰(ℒ^{2k}) ↠ …` (Serre vanishing /
Castelnuovo–Mumford); let `ι : A ↪ ℙ^N` be the embedding by `H⁰(ℒ^k)` with ideal `J`.
Then `[2]` and `(x,y) ↦ (x+y, x-y)` are given by base point free (modulo `J`) systems of forms,
the second in the Segre coordinates `ι(x) ⊗ ι(y)`.  The ideals appear because the forms need
only have no common zero on `A`, resp. on `A × A` (inside the Segre variety). -/
theorem exists_polynomial_embedding (L : Type u) [Field L] [CharZero L]
    (A : Over (Spec (.of L))) [GrpObj A] [IsAbelianVariety L A] :
    ∃ (Idx : Type) (_ : Fintype Idx) (emb : Pts L A → Projectivization L (Idx → L)),
      Function.Injective emb ∧
      (∃ J : Ideal (MvPolynomial Idx L), (∀ p ∈ J, ∀ n, homogeneousComponent n p ∈ J) ∧
        (∀ x, ∀ p ∈ J, eval (emb x).rep p = 0) ∧
        ∃ F : Idx → MvPolynomial Idx L, (∀ j, (F j).IsHomogeneous 4) ∧
          (∃ e : ℕ, ∀ i, (X i : MvPolynomial Idx L) ^ e ∈ Ideal.span (Set.range F) ⊔ J) ∧
          ∀ x, ∃ c : L, c ≠ 0 ∧ c • (emb (2 • x)).rep = fun j => eval (emb x).rep (F j)) ∧
      (∃ J : Ideal (MvPolynomial (Idx × Idx) L),
        (∀ p ∈ J, ∀ n, homogeneousComponent n p ∈ J) ∧
        (∀ x y, ∀ p ∈ J, eval (segreVec (emb x).rep (emb y).rep) p = 0) ∧
        ∃ F : Idx × Idx → MvPolynomial (Idx × Idx) L, (∀ j, (F j).IsHomogeneous 2) ∧
          (∃ e : ℕ, ∀ i, (X i : MvPolynomial (Idx × Idx) L) ^ e ∈ Ideal.span (Set.range F) ⊔ J) ∧
          ∀ x y, ∃ c : L, c ≠ 0 ∧
            c • segreVec (emb (x + y)).rep (emb (x - y)).rep =
              fun j => eval (segreVec (emb x).rep (emb y).rep) (F j)) :=
  exists_polynomial_embedding_aux L A

theorem segreVec_ne_zero {L : Type*} [Field L] {Idx κ : Type*} {v : Idx → L} {w : κ → L}
    (hv : v ≠ 0) (hw : w ≠ 0) : segreVec v w ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  intro h
  have := congrFun h (i, j)
  simp only [segreVec, Pi.zero_apply, mul_eq_zero] at this
  rcases this with h1 | h1
  · exact hi h1
  · exact hj h1

theorem mk_eq_of_smul_eq {L : Type*} [Field L] {V : Type*} [AddCommGroup V] [Module L V]
    {u w : V} (hu : u ≠ 0) (hw : w ≠ 0) {c : L} (hc : c ≠ 0) (h : c • u = w) :
    Projectivization.mk L w hw = Projectivization.mk L u hu := by
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 c hc, h⟩

/-- (AV-ht) **Quasi-quadratic height on `A(L)`** from a Weil height on `L` and `AV-poly`. -/
theorem exists_quasi_height (L : Type u) [Field L] [CharZero L] (hH : HasProjHeight L)
    (A : Over (Spec (.of L))) [GrpObj A] [IsAbelianVariety L A] :
    ∃ (h : Pts L A → ℝ) (c : ℝ), (∀ B : ℝ, {x | h x ≤ B}.Finite) ∧
      (∀ x y, h (x + y) + h (x - y) ≤ 2 * h x + 2 * h y + c) ∧
      (∀ x, 4 * h x ≤ h (2 • x) + c) := by
  obtain ⟨H, hH⟩ := hH
  obtain ⟨Idx, _, emb, hinj, ⟨J1, hJh1, hJ1, F1, hF1, he1, hrel1⟩, ⟨J2, hJh2, hJ2, F2, hF2, he2, hrel2⟩⟩ :=
    exists_polynomial_embedding L A
  obtain ⟨c1, hc1⟩ := hH.polyMap Idx Idx J1 F1 4 hJh1 hF1 he1
  obtain ⟨c2, hc2⟩ := hH.polyMap (Idx × Idx) (Idx × Idx) J2 F2 2 hJh2 hF2 he2
  obtain ⟨c3, hc3⟩ := hH.segre Idx Idx
  have hrep : ∀ x : Pts L A, (emb x).rep ≠ 0 := fun x => (emb x).rep_nonzero
  have hmk : ∀ x : Pts L A, Projectivization.mk L (emb x).rep (hrep x) = emb x :=
    fun x => Projectivization.mk_rep _
  have m1 := le_max_left c1 0
  have m2 := le_max_left c2 0
  have m3 := le_max_left c3 0
  have m1' := le_max_right c1 0
  have m2' := le_max_right c2 0
  have m3' := le_max_right c3 0
  refine ⟨fun x => H Idx (emb x), max c1 0 + max c2 0 + 3 * max c3 0, ?_, ?_, ?_⟩
  · intro B
    exact (hH.northcott Idx B).preimage hinj.injOn
  · intro x y
    obtain ⟨c, hc0, hc⟩ := hrel2 x y
    have hz : segreVec (emb x).rep (emb y).rep ≠ 0 := segreVec_ne_zero (hrep x) (hrep y)
    have hS : segreVec (emb (x + y)).rep (emb (x - y)).rep ≠ 0 :=
      segreVec_ne_zero (hrep _) (hrep _)
    have hw : (fun j => eval (segreVec (emb x).rep (emb y).rep) (F2 j)) ≠ 0 := by
      rw [← hc]; intro h0
      exact hS (by simpa [hc0] using congrArg (fun u => c⁻¹ • u) h0)
    have a1 := hc2 _ hz (hJ2 x y) hw
    rw [mk_eq_of_smul_eq hS hw hc0 hc] at a1
    have a2 := hc3 (emb (x + y)).rep (emb (x - y)).rep (hrep _) (hrep _) hS
    have a3 := hc3 (emb x).rep (emb y).rep (hrep _) (hrep _) hz
    rw [hmk, hmk] at a2 a3
    rw [abs_le] at a1 a2 a3
    simp only [Nat.cast_ofNat] at a1
    show H Idx (emb (x + y)) + H Idx (emb (x - y)) ≤ _
    linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  · intro x
    obtain ⟨c, hc0, hc⟩ := hrel1 x
    have hw : (fun j => eval (emb x).rep (F1 j)) ≠ 0 := by
      rw [← hc]; intro h0
      exact hrep (2 • x) (by simpa [hc0] using congrArg (fun u => c⁻¹ • u) h0)
    have a1 := hc1 (emb x).rep (hrep x) (hJ1 x) hw
    rw [hmk x, mk_eq_of_smul_eq (hrep (2 • x)) hw hc0 hc, hmk] at a1
    rw [abs_le] at a1
    simp only [Nat.cast_ofNat] at a1
    show 4 * H Idx (emb x) ≤ H Idx (emb (2 • x)) + _
    linarith [a1.1, a1.2]

end KLOS.MordellWeil.Height

end
