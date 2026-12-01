module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadGraph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormPoint
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormNonbase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormLocal

set_option maxSynthPendingDepth 3

/-!
# The component `B_j` lies over the zero set of a nonzero polynomial

With the generalised `hBsub` (each `B_j ⊆ M_{g_j}` for an irreducible binary form `g_j`), the
dehomogenisation `P_j = g_j(X, 1) ∈ K[X]` is a nonzero polynomial such that every point of the graph
closure lying over the generic point of `B_j` lies over a zero of `P_j` (this replaces `graphToS_eq_B`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Polynomial

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}

/-- Dehomogenisation `g(X, 1)`. -/
def dehomog (g : MvPolynomial (Fin 2) K) : K[X] :=
  MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] g

theorem eval₂_dehomog {R : Type*} [CommRing R] (φ : K →+* R) (g : MvPolynomial (Fin 2) K)
    (t : R) : (dehomog g).eval₂ φ t = MvPolynomial.eval₂ φ ![t, 1] g := by
  have h := MvPolynomial.hom_eval₂ g (Polynomial.C : K →+* K[X])
    (Polynomial.eval₂RingHom φ t) ![Polynomial.X, 1]
  have e1 : (Polynomial.eval₂RingHom φ t).comp Polynomial.C = φ := by
    ext k; simp
  have e2 : (fun i => (Polynomial.eval₂RingHom φ t) (![Polynomial.X, 1] i)) = ![t, 1] := by
    ext i; fin_cases i <;> simp
  rw [e1, e2] at h
  exact h

theorem eval₂_dehomog_mul {R : Type*} [CommRing R] (φ : K →+* R) (g : MvPolynomial (Fin 2) K)
    (d : ℕ) (hg : g.IsHomogeneous d) (t u a : R) (h : t * u = a) :
    MvPolynomial.eval₂ φ ![a, u] g = u ^ d * (dehomog g).eval₂ φ t := by
  rw [eval₂_dehomog, ← eval₂_smul_of_isHomogeneous φ g d hg u ![t, 1]]
  congr 1
  ext i; fin_cases i
  · simp [← h, mul_comm]
  · simp

theorem dehomog_ne_zero (g : MvPolynomial (Fin 2) K) (d : ℕ) (hg : g.IsHomogeneous d)
    (h0 : g ≠ 0) : dehomog g ≠ 0 := by
  intro hP
  let F := FractionRing (MvPolynomial (Fin 2) K)
  let φ : K →+* F := (algebraMap (MvPolynomial (Fin 2) K) F).comp MvPolynomial.C
  have hX1 : algebraMap (MvPolynomial (Fin 2) K) F (MvPolynomial.X 1) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective _ _)]
    exact MvPolynomial.X_ne_zero 1
  have h1 := eval₂_dehomog_mul φ g d hg
    (algebraMap (MvPolynomial (Fin 2) K) F (MvPolynomial.X 0) /
      algebraMap (MvPolynomial (Fin 2) K) F (MvPolynomial.X 1))
    (algebraMap (MvPolynomial (Fin 2) K) F (MvPolynomial.X 1))
    (algebraMap (MvPolynomial (Fin 2) K) F (MvPolynomial.X 0))
    (div_mul_cancel₀ _ hX1)
  rw [hP] at h1
  simp only [Polynomial.eval₂_zero, mul_zero] at h1
  have h2 := MvPolynomial.hom_eval₂ g (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)
    (algebraMap (MvPolynomial (Fin 2) K) F) (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) K)
  have h3 : MvPolynomial.eval₂ MvPolynomial.C (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) K) g
      = g := MvPolynomial.eval₂_eta g
  rw [h3] at h2
  have h4 : (![algebraMap (MvPolynomial (Fin 2) K) F (MvPolynomial.X 0),
      algebraMap (MvPolynomial (Fin 2) K) F (MvPolynomial.X 1)] : Fin 2 → F) =
      fun i => algebraMap (MvPolynomial (Fin 2) K) F (MvPolynomial.X i) := by
    ext i; fin_cases i <;> rfl
  rw [h4] at h1
  rw [show (algebraMap (MvPolynomial (Fin 2) K) F).comp MvPolynomial.C = φ from rfl, h1] at h2
  exact h0 ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 h2)

/-- **A point of `Γ` over the generic point of `B_j` lies over a zero of `P_j`.**  For each `j` there
is a nonzero polynomial `P ∈ K[t]` such that every point `w` of `Γ` with `π₁(w) = B_j` lies over a
point of `𝔸¹_K` where the function `P(t)` vanishes.

Proof (math).  `hBsub` gives an irreducible homogeneous `g` with `B_j ∈ M_g`.  Put `P = g(X, 1)`
(nonzero as `g ≠ 0` is homogeneous: the degree `d` monomials `X^i Y^{d-i}` correspond to `X^i`).  If
`s₁(B_j) = 0` then no point of `Γ` lies over `B_j` (it would lie over a base point, but `B_j` is a
codimension-one, hence non-closed, hence non-base point).  Otherwise, with a stalk basis
`s₀ = a e`, `s₁ = b e`, `b` a unit and `t(-b) = a`: `g(a, -b) = (-b)^d P(t)` (homogeneity), so
`g(a,-b) ∈ 𝔪` gives `P(t) ∈ 𝔪_x`, and by the description of the points of `Γ` over `x`
(`exists_point_iff_eval_mem`, which does not need irreducibility of `P`) `P(t)` vanishes at the
point of `𝔸¹_K` under any `w` over `x`. -/
theorem exists_poly_of_B (H : PencilHyp gS L s₀ s₁ r p V G J B) (jj : J) :
    ∃ P : K[X], P ≠ 0 ∧ ∀ w : graphZ L s₀ s₁, (graphToS L s₀ s₁).base w = (B jj).1 →
      (graphToLine L s₀ s₁ gS).base w ∉ (Line K).basicOpen (polyAtCoord P) := by
  obtain ⟨g, hg, hirr, hsub⟩ := H.hBsub jj
  have hx : (B jj).1 ∈ pencilFormZero L s₀ s₁ gS g := hsub (subset_closure rfl)
  refine ⟨dehomog g, dehomog_ne_zero g _ hg hirr.ne_zero, fun w hw => ?_⟩
  by_cases h1 : (B jj).1 ∈ zeroSetOf L s₁
  · have h0 := graphToS_mem_zeroSetOf_zero w (hw ▸ h1)
    have hz : (B jj).1 ∈ Set.range p := H.hbase ▸ (⟨hw ▸ h0, h1⟩ :
      (B jj).1 ∈ zeroSetOf L s₀ ∩ zeroSetOf L s₁)
    obtain ⟨i, hi⟩ := hz
    exact not_isClosed_codimOne H.hS H.hdim (B jj) (hi ▸ H.hpc i) |>.elim
  · obtain ⟨e, a, b, he, ha, hb⟩ := exists_stalkBasis_data s₀ s₁ (B jj).1
    have hbm : b ∉ IsLocalRing.maximalIdeal (S.presheaf.stalk (B jj).1) :=
      fun h => h1 ((mem_zeroSetOf_iff_of_basis s₁ _ e he b hb).2 h)
    have hbu : IsUnit b := IsLocalRing.notMem_maximalIdeal.1 hbm
    have hbu' : IsUnit (-b) := hbu.neg
    set t : S.presheaf.stalk (B jj).1 := -a * ↑(hbu.unit⁻¹) with htdef
    have ht : t * (-b) = a := by
      have : b * ↑(hbu.unit⁻¹) = 1 := hbu.mul_val_inv
      calc -a * ↑(hbu.unit⁻¹) * -b = a * (b * ↑(hbu.unit⁻¹)) := by ring
        _ = a := by rw [this, mul_one]
    have hm := (mem_pencilFormZero_iff s₀ s₁ _ e he a b ha hb g _ hg).1 hx
    rw [eval₂_dehomog_mul (stalkAlg gS (B jj).1) g _ hg t (-b) a ht] at hm
    have hm' := (Ideal.unit_mul_mem_iff_mem _ (hbu'.pow _)).1 hm
    exact ((vanishes_iff_eval_mem (L := L) (s₀ := s₀) (s₁ := s₁) (gS := gS) (dehomog g) h1 e he a b ha hb t ht).2 w hw).2 hm'

end KLOS.Lsim

end
