module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.DescentWireKer
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilFormZero
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilLabel

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Steps (4)-(5) of 8.5.12 on the surface: Néron (8.4.7) and the rank-one criterion (8.5.11)

For a `PencilData` on a normal projective surface `S` we show:

* `PencilData.hBsub`, `hBcomp`, `hBirr`: the hypotheses of `KLOS.relations_of_base_points` hold for
  `J = Fin (|W| + 2)` and the labelled components `B = BF` (the components `D₀, D_x` of the special
  member and the generic point `b` of the irreducible member `u₁`);
* `neron_rel`: hence there is an infinite set `N` with the relation property (`RelStmt`);
* `neron_rel_ker` (**leaf**): the same `N` can be chosen such that moreover
  `ker (Cl S → Pic C_u)` is torsion (`KerStmt`) -- the book's last paragraph of 8.5.12, from the
  injectivity `Pic(T_U) → Pic(T_u)` of Néron's theorem (`relations_of_base_points` does not export it);
* `rankOneData_of_pencil` (**leaf**): for `u ∈ N` (`u ≠ u₁`) and each component `c i` the hypotheses of
  `detectsLinSim_of_rank_one` hold (G5: private base points + the fibre relation);
* `pencil_detects`: for `u ∈ N` the curve `C_u` detects linear similarity (in `S`) to every `c i`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.SheafOfModules

universe u

namespace KLOS.Lsim.Dense

attribute [local instance] schemePicardGroupAddCommGroup

section

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] {K : Type u} [Field K]
  (gS : S ⟶ Spec (.of K)) {W : Type u}
  (L : S.Modules) [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  (s₀ s₁ : Γ(L, ⊤)) (c : Option W → CodimOne S)

/-- The closed immersion of the member `C_u` into `S`. -/
abbrev memι (u : K) : KLOS.pencilMember L s₀ s₁ u gS ⟶ S :=
  (Stacks.Chow.zeroSchemeOfSection S L (KLOS.pencilSec L s₀ s₁ u gS)).subschemeι

/-- The map `C ⟶ V` induced by `ι : C ⟶ S` with `ι(C) ⊆ V` for an open `V ⊆ S`. -/
def liftV (V : S.Opens) {C : Scheme.{u}} (ι : C ⟶ S) (hCV : Set.range ι ⊆ V) : C ⟶ V.toScheme :=
  IsOpenImmersion.lift V.ι ι (by rw [Scheme.Opens.range_ι]; exact hCV)

/-- The conclusion of `relations_of_base_points` at the parameter `u` (the curve `C = ι(C)`):
for integers `aᵢ` and every labelling `pu` of the base points on `C`, some positive multiple of
`Σ aᵢ [pᵢ]` lies in the image of `Cl(S)` in `Pic(C)` iff `(aᵢ)` is a `ℚ`-combination of the rows
`(i_{pᵢ}(B_j, C))_i`. -/
def RelStmt (V : S.Opens) {J : Type} [Fintype J] (B : J → CodimOne S) {r : ℕ} (p : Fin r → S)
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] (ι : C ⟶ S) (hCV : Set.range ι ⊆ V) :
    Prop :=
  ∀ (a : Fin r → ℤ) (pu : Fin r → CodimOne C), (∀ i, ι (pu i).1 = p i) →
    ((∃ q : ℕ, 0 < q ∧ (q : ℤ) • ∑ i, a i • ptClass (pu i) ∈ ImCl V (liftV V ι hCV)) ↔
      ∃ b : J → ℚ, ∀ i, (a i : ℚ) =
        ∑ j, ((intersMult ι (pu i).1 (B j).1).toNat : ℚ) * b j)

/-- `ker (Cl(S) → Pic(C))` is torsion (the hypothesis `hker` of the rank-one criterion). -/
def KerStmt (V : S.Opens) {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] (ι : C ⟶ S)
    (hCV : Set.range ι ⊆ V) : Prop :=
  ∀ y : V.toScheme.picardGroup, Stacks.SheafOfModules.pullbackPicardHom (liftV V ι hCV) y = 0 →
    ∃ n : ℕ, 0 < n ∧ n • y = 0

/-- The hypotheses of `detectsLinSim_of_rank_one` concerning the points `D ∩ C` (for `D = closure {x}`)
and the rank-one condition `hrank`. -/
def RankOneData (V : S.Opens) {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] (ι : C ⟶ S)
    (hCV : Set.range ι ⊆ V) (x : CodimOne S) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (pts : Fin r → CodimOne C), Function.Injective pts ∧
    closure {x.1} ∩ Set.range ι = ι '' Set.range (fun i => (pts i).1) ∧
    ∃ a₀ : Fin r → ℤ, ∀ a : Fin r → ℤ,
      (∃ q : ℕ, 0 < q ∧ (q : ℤ) • ∑ i, a i • ptClass (pts i) ∈ ImCl V (liftV V ι hCV)) →
      ∃ c q' : ℤ, q' ≠ 0 ∧ q' • a = c • a₀

variable {gS L s₀ s₁ c}

/-- The index type of the list `B`: `none ↦ b` (the irreducible member), `some none ↦ D₀`,
`some (some x) ↦ D_x`, and the extra divisors `badDiv`. -/
abbrev PencilData.Idx (P : PencilData gS L s₀ s₁ c) : Type u := Option (Option W) ⊕ ↥P.badDiv

/-- The labelled generic points `B : P.Idx → CodimOne S`. -/
def PencilData.B (P : PencilData gS L s₀ s₁ c) : P.Idx → CodimOne S
  | Sum.inl none => P.b
  | Sum.inl (some i) => c i
  | Sum.inr y => y.1

/-- `B` re-indexed by `Fin N` (the book's `J`; `relations_of_base_points` wants `J : Type`). -/
def PencilData.BF [Fintype W] (P : PencilData gS L s₀ s₁ c) :
    Fin (Fintype.card P.Idx) → CodimOne S :=
  fun j => P.B ((Fintype.equivFin P.Idx).symm j)

theorem pencilSec_zero (gS : S ⟶ Spec (.of K)) (L : S.Modules)
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] (s₀ s₁ : Γ(L, ⊤)) :
    KLOS.pencilSec L s₀ s₁ (0 : K) gS = s₀ := by
  simp [KLOS.pencilSec]

/-- For `g` associated to `X₀` the form member is the special member `Z(s₀)`. -/
theorem pencilFormZero_of_associated (gS : S ⟶ Spec (.of K)) (L : S.Modules)
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] (s₀ s₁ : Γ(L, ⊤))
    (g : MvPolynomial (Fin 2) K) (hg : Associated g (MvPolynomial.X 0)) :
    KLOS.pencilFormZero L s₀ s₁ gS g = zeroSetOf L s₀ :=
  KLOS.Lsim.PencilFormZero.pencilFormZero_of_associated' s₀ s₁ g hg

/-- The linear form `X₀ - u X₁` cuts out the member `Z(s₀ + u s₁)`. -/
theorem pencilFormZero_linear (gS : S ⟶ Spec (.of K)) (L : S.Modules)
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] (s₀ s₁ : Γ(L, ⊤)) (u : K) :
    KLOS.pencilFormZero L s₀ s₁ gS (MvPolynomial.X 0 - MvPolynomial.C u * MvPolynomial.X 1) =
      zeroSetOf L (KLOS.pencilSec L s₀ s₁ u gS) :=
  KLOS.Lsim.PencilFormZero.pencilFormZero_linear' s₀ s₁ u

theorem linForm_ne (u : K) :
    (MvPolynomial.X 0 - MvPolynomial.C u * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
  intro h0
  have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → K)) h0
  simp at this

theorem linForm_homogeneous (u : K) :
    (MvPolynomial.X 0 - MvPolynomial.C u * MvPolynomial.X 1 : MvPolynomial (Fin 2) K).IsHomogeneous
      (MvPolynomial.X 0 - MvPolynomial.C u * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) K).totalDegree := by
  have h : (MvPolynomial.X 0 - MvPolynomial.C u * MvPolynomial.X 1 : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X K 0).sub (MvPolynomial.isHomogeneous_C_mul_X u 1)
  rw [h.totalDegree (linForm_ne u)]; exact h

theorem linForm_irreducible (u : K) :
    Irreducible (MvPolynomial.X 0 - MvPolynomial.C u * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) := by
  have := MvPolynomial.irreducible_mul_X_add (1 : MvPolynomial (Fin 2) K)
    (-(MvPolynomial.C u * MvPolynomial.X 1)) (0 : Fin 2) one_ne_zero
    (by simp) (by
      intro h
      rw [MvPolynomial.vars_neg] at h
      have h2 := MvPolynomial.vars_mul (MvPolynomial.C u : MvPolynomial (Fin 2) K) (MvPolynomial.X 1) h
      simp at h2) isRelPrime_one_left
  simpa [sub_eq_add_neg] using this

theorem X0_homogeneous :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) K).IsHomogeneous
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) K).totalDegree := by
  rw [MvPolynomial.totalDegree_X]; exact MvPolynomial.isHomogeneous_X K 0

theorem X0_irreducible : Irreducible (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) := by
  have := MvPolynomial.irreducible_mul_X_add (1 : MvPolynomial (Fin 2) K) 0 (0 : Fin 2) one_ne_zero
    (by simp) (by simp) isRelPrime_one_left
  simpa using this

theorem PencilData.hBsub [Fintype W] (P : PencilData gS L s₀ s₁ c) (j : Fin (Fintype.card P.Idx)) :
    ∃ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree ∧ Irreducible g ∧
      closure {(P.BF j).1} ⊆ KLOS.pencilFormZero L s₀ s₁ gS g := by
  unfold PencilData.BF
  generalize (Fintype.equivFin P.Idx).symm j = j'
  rcases j' with (_ | i) | y
  · refine ⟨_, linForm_homogeneous P.u₁, linForm_irreducible P.u₁, ?_⟩
    rw [pencilFormZero_linear]; exact P.b_eq.le
  · refine ⟨MvPolynomial.X 0, X0_homogeneous, X0_irreducible, ?_⟩
    rw [pencilFormZero_of_associated gS L s₀ s₁ _ (Associated.refl _), P.zero_eq]
    exact Set.subset_iUnion (fun i => closure {(c i).1}) i
  · exact P.badDiv_sub y.1 y.2

theorem PencilData.hBcomp [Fintype W] (P : PencilData gS L s₀ s₁ c)
    (g : MvPolynomial (Fin 2) K) (hh : g.IsHomogeneous g.totalDegree) (hirr : Irreducible g)
    (hred : ¬ IsIrreducible (KLOS.pencilFormZero L s₀ s₁ gS g)) (y : CodimOne S)
    (hy : IsMinPt (KLOS.pencilFormZero L s₀ s₁ gS g) y.1) :
    ∃ j : Fin (Fintype.card P.Idx), P.BF j = y := by
  by_cases h0 : Associated g (MvPolynomial.X 0)
  · rw [pencilFormZero_of_associated gS L s₀ s₁ g h0, P.zero_eq] at hy
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨i, hyi⟩ := Set.mem_iUnion.1 hy1
    have hsp : (c i).1 ⤳ y.1 := specializes_iff_mem_closure.2 hyi
    have : (c i).1 = y.1 :=
      hy2 _ (Set.mem_iUnion.2 ⟨i, subset_closure rfl⟩) hsp
    refine ⟨(Fintype.equivFin P.Idx) (Sum.inl (some i)), ?_⟩
    unfold PencilData.BF
    rw [Equiv.symm_apply_apply]
    exact Subtype.ext this
  · refine ⟨(Fintype.equivFin P.Idx) (Sum.inr ⟨y, P.bad_comp g hh hirr h0 hred y hy⟩), ?_⟩
    unfold PencilData.BF
    rw [Equiv.symm_apply_apply]
    rfl

theorem PencilData.hBirr [Fintype W] (P : PencilData gS L s₀ s₁ c) :
    ∃ (j : Fin (Fintype.card P.Idx)) (u : K),
      closure {(P.BF j).1} = zeroSetOf L (KLOS.pencilSec L s₀ s₁ u gS) := by
  refine ⟨(Fintype.equivFin P.Idx) (Sum.inl none), P.u₁, ?_⟩
  unfold PencilData.BF
  rw [Equiv.symm_apply_apply]
  exact P.b_eq

/-- **8.4.7 for a `PencilData`**: `relations_of_base_points` applies (the hypotheses are exactly
the fields of `PencilData`); this is the relation part of `neron_rel_ker`. -/
theorem neron_rel [Fintype W] (hS : NPVar S K gS) (hdim : topologicalKrullDim S = 2)
    (P : PencilData gS L s₀ s₁ c) :
    ∃ N : Set K, N.Infinite ∧ ∀ u ∈ N, ∃ hu : u ∈ P.G,
      haveI := (P.hG u hu).1
      haveI := (P.hG u hu).2.1
      RelStmt P.V P.BF P.p (memι gS L s₀ s₁ u) (P.hG u hu).2.2.2 := by
  obtain ⟨N, hN, hN'⟩ := KLOS.relations_of_base_points hS hdim L s₀ s₁ P.r P.p P.p_inj P.p_closed
    P.base_eq P.V P.hV P.G P.G_cofinite P.hG (Fin (Fintype.card P.Idx)) P.BF
    P.hBsub P.hBcomp P.hBirr
  exact ⟨N, hN, fun u hu => by
    obtain ⟨hu', h⟩ := hN' u hu
    exact ⟨hu', h⟩⟩

/-- The base points lie on `C_u`, as closed (codimension-one) points of the curve. -/
theorem PencilData.exists_labelling [Fintype W] (P : PencilData gS L s₀ s₁ c) (u : K) (hu : u ∈ P.G) :
    haveI := (P.hG u hu).1
    haveI := (P.hG u hu).2.1
    ∃ pu : Fin P.r → CodimOne (KLOS.pencilMember L s₀ s₁ u gS), ∀ i, memι gS L s₀ s₁ u (pu i).1 = P.p i :=
  P.exists_labelling_aux u hu

/-- `V` (the regular locus) is an integral locally Noetherian scheme (nonempty open of `S`). -/
theorem PencilData.V_instances [Fintype W] (P : PencilData gS L s₀ s₁ c) :
    IsIntegral P.V.toScheme ∧ IsLocallyNoetherian P.V.toScheme ∧ IsNormal P.V.toScheme :=
  regularLocus_instances P.V P.hV

end

end KLOS.Lsim.Dense

end
