module

public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Defs
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.ChartIso

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Local coordinates at a boundary point of a general-position arrangement

`K` a field, `A` a general-position arrangement in `ℙ^t_K` (`Arrangement/Basic.lean`), `x ∈ ℙ^t`
a point lying on exactly the hyperplanes `ℓ_i = 0`, `i ∈ I` (`I = A.boundaryIdx x`, `|I| ≤ t`).

The ratios `ℓ_i / ℓ_{i₀}` (`ratio`) are sections of `𝒪` over `D₊(ℓ_{i₀})`.  We show
(`exists_localCoordinates`) that, choosing `i₀ ∉ I`, there is an open neighbourhood `V` of `x`
(in particular an étale neighbourhood `V ⟶ ℙ^t`) and an étale (indeed: a chart-isomorphism
followed by an open immersion) map `φ : V ⟶ 𝔸^t` whose first `|I|` coordinates are the
`ℓ_i/ℓ_{i₀}` (`i ∈ I`), such that `V ∩ U = φ⁻¹(𝔾_m^{|I|} × 𝔸^{t-|I|})`, and the unit
`g = ∏_{i ≠ i₀} (ℓ_i/ℓ_{i₀})^{e_i}` defining the Kummer sheaf of `A` factors on `V ∩ U` as
`g = (∏_k x_k^{e_{i_k}}) · u` with `u` a unit on all of `V`.  Since each `e_i` is odd, the quadratic
Kummer sheaf of `g` on `V ∩ U` is therefore `(⊠ L_χ(x_k)) ⊗ (Kummer sheaf of u)` with the second
factor lisse on `V`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace ChowlaDraft

namespace GenPosArrangement

variable {K : Type u} [Field K] {t r : ℕ} (A : GenPosArrangement K t r)

open Arrangement

attribute [local instance] MvPolynomial.gradedAlgebra

lemma formPoly_mem (i : Fin (r + 1)) : A.formPoly i ∈ gradedPieces K t 1 := by
  unfold formPoly
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [gradedPieces, MvPolynomial.mem_homogeneousSubmodule]
  simpa using MvPolynomial.isHomogeneous_C_mul_X (A.form i j) j

/-- The indices of the hyperplanes through `x`. -/
noncomputable def boundaryIdx (x : ProjSpace K t) : Finset (Fin (r + 1)) := by
  classical exact Finset.univ.filter fun i => x ∉ A.opensOf {i}

/-- `D₊(ℓ_{i₀})`. -/
noncomputable abbrev chart (i0 : Fin (r + 1)) : (ProjSpace K t).Opens :=
  Proj.basicOpen (gradedPieces K t) (A.formPoly i0)

lemma opensOf_singleton (i : Fin (r + 1)) : A.opensOf {i} = A.chart i := by
  simp [opensOf, chart]

/-- The section `ℓ_i / ℓ_{i₀}` of `𝒪_{ℙ^t}` over `D₊(ℓ_{i₀})`. -/
noncomputable def ratio (i i0 : Fin (r + 1)) : Γ(ProjSpace K t, A.chart i0) :=
  (Proj.basicOpenIsoAway (gradedPieces K t) (A.formPoly i0) (A.formPoly_mem i0) one_pos).hom
    (HomogeneousLocalization.mk
      ⟨1, ⟨A.formPoly i, A.formPoly_mem i⟩, ⟨A.formPoly i0, A.formPoly_mem i0⟩,
        ⟨1, by simp⟩⟩)

lemma opensOf_anti {s s' : Finset (Fin (r + 1))} (h : s ⊆ s') : A.opensOf s' ≤ A.opensOf s :=
  Proj.basicOpen_mono _ _ _ (Finset.prod_dvd_prod_of_subset _ _ _ h)

lemma opens_le_chart (i : Fin (r + 1)) : A.opens ≤ A.chart i := by
  rw [← A.opensOf_singleton]; exact A.opensOf_anti (Finset.subset_univ _)

/-- The restriction of `ℓ_i/ℓ_{i₀}` to an open `W ⊂ D₊(ℓ_{i₀})`. -/
noncomputable def ratioOn (W : (ProjSpace K t).Opens) (i0 : Fin (r + 1)) (hW : W ≤ A.chart i0)
    (i : Fin (r + 1)) : Γ(ProjSpace K t, W) :=
  (ProjSpace K t).presheaf.map (homOfLE hW).op (A.ratio i i0)

/-- `ℓ_i/ℓ_{i₀}` is a unit on `D₊(ℓ_i) ∩ D₊(ℓ_{i₀})`
(its inverse is `ℓ_{i₀}/ℓ_i`). -/
lemma isUnit_ratioOn (W : (ProjSpace K t).Opens) (i0 i : Fin (r + 1)) (hW : W ≤ A.chart i0)
    (hi : W ≤ A.chart i) : IsUnit (A.ratioOn W i0 hW i) := by
  classical
  set x := A.formPoly i0 * A.formPoly i with hxdef
  have hx1 : x = A.formPoly i0 * A.formPoly i := rfl
  have hx2 : x = A.formPoly i * A.formPoly i0 := mul_comm _ _
  have hxle : W ≤ Proj.basicOpen (gradedPieces K t) x := by
    rw [hxdef, Proj.basicOpen_mul]; exact le_inf hW hi
  let ma : HomogeneousLocalization.Away (gradedPieces K t) (A.formPoly i0) :=
    HomogeneousLocalization.mk
      ⟨1, ⟨A.formPoly i, A.formPoly_mem i⟩, ⟨A.formPoly i0, A.formPoly_mem i0⟩, ⟨1, by simp⟩⟩
  let mb : HomogeneousLocalization.Away (gradedPieces K t) (A.formPoly i) :=
    HomogeneousLocalization.mk
      ⟨1, ⟨A.formPoly i0, A.formPoly_mem i0⟩, ⟨A.formPoly i, A.formPoly_mem i⟩, ⟨1, by simp⟩⟩
  have h1 := Proj.awayMap_awayToSection (gradedPieces K t) (f := A.formPoly i0)
    (A.formPoly_mem i) hx1
  have h2 := Proj.awayMap_awayToSection (gradedPieces K t) (f := A.formPoly i)
    (A.formPoly_mem i0) hx2
  have e1 := congrArg (fun φ => φ.hom ma) h1
  have e2 := congrArg (fun φ => φ.hom mb) h2
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at e1 e2
  have hprod : HomogeneousLocalization.awayMap (gradedPieces K t) (A.formPoly_mem i) hx1 ma *
      HomogeneousLocalization.awayMap (gradedPieces K t) (A.formPoly_mem i0) hx2 mb = 1 := by
    have va : (HomogeneousLocalization.awayMap (gradedPieces K t) (A.formPoly_mem i) hx1 ma).val =
        Localization.mk (A.formPoly i * A.formPoly i) ⟨x, Submonoid.mem_powers _⟩ := by
      have := HomogeneousLocalization.val_awayMap_mk (gradedPieces K t) (A.formPoly_mem i) hx1 1
        ⟨A.formPoly i, A.formPoly_mem i⟩ 1 (by simpa using A.formPoly_mem i0)
      refine (congrArg (fun z => (HomogeneousLocalization.awayMap (gradedPieces K t)
        (A.formPoly_mem i) hx1 z).val) ?_).trans (this.trans ?_)
      · apply HomogeneousLocalization.val_injective
        simp [ma, HomogeneousLocalization.val_mk]
      · simp [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    have vb : (HomogeneousLocalization.awayMap (gradedPieces K t) (A.formPoly_mem i0) hx2 mb).val =
        Localization.mk (A.formPoly i0 * A.formPoly i0) ⟨x, Submonoid.mem_powers _⟩ := by
      have := HomogeneousLocalization.val_awayMap_mk (gradedPieces K t) (A.formPoly_mem i0) hx2 1
        ⟨A.formPoly i0, A.formPoly_mem i0⟩ 1 (by simpa using A.formPoly_mem i)
      refine (congrArg (fun z => (HomogeneousLocalization.awayMap (gradedPieces K t)
        (A.formPoly_mem i0) hx2 z).val) ?_).trans (this.trans ?_)
      · apply HomogeneousLocalization.val_injective
        simp [mb, HomogeneousLocalization.val_mk]
      · simp [Localization.mk_eq_mk_iff, Localization.r_iff_exists, hx2, mul_comm]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, va, vb, HomogeneousLocalization.val_one,
      Localization.mk_mul]
    rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp [hxdef]
    ring
  have R1 : A.ratioOn W i0 hW i = (ProjSpace K t).presheaf.map (homOfLE hxle).op
      ((Proj.awayToSection (gradedPieces K t) x).hom
        (HomogeneousLocalization.awayMap (gradedPieces K t) (A.formPoly_mem i) hx1 ma)) := by
    rw [e1]
    unfold ratioOn ratio
    simp only [Proj.basicOpenIsoAway_hom, ← CommRingCat.comp_apply, ← Functor.map_comp,
      ← op_comp]
    rfl
  have R2 : A.ratioOn W i hi i0 = (ProjSpace K t).presheaf.map (homOfLE hxle).op
      ((Proj.awayToSection (gradedPieces K t) x).hom
        (HomogeneousLocalization.awayMap (gradedPieces K t) (A.formPoly_mem i0) hx2 mb)) := by
    rw [e2]
    unfold ratioOn ratio
    simp only [Proj.basicOpenIsoAway_hom, ← CommRingCat.comp_apply, ← Functor.map_comp,
      ← op_comp]
    rfl
  refine IsUnit.of_mul_eq_one (A.ratioOn W i hi i0) ?_
  rw [R1, R2, ← map_mul, ← map_mul, hprod, map_one, map_one]

/-- Degree one: the image of `ℓ_a/ℓ_f` under `A_{(f)} → A_{(f g)}` has numerator `ℓ_a g`. -/
lemma val_awayMap_ratio {f g a : MvPolynomial (Fin (t + 1)) K} (hf : f ∈ gradedPieces K t 1)
    (hg : g ∈ gradedPieces K t 1) (ha : a ∈ gradedPieces K t 1) {x : MvPolynomial (Fin (t + 1)) K}
    (hx : x = f * g) :
    (HomogeneousLocalization.awayMap (gradedPieces K t) hg hx
      (HomogeneousLocalization.mk ⟨1, ⟨a, ha⟩, ⟨f, hf⟩, ⟨1, by simp⟩⟩)).val =
      Localization.mk (a * g) ⟨x, Submonoid.mem_powers _⟩ := by
  have := HomogeneousLocalization.val_awayMap_mk (gradedPieces K t) hg hx 1 ⟨a, ha⟩ 1
    (by simpa using hf)
  refine (congrArg (fun z => (HomogeneousLocalization.awayMap (gradedPieces K t)
    hg hx z).val) ?_).trans (this.trans ?_)
  · apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.val_mk]
  · simp [Localization.mk_eq_mk_iff, Localization.r_iff_exists]

/-- `ℓ_a/ℓ_{i₀}` on `W` as the image of a fraction in `A_{(ℓ_{i₀} g)}`. -/
lemma ratioOn_eq_awayMap (W : (ProjSpace K t).Opens) (i0 i : Fin (r + 1)) (hW : W ≤ A.chart i0)
    {g x : MvPolynomial (Fin (t + 1)) K} (hg : g ∈ gradedPieces K t 1) (hx : x = A.formPoly i0 * g)
    (hxle : W ≤ Proj.basicOpen (gradedPieces K t) x) :
    A.ratioOn W i0 hW i = (ProjSpace K t).presheaf.map (homOfLE hxle).op
      ((Proj.awayToSection (gradedPieces K t) x).hom
        (HomogeneousLocalization.awayMap (gradedPieces K t) hg hx
          (HomogeneousLocalization.mk ⟨1, ⟨A.formPoly i, A.formPoly_mem i⟩,
            ⟨A.formPoly i0, A.formPoly_mem i0⟩, ⟨1, by simp⟩⟩))) := by
  have h1 := Proj.awayMap_awayToSection (gradedPieces K t) (f := A.formPoly i0) hg hx
  have e1 := congrArg (fun φ => φ.hom (HomogeneousLocalization.mk ⟨1, ⟨A.formPoly i, A.formPoly_mem i⟩,
            ⟨A.formPoly i0, A.formPoly_mem i0⟩, ⟨1, by simp⟩⟩ :
              HomogeneousLocalization.Away (gradedPieces K t) (A.formPoly i0))) h1
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at e1
  rw [e1]
  unfold ratioOn ratio
  simp only [Proj.basicOpenIsoAway_hom, ← CommRingCat.comp_apply, ← Functor.map_comp,
    ← op_comp]
  rfl

/-- Cocycle for the ratios: `(ℓ_i/ℓ_j)(ℓ_j/ℓ_k) = ℓ_i/ℓ_k` on `W ⊂ D₊(ℓ_j) ∩ D₊(ℓ_k)`. -/
lemma ratioOn_mul (W : (ProjSpace K t).Opens) (i j k : Fin (r + 1)) (hj : W ≤ A.chart j)
    (hk : W ≤ A.chart k) :
    A.ratioOn W j hj i * A.ratioOn W k hk j = A.ratioOn W k hk i := by
  set x := A.formPoly j * A.formPoly k with hxdef
  have hx1 : x = A.formPoly j * A.formPoly k := rfl
  have hx2 : x = A.formPoly k * A.formPoly j := mul_comm _ _
  have hxle : W ≤ Proj.basicOpen (gradedPieces K t) x := by
    rw [hxdef, Proj.basicOpen_mul]; exact le_inf hj hk
  rw [A.ratioOn_eq_awayMap W j i hj (A.formPoly_mem k) hx1 hxle,
    A.ratioOn_eq_awayMap W k j hk (A.formPoly_mem j) hx2 hxle,
    A.ratioOn_eq_awayMap W k i hk (A.formPoly_mem j) hx2 hxle,
    ← map_mul, ← map_mul]
  congr 2
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, val_awayMap_ratio (A.formPoly_mem j) (A.formPoly_mem k)
      (A.formPoly_mem i) hx1, val_awayMap_ratio (A.formPoly_mem k) (A.formPoly_mem j)
      (A.formPoly_mem j) hx2, val_awayMap_ratio (A.formPoly_mem k) (A.formPoly_mem j)
      (A.formPoly_mem i) hx2, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [hxdef, Submonoid.coe_mul]
  ring

/-- The unit `g = ∏_{i ≠ i₀} (ℓ_i/ℓ_{i₀})^{e_i} = ∏ ℓ_i^{e_i} / ℓ_{i₀}^{∑ e_i}` of `Γ(U)` defining
the Kummer sheaf of `A` (up to squares, independent of `i₀`). -/
noncomputable def kummerUnit (i0 : Fin (r + 1)) : Γ(ProjSpace K t, A.opens)ˣ :=
  ∏ i ∈ Finset.univ.erase i0,
    ((A.isUnit_ratioOn A.opens i0 i (A.opens_le_chart i0) (A.opens_le_chart i)).unit) ^
      A.exponent i

lemma formPoly_eq_linForm (i : Fin (r + 1)) : A.formPoly i = ChartIso.linForm (A.form i) := rfl

lemma ratio_eq (i i0 : Fin (r + 1)) :
    A.ratio i i0 =
      (Proj.basicOpenIsoAway (gradedPieces K t) (A.formPoly i0) (A.formPoly_mem i0) one_pos).hom
        (HomogeneousLocalization.Away.mk (gradedPieces K t) (A.formPoly_mem i0) 1 (A.formPoly i)
          (by simpa using A.formPoly_mem i)) := by
  unfold ratio
  congr 1
  rw [HomogeneousLocalization.ext_iff_val]
  simp [HomogeneousLocalization.Away.val_mk]

open AffineSpace in
/-- The chart `D₊(ℓ_{i₀}) ≅ 𝔸^t`, with the first `m` coordinates the
ratios `ℓ_{ι k}/ℓ_{i₀}` (the forms `ℓ_{ι k}`, `ℓ_{i₀}` are independent by general position). -/
theorem exists_chartIso (i0 : Fin (r + 1)) {m : ℕ} (hm : m ≤ t) (ι : Fin m → Fin (r + 1))
    (hι : Function.Injective ι) (hne : ∀ k, ι k ≠ i0) :
    ∃ (ψ : (A.chart i0).toScheme ⟶ 𝔸(ULift.{u} (Fin t); Spec (.of K))) (_ : IsIso ψ),
      ∀ k : Fin m, ψ.appTop (coord (Spec (.of K)) ⟨Fin.castLE hm k⟩) =
        (A.chart i0).ι.appLE (A.chart i0) ⊤ (fun p _ => p.2) (A.ratio (ι k) i0) := by
  classical
  set κ : Fin (m + 1) → Fin (r + 1) := Fin.snoc ι i0 with hκ
  have hκinj : Function.Injective κ := by
    intro x y
    refine Fin.lastCases ?_ (fun x => ?_) x <;> refine Fin.lastCases ?_ (fun y => ?_) y <;>
      intro hxy <;> simp [hκ] at hxy ⊢
    · exact (hne _ hxy.symm).elim
    · exact (hne _ hxy).elim
    · exact hι hxy
  set s : Finset (Fin (r + 1)) := Finset.univ.image κ with hs
  have hscard : s.card ≤ t + 1 := by
    calc s.card ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_image_le
      _ = m + 1 := by simp
      _ ≤ t + 1 := by omega
  have hli : LinearIndependent K (fun k : Fin (m + 1) => A.form (κ k)) := by
    have := (A.genPos s hscard).comp (fun k : Fin (m + 1) => (⟨κ k, Finset.mem_image_of_mem _
      (Finset.mem_univ k)⟩ : s)) (fun x y hxy => hκinj (congrArg Subtype.val hxy))
    exact this
  obtain ⟨b, hb⟩ := ChartIso.exists_basis_extending hm _ hli
  set i : Fin (t + 1) := Fin.castLE (by omega) (Fin.last m) with hi
  have hbi : b i = A.form i0 := by
    rw [hi, hb]; simp [hκ]
  obtain ⟨ψ, hψ, h⟩ := ChartIso.exists_chartIso_of_eq b i (A.formPoly i0)
    (by rw [formPoly_eq_linForm, hbi]) (A.formPoly_mem i0)
  refine ⟨ψ, hψ, fun k => ?_⟩
  have hk : b (i.succAbove (Fin.castLE hm k)) = A.form (ι k) := by
    have : i.succAbove (Fin.castLE hm k) = Fin.castLE (by omega) (Fin.castSucc k) := by
      rw [Fin.succAbove_of_castSucc_lt]
      · ext; simp
      · simp [hi, Fin.lt_def]
    rw [this, hb]; simp [hκ]
  rw [h (Fin.castLE hm k) (A.formPoly (ι k)) (by rw [formPoly_eq_linForm, hk])
    (by simpa using A.formPoly_mem (ι k)), ratio_eq]

lemma mem_opensOf_iff (x : ProjSpace K t) (s : Finset (Fin (r + 1))) :
    x ∈ A.opensOf s ↔ ∀ i ∈ s, x ∈ A.chart i := by
  classical
  have hp : (x.asHomogeneousIdeal.toIdeal).IsPrime := x.isPrime
  have key := (Ideal.IsPrime.prod_mem_iff (s := s) (x := fun i => A.formPoly i)
    (p := x.asHomogeneousIdeal.toIdeal) (hp := hp))
  simp only [opensOf, chart, Proj.mem_basicOpen]
  change _ ∉ x.asHomogeneousIdeal.toIdeal ↔ _
  rw [key]
  push Not
  rfl

/-- The Zariski neighbourhood `V = D₊(ℓ_{i₀}) ∩ ⋂_{j ∉ I} D₊(ℓ_j)` of a point on exactly the
hyperplanes `I`. -/
noncomputable def nbhd (I : Finset (Fin (r + 1))) (i0 : Fin (r + 1)) : (ProjSpace K t).Opens := by
  classical exact A.opensOf (insert i0 Iᶜ)

/-- The open `D₊(∏_{i ∈ s} ℓ_i)` is affine for non-empty `s`. -/
lemma isAffine_opensOf (s : Finset (Fin (r + 1))) (hs : s.Nonempty) :
    IsAffine (A.opensOf s).toScheme := by
  have hmem : ∏ i ∈ s, A.formPoly i ∈ gradedPieces K t s.card := by
    have := MvPolynomial.IsHomogeneous.prod s A.formPoly (fun _ => 1)
      (fun i _ => A.formPoly_isHomogeneous i)
    simpa using this
  let e := Proj.basicOpenIsoSpec (gradedPieces K t) _ hmem (Finset.card_pos.2 hs)
  exact @IsAffine.of_isIso _ _ e.hom (Iso.isIso_hom e) _

lemma isAffine_nbhd (I : Finset (Fin (r + 1))) (i0 : Fin (r + 1)) :
    IsAffine (A.nbhd I i0).toScheme := by
  classical
  exact A.isAffine_opensOf _ ⟨i0, Finset.mem_insert_self _ _⟩

lemma nbhd_le_chart (I : Finset (Fin (r + 1))) (i0 : Fin (r + 1)) : A.nbhd I i0 ≤ A.chart i0 := by
  classical
  intro x hx
  exact (A.mem_opensOf_iff x _).1 hx i0 (Finset.mem_insert_self _ _)

lemma nbhd_le_chart' (I : Finset (Fin (r + 1))) (i0 j : Fin (r + 1)) (hj : j ∉ I) :
    A.nbhd I i0 ≤ A.chart j := by
  classical
  intro x hx
  exact (A.mem_opensOf_iff x _).1 hx j (Finset.mem_insert_of_mem (by simpa using hj))

lemma mem_nbhd (x : ProjSpace K t) (I : Finset (Fin (r + 1))) (i0 : Fin (r + 1))
    (h0 : x ∈ A.chart i0) (h : ∀ j ∉ I, x ∈ A.chart j) : x ∈ A.nbhd I i0 := by
  classical
  refine (A.mem_opensOf_iff x _).2 fun i hi => ?_
  rcases Finset.mem_insert.1 hi with rfl | hi
  · exact h0
  · exact h i (by simpa using hi)

open ProjectiveSpectrum in
lemma mem_chart_of_isUnit_germ (i i0 : Fin (r + 1)) (p : ProjSpace K t) (hp : p ∈ A.chart i0)
    (h : IsUnit ((ProjSpace K t).presheaf.germ (A.chart i0) p hp (A.ratio i i0))) :
    p ∈ A.chart i := by
  let ma : HomogeneousLocalization.Away (gradedPieces K t) (A.formPoly i0) :=
    HomogeneousLocalization.mk
      ⟨1, ⟨A.formPoly i, A.formPoly_mem i⟩, ⟨A.formPoly i0, A.formPoly_mem i0⟩, ⟨1, by simp⟩⟩
  have key := ConcreteCategory.congr_hom
    (ProjectiveSpectrum.Proj.awayToSection_germ (gradedPieces K t) (A.formPoly i0) p hp) ma
  have e : (ProjSpace K t).presheaf.germ (A.chart i0) p hp (A.ratio i i0) =
      (Proj.stalkIso' (gradedPieces K t) p).toCommRingCatIso.inv
        (HomogeneousLocalization.mapId (gradedPieces K t) (Submonoid.powers_le.mpr hp) ma) :=
    key
  rw [e] at h
  have h2 := (MulEquiv.isUnit_map (Proj.stalkIso' (gradedPieces K t) p).symm.toMulEquiv).1 h
  rw [← HomogeneousLocalization.isUnit_iff_isUnit_val] at h2
  haveI : p.asHomogeneousIdeal.toIdeal.IsPrime := p.isPrime
  change IsUnit (Localization.mk (A.formPoly i)
    (⟨A.formPoly i0, hp⟩ : p.asHomogeneousIdeal.toIdeal.primeCompl)) at h2
  rw [Localization.mk_eq_mk', IsLocalization.AtPrime.isUnit_mk'_iff] at h2
  exact h2


/-- The non-vanishing locus of `ℓ_i/ℓ_{i₀}` is `D₊(ℓ_i) ∩ D₊(ℓ_{i₀})`. -/
lemma basicOpen_ratio (i i0 : Fin (r + 1)) :
    (ProjSpace K t).basicOpen (A.ratio i i0) = A.chart i ⊓ A.chart i0 := by
  apply le_antisymm
  · intro p hp
    have hp0 : p ∈ A.chart i0 := Scheme.basicOpen_le _ _ hp
    exact ⟨A.mem_chart_of_isUnit_germ i i0 p hp0 ((Scheme.mem_basicOpen _ _ p hp0).1 hp), hp0⟩
  · have hW : A.chart i ⊓ A.chart i0 ≤ A.chart i0 := inf_le_right
    have hunit := A.isUnit_ratioOn (A.chart i ⊓ A.chart i0) i0 i hW inf_le_left
    have h1 := Scheme.basicOpen_of_isUnit _ hunit
    have h2 : (ProjSpace K t).basicOpen (A.ratioOn (A.chart i ⊓ A.chart i0) i0 hW i) =
        (A.chart i ⊓ A.chart i0) ⊓ (ProjSpace K t).basicOpen (A.ratio i i0) :=
      Scheme.basicOpen_res _ _ _
    rw [h1] at h2
    exact inf_eq_left.1 h2.symm

/-- On an open `V ⊂ D₊(ℓ_{i₀})`, the non-vanishing locus of the pulled back `ℓ_i/ℓ_{i₀}` is
`V ∩ D₊(ℓ_i)`. -/
lemma basicOpen_appLE_ratio (V : (ProjSpace K t).Opens) (i0 i : Fin (r + 1)) (hV : V ≤ A.chart i0) :
    V.toScheme.basicOpen (V.ι.appLE (A.chart i0) ⊤ (fun p _ => hV p.2) (A.ratio i i0)) =
      V.ι ⁻¹ᵁ A.chart i := by
  refine (Scheme.basicOpen_appLE V.ι ⊤ (A.chart i0) _ _).trans ?_
  rw [A.basicOpen_ratio]
  apply le_antisymm
  · intro p hp
    exact hp.2.1
  · intro p hp
    exact ⟨trivial, hp, hV p.2⟩

lemma mem_basicOpen_finset_prod {X : Scheme.{u}} {ι : Type*} (s : Finset ι) (f : ι → Γ(X, ⊤))
    (x : X) : x ∈ X.basicOpen (∏ k ∈ s, f k) ↔ ∀ k ∈ s, x ∈ X.basicOpen (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Scheme.basicOpen_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Scheme.basicOpen_mul, TopologicalSpace.Opens.mem_inf, ih]
    simp

open AffineSpace in
/-- The intersection `V ∩ U` in the coordinates of `φ`. -/
theorem preimage_opens_eq (I : Finset (Fin (r + 1))) (i0 : Fin (r + 1)) {m : ℕ} (hm : m ≤ t)
    (ι : Fin m → Fin (r + 1)) (hI : Finset.univ.image ι = I)
    (φ : (A.nbhd I i0).toScheme ⟶ 𝔸(ULift.{u} (Fin t); Spec (.of K)))
    (hφ : ∀ k, φ.appTop (coord (Spec (.of K)) ⟨Fin.castLE hm k⟩) =
        (A.nbhd I i0).ι.appLE (A.chart i0) ⊤ (fun p _ => (A.nbhd_le_chart I i0) p.2)
          (A.ratio (ι k) i0)) :
    (A.nbhd I i0).ι ⁻¹ᵁ A.opens = φ ⁻¹ᵁ (𝔸(ULift.{u} (Fin t); Spec (.of K))).basicOpen
        (∏ k : Fin m, coord (Spec (.of K)) ⟨Fin.castLE hm k⟩) := by
  classical
  rw [Scheme.preimage_basicOpen_top, map_prod]
  ext p
  simp only [SetLike.mem_coe, hφ]
  rw [mem_basicOpen_finset_prod]
  have hk : ∀ k, p ∈ (A.nbhd I i0).toScheme.basicOpen ((A.nbhd I i0).ι.appLE (A.chart i0) ⊤
      (fun p _ => (A.nbhd_le_chart I i0) p.2) (A.ratio (ι k) i0)) ↔ p.1 ∈ A.chart (ι k) := by
    intro k
    rw [A.basicOpen_appLE_ratio _ i0 (ι k) (A.nbhd_le_chart I i0)]
    rfl
  simp only [hk, Finset.mem_univ, true_implies]
  change p.1 ∈ A.opens ↔ _
  rw [opens, mem_opensOf_iff]
  constructor
  · intro h k
    exact h _ (Finset.mem_univ _)
  · intro h j _
    by_cases hj : j ∈ I
    · rw [← hI] at hj
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
      exact h k
    · exact A.nbhd_le_chart' I i0 j hj p.2

/-- The Kummer unit factors on `V ∩ U` as `(∏_k x_k^{e_{ι k}}) · u` with `x_k`
the restrictions of the ratios `ℓ_{ι k}/ℓ_{i₀}` and `u = ∏_{j ∉ I, j ≠ i₀} (ℓ_j/ℓ_{i₀})^{e_j}`
a unit on all of `V` (as `V ⊂ D₊(ℓ_j)`, `isUnit_ratioOn`). -/
theorem kummerUnit_factor (I : Finset (Fin (r + 1))) (i0 : Fin (r + 1)) (hi0 : i0 ∉ I) {m : ℕ}
    (ι : Fin m → Fin (r + 1)) (hι : Function.Injective ι) (hI : Finset.univ.image ι = I) :
    ∃ (xk : Fin m → Γ((A.nbhd I i0).toScheme, (A.nbhd I i0).ι ⁻¹ᵁ A.opens)ˣ)
      (u : Γ((A.nbhd I i0).toScheme, ⊤)ˣ),
      (∀ k, (xk k : Γ((A.nbhd I i0).toScheme, (A.nbhd I i0).ι ⁻¹ᵁ A.opens)) =
        (A.nbhd I i0).toScheme.presheaf.map (homOfLE le_top).op
          ((A.nbhd I i0).ι.appLE (A.chart i0) ⊤ (fun p _ => (A.nbhd_le_chart I i0) p.2)
            (A.ratio (ι k) i0))) ∧
      (A.nbhd I i0).ι.app A.opens (A.kummerUnit i0 : Γ(ProjSpace K t, A.opens)) =
        ((∏ k, xk k ^ A.exponent (ι k) :
          Γ((A.nbhd I i0).toScheme, (A.nbhd I i0).ι ⁻¹ᵁ A.opens)ˣ) :
          Γ((A.nbhd I i0).toScheme, (A.nbhd I i0).ι ⁻¹ᵁ A.opens)) *
        (A.nbhd I i0).toScheme.presheaf.map (homOfLE le_top).op (u : Γ((A.nbhd I i0).toScheme, ⊤)) := by
  classical
  set V := A.nbhd I i0 with hV
  have hV0 : V ≤ A.chart i0 := A.nbhd_le_chart I i0
  have key : ∀ (B : (ProjSpace K t).Opens) (hB : B ≤ A.chart i0) (s : Γ(ProjSpace K t, A.chart i0)),
      V.ι.app B ((ProjSpace K t).presheaf.map (homOfLE hB).op s) =
        V.toScheme.presheaf.map (homOfLE le_top).op
          (V.ι.appLE (A.chart i0) ⊤ (fun p _ => hV0 p.2) s) := by
    intro B hB s
    rw [Scheme.Hom.app_eq_appLE]
    have h1 := congr($(Scheme.Hom.map_appLE V.ι (U := B) (V := V.ι ⁻¹ᵁ B) (U' := A.chart i0)
      le_rfl (homOfLE hB).op) s)
    have h2 := congr($(Scheme.Hom.appLE_map V.ι (U := A.chart i0) (V := ⊤) (V' := V.ι ⁻¹ᵁ B)
      (fun p _ => hV0 p.2) (homOfLE le_top).op) s)
    exact h1.trans h2.symm
  -- the I-part
  let ρ : Γ(ProjSpace K t, A.opens) →* Γ(V.toScheme, V.ι ⁻¹ᵁ A.opens) :=
    (V.ι.app A.opens).hom.toMonoidHom
  let xk : Fin m → Γ(V.toScheme, V.ι ⁻¹ᵁ A.opens)ˣ := fun k =>
    Units.map ρ (A.isUnit_ratioOn A.opens i0 (ι k) (A.opens_le_chart i0)
      (A.opens_le_chart (ι k))).unit
  have hxk : ∀ k, (xk k : Γ(V.toScheme, V.ι ⁻¹ᵁ A.opens)) =
      V.toScheme.presheaf.map (homOfLE le_top).op
        (V.ι.appLE (A.chart i0) ⊤ (fun p _ => hV0 p.2) (A.ratio (ι k) i0)) := fun k =>
    key A.opens (A.opens_le_chart i0) _
  -- the other part
  let ρ' : Γ(ProjSpace K t, V) →* Γ(V.toScheme, ⊤) :=
    (V.ι.appLE V ⊤ (fun p _ => p.2)).hom.toMonoidHom
  let uj : Fin (r + 1) → Γ(V.toScheme, ⊤)ˣ := fun j =>
    if hj : j ∈ Iᶜ then
      Units.map ρ' (A.isUnit_ratioOn V i0 j hV0 (A.nbhd_le_chart' I i0 j (by simpa using hj))).unit
    else 1
  have huj : ∀ j ∈ Iᶜ, (uj j : Γ(V.toScheme, ⊤)) =
      V.ι.appLE (A.chart i0) ⊤ (fun p _ => hV0 p.2) (A.ratio j i0) := by
    intro j hj
    simp only [uj, dif_pos hj]
    have := congr($(Scheme.Hom.map_appLE V.ι (U := V) (V := ⊤) (U' := A.chart i0)
      (fun p _ => p.2) (homOfLE hV0).op) (A.ratio j i0))
    exact this
  let res : Γ(V.toScheme, ⊤) →* Γ(V.toScheme, V.ι ⁻¹ᵁ A.opens) :=
    (V.toScheme.presheaf.map (homOfLE le_top).op).hom.toMonoidHom
  refine ⟨xk, ∏ j ∈ Iᶜ.erase i0, uj j ^ A.exponent j, hxk, ?_⟩
  have hdisj : Disjoint (Finset.univ.image ι) (Iᶜ.erase i0) := by
    rw [hI, Finset.disjoint_left]
    intro a ha hb
    simp [ha] at hb
  have hsplit : Finset.univ.erase i0 = Finset.univ.image ι ∪ Iᶜ.erase i0 := by
    ext a
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, hI,
      Finset.mem_compl]
    by_cases ha : a ∈ I <;> by_cases h0 : a = i0 <;> simp_all
  have hU : Units.map res (∏ j ∈ Iᶜ.erase i0, uj j ^ A.exponent j) =
      ∏ j ∈ Iᶜ.erase i0, Units.map ρ (A.isUnit_ratioOn A.opens i0 j (A.opens_le_chart i0)
        (A.opens_le_chart j)).unit ^ A.exponent j := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [map_zpow (Units.map res)]
    congr 1
    ext
    have hjI : j ∈ Iᶜ := (Finset.mem_erase.1 hj).2
    change res (uj j : Γ(V.toScheme, ⊤)) = _
    rw [huj j hjI]
    exact (key A.opens (A.opens_le_chart i0) _).symm
  have hK : Units.map ρ (A.kummerUnit i0) =
      (∏ k, xk k ^ A.exponent (ι k)) *
        Units.map res (∏ j ∈ Iᶜ.erase i0, uj j ^ A.exponent j) := by
    rw [hU, kummerUnit, map_prod, hsplit, Finset.prod_union hdisj,
      Finset.prod_image (fun a _ b _ h => hι h)]
    simp only [map_zpow (Units.map ρ)]
    rfl
  have := congrArg (fun z : Γ(V.toScheme, V.ι ⁻¹ᵁ A.opens)ˣ => (z : Γ(V.toScheme, V.ι ⁻¹ᵁ A.opens))) hK
  rw [Units.val_mul] at this
  exact this

open AffineSpace in
/-- **Étale-local coordinates at a boundary point.**  Let `x ∈ ℙ^t` lie on exactly the hyperplanes
`H_i`, `i ∈ I = A.boundaryIdx x`, with `|I| = m ≤ t`.  Then there are `i₀ ∉ I` and an open
neighbourhood `V ∋ x` (so `V ⟶ ℙ^t` is an étale neighbourhood of `x`; `V ⊂ D₊(ℓ_j)` for all
`j ∉ I`) with an étale map `φ : V ⟶ 𝔸^t` such that
* the first `m` coordinates of `φ` are `ℓ_{ι k}/ℓ_{i₀}` where `ι : Fin m ≃ I`;
* `V ∩ U = φ⁻¹(𝔾_m^m × 𝔸^{t-m})`;
* on `V ∩ U` the Kummer unit factors as `g = (∏_k x_k^{e_{ι k}}) · u` with `u` a unit on `V`.
As all `e_i` are odd, `L|_{V∩U} ≅ (⊠_k L_χ(x_k)) ⊗ M` with `M` the (lisse on `V`) Kummer sheaf
of `u`. -/
theorem exists_localCoordinates (x : ProjSpace K t) (hI : (A.boundaryIdx x).card ≤ t) :
    ∃ (i0 : Fin (r + 1)) (_ : i0 ∉ A.boundaryIdx x) (V : (ProjSpace K t).Opens) (_ : x ∈ V)
      (hV : V ≤ A.chart i0) (_ : ∀ j ∉ A.boundaryIdx x, V ≤ A.chart j) (_ : IsAffine V.toScheme)
      (φ : V.toScheme ⟶ 𝔸(ULift.{u} (Fin t); Spec (.of K))) (_ : Etale φ)
      (ι : Fin (A.boundaryIdx x).card → Fin (r + 1)) (_ : Function.Injective ι)
      (_ : Finset.univ.image ι = A.boundaryIdx x),
      (∀ k, φ.appTop (coord (Spec (.of K)) ⟨Fin.castLE hI k⟩) =
        V.ι.appLE (A.chart i0) ⊤ (fun p _ => hV p.2) (A.ratio (ι k) i0)) ∧
      V.ι ⁻¹ᵁ A.opens = φ ⁻¹ᵁ (𝔸(ULift.{u} (Fin t); Spec (.of K))).basicOpen
        (∏ k : Fin (A.boundaryIdx x).card, coord (Spec (.of K)) ⟨Fin.castLE hI k⟩) ∧
      ∃ (xk : Fin (A.boundaryIdx x).card → Γ(V.toScheme, V.ι ⁻¹ᵁ A.opens)ˣ)
        (u : Γ(V.toScheme, ⊤)ˣ),
        (∀ k, (xk k : Γ(V.toScheme, V.ι ⁻¹ᵁ A.opens)) =
          V.toScheme.presheaf.map (homOfLE le_top).op
            (φ.appTop (coord (Spec (.of K)) ⟨Fin.castLE hI k⟩))) ∧
        V.ι.app A.opens (A.kummerUnit i0 : Γ(ProjSpace K t, A.opens)) =
          ((∏ k, xk k ^ A.exponent (ι k) : Γ(V.toScheme, V.ι ⁻¹ᵁ A.opens)ˣ) :
            Γ(V.toScheme, V.ι ⁻¹ᵁ A.opens)) *
          V.toScheme.presheaf.map (homOfLE le_top).op (u : Γ(V.toScheme, ⊤)) := by
  have hcard : (A.boundaryIdx x).card < Fintype.card (Fin (r + 1)) := by
    have := A.le_r
    simp only [Fintype.card_fin]; omega
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := A.boundaryIdx x) (t := Finset.univ) (by simpa using hcard)
  have hi0' : i0 ∉ A.boundaryIdx x := hi0
  have hmem : ∀ j, j ∉ A.boundaryIdx x → x ∈ A.chart j := by
    intro j hj
    classical
    simpa [boundaryIdx, opensOf_singleton] using hj
  set ι : Fin (A.boundaryIdx x).card → Fin (r + 1) :=
    fun k => ((A.boundaryIdx x).equivFin.symm k).1 with hιdef
  have hinj : Function.Injective ι := fun a b h =>
    (A.boundaryIdx x).equivFin.symm.injective (Subtype.ext h)
  have himg : Finset.univ.image ι = A.boundaryIdx x := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact ((A.boundaryIdx x).equivFin.symm k).2
    · intro hj; exact ⟨(A.boundaryIdx x).equivFin ⟨j, hj⟩, by simp [hιdef]⟩
  have hne : ∀ k, ι k ≠ i0 := fun k h =>
    hi0' (h ▸ ((A.boundaryIdx x).equivFin.symm k).2)
  obtain ⟨ψ, hψiso, hψ⟩ := A.exists_chartIso i0 hI ι hinj hne
  let g1 : (A.nbhd (A.boundaryIdx x) i0).toScheme ⟶ (A.chart i0).toScheme :=
    Scheme.homOfLE _ (A.nbhd_le_chart _ i0)
  have hcoord : ∀ k, (g1 ≫ ψ).appTop (coord (Spec (.of K)) ⟨Fin.castLE hI k⟩) =
      (A.nbhd (A.boundaryIdx x) i0).ι.appLE (A.chart i0) ⊤
        (fun p _ => (A.nbhd_le_chart _ i0) p.2) (A.ratio (ι k) i0) := by
    intro k
    rw [Scheme.Hom.comp_appTop]
    simp only [CategoryTheory.comp_apply, hψ]
    have hv : (A.nbhd (A.boundaryIdx x) i0).ι = g1 ≫ (A.chart i0).ι :=
      (Scheme.homOfLE_ι _ _).symm
    have := Scheme.Hom.appLE_comp_appLE g1 (A.chart i0).ι (A.chart i0) ⊤ ⊤
      (fun p _ => p.2) (fun p _ => trivial)
    have h2 : ∀ {X Y : Scheme.{u}} (f f' : X ⟶ Y) (h : f = f') (U : Y.Opens) (V : X.Opens)
        (e : V ≤ f ⁻¹ᵁ U), f.appLE U V e = f'.appLE U V (h ▸ e) := by
      intro X Y f f' h U V e; subst h; rfl
    have h4 := h2 _ _ hv (A.chart i0) ⊤
        (by exact fun p _ => (A.nbhd_le_chart (A.boundaryIdx x) i0) p.2)
    rw [h4, ← this]
    rfl
  refine ⟨i0, hi0', A.nbhd (A.boundaryIdx x) i0, A.mem_nbhd x _ i0 (hmem i0 hi0') hmem,
    A.nbhd_le_chart _ i0, fun j hj => A.nbhd_le_chart' _ i0 j hj, A.isAffine_nbhd _ i0, g1 ≫ ψ, ?_, ι, hinj, himg,
    hcoord, A.preimage_opens_eq _ i0 hI ι himg (g1 ≫ ψ) hcoord, ?_⟩
  · haveI := hψiso
    infer_instance
  · obtain ⟨xk, u, hxk, hu⟩ := A.kummerUnit_factor (A.boundaryIdx x) i0 hi0' ι hinj himg
    refine ⟨xk, u, fun k => ?_, hu⟩
    rw [hxk k, ← hcoord k]
