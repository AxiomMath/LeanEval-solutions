module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ULABase
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.VanishingCyclesShift
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordSquareRetract
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.InftyChartData
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.InftyChartAlg
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.OpenClosedTriangle
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordSquareOnRetract

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Universal local acyclicity of the pencil (Sawin–Shusterman, Lemmas 2.4 and 2.5): coordinate model and charts

Continuation of `ULABase.lean`: the coordinate model (`ula_coordinate_model`, `ula_coordinate_model_on`),
the SNC charts `PencilChart` / `PencilChartPre` of the compactified pencil and their existence.
-/

@[expose] public noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

namespace ChowlaDraft.Pencil

section CoordinateModel

/-- **`j_! L_{x₁⋯x_r}` is a retract of `π_* Λ`** (`ℓ` odd, `2` invertible). The group `(ℤ/2)^r` acts on
`π_* Λ` through the deck involutions `x_i ↦ -x_i`; the idempotent `e = ∏_i (1 - σ_i)/2` (`2` invertible in
`ℤ/ℓ`) cuts out a summand whose restriction to the torus is the Kummer sheaf of `x₁ ⋯ x_r` (the cover
`y² = x₁⋯x_r` is the quotient of the `(ℤ/2)^r`-torsor by the kernel of the product character) and whose
stalks on the coordinate hyperplanes vanish (at a point with `x_i = 0`, `σ_i` fixes the fibre, so
`(1 - σ_i)/2` acts by `0`); hence the summand is `j_! L`, i.e. isomorphic to any `K` with
`IsExtensionByZero j K L`. -/
theorem exists_retract_coordSquare (R : Type u) [CommRing R] (r : ℕ) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (hℓ : IsUnit (ℓ : R)) (h2 : IsUnit (2 : R))
    (K : smallEtaleDerivedCategory (Spec (CommRingCat.of (MvPolynomial (Fin r) R))))
    (hK : IsExtensionByZero
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r)))) K
      (kummerSheafComplex (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (coordProd R r)) ℓ)) :
    ∃ (i : K ⟶ (smallEtaleDerivedPushforwardAb (coordSquare R r)).obj
        (smallEtaleConstantZModComplex _ ℓ))
      (p : (smallEtaleDerivedPushforwardAb (coordSquare R r)).obj
        (smallEtaleConstantZModComplex _ ℓ) ⟶ K), i ≫ p = 𝟙 K := by
  exact exists_retract_coordSquare' R r ℓ hℓ2 hℓ h2 K hK

/-- `𝔸^r_R ⟶ Spec R` is smooth. -/
theorem smooth_affineSpace_toSpec (R : Type u) [CommRing R] (r : ℕ) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin r) R)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.2 ((Algebra.smooth_iff R (MvPolynomial (Fin r) R)).2
    ⟨inferInstance, inferInstance⟩)

/-- `π` is a morphism over `Spec R`. -/
theorem coordSquare_comp (R : Type u) [CommRing R] (r : ℕ) :
    coordSquare R r ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin r) R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin r) R))) := by
  rw [coordSquare, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext ?_
  ext a
  simp

/-- **The coordinate model.** For a ring `R` with `ℓ` (odd) and `2` invertible, `𝔸^r_R → Spec R` is
universally locally acyclic relative to `j_! L`, `j : 𝔾_m^r_R ⊂ 𝔸^r_R` the complement of the coordinate
hyperplanes and `L` the Kummer sheaf of `x₁ ⋯ x_r`.
Proof: `j_! L` is a retract of `π_* Λ` (`exists_retract_coordSquare`), `π` is finite and `π ≫ pr` is the
smooth `pr` (so `Λ` is ULA for it), finite pushforward preserves ULA. (No Künneth formula needed.) -/
theorem ula_coordinate_model (R : Type u) [CommRing R] (r : ℕ) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (hℓ : IsUnit (ℓ : R)) (h2 : IsUnit (2 : R))
    (K : smallEtaleDerivedCategory (Spec (CommRingCat.of (MvPolynomial (Fin r) R))))
    (hK : IsExtensionByZero
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r)))) K
      (kummerSheafComplex (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (coordProd R r)) ℓ)) :
    IsUniversallyLocallyAcyclicRelative
      (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin r) R)))) K := by
  obtain ⟨i, p, hip⟩ := exists_retract_coordSquare R r ℓ hℓ2 hℓ h2 K hK
  haveI := isFinite_coordSquare R r
  haveI := smooth_affineSpace_toSpec R r
  have hsm : IsUniversallyLocallyAcyclicRelative
      (coordSquare R r ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin r) R))))
      (smallEtaleConstantZModComplex _ ℓ) := by
    rw [coordSquare_comp]
    refine isUniversallyLocallyAcyclicRelative_const_of_smooth _ ℓ fun s => ?_
    have := hℓ.map (((Spec (CommRingCat.of R)).presheaf.germ ⊤ s trivial).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)
    simpa using this
  exact isUniversallyLocallyAcyclicRelative_of_retract _ i p hip
    (isUniversallyLocallyAcyclicRelative_pushforward_of_isFinite _ _ _ hsm)

end CoordinateModel

section Pencil

variable (k : Type u) [Field k] [DecidableEq k] (f g : k[X]) (t : ℕ)

/-- The good locus `B°` is an open subscheme (the complement of finitely many lines through `0`, Lemma 2.4;
needs `exists_finset_lines_goodLocus`); it contains the monic point `(0, 1)`. -/
theorem exists_goodOpen [IsAlgClosed k] (hg : g ≠ 0) : ∃ V : (pencilBase k).Opens, IsGoodOpen k f g t V := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_lines_goodLocus f hg t
  let L : k × k → BaseRing k := fun v => MvPolynomial.C v.2 * MvPolynomial.X 0 - MvPolynomial.C v.1 * MvPolynomial.X 1
  let P : BaseRing k := ∏ v ∈ s.filter (· ≠ 0), L v
  let W : Set (PrimeSpectrum (BaseRing k)) :=
    (PrimeSpectrum.basicOpen P : Set _) ∩
      ((PrimeSpectrum.basicOpen (MvPolynomial.X 0 : BaseRing k) : Set _) ∪
        (PrimeSpectrum.basicOpen (MvPolynomial.X 1 : BaseRing k) : Set _))
  have hW : IsOpen W :=
    (PrimeSpectrum.basicOpen P).isOpen.inter
      ((PrimeSpectrum.basicOpen _).isOpen.union (PrimeSpectrum.basicOpen _).isOpen)
  refine ⟨⟨W, hW⟩, fun c => ?_⟩
  let q : PrimeSpectrum (BaseRing k) :=
    ⟨RingHom.ker (MvPolynomial.eval ![c.1, c.2] : BaseRing k →+* k), RingHom.ker_isPrime _⟩
  have hmem : ∀ a : BaseRing k, q ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum (BaseRing k)))
      ↔ MvPolynomial.eval ![c.1, c.2] a ≠ 0 := by
    intro a
    show a ∉ RingHom.ker (MvPolynomial.eval ![c.1, c.2] : BaseRing k →+* k) ↔ _
    simp [RingHom.mem_ker]
  have hL : ∀ v, MvPolynomial.eval ![c.1, c.2] (L v) = v.2 * c.1 - v.1 * c.2 := by
    intro v; simp [L]
  have hP : MvPolynomial.eval ![c.1, c.2] P = ∏ v ∈ s.filter (· ≠ 0), (v.2 * c.1 - v.1 * c.2) := by
    simp [P, map_prod, hL]
  suffices H : q ∈ W ↔ c ∈ goodLocus f g t from H
  simp only [W, Set.mem_inter_iff, Set.mem_union, hmem, hP]
  have hne : (c ≠ 0) ↔ (c.1 ≠ 0 ∨ c.2 ≠ 0) := by
    rw [Ne, Prod.ext_iff, not_and_or]; rfl
  try simp only [MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [← hne]
  constructor
  · rintro ⟨hP0, hc⟩
    refine ⟨hc, ?_⟩
    have hg' : ¬IsBadParam f g t c ↔ _ := (and_iff_right hc).symm.trans (hs c hc)
    rw [hg']
    intro v hv μ hμ
    by_cases hv0 : v = 0
    · subst hv0; apply hc; simpa using hμ
    · apply hP0
      rw [Finset.prod_eq_zero_iff]
      exact ⟨v, Finset.mem_filter.2 ⟨hv, hv0⟩, by rw [hμ]; simp; ring⟩
  · rintro ⟨hc, hgood⟩
    refine ⟨?_, hc⟩
    have hg' : ¬IsBadParam f g t c ↔ _ := (and_iff_right hc).symm.trans (hs c hc)
    rw [hg'] at hgood
    rw [Finset.prod_ne_zero_iff]
    intro v hv hz
    obtain ⟨hvs, hv0⟩ := Finset.mem_filter.1 hv
    by_cases h1 : v.1 = 0
    · have h2 : v.2 ≠ 0 := fun h2 => hv0 (Prod.ext h1 h2)
      rw [h1, zero_mul, sub_zero] at hz
      have hc1 : c.1 = 0 := (mul_eq_zero.1 hz).resolve_left h2
      refine hgood v hvs (c.2 / v.2) (Prod.ext ?_ ?_)
      · simp [hc1, h1]
      · simp [h2]
    · refine hgood v hvs (c.1 / v.1) (Prod.ext ?_ ?_)
      · simp [h1]
      · simp only [Prod.smul_snd, smul_eq_mul]
        field_simp
        linear_combination (-1 : k) * hz

/-- **`j_{I!} L_I` is a retract of `π_{I*} Λ`** (`ℓ` odd, `2` invertible). Same proof as
`exists_retract_coordSquare`, with the group `(ℤ/2)^I` and the idempotent `e_I = ∏_{i∈I} (1 - σ_i)/2`;
the summand is `j_{I!} L_I` (uniqueness of extension by zero). -/
theorem exists_retract_coordSquareOn (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r)) (ℓ : ℕ)
    [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hℓ : IsUnit (ℓ : R)) (h2 : IsUnit (2 : R))
    (K : smallEtaleDerivedCategory (Spec (CommRingCat.of (MvPolynomial (Fin r) R))))
    (hK : IsExtensionByZero
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R)
        (Localization.Away (coordProdOn R r I))))) K
      (kummerSheafComplex (algebraMap (MvPolynomial (Fin r) R)
        (Localization.Away (coordProdOn R r I)) (coordProdOn R r I)) ℓ)) :
    ∃ (i : K ⟶ (smallEtaleDerivedPushforwardAb (coordSquareOn R r I)).obj
        (smallEtaleConstantZModComplex _ ℓ))
      (p : (smallEtaleDerivedPushforwardAb (coordSquareOn R r I)).obj
        (smallEtaleConstantZModComplex _ ℓ) ⟶ K), i ≫ p = 𝟙 K := by
  exact exists_retract_coordSquareOn' R r I ℓ hℓ2 hℓ h2 K hK

/-- `π_I` is a morphism over `Spec R`. -/
theorem coordSquareOn_comp (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r)) :
    coordSquareOn R r I ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin r) R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin r) R))) := by
  rw [coordSquareOn, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext ?_
  ext a
  simp

/-- The coordinate-model statement in dimension `r`: for `I ⊆ S ⊆ Fin r`, any `K` that is the extension by
zero from the open `{∏_{i∈S} x_i ≠ 0} ⊂ 𝔸^r_R` of the Kummer sheaf of `∏_{i∈I} x_i` is ULA over `Spec R`. -/
def CoordModelStmt (R : Type u) [CommRing R] (r : ℕ) (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (I S : Finset (Fin r)), I ⊆ S →
    ∀ K : smallEtaleDerivedCategory (Spec (CommRingCat.of (MvPolynomial (Fin r) R))),
      IsExtensionByZero
        (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R)
          (Localization.Away (coordProdOn R r S))))) K
        (kummerSheafComplex (algebraMap (MvPolynomial (Fin r) R)
          (Localization.Away (coordProdOn R r S)) (coordProdOn R r I)) ℓ) →
      IsUniversallyLocallyAcyclicRelative
        (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin r) R)))) K

/-- **Base case (`S = I`)**: `M = j_{I!} L_I` is ULA. `M` is a retract of `π_{I*}Λ`, `π_I` the squaring of the
`I`-coordinates (generalise `exists_retract_coordSquare`, `isFinite_coordSquare`, `coordSquare_comp`;
the proof of `ula_coordinate_model` goes through verbatim). -/
theorem ula_coordinate_model_base (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r)) (ℓ : ℕ)
    [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hℓ : IsUnit (ℓ : R)) (h2 : IsUnit (2 : R))
    (K : smallEtaleDerivedCategory (Spec (CommRingCat.of (MvPolynomial (Fin r) R))))
    (hK : IsExtensionByZero
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R)
        (Localization.Away (coordProdOn R r I))))) K
      (kummerSheafComplex (algebraMap (MvPolynomial (Fin r) R)
        (Localization.Away (coordProdOn R r I)) (coordProdOn R r I)) ℓ)) :
    IsUniversallyLocallyAcyclicRelative
      (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin r) R)))) K := by
  obtain ⟨i, p, hip⟩ := exists_retract_coordSquareOn R r I ℓ hℓ2 hℓ h2 K hK
  haveI := isFinite_coordSquareOn R r I
  haveI := smooth_affineSpace_toSpec R r
  have hsm : IsUniversallyLocallyAcyclicRelative
      (coordSquareOn R r I ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin r) R))))
      (smallEtaleConstantZModComplex _ ℓ) := by
    rw [coordSquareOn_comp]
    refine isUniversallyLocallyAcyclicRelative_const_of_smooth _ ℓ fun s => ?_
    have := hℓ.map (((Spec (CommRingCat.of R)).presheaf.germ ⊤ s trivial).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)
    simpa using this
  exact isUniversallyLocallyAcyclicRelative_of_retract _ i p hip
    (isUniversallyLocallyAcyclicRelative_pushforward_of_isFinite _ _ _ hsm)

/-- Restriction of coordinates to the hyperplane `x_j = 0`: `R[x_0..x_r] → R[x_0..x_{r-1}]` sending `x_j ↦ 0`
and `x_{j.succAbove i} ↦ x_i`. -/
def coordRestrict (R : Type u) [CommRing R] (r : ℕ) (j : Fin (r + 1)) :
    MvPolynomial (Fin (r + 1)) R →ₐ[R] MvPolynomial (Fin r) R :=
  MvPolynomial.aeval (fun i => Fin.insertNth (α := fun _ => MvPolynomial (Fin r) R) j (0 : MvPolynomial (Fin r) R)
    (fun i' => (MvPolynomial.X i' : MvPolynomial (Fin r) R)) i)

lemma coordRestrict_surjective (R : Type u) [CommRing R] (r : ℕ) (j : Fin (r + 1)) :
    Function.Surjective (coordRestrict R r j) := by
  let s : MvPolynomial (Fin r) R →ₐ[R] MvPolynomial (Fin (r + 1)) R :=
    MvPolynomial.aeval (fun i' => MvPolynomial.X (j.succAbove i'))
  have : (coordRestrict R r j).comp s = AlgHom.id R _ := by
    refine MvPolynomial.algHom_ext fun i' => ?_
    simp [coordRestrict, s]
  intro y
  exact ⟨s y, by simpa using congrArg (fun φ => φ y) this⟩

/-- The closed immersion `𝔸^r_R ≅ {x_j = 0} ⊂ 𝔸^{r+1}_R`. -/
def coordHyperplane (R : Type u) [CommRing R] (r : ℕ) (j : Fin (r + 1)) :
    Spec (CommRingCat.of (MvPolynomial (Fin r) R)) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin (r + 1)) R)) :=
  Spec.map (CommRingCat.ofHom (coordRestrict R r j).toRingHom)

instance isClosedImmersion_coordHyperplane (R : Type u) [CommRing R] (r : ℕ) (j : Fin (r + 1)) :
    IsClosedImmersion (coordHyperplane R r j) :=
  IsClosedImmersion.spec_of_surjective _ (coordRestrict_surjective R r j)

instance isFinite_coordHyperplane (R : Type u) [CommRing R] (r : ℕ) (j : Fin (r + 1)) :
    IsFinite (coordHyperplane R r j) :=
  (IsClosedImmersion.iff_isFinite_and_mono _).1 inferInstance |>.1

lemma coordHyperplane_comp (R : Type u) [CommRing R] (r : ℕ) (j : Fin (r + 1)) :
    coordHyperplane R r j ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin (r + 1)) R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin r) R))) := by
  rw [coordHyperplane, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (by ext x; simp)

section HyperplaneRange

variable (R : Type u) [CommRing R] (r : ℕ) (j : Fin (r + 1))

lemma coordRestrict_X_self : coordRestrict R r j (MvPolynomial.X j) = 0 := by
  simp [coordRestrict]

lemma ker_coordRestrict :
    RingHom.ker (coordRestrict R r j).toRingHom = Ideal.span {(MvPolynomial.X j : MvPolynomial (Fin (r + 1)) R)} := by
  apply le_antisymm
  · intro f hf
    let s : MvPolynomial (Fin r) R →ₐ[R] MvPolynomial (Fin (r + 1)) R :=
      MvPolynomial.aeval (fun i' => MvPolynomial.X (j.succAbove i'))
    let mk := Ideal.Quotient.mkₐ R (Ideal.span {(MvPolynomial.X j : MvPolynomial (Fin (r + 1)) R)})
    have h1 : mk.comp (s.comp (coordRestrict R r j)) = mk := by
      refine MvPolynomial.algHom_ext fun i => ?_
      obtain rfl | ⟨i', rfl⟩ := Fin.eq_self_or_eq_succAbove j i
      · simp [mk, coordRestrict_X_self, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton_self]
      · simp [mk, s, coordRestrict]
    have hf' : coordRestrict R r j f = 0 := hf
    have := congrArg (fun m => m f) h1
    simp only [AlgHom.comp_apply, hf', map_zero] at this
    exact (Ideal.Quotient.eq_zero_iff_mem.1 this.symm)
  · rw [Ideal.span_le]
    intro f hf
    rw [Set.mem_singleton_iff.1 hf]
    exact coordRestrict_X_self R r j

lemma range_awayMap_base {A : Type u} [CommRing A] (a : A) :
    Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))).base =
      (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) :=
  PrimeSpectrum.localization_away_comap_range (Localization.Away a) a

lemma range_coordHyperplane_base :
    Set.range (coordHyperplane R r j).base =
      (Set.range (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (r + 1)) R)
        (Localization.Away (MvPolynomial.X j : MvPolynomial (Fin (r + 1)) R))))).base)ᶜ := by
  rw [range_awayMap_base]
  have h2 : Set.range (PrimeSpectrum.comap (coordRestrict R r j).toRingHom) =
      PrimeSpectrum.zeroLocus (RingHom.ker (coordRestrict R r j).toRingHom) :=
    range_comap_of_surjective _ _ (coordRestrict_surjective R r j)
  change Set.range (PrimeSpectrum.comap (coordRestrict R r j).toRingHom) = _
  rw [h2, ker_coordRestrict]
  rw [PrimeSpectrum.zeroLocus_span, PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
  exact (compl_compl (PrimeSpectrum.zeroLocus {(MvPolynomial.X j : MvPolynomial (Fin (r + 1)) R)})).symm

end HyperplaneRange

lemma specHom_Spec_map_aux {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (x : A) :
    specHom (Spec.map (CommRingCat.ofHom φ)) x = (Scheme.ΓSpecIso (CommRingCat.of B)).inv (φ x) := by
  have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
  unfold specHom
  rw [← this]
  rfl

lemma specHom_id_aux {A : Type u} [CommRing A] (x : A) :
    specHom (𝟙 (Spec (CommRingCat.of A))) x = (Scheme.ΓSpecIso (CommRingCat.of A)).inv x := rfl

section HyperplaneMaps

variable (R : Type u) [CommRing R] (r : ℕ) (S : Finset (Fin (r + 1))) (j : Fin (r + 1))

lemma coordProdOn_eq_X_mul (hjS : j ∈ S) :
    coordProdOn R (r + 1) S = MvPolynomial.X j * coordProdOn R (r + 1) (S.erase j) :=
  (Finset.mul_prod_erase S _ hjS).symm

/-- The comparison `R[x][1/∏_{S∖j}] → R[x][1/∏_S]`. -/
noncomputable def awayEraseToAway (hjS : j ∈ S) :
    Localization.Away (coordProdOn R (r + 1) (S.erase j)) →+* Localization.Away (coordProdOn R (r + 1) S) :=
  IsLocalization.Away.lift (coordProdOn R (r + 1) (S.erase j))
    (g := algebraMap (MvPolynomial (Fin (r + 1)) R) (Localization.Away (coordProdOn R (r + 1) S)))
    (isUnit_of_mul_isUnit_right (x := algebraMap _ (Localization.Away (coordProdOn R (r + 1) S))
      (MvPolynomial.X j : MvPolynomial (Fin (r + 1)) R)) (by
        rw [← map_mul, ← coordProdOn_eq_X_mul R r S j hjS]
        exact IsLocalization.Away.algebraMap_isUnit _))

lemma awayEraseToAway_comp (hjS : j ∈ S) (c : MvPolynomial (Fin (r + 1)) R) :
    awayEraseToAway R r S j hjS (algebraMap _ _ c) =
      algebraMap (MvPolynomial (Fin (r + 1)) R) (Localization.Away (coordProdOn R (r + 1) S)) c :=
  IsLocalization.lift_eq _ _

/-- The comparison `R[x][1/x_j] → R[x][1/∏_S]`. -/
noncomputable def awayXToAway (hjS : j ∈ S) :
    Localization.Away (MvPolynomial.X j : MvPolynomial (Fin (r + 1)) R) →+*
      Localization.Away (coordProdOn R (r + 1) S) :=
  IsLocalization.Away.lift (MvPolynomial.X j : MvPolynomial (Fin (r + 1)) R)
    (g := algebraMap (MvPolynomial (Fin (r + 1)) R) (Localization.Away (coordProdOn R (r + 1) S)))
    (isUnit_of_mul_isUnit_left (y := algebraMap _ (Localization.Away (coordProdOn R (r + 1) S))
      (coordProdOn R (r + 1) (S.erase j))) (by
        rw [← map_mul, ← coordProdOn_eq_X_mul R r S j hjS]
        exact IsLocalization.Away.algebraMap_isUnit _))

lemma awayXToAway_comp (hjS : j ∈ S) (c : MvPolynomial (Fin (r + 1)) R) :
    awayXToAway R r S j hjS (algebraMap _ _ c) =
      algebraMap (MvPolynomial (Fin (r + 1)) R) (Localization.Away (coordProdOn R (r + 1) S)) c :=
  IsLocalization.lift_eq _ _

lemma range_awayMap_mul_base (hjS : j ∈ S) :
    Set.range (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (r + 1)) R)
      (Localization.Away (coordProdOn R (r + 1) S))))).base =
    Set.range (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (r + 1)) R)
      (Localization.Away (MvPolynomial.X j : MvPolynomial (Fin (r + 1)) R))))).base ∩
    Set.range (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (r + 1)) R)
      (Localization.Away (coordProdOn R (r + 1) (S.erase j)))))).base := by
  rw [range_awayMap_base, range_awayMap_base, range_awayMap_base, coordProdOn_eq_X_mul R r S j hjS]
  rw [PrimeSpectrum.basicOpen_mul]
  rfl

end HyperplaneMaps

/-- **ULA is closed under cones (two out of three).** If `T` is a distinguished triangle in `D(X_ét)`
and `f : X ⟶ S` is ULA relative to `T.obj₂` and `T.obj₃`, then also relative to `T.obj₁`.
Proof: `α_{K,x,t}` is a natural transformation between triangulated functors (stalk, pullback to the
variety of vanishing cycles, derived sections), so the five lemma applies to the morphism of long exact
sequences. -/
theorem isUniversallyLocallyAcyclicRelative_of_distTriang {X S : Scheme.{u}} (f : X ⟶ S)
    (T : Pretriangulated.Triangle (smallEtaleDerivedCategory X))
    (hT : T ∈ Pretriangulated.distinguishedTriangles)
    (h₂ : IsUniversallyLocallyAcyclicRelative f T.obj₂)
    (h₃ : IsUniversallyLocallyAcyclicRelative f T.obj₃) :
    IsUniversallyLocallyAcyclicRelative f T.obj₁ := by
  intro S' g B hX' hS' x t
  have hT' := (smallEtaleDerivedPullbackAb (pullback.fst f g)).map_distinguished T hT
  have h2 := h₂ S' g B hX' hS' x t
  have h3 := h₃ S' g B hX' hS' x t
  rw [vanishingCyclesFibreMap_eq] at h2 h3 ⊢
  exact isIso_vanishingCyclesMap_app_obj₁_of_distTriang B _ hX' x _ _ hT' h2 h3

/-- **Open–closed triangle for the coordinate hyperplane.** If `K` is the extension by zero from `{∏_S x ≠ 0}`
of `L` and `K'` the extension by zero from `{∏_{S∖j} x ≠ 0}` of the same Kummer sheaf, then there is a
distinguished triangle `K → K' → i_* i^* K' → K[1]` (`i = coordHyperplane`). -/
theorem exists_distTriang_coordHyperplane (R : Type u) [CommRing R] (r : ℕ) (ℓ : ℕ) [Fact ℓ.Prime]
    (I S : Finset (Fin (r + 1))) (hIS : I ⊆ S) (j : Fin (r + 1)) (hjS : j ∈ S)
    (K K' : smallEtaleDerivedCategory (Spec (CommRingCat.of (MvPolynomial (Fin (r + 1)) R))))
    (hK : IsExtensionByZero
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (r + 1)) R)
        (Localization.Away (coordProdOn R (r + 1) S))))) K
      (kummerSheafComplex (algebraMap (MvPolynomial (Fin (r + 1)) R)
        (Localization.Away (coordProdOn R (r + 1) S)) (coordProdOn R (r + 1) I)) ℓ))
    (hK' : IsExtensionByZero
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (r + 1)) R)
        (Localization.Away (coordProdOn R (r + 1) (S.erase j)))))) K'
      (kummerSheafComplex (algebraMap (MvPolynomial (Fin (r + 1)) R)
        (Localization.Away (coordProdOn R (r + 1) (S.erase j))) (coordProdOn R (r + 1) I)) ℓ)) :
    ∃ T : Pretriangulated.Triangle
        (smallEtaleDerivedCategory (Spec (CommRingCat.of (MvPolynomial (Fin (r + 1)) R)))),
      T ∈ Pretriangulated.distinguishedTriangles ∧ Nonempty (T.obj₁ ≅ K) ∧ Nonempty (T.obj₂ ≅ K') ∧
        Nonempty (T.obj₃ ≅ (smallEtaleDerivedPushforwardAb (coordHyperplane R r j)).obj
          ((smallEtaleDerivedPullbackAb (coordHyperplane R r j)).obj K')) := by
  classical
  let jW : Spec (CommRingCat.of (Localization.Away (MvPolynomial.X j : MvPolynomial (Fin (r + 1)) R))) ⟶
      Spec (CommRingCat.of (MvPolynomial (Fin (r + 1)) R)) :=
    Spec.map (CommRingCat.ofHom (algebraMap _ _))
  haveI : IsOpenImmersion jW := IsOpenImmersion.of_isLocalization (MvPolynomial.X j)
  let jS := Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (r + 1)) R)
        (Localization.Away (coordProdOn R (r + 1) S))))
  let j' := Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (r + 1)) R)
        (Localization.Away (coordProdOn R (r + 1) (S.erase j)))))
  let h := Spec.map (CommRingCat.ofHom (awayEraseToAway R r S j hjS))
  let k := Spec.map (CommRingCat.ofHom (awayXToAway R r S j hjS))
  have hh : h ≫ j' = jS := by
    simp only [h, j', jS, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c => awayEraseToAway_comp R r S j hjS c)
  have hk : k ≫ jW = jS := by
    simp only [k, jW, jS, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c => awayXToAway_comp R r S j hjS c)
  have hij : Set.range jW.base = (Set.range (coordHyperplane R r j).base)ᶜ := by
    rw [range_coordHyperplane_base, compl_compl]
  have hrange := range_awayMap_mul_base R r S j hjS
  -- the Kummer sheaf of `S ∖ j` pulled back to the smaller open
  have hiso : Nonempty ((smallEtaleDerivedPullbackAb jS).obj K' ≅
      kummerSheafComplex (algebraMap (MvPolynomial (Fin (r + 1)) R)
        (Localization.Away (coordProdOn R (r + 1) S)) (coordProdOn R (r + 1) I)) ℓ) := by
    obtain ⟨e'⟩ := hK'.iso
    obtain ⟨e2⟩ := nonempty_pullback_kummerSheafComplex_iso ℓ
      (algebraMap (MvPolynomial (Fin (r + 1)) R)
        (Localization.Away (coordProdOn R (r + 1) (S.erase j))) (coordProdOn R (r + 1) I))
      (algebraMap (MvPolynomial (Fin (r + 1)) R)
        (Localization.Away (coordProdOn R (r + 1) S)) (coordProdOn R (r + 1) I)) h
      (𝟙 _) 1 (by
        rw [specHom_Spec_map_aux, specHom_id_aux, Units.val_one, one_pow, one_mul]
        simp only [awayEraseToAway_comp])
    let c := smallEtaleDerivedPullbackAbCompIsoQhLift (smallEtalePullbackAbCompIso h j')
    let id' : smallEtaleDerivedPullbackAb (𝟙 (Spec (CommRingCat.of (Localization.Away
        (coordProdOn R (r + 1) S))))) ≅ 𝟭 _ :=
      mapDerivedCategoryIsoOfNatIso (smallEtalePullbackAbIdOf (𝟙 _) rfl) ≪≫
        Stacks.Homology.mapDerivedCategoryIdIso
    have key : Nonempty ((smallEtaleDerivedPullbackAb (h ≫ j')).obj K' ≅ _) :=
      ⟨(c.symm.app K') ≪≫ (smallEtaleDerivedPullbackAb h).mapIso e' ≪≫ e2 ≪≫ id'.app _⟩
    rwa [hh] at key
  have hz : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (CommRingCat.of Ω) ⟶ _),
      (∀ p, x.base p ∉ Set.range jS.base) → (∃ p, x.base p ∈ Set.range jW.base) →
        Limits.IsZero ((smallEtaleDerivedStalkAb x).obj K') := by
    intro Ω _ _ x hx ⟨p0, hp0⟩
    refine hK'.stalk_zero x fun p hp => hx p ?_
    have : p = p0 := Subsingleton.elim _ _
    subst this
    rw [hrange]
    exact ⟨hp0, hp⟩
  have hK'' := ChowlaDraft.Pencil.isExtensionByZero_extensionByZero_pullback jW jS k hk K' _ hiso hz
  obtain ⟨e⟩ := nonempty_iso_of_isExtensionByZero jS hK hK''
  obtain ⟨T, hT, ⟨e1⟩, hT2, ⟨e3⟩⟩ :=
    exists_distTriang_openClosed (coordHyperplane R r j) jW hij K'
  exact ⟨T, hT, ⟨e1 ≪≫ e.symm⟩, ⟨eqToIso hT2⟩, ⟨e3⟩⟩

lemma coordRestrict_X_succAbove (R : Type u) [CommRing R] (r : ℕ) (j : Fin (r + 1)) (i : Fin r) :
    coordRestrict R r j (MvPolynomial.X (j.succAbove i)) = MvPolynomial.X i := by
  simp [coordRestrict]

/-- `coordRestrict` sends `∏_{T} x` to `∏_{T'} x` for `j ∉ T`, `T' = succAbove⁻¹ T`. -/
lemma coordRestrict_coordProdOn (R : Type u) [CommRing R] (r : ℕ) (j : Fin (r + 1))
    (T : Finset (Fin (r + 1))) (hjT : j ∉ T) :
    coordRestrict R r j (coordProdOn R (r + 1) T) =
      coordProdOn R r (T.preimage j.succAbove (Fin.succAbove_right_injective.injOn)) := by
  have hT : T = (T.preimage j.succAbove (Fin.succAbove_right_injective.injOn)).map
      ⟨j.succAbove, Fin.succAbove_right_injective⟩ := by
    ext y
    simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
    constructor
    · intro hy
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (x := y) (y := j) (by rintro rfl; exact hjT hy)
      exact ⟨i, hy, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact hi
  conv_lhs => rw [hT]
  simp [coordProdOn, map_prod, coordRestrict_X_succAbove]

lemma specHom_spec_map {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) :
    specHom (Spec.map (CommRingCat.ofHom φ)) a = (Scheme.ΓSpecIso (CommRingCat.of B)).inv (φ a) :=
  (congrArg (fun F => F a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))).symm

lemma specHom_id {B : Type u} [CommRing B] (b : B) :
    specHom (𝟙 (Spec (CommRingCat.of B))) b = (Scheme.ΓSpecIso (CommRingCat.of B)).inv b := rfl

/-- **Restriction of the model to the hyperplane.** For `j ∉ I`, `i^* K'` (with `K'` the model for `S∖j`)
is a model in dimension `r` for `I' = j.succAbove⁻¹ I`, `S' = j.succAbove⁻¹ S`: restriction of extension by
zero is extension by zero (`ChartIso`: `IsExtensionByZero` is stable under base change), and the Kummer
sheaf is compatible with the ring map `coordRestrict` (which sends `∏_{S∖j} x_i` to `∏_{S'} x_i` and
`∏_I x_i` to `∏_{I'} x_i`). -/
theorem isExtensionByZero_pullback_coordHyperplane (R : Type u) [CommRing R] (r : ℕ) (ℓ : ℕ) [Fact ℓ.Prime]
    (I S : Finset (Fin (r + 1))) (hIS : I ⊆ S) (j : Fin (r + 1)) (hjI : j ∉ I)
    (K' : smallEtaleDerivedCategory (Spec (CommRingCat.of (MvPolynomial (Fin (r + 1)) R))))
    (hK' : IsExtensionByZero
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (r + 1)) R)
        (Localization.Away (coordProdOn R (r + 1) (S.erase j)))))) K'
      (kummerSheafComplex (algebraMap (MvPolynomial (Fin (r + 1)) R)
        (Localization.Away (coordProdOn R (r + 1) (S.erase j))) (coordProdOn R (r + 1) I)) ℓ)) :
    IsExtensionByZero
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R)
        (Localization.Away (coordProdOn R r (S.preimage j.succAbove (Fin.succAbove_right_injective.injOn)))))))
      ((smallEtaleDerivedPullbackAb (coordHyperplane R r j)).obj K')
      (kummerSheafComplex (algebraMap (MvPolynomial (Fin r) R)
        (Localization.Away (coordProdOn R r (S.preimage j.succAbove (Fin.succAbove_right_injective.injOn))))
        (coordProdOn R r (I.preimage j.succAbove (Fin.succAbove_right_injective.injOn)))) ℓ) := by
  classical
  set S' := S.preimage j.succAbove (Fin.succAbove_right_injective.injOn) with hS'
  set I' := I.preimage j.succAbove (Fin.succAbove_right_injective.injOn) with hI'
  have hjS : j ∉ S.erase j := by simp
  have hres : coordRestrict R r j (coordProdOn R (r + 1) (S.erase j)) = coordProdOn R r S' := by
    rw [coordRestrict_coordProdOn R r j _ hjS]
    congr 1
    ext i; simp [hS']
  have hresI : coordRestrict R r j (coordProdOn R (r + 1) I) = coordProdOn R r I' :=
    coordRestrict_coordProdOn R r j I hjI
  haveI : IsLocalization.Away (coordRestrict R r j (coordProdOn R (r + 1) (S.erase j)))
      (Localization.Away (coordProdOn R r S')) := by rw [hres]; infer_instance
  let fm : Localization.Away (coordProdOn R (r + 1) (S.erase j)) →+*
      Localization.Away (coordProdOn R r S') :=
    IsLocalization.Away.map _ _ (coordRestrict R r j).toRingHom (coordProdOn R (r + 1) (S.erase j))
  have H : fm.comp (algebraMap _ _) = (algebraMap _ _).comp (coordRestrict R r j).toRingHom :=
    IsLocalization.map_comp _
  haveI : IsLocalization ((Submonoid.powers (coordProdOn R (r + 1) (S.erase j))).map
      (coordRestrict R r j).toRingHom) (Localization.Away (coordProdOn R r S')) := by
    rw [Submonoid.map_powers]
    change IsLocalization (Submonoid.powers (coordRestrict R r j _)) _
    infer_instance
  have hpo := CommRingCat.isPushout_of_isLocalization (coordRestrict R r j).toRingHom fm H
    (Submonoid.powers (coordProdOn R (r + 1) (S.erase j)))
  have hsq := isPullback_SpecMap_of_isPushout _ _ _ _ hpo
  have key := isExtensionByZero_pullback _ (coordHyperplane R r j) _ _ hsq.flip hK'
  refine IsExtensionByZero.congr_right key ?_
  have e := Classical.choice (nonempty_pullback_kummerSheafComplex_iso ℓ
    (algebraMap (MvPolynomial (Fin (r + 1)) R) (Localization.Away (coordProdOn R (r + 1) (S.erase j)))
      (coordProdOn R (r + 1) I))
    (algebraMap (MvPolynomial (Fin r) R) (Localization.Away (coordProdOn R r S')) (coordProdOn R r I'))
    (Spec.map (CommRingCat.ofHom fm)) (𝟙 _) 1 (by
      have h1 := RingHom.congr_fun H (coordProdOn R (r + 1) I)
      simp only [RingHom.comp_apply] at h1
      change fm _ = algebraMap _ _ (coordRestrict R r j _) at h1
      rw [hresI] at h1
      rw [specHom_Spec_map_aux, specHom_id_aux, Units.val_one, one_pow, one_mul]
      exact congrArg _ h1))
  exact e ≪≫ (Stacks.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
    (smallEtalePullbackAbIdOf (𝟙 _) rfl) ≪≫ Stacks.Homology.mapDerivedCategoryIdIso).app _


/-- **Induction step.** Let `j ∈ S \ I`. With `K_{S∖j}` the model for `S.erase j` (ULA by the inner induction
hypothesis `hsame`) and `i : {x_j = 0} ≅ 𝔸^{r}_R` (`r+1` coordinates minus one), the triangle
`K_S → K_{S∖j} → i_* i^* K_{S∖j}` has `i^*K_{S∖j}` a model in dimension `r` (`hlow`: restriction of
extension by zero is extension by zero, Kummer sheaves are compatible with the ring map
`R[x_0..x_r] → R[x_0..x_r]/(x_j) ≅ R[x_0..x_{r-1}]`), `i_*` finite preserves ULA
(`isUniversallyLocallyAcyclicRelative_pushforward_of_isFinite`), and ULA is closed under cones. -/
theorem ula_coordinate_model_step (R : Type u) [CommRing R] (r : ℕ) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (hℓ : IsUnit (ℓ : R)) (h2 : IsUnit (2 : R)) (hlow : CoordModelStmt R r ℓ)
    (I S : Finset (Fin (r + 1))) (hIS : I ⊆ S) (j : Fin (r + 1)) (hjS : j ∈ S) (hjI : j ∉ I)
    (hsame : ∀ K' : smallEtaleDerivedCategory (Spec (CommRingCat.of (MvPolynomial (Fin (r + 1)) R))),
      IsExtensionByZero
        (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (r + 1)) R)
          (Localization.Away (coordProdOn R (r + 1) (S.erase j)))))) K'
        (kummerSheafComplex (algebraMap (MvPolynomial (Fin (r + 1)) R)
          (Localization.Away (coordProdOn R (r + 1) (S.erase j))) (coordProdOn R (r + 1) I)) ℓ) →
      IsUniversallyLocallyAcyclicRelative
        (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin (r + 1)) R)))) K')
    (K : smallEtaleDerivedCategory (Spec (CommRingCat.of (MvPolynomial (Fin (r + 1)) R))))
    (hK : IsExtensionByZero
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (r + 1)) R)
        (Localization.Away (coordProdOn R (r + 1) S))))) K
      (kummerSheafComplex (algebraMap (MvPolynomial (Fin (r + 1)) R)
        (Localization.Away (coordProdOn R (r + 1) S)) (coordProdOn R (r + 1) I)) ℓ)) :
    IsUniversallyLocallyAcyclicRelative
      (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin (r + 1)) R)))) K := by
  classical
  obtain ⟨K', hK'⟩ : ∃ K', IsExtensionByZero
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (r + 1)) R)
        (Localization.Away (coordProdOn R (r + 1) (S.erase j)))))) K'
      (kummerSheafComplex (algebraMap (MvPolynomial (Fin (r + 1)) R)
        (Localization.Away (coordProdOn R (r + 1) (S.erase j))) (coordProdOn R (r + 1) I)) ℓ) :=
    ⟨_, isExtensionByZero_derivedExtensionByZeroAb _ _⟩
  obtain ⟨T, hT, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_distTriang_coordHyperplane R r ℓ I S hIS j hjS K K' hK hK'
  rw [← isUniversallyLocallyAcyclicRelative_congr_iso _ e₁]
  refine isUniversallyLocallyAcyclicRelative_of_distTriang _ T hT ?_ ?_
  · rw [isUniversallyLocallyAcyclicRelative_congr_iso _ e₂]
    exact hsame K' hK'
  · rw [isUniversallyLocallyAcyclicRelative_congr_iso _ e₃]
    refine isUniversallyLocallyAcyclicRelative_pushforward_of_isFinite _ _ _ ?_
    rw [coordHyperplane_comp]
    exact hlow _ _ (fun i hi => by simpa using hIS (by simpa using hi)) _
      (isExtensionByZero_pullback_coordHyperplane R r ℓ I S hIS j hjI K' hK')

/-- The coordinate model in every dimension (induction on `r`, then on `|S \ I|`). -/
theorem coordModelStmt (R : Type u) [CommRing R] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (hℓ : IsUnit (ℓ : R)) (h2 : IsUnit (2 : R)) (r : ℕ) : CoordModelStmt R r ℓ := by
  induction r with
  | zero =>
    intro I S hIS K hK
    have : S = I := by
      ext i; exact i.elim0
    subst this
    exact ula_coordinate_model_base R 0 S ℓ hℓ2 hℓ h2 K hK
  | succ r ih =>
    have key : ∀ n : ℕ, ∀ (I S : Finset (Fin (r + 1))), I ⊆ S → (S \ I).card = n →
        ∀ K, IsExtensionByZero
          (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (r + 1)) R)
            (Localization.Away (coordProdOn R (r + 1) S))))) K
          (kummerSheafComplex (algebraMap (MvPolynomial (Fin (r + 1)) R)
            (Localization.Away (coordProdOn R (r + 1) S)) (coordProdOn R (r + 1) I)) ℓ) →
          IsUniversallyLocallyAcyclicRelative
            (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin (r + 1)) R)))) K := by
      intro n
      induction n with
      | zero =>
        intro I S hIS hc K hK
        have : S = I := by
          have := Finset.card_eq_zero.1 hc
          exact (Finset.sdiff_eq_empty_iff_subset.1 this).antisymm hIS
        subst this
        exact ula_coordinate_model_base R _ S ℓ hℓ2 hℓ h2 K hK
      | succ n ihn =>
        intro I S hIS hc K hK
        obtain ⟨j, hj⟩ : (S \ I).Nonempty := Finset.card_pos.1 (by omega)
        obtain ⟨hjS, hjI⟩ := Finset.mem_sdiff.1 hj
        refine ula_coordinate_model_step R r ℓ hℓ2 hℓ h2 ih I S hIS j hjS hjI ?_ K hK
        intro K' hK'
        refine ihn I (S.erase j) (fun i hi => Finset.mem_erase.2 ⟨?_, hIS hi⟩) ?_ K' hK'
        · rintro rfl; exact hjI hi
        · have : S.erase j \ I = (S \ I).erase j := by
            ext i; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
          rw [this, Finset.card_erase_of_mem hj]; omega
    exact fun I S hIS K hK => key _ I S hIS rfl K hK

/-- **The coordinate model along a ramification set `I`.** Same as `ula_coordinate_model`, but the Kummer sheaf
is that of `∏_{i ∈ I} x_i` (extension by zero across the whole torus complement, i.e. also across the
hyperplanes `x_j = 0`, `j ∉ I`, where the sheaf is lisse).
Route: (a) retract (`ula_coordinate_model_base`): the `e_I`-summand of `π_{I*}Λ` is `M := j_{I!}(L_I)`;
(b) induct on `|Iᶜ|` with the triangle `j_!j^*M → M → i_*i^*M` (`ula_coordinate_model_step`). -/
theorem ula_coordinate_model_on (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r)) (ℓ : ℕ)
    [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hℓ : IsUnit (ℓ : R)) (h2 : IsUnit (2 : R))
    (K : smallEtaleDerivedCategory (Spec (CommRingCat.of (MvPolynomial (Fin r) R))))
    (hK : IsExtensionByZero
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r)))) K
      (kummerSheafComplex (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r)
        (coordProdOn R r I)) ℓ)) :
    IsUniversallyLocallyAcyclicRelative
      (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin r) R)))) K :=
  coordModelStmt R ℓ hℓ2 hℓ h2 r I Finset.univ (Finset.subset_univ _) K hK

variable {k f g t} in
/-- An **SNC chart** of the pencil around a point of `π⁻¹V`: an étale neighbourhood `φ : W → π⁻¹V` together
with an étale `ψ : W → 𝔸^r_R` over an open affine `Spec R ⊂ V` in which the boundary is the union of the
coordinate hyperplanes and the norm `G` is `u² · x₁ ⋯ x_r` on `φ⁻¹(𝒰)` for a unit `u` (étale-locally every
unit is a square, as `char k ≠ 2`; so the Kummer sheaf of `G` is that of `x₁ ⋯ x_r`). -/
structure PencilChart (C : PencilCompactification k f g t) (V : (pencilBase k).Opens)
    (x : ↥(C.π ⁻¹ᵁ V)) where
  R : Type u
  [commRing : CommRing R]
  r : ℕ
  W : Scheme.{u}
  φ : W ⟶ (C.π ⁻¹ᵁ V).toScheme
  ψ : W ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) R))
  ρ : Spec (CommRingCat.of R) ⟶ V.toScheme
  [etale_φ : Etale φ]
  [etale_ψ : Etale ψ]
  [isOpenImmersion_ρ : IsOpenImmersion ρ]
  mem_range : x ∈ Set.range φ.base
  comm : φ ≫ C.π ∣_ V =
    ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin r) R))) ≫ ρ
  /-- the part of `W` over `𝒰` -/
  T : Scheme.{u}
  q : T ⟶ pencilAffine k f g t
  p : T ⟶ W
  e : T ⟶ Spec (CommRingCat.of (coordTorus R r))
  isPullback_q : IsPullback q p C.j (φ ≫ (C.π ⁻¹ᵁ V).ι)
  isPullback_e : IsPullback e p
    (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r)))) ψ
  /-- the coordinates along which the boundary is ramified for the norm (odd multiplicity) -/
  I : Finset (Fin r)
  u : Γ(T, ⊤)ˣ
  norm_eq : Scheme.Hom.appTop q
      ((Scheme.ΓSpecIso (CommRingCat.of (AffineRing k f g t))).inv
        (algebraMap (FibreRing k t) (AffineRing k f g t) (pencilNorm k f g t))) =
    (u : Γ(T, ⊤)) ^ 2 * Scheme.Hom.appTop e
      ((Scheme.ΓSpecIso (CommRingCat.of (coordTorus R r))).inv (algebraMap (MvPolynomial (Fin r) R)
        (coordTorus R r) (coordProdOn R r I)))

attribute [instance] PencilChart.commRing PencilChart.etale_φ PencilChart.etale_ψ
  PencilChart.isOpenImmersion_ρ

variable {k f g t} in
/-- An SNC chart with an *affine* source `W = Spec A` in which the norm is `u · x₁ ⋯ x_r` for a unit `u ∈ A`
(not necessarily a square); `PencilChartPre.toPencilChart` extracts the square root by the étale double cover
`A[s]/(s² - u)`. -/
structure PencilChartPre (C : PencilCompactification k f g t) (V : (pencilBase k).Opens)
    (x : ↥(C.π ⁻¹ᵁ V)) where
  R : Type u
  [commRing : CommRing R]
  r : ℕ
  A : Type u
  [commRingA : CommRing A]
  isUnit_two : IsUnit (2 : A)
  φ : Spec (CommRingCat.of A) ⟶ (C.π ⁻¹ᵁ V).toScheme
  ψ : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) R))
  ρ : Spec (CommRingCat.of R) ⟶ V.toScheme
  [etale_φ : Etale φ]
  [etale_ψ : Etale ψ]
  [isOpenImmersion_ρ : IsOpenImmersion ρ]
  mem_range : x ∈ Set.range φ.base
  comm : φ ≫ C.π ∣_ V =
    ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin r) R))) ≫ ρ
  T : Scheme.{u}
  q : T ⟶ pencilAffine k f g t
  p : T ⟶ Spec (CommRingCat.of A)
  e : T ⟶ Spec (CommRingCat.of (coordTorus R r))
  isPullback_q : IsPullback q p C.j (φ ≫ (C.π ⁻¹ᵁ V).ι)
  isPullback_e : IsPullback e p
    (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r)))) ψ
  /-- the coordinates along which the boundary is ramified for the norm (odd multiplicity) -/
  I : Finset (Fin r)
  u : Aˣ
  /-- a square factor on `T` (e.g. from even multiplicities along the boundary) -/
  s : Γ(T, ⊤)ˣ
  norm_eq : Scheme.Hom.appTop q
      ((Scheme.ΓSpecIso (CommRingCat.of (AffineRing k f g t))).inv
        (algebraMap (FibreRing k t) (AffineRing k f g t) (pencilNorm k f g t))) =
    Scheme.Hom.appTop p ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (u : A)) * (s : Γ(T, ⊤)) ^ 2 *
      Scheme.Hom.appTop e
      ((Scheme.ΓSpecIso (CommRingCat.of (coordTorus R r))).inv (algebraMap (MvPolynomial (Fin r) R)
        (coordTorus R r) (coordProdOn R r I)))

attribute [instance] PencilChartPre.commRing PencilChartPre.commRingA PencilChartPre.etale_φ
  PencilChartPre.etale_ψ PencilChartPre.isOpenImmersion_ρ

lemma QuadraticCover.surjective_coverHom {A : Type u} [CommRing A] (G : A) :
    Function.Surjective (QuadraticCover.coverHom G).base := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intro y
    exact (y.isPrime.ne_top (Subsingleton.elim _ _)).elim
  haveI : Module.Free A (QuadraticCover.Ring G) :=
    Module.Free.of_basis (AdjoinRoot.powerBasis' (QuadraticCover.monic_poly G)).basis
  haveI : Nontrivial (QuadraticCover.Ring G) :=
    (AdjoinRoot.nontrivial_iff_of_monic (QuadraticCover.monic_poly G)).2 (by
      simp [QuadraticCover.poly, Polynomial.degree_X_pow_sub_C])
  haveI : Module.FaithfullyFlat A (QuadraticCover.Ring G) := inferInstance
  exact PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := QuadraticCover.Ring G)

variable {k f g t} in
/-- **Square-root extraction (b).** A chart with norm `u · x₁ ⋯ x_r`, `u` a unit of the affine source, gives a
chart with norm `u'² · x₁ ⋯ x_r` after the étale double cover `Y² = u`. -/
theorem PencilChartPre.nonempty_pencilChart {C : PencilCompactification k f g t}
    {V : (pencilBase k).Opens} {x : ↥(C.π ⁻¹ᵁ V)} (c : PencilChartPre C V x) :
    Nonempty (PencilChart C V x) := by
  classical
  have hu : IsUnit (c.u : c.A) := c.u.isUnit
  haveI : Etale (QuadraticCover.coverHom (c.u : c.A)) :=
    QuadraticCover.etale_coverHom c.isUnit_two hu
  set G : c.A := (c.u : c.A) with hG
  set cov := QuadraticCover.coverHom G with hcov
  have hnat : ∀ a : c.A, Scheme.Hom.appTop cov
      ((Scheme.ΓSpecIso (CommRingCat.of c.A)).inv a) =
      (Scheme.ΓSpecIso (CommRingCat.of (QuadraticCover.Ring G))).inv (algebraMap c.A _ a) := by
    intro a
    exact (congrArg (fun F => F a) (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap c.A (QuadraticCover.Ring G))))).symm
  have hcond : pullback.fst c.p cov ≫ c.p = pullback.snd c.p cov ≫ cov := pullback.condition
  set s : Γ(pullback c.p cov, ⊤) := Scheme.Hom.appTop (pullback.snd c.p cov)
    ((Scheme.ΓSpecIso (CommRingCat.of (QuadraticCover.Ring G))).inv (AdjoinRoot.root _)) with hs
  have hs2 : s ^ 2 = Scheme.Hom.appTop (pullback.fst c.p cov)
      (Scheme.Hom.appTop c.p ((Scheme.ΓSpecIso (CommRingCat.of c.A)).inv G)) := by
    have h1 : Scheme.Hom.appTop (pullback.fst c.p cov)
        (Scheme.Hom.appTop c.p ((Scheme.ΓSpecIso (CommRingCat.of c.A)).inv G)) =
        Scheme.Hom.appTop (pullback.snd c.p cov)
          (Scheme.Hom.appTop cov ((Scheme.ΓSpecIso (CommRingCat.of c.A)).inv G)) := by
      have := congrArg (fun F => Scheme.Hom.appTop F ((Scheme.ΓSpecIso (CommRingCat.of c.A)).inv G))
        hcond
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at this
      exact this
    rw [h1, hnat, hs, ← map_pow, ← map_pow, QuadraticCover.root_sq]
  have hsu : IsUnit s := by
    have : IsUnit (s ^ 2) := by
      rw [hs2]
      exact (hu.map (Scheme.ΓSpecIso (CommRingCat.of c.A)).inv.hom).map _ |>.map _
    exact isUnit_of_mul_isUnit_left (by rwa [← sq])
  refine ⟨{
    R := c.R, r := c.r, W := Spec (CommRingCat.of (QuadraticCover.Ring G))
    φ := cov ≫ c.φ, ψ := cov ≫ c.ψ, ρ := c.ρ
    mem_range := ?_, comm := ?_
    T := pullback c.p cov, q := pullback.fst c.p cov ≫ c.q, p := pullback.snd c.p cov
    e := pullback.fst c.p cov ≫ c.e
    isPullback_q := ?_, isPullback_e := ?_, I := c.I,
    u := hsu.unit * Units.map (Scheme.Hom.appTop (pullback.fst c.p cov)).hom.toMonoidHom c.s,
    norm_eq := ?_ }⟩
  · obtain ⟨y, hy⟩ := c.mem_range
    obtain ⟨z, hz⟩ := QuadraticCover.surjective_coverHom G y
    refine ⟨z, ?_⟩
    show c.φ.base (cov.base z) = x
    rw [hz]; exact hy
  · simpa [Category.assoc] using congrArg (fun F => cov ≫ F) c.comm
  · have h1 : IsPullback (pullback.fst c.p cov) (pullback.snd c.p cov) c.p cov :=
      IsPullback.of_hasPullback _ _
    simpa [Category.assoc] using h1.paste_horiz c.isPullback_q
  · have h1 : IsPullback (pullback.fst c.p cov) (pullback.snd c.p cov) c.p cov :=
      IsPullback.of_hasPullback _ _
    simpa [Category.assoc] using h1.paste_horiz c.isPullback_e
  · have e1 : ∀ a, Scheme.Hom.appTop (pullback.fst c.p cov ≫ c.q) a =
        Scheme.Hom.appTop (pullback.fst c.p cov) (Scheme.Hom.appTop c.q a) := fun a => rfl
    have e2 : ∀ a, Scheme.Hom.appTop (pullback.fst c.p cov ≫ c.e) a =
        Scheme.Hom.appTop (pullback.fst c.p cov) (Scheme.Hom.appTop c.e a) := fun a => rfl
    rw [Units.val_mul, IsUnit.unit_spec, mul_pow, hs2]
    refine (e1 _).trans ((congrArg _ c.norm_eq).trans ?_)
    rw [e2]
    have hs' : (((Units.map (Scheme.Hom.appTop (pullback.fst c.p cov)).hom.toMonoidHom c.s :
        Γ(pullback c.p cov, ⊤)ˣ)) : Γ(pullback c.p cov, ⊤)) =
        Scheme.Hom.appTop (pullback.fst c.p cov) (c.s : Γ(c.T, ⊤)) := rfl
    rw [hs']
    simp only [map_mul, map_pow]
    rw [← hG]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
lemma isOpenImmersion_specMap_mvPolynomial_map {B : Type u} [CommRing B] (b : B) (σ : Type*) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (MvPolynomial.map (σ := σ) (algebraMap B (Localization.Away b))))) := by
  haveI : IsLocalization.Away (MvPolynomial.C b : MvPolynomial σ B)
      (MvPolynomial σ (Localization.Away b)) := by
    have := MvPolynomial.isLocalization (σ := σ) (Submonoid.powers b) (Localization.Away b)
    rwa [Submonoid.map_powers] at this
  exact IsOpenImmersion.of_isLocalization (MvPolynomial.C b : MvPolynomial σ B)


end Pencil

end ChowlaDraft.Pencil
