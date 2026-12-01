module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.OrbitDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.Types
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.Count

/-!
# O2a, reduction: `GL`-types of the centres, then forms for a fixed centre

`BLUEPRINT-MSForms.md` §3.  Every centre `Z = commCenter H` (`H` semisimple) is a commutative
reduced algebra, hence `GL ι K`-conjugate to one of few standard algebras `Z₀`
(`exists_glClassReps`, no form involved).  For a fixed `Z₀` the isometry orbits of its conjugates
that occur as centres are counted in `Orbit2a/Forms.lean`.  This file proves the combination.

## Main definitions and results

* `conjSet`, `GLConj Z₀ C`, `IsRedComm C` : conjugation of a set of matrices, `GL`-conjugacy of
  subalgebras, and "commutative without nonzero nilpotents".
* `Realizes C s` : `C` is the image of a faithful representation of a reduced finite commutative
  algebra of type `s` (`repType`, see `Types.lean`).
* `glConj_of_realizes` : two algebras realizing the same type are `GL`-conjugate.
* `exists_realizes` : every `IsRedComm` subalgebra realizes some type.
* `exists_glClassReps` : there is a set `R₀` of at most `8 ^ n` representatives of the `GL`-classes
  of commutative reduced subalgebras (`n = |ι|`).
* `algOrbitBound_of_cover` : `a` `GL`-classes, each splitting into `≤ m` `G`-orbits among the members
  of `𝒞`, give `AlgOrbitBound G 𝒞 (a * m)`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

/-- The conjugate of a set of matrices by `g`. -/
def conjSet (g : GL ι K) (r : Set (Matrix ι ι K)) : Set (Matrix ι ι K) :=
  (fun X => (g : Matrix ι ι K) * X * (g⁻¹ : GL ι K)) '' r

/-- `C` is `GL`-conjugate to `Z₀`. -/
def GLConj (Z₀ C : Subalgebra K (Matrix ι ι K)) : Prop :=
  ∃ h : GL ι K, (C : Set (Matrix ι ι K)) = conjSet h Z₀

/-- A commutative subalgebra without nonzero nilpotents. -/
def IsRedComm (C : Subalgebra K (Matrix ι ι K)) : Prop :=
  (∀ X ∈ C, ∀ Y ∈ C, X * Y = Y * X) ∧ ∀ X ∈ C, ∀ k : ℕ, X ^ k = 0 → X = 0

/-- The type of subalgebras of a matrix algebra over a finite field is finite. -/
instance : Finite (Subalgebra K (Matrix ι ι K)) :=
  Finite.of_injective (fun C : Subalgebra K (Matrix ι ι K) => (C : Set (Matrix ι ι K)))
    SetLike.coe_injective

/-- Combination: `a` `GL`-classes, each splitting into `≤ m` `G`-orbits among the members of `𝒞`. -/
theorem algOrbitBound_of_cover {G : Subgroup (GL ι K)} {𝒞 : Set (Subalgebra K (Matrix ι ι K))}
    {R₀ : Set (Subalgebra K (Matrix ι ι K))} {a m : ℕ} (hR₀ : Nat.card R₀ ≤ a)
    (hcov : ∀ C ∈ 𝒞, ∃ Z₀ ∈ R₀, GLConj Z₀ C)
    (hper : ∀ Z₀ ∈ R₀, AlgOrbitBound G {C ∈ 𝒞 | GLConj Z₀ C} m) :
    AlgOrbitBound G 𝒞 (a * m) := by
  classical
  choose! f hf using hper
  refine ⟨⋃ Z₀ ∈ R₀, f Z₀, ?_, ?_⟩
  · rw [Nat.card_coe_set_eq]
    refine (Set.Finite.ncard_biUnion_le (Set.toFinite R₀) f).trans ?_
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite R₀)]
    calc ∑ i ∈ (Set.toFinite R₀).toFinset, (f i).ncard
        ≤ ∑ i ∈ (Set.toFinite R₀).toFinset, m := Finset.sum_le_sum fun i hi => by
          have := (hf i ((Set.toFinite R₀).mem_toFinset.1 hi)).1
          rwa [Nat.card_coe_set_eq] at this
      _ = R₀.ncard * m := by
          rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card R₀ (Set.toFinite R₀)]
      _ ≤ a * m := Nat.mul_le_mul_right _ (by rwa [Nat.card_coe_set_eq] at hR₀)
  · intro C hC
    obtain ⟨Z₀, hZ₀, hg⟩ := hcov C hC
    obtain ⟨r, hr, g, hg', hrg⟩ := (hf Z₀ hZ₀).2 C ⟨hC, hg⟩
    exact ⟨r, Set.mem_biUnion hZ₀ hr, g, hg', hrg⟩

/-- `C` is the image of a faithful representation `ρ` of a reduced finite commutative algebra `R`
of the given type. -/
def Realizes (C : Subalgebra K (Matrix ι ι K)) (s : Multiset (ℕ × ℕ)) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (_ : Module.Finite K R) (_ : IsReduced R)
    (_ : Finite (MaximalSpectrum R)) (ρ : R →ₐ[K] Module.End K (ι → K)),
    Function.Injective ρ ∧
      (C : Set (Matrix ι ι K)) = Set.range (fun r => LinearMap.toMatrix' (ρ r)) ∧ repType ρ = s

/-- Two algebras of the same type are `GL`-conjugate. -/
theorem glConj_of_realizes {Z₀ C : Subalgebra K (Matrix ι ι K)} {s : Multiset (ℕ × ℕ)}
    (h₀ : Realizes Z₀ s) (h : Realizes C s) : GLConj Z₀ C := by
  obtain ⟨R, _, _, _, _, _, ρ, hinj, hZ, hs⟩ := h₀
  obtain ⟨R', _, _, _, _, _, ρ', hinj', hC, hs'⟩ := h
  obtain ⟨ψ, f, hf⟩ := exists_conj_of_repType_eq ρ ρ' (hs.trans hs'.symm)
  let A : Matrix ι ι K := LinearMap.toMatrix' (f : (ι → K) →ₗ[K] (ι → K))
  let A' : Matrix ι ι K := LinearMap.toMatrix' (f.symm : (ι → K) →ₗ[K] (ι → K))
  have h1 : A * A' = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    convert LinearMap.toMatrix'_id (R := K) (n := ι)
    exact LinearMap.ext fun v => by simp
  have h2 : A' * A = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    convert LinearMap.toMatrix'_id (R := K) (n := ι)
    exact LinearMap.ext fun v => by simp
  refine ⟨Units.mk A A' h1 h2, ?_⟩
  have key : ∀ r : R, A * LinearMap.toMatrix' (ρ r) * A' = LinearMap.toMatrix' (ρ' (ψ r)) := by
    intro r
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp]
    congr 1
    refine LinearMap.ext fun v => ?_
    have := hf r (f.symm v)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this
  rw [hC, conjSet, hZ]
  ext M
  constructor
  · rintro ⟨r', rfl⟩
    refine ⟨LinearMap.toMatrix' (ρ ((ψ.symm) r')), ⟨ψ.symm r', rfl⟩, ?_⟩
    simpa using key (ψ.symm r')
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨ψ r, (key r).symm⟩

/-- Every commutative reduced subalgebra realizes some type. -/
theorem exists_realizes {C : Subalgebra K (Matrix ι ι K)} (hC : IsRedComm C) :
    ∃ s, Realizes C s := by
  letI : CommRing C := { (inferInstance : Ring C) with
    mul_comm := fun a b => Subtype.ext (hC.1 _ a.2 _ b.2) }
  haveI : IsReduced C := ⟨fun x ⟨k, hk⟩ => Subtype.ext (hC.2 x x.2 k (by
    simpa using congrArg Subtype.val hk))⟩
  haveI : Module.Finite K C := Module.Finite.of_injective C.val.toLinearMap Subtype.val_injective
  haveI : Finite (MaximalSpectrum C) := by
    have := IsArtinianRing.of_finite K C
    infer_instance
  let ρ : C →ₐ[K] Module.End K (ι → K) := (Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] _).toAlgHom.comp C.val
  refine ⟨repType ρ, C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ρ, ?_, ?_, rfl⟩
  · exact (Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] _).injective.comp Subtype.val_injective
  · have hρ : ∀ M : Matrix ι ι K,
        LinearMap.toMatrix' ((Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] _) M) = M :=
      fun M => LinearMap.toMatrix'_toLin' M
    ext M
    constructor
    · intro hM
      exact ⟨⟨M, hM⟩, hρ M⟩
    · rintro ⟨r, rfl⟩
      change LinearMap.toMatrix' (ρ r) ∈ (C : Set (Matrix ι ι K))
      rw [show LinearMap.toMatrix' (ρ r) = r.1 from hρ r.1]
      exact r.2

/-- **`GL`-classes of commutative reduced algebras.**  A commutative reduced subalgebra is
`∏ F_i` acting on `V ≅ ⊕ F_i^{m_i}`; its `GL`-class is the multiset of pairs
`(dim_K F_i, m_i)` with `∑ dim F_i · m_i = n` (Skolem–Noether; finite fields of equal degree are
isomorphic).  There are `≤ 8^n` such multisets.  (Proved.) -/
theorem exists_glClassReps :
    ∃ R₀ : Set (Subalgebra K (Matrix ι ι K)), Nat.card R₀ ≤ 8 ^ Fintype.card ι ∧ (∀ Z₀ ∈ R₀, IsRedComm Z₀) ∧
      ∀ C : Subalgebra K (Matrix ι ι K), IsRedComm C → ∃ Z₀ ∈ R₀, GLConj Z₀ C := by
  classical
  let n := Fintype.card ι
  have hvalid : ∀ {C : Subalgebra K (Matrix ι ι K)} {s : Multiset (ℕ × ℕ)}, Realizes C s →
      (∀ p ∈ s, 1 ≤ p.1 ∧ p.1 ≤ p.2) ∧ (s.map Prod.snd).sum = n := by
    intro C s hs
    obtain ⟨R, _, _, _, _, _, ρ, hinj, -, rfl⟩ := hs
    have := repType_valid ρ hinj
    rwa [Module.finrank_fintype_fun_eq_card] at this
  let S : Set (Multiset (ℕ × ℕ)) := {s | ∃ C : Subalgebra K (Matrix ι ι K), IsRedComm C ∧ Realizes C s}
  have hS : S ⊆ (((typeLists n).image (Multiset.ofList (α := ℕ × ℕ)) : Finset _) : Set _) := by
    rintro s ⟨C, -, hC⟩
    obtain ⟨h1, h2⟩ := hvalid hC
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    refine ⟨s.toList, mem_typeLists (fun p hp => h1 p (Multiset.mem_toList.1 hp)) ?_, ?_⟩
    · rw [← h2, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
    · exact Multiset.coe_toList s
  have hSfin : S.Finite := (Finset.finite_toSet _).subset hS
  have hch : ∀ s : Multiset (ℕ × ℕ), s ∈ S → ∃ C : Subalgebra K (Matrix ι ι K),
      IsRedComm C ∧ Realizes C s := fun s hs => hs
  choose! Cs hCs using hch
  refine ⟨Cs '' S, ?_, ?_, ?_⟩
  · rw [Nat.card_coe_set_eq]
    calc (Cs '' S).ncard ≤ S.ncard := Set.ncard_image_le hSfin
      _ ≤ ((typeLists n).image (Multiset.ofList (α := ℕ × ℕ)) : Finset _).card := by
          rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hS (Finset.finite_toSet _)
      _ ≤ (typeLists n).card := Finset.card_image_le
      _ ≤ 4 ^ n := card_typeLists n
      _ ≤ 8 ^ n := Nat.pow_le_pow_left (by norm_num) n
  · rintro _ ⟨s, hs, rfl⟩
    exact (hCs s hs).1
  · intro C hC
    obtain ⟨s, hs⟩ := exists_realizes hC
    have hsS : s ∈ S := ⟨C, hC, hs⟩
    exact ⟨Cs s, ⟨s, hsS, rfl⟩, glConj_of_realizes (hCs s hsS).2 hs⟩

end NikolovSegal.MS.Forms
