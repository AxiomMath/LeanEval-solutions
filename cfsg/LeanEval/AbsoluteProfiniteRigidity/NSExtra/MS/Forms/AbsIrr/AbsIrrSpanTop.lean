module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.Defs

/-!
# Absolutely irreducible subgroups span the full matrix algebra (Burnside)

Node 1 (R0) of `BLUEPRINT-AbsIrr.md` (split from `CaseA.lean`).

* `absIrrSpanTopAlg H`: the `F`-linear span of a subgroup `H ≤ GL ι F` is a subalgebra of
  `Matrix ι ι F`.
* `absIrr_span_top`: if `H` acts irreducibly on `F^ι` and its commutant in `Matrix ι ι F` consists of
  scalars (absolute irreducibility in the form `IsScalarCommutant`), then the span of `H` is all of
  `Matrix ι ι F`.  This is Burnside's theorem, proved here via Jacobson's density theorem
  (`jacobson_density`) applied to the simple module `F^ι` over the span algebra.

References: Burnside's theorem on matrix algebras (e.g. Lam, *A First Course in Noncommutative
Rings*, §27 (density theorem)); Isaacs, *Character Theory of Finite Groups*, Ch. 1-2
for the group-theoretic use.  Mathlib has Wedderburn-Artin and the density theorem but, at the time of
writing, no Burnside theorem for subgroups of `GL`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

/-- The `F`-linear span of (the matrices of) a subgroup `H ≤ GL ι F` is a subalgebra of
`Matrix ι ι F`, since `H` is closed under products and contains `1`. -/
noncomputable def absIrrSpanTopAlg (H : Subgroup (GL ι F)) : Subalgebra F (Matrix ι ι F) where
  carrier := Submodule.span F (Set.range fun h : H => ((h : GL ι F) : Matrix ι ι F))
  mul_mem' := by
    intro a b ha hb
    induction ha using Submodule.span_induction with
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g, rfl⟩ := hx
        obtain ⟨k, rfl⟩ := hy
        exact Submodule.subset_span ⟨g * k, by simp⟩
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
      | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
    | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  one_mem' := Submodule.subset_span ⟨1, by simp⟩
  add_mem' := add_mem
  zero_mem' := zero_mem _
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩)

/-- **Node 1 (R0, Burnside / Jacobson density).**  An irreducible subgroup of `GL ι F` with scalar
commutant spans the full matrix algebra.  (Mathlib has Wedderburn–Artin but no Burnside.) -/
theorem absIrr_span_top [Finite F] (H : Subgroup (GL ι F)) (hI : IsIrred H)
    (hS : IsScalarCommutant H) :
    Submodule.span F (Set.range fun h : H => ((h : GL ι F) : Matrix ι ι F)) = ⊤ := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [eq_top_iff]; intro x _
    rw [Subsingleton.elim x 0]; exact zero_mem _
  set S := absIrrSpanTopAlg H with hSdef
  have hmem : ∀ X, X ∈ S ↔ X ∈ Submodule.span F
      (Set.range fun h : H => ((h : GL ι F) : Matrix ι ι F)) := fun X => Iff.rfl
  -- simple module
  obtain ⟨i⟩ := hι
  haveI : Nontrivial (ι → F) :=
    ⟨⟨0, Pi.single i 1, fun h => by simpa using congrFun h i⟩⟩
  have hHS : ∀ h : H, ((h : GL ι F) : Matrix ι ι F) ∈ S := fun h => Submodule.subset_span ⟨h, rfl⟩
  haveI : IsSimpleModule S (ι → F) := by
    rw [isSimpleModule_iff]
    refine { exists_pair_ne := ⟨⊥, ⊤, (by haveI := (Submodule.nontrivial_iff S).2 (inferInstance : Nontrivial (ι → F)); exact bot_ne_top)⟩, eq_bot_or_eq_top := fun W => ?_ }
    have := hI (W.restrictScalars F) (by
      intro h hh v hv
      exact W.smul_mem (⟨_, hHS ⟨h, hh⟩⟩ : S) (show v ∈ W from hv))
    rcases this with h | h
    · left; exact (Submodule.restrictScalars_eq_bot_iff _ _ _).1 h
    · right; exact (Submodule.restrictScalars_eq_top_iff _ _ _).1 h
  rw [eq_top_iff]
  intro X _
  have hscal : ∀ φ : Module.End S (ι → F), ∃ c : F, ∀ v, φ v = c • v := by
    intro φ
    let Y : Matrix ι ι F := LinearMap.toMatrix' (φ.restrictScalars F : (ι → F) →ₗ[F] (ι → F))
    have hY : ∀ v, Y *ᵥ v = φ v := fun v => by
      simp [Y, LinearMap.toMatrix'_mulVec]
    have hc : Y ∈ commutant H := by
      intro h hh
      refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
      have key : φ ((h : Matrix ι ι F) *ᵥ v) = (h : Matrix ι ι F) *ᵥ φ v :=
        φ.map_smul (⟨_, hHS ⟨h, hh⟩⟩ : S) v
      simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
      rw [hY, key, hY]
    obtain ⟨c, hc⟩ := hS Y hc
    exact ⟨c, fun v => by rw [← hY, hc, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
  let f : Module.End (Module.End S (ι → F)) (ι → F) :=
    { toFun := fun m => X *ᵥ m
      map_add' := fun a b => Matrix.mulVec_add _ _ _
      map_smul' := fun φ m => by
        obtain ⟨c, hc⟩ := hscal φ
        simp only [RingHom.id_apply]
        show X *ᵥ φ m = φ (X *ᵥ m)
        rw [hc, hc, Matrix.mulVec_smul] }
  haveI : Fintype F := Fintype.ofFinite F
  obtain ⟨r, hr⟩ := jacobson_density f Finset.univ
  have : X = (r : Matrix ι ι F) := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    exact hr v (Finset.mem_univ _)
  rw [this]; exact r.2
