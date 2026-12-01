module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.DefinableLines
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.VeryAmple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LeanEval.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ClosedPts

set_option maxSynthPendingDepth 3

/-!
# The geometric input of the reconstruction (KLOS 3.3.10–3.3.13, 4.2.2, N4.2.4, EF-14)

For `X` normal, projective, integral, of dimension `≥ 2`, with constant field `κ` of characteristic
zero, and `D` ample, after replacing `D` by a suitable multiple:

* `KLOS.Package` (a) for every `m ≥ 1` a nonempty Zariski-open set `W m` of *definable* lines of
  `L(mD)` (3.3.12, 3.3.13 via N3.3.a and Bertini EF-13);
  (b) general `m`-tuples of sections of `L(D)` lie in the sweep of `W 1` and their product in the
  sweep of `W m` (4.2.2);
  (c) every closed point is the intersection of the supports of finitely many members of `|mD|`
  in the sweep of `W m`, for all large `m` (N4.2.4);
* `KLOS.GeneratedInDegreeOne` for the multiple (projective normality, EF-14).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- The standing hypotheses on a variety in Theorem A. -/
structure GoodVariety (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] (κ : Type u)
    [Field κ] [Algebra κ X.functionField] : Prop where
  normal : IsNormalScheme X
  projective : ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (f : X ⟶ Spec (.of K)),
    IsProjectiveHom f
  const : IsConstantField X κ
  dim : 2 ≤ topologicalKrullDim X

variable (κ : Type u) [Field κ] [Algebra κ X.functionField]

/-- The geometric package for `D` with the chosen open sets of definable lines `W`. -/
structure Package (D : Div X) (W : (m : ℕ) → Set (Submodule κ (L κ (m • D)))) : Prop where
  rank : ∀ m, 1 ≤ m → 3 ≤ Module.finrank κ (L κ (m • D))
  lines : ∀ m, 1 ≤ m → (∀ l ∈ W m, Module.finrank κ l = 2 ∧ IsDefinable κ (m • D) l) ∧
    IsOpenLines (W m) ∧ (W m).Nonempty
  sums : ∀ m, 1 ≤ m → ∃ V : Set (Fin m → L κ (1 • D)), IsZariskiOpen (k := κ) V ∧ V.Nonempty ∧
    ∀ v ∈ V, (∀ i, InSweep κ (W 1) (v i)) ∧
      InSweep κ (W m) ⟨∏ i, (v i : X.functionField), prod_mem_L' κ _ fun i => (v i).2⟩
  closedPts : ∀ z : X, IsClosed ({z} : Set X) → ∃ m₀, ∀ m ≥ m₀, ∃ s : Finset (L κ (m • D)),
    (∀ f ∈ s, InSweep κ (W m) f) ∧ (⋂ f ∈ s, (divisorOf (f : X.functionField) + m • D).supp) = {z}

/-- KLOS 3.3.13, 4.2.2, N4.2.4: the package exists for all multiples of a suitable multiple. -/
theorem exists_package [CharZero κ] (hX : GoodVariety X κ) {D : Div X} (hD : IsBasisAmple X D) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ k : ℕ, 1 ≤ k → ∃ W, Package κ ((k * d₀) • D) W := by
  obtain ⟨K, _, _, f, hf⟩ := hX.projective
  obtain ⟨S⟩ := exists_kStr hX.normal f hf hX.const
  obtain ⟨d₀, hd₀, hmod⟩ := VeryAmpleAux.exists_veryAmpleModel' S hX.normal hX.const hD
  refine ⟨d₀, hd₀, fun k hk => ?_⟩
  have hmodel : ∀ m : ℕ, 1 ≤ m → VeryAmpleModel S (m • ((k * d₀) • D)) := fun m hm => by
    have := (hmod (m * k) (Nat.mul_pos hm hk)).some
    rwa [mul_assoc, mul_smul] at this
  exact ⟨pkgW hmodel, pkg_rank hX.dim hmodel, pkg_lines hX.normal hX.dim hmodel,
    pkg_sums hX.normal hX.const (hD.smul (Nat.mul_pos hk hd₀)) hX.dim hmodel, pkg_closedPts hX.normal hX.const (hD.smul (Nat.mul_pos hk hd₀)) hX.dim hmodel⟩

-- `KLOS.exists_generatedInDegreeOne` (EF-14) is in `KLOSDraft.Reconstruction.SectionRingGeneration`.


end KLOS

end
