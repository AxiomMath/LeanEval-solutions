module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Scheme1
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Scheme2a
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Scheme2b
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Scheme2c
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Scheme3

/-!
# Forms families: Assembly

`BLUEPRINT-MSForms.md` §2 (linear schemes) and §5.

* `charSimple_subset_cases`: coverage, every characteristically simple proper subgroup falls into
  one of the five Aschbacher-style cases (not semisimple; semisimple with idempotent in the centre of
  the commutant; centre a field `≠ K`; centre `K` with commutant `≠ K`; absolutely irreducible), see
  Aschbacher 1984 and Kleidman–Liebeck, ch. 4;
* `hasScheme_forms`: for `FormFamilyData` and `LargeSimple`, `HasScheme` holds, combining the five
  case schemes with the orbit counts of `Orbit1`, `Orbit2a`, `Orbit2b`, `Orbit2c` and `AbsIrrDeep`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
variable [Fintype K] {Ŝ G : Subgroup (GL ι K)} {σ : K →+* K} {ε : K}
  {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}

/-- **Coverage**: every characteristically simple proper subgroup is in one of the five cases. -/
theorem charSimple_subset_cases :
    {L : Subgroup (StatedProj Ŝ) | IsCharSimpleSub L ∧ L ≠ ⊤} ⊆
      D1 Ŝ ∪ D2a Ŝ ∪ D2b Ŝ ∪ D2c Ŝ ∪ D3 Ŝ := by
  rintro L ⟨hL, hne⟩
  by_cases h1 : IsSemisimpleRep (liftS Ŝ L)
  · by_cases h2 : HasNontrivIdem (commCenter (liftS Ŝ L))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h2⟩)))
    · by_cases h3 : IsScalarAlg (commCenter (liftS Ŝ L))
      · by_cases h4 : IsScalarCommutant (liftS Ŝ L)
        · exact Or.inr ⟨hL, hne, h1, h4⟩
        · exact Or.inl (Or.inr ⟨h1, h3, h4⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨h1, h2, h3⟩))
  · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))

/-- **Assembly** of the five schemes. -/
theorem hasScheme_forms (hF : FormFamilyData Ŝ G σ ε B) (hS : LargeSimple Ŝ)
    {b₁ b₂ b₃ b₄ b₅ : ℕ} (h₁ : SubspaceOrbitBound G (totIsoSubs B) b₁)
    (h₂ : AlgOrbitBound G (ctr2a Ŝ) b₂) (h₃ : AlgOrbitBound G (ctr2b Ŝ) b₃)
    (h₄ : AlgOrbitBound G (comm2c Ŝ) b₄) (h₅ : SubgroupOrbitBound G (abs3 Ŝ) b₅) :
    HasScheme {L : Subgroup (StatedProj Ŝ) | IsCharSimpleSub L ∧ L ≠ ⊤}
      (b₁ + b₂ + b₃ + b₄ + b₅) :=
  ((((hasScheme_D1 hF h₁).union (hasScheme_D2a hF hS h₂)).union (hasScheme_D2b hF hS h₃)).union
    (hasScheme_D2c hF hS h₄)).union (hasScheme_D3 hF hS h₅) |>.mono charSimple_subset_cases le_rfl

end NikolovSegal.MS.Forms
