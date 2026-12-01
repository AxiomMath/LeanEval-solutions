module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Sigma
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.SigmaFinite
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.ZeroSchemeEq
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Orbits
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.FiniteOrbits

set_option maxSynthPendingDepth 3

/-!
# Layer A: sections of line bundles and their zero sets (book 8.3.2–8.3.10)

Representation (see `blueprint/B-Lsim.md`): a line bundle is an invertible `Y.Modules` `L`; its
`m`-th power is `tpow Y L m` (Stacks `tensorPower`); a section of `L^m` is an element of
`Γ(tpow Y L m, ⊤)`, with zero set `zeroSetOf` (complement of the nonvanishing locus) and zero
scheme `Stacks.Chow.zeroSchemeOfSection`. Restriction to a subscheme `f : W ⟶ Y` is `resSec`,
landing in `Γ((pullback f).obj (tpow Y L m), ⊤)` (= sections of `(L|_W)^m` by
`pullbackTensorPowerIso`). Units `Γ(Y, ⊤)ˣ` act through the module structure.

Not formalized (multiplication of sections of tensor powers is missing from the API): the monoid structure
of `Γ_B(Y, L)` (8.3.7 (3)), `s^m|_V` in 8.3.10 (1) and the saturations of 8.3.10 (2).
If `L-link` needs them, add `secMul`/`secPow` using `Stacks.SheafOfModules.tensorPowerMulSectionAt`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS

section

variable {Y : Scheme.{u}} [IsReduced Y] [IsLocallyNoetherian Y]

/-- **Lemma 8.3.3 (1).** `Σ(Y)` is finite for a reduced noetherian excellent scheme (here:
reduced, of finite type over a field, quasi-compact). -/
theorem finite_sigma {k : Type u} [Field k] (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    [CompactSpace Y] : (Sigma Y).Finite :=
  Lsim.finite_sigma_of_finite_notDepthOK g (Lsim.finite_notDepthOK g)

/-- **Lemma 8.3.3 (2).** For a section `s` of a line bundle on a reduced scheme of finite type
over a field, `Z(s)` is disjoint from `Σ(Y)` iff `s` vanishes at no generic point of `Y`, every
generic point of `Supp Z(s)` is a regular codimension-one point (8.3.1.1) and `Y` is `S₂` along
`Supp Z(s)` (8.3.1.2, read pointwise via `DepthOK`). -/
theorem disjoint_sigma_iff {k : Type u} [Field k] (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    [CompactSpace Y] (L : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (s : Γ(L, ⊤)) :
    Disjoint (zeroSetOf L s) (Sigma Y) ↔
      (∀ y : Y, IsMinPt Set.univ y → y ∉ zeroSetOf L s) ∧
      (∀ y : Y, IsMinPt (zeroSetOf L s) y →
        ringKrullDim (Y.presheaf.stalk y) = 1 ∧ IsRegularLocalRing (Y.presheaf.stalk y)) ∧
      (∀ y ∈ zeroSetOf L s, DepthOK Y y) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro y hy hyZ
      exact Set.disjoint_left.1 h hyZ (Or.inl ((Lsim.ringKrullDim_stalk_eq_zero_iff y).2 hy))
    · intro y hy
      have hns : y ∉ Sigma Y := Set.disjoint_left.1 h hy.1
      simp only [Sigma, Set.mem_setOf_eq, not_or, not_not] at hns
      have hle := Lsim.ringKrullDim_stalk_le_one_of_isMinPt L s y hy
      have hge : 1 ≤ ringKrullDim (Y.presheaf.stalk y) := by
        apply Lsim.one_le_ringKrullDim_stalk
        intro hm
        exact hns.1 ((Lsim.ringKrullDim_stalk_eq_zero_iff y).2 hm)
      have h1 : ringKrullDim (Y.presheaf.stalk y) = 1 := le_antisymm hle hge
      exact ⟨h1, by by_contra hr; exact hns.2.1 ⟨h1, hr⟩⟩
    · intro y hy
      have hns : y ∉ Sigma Y := Set.disjoint_left.1 h hy
      simp only [Sigma, Set.mem_setOf_eq, not_or, not_not] at hns
      exact hns.2.2
  · rintro ⟨h1, h2, h3⟩
    rw [Set.disjoint_left]
    intro y hyZ hyS
    rcases hyS with h0 | ⟨hd, hr⟩ | hdep
    · exact h1 y ((Lsim.ringKrullDim_stalk_eq_zero_iff y).1 h0) hyZ
    · refine hr (h2 y ⟨hyZ, fun z hz hzy => ?_⟩).2
      by_contra hne
      exact h1 z (Lsim.isMinPt_univ_of_specializes_of_ne hd hzy hne) hz
    · exact hdep (h3 y hyZ)

/-- **Lemma 8.3.4.** Two sections of a line bundle on a reduced noetherian scheme that do not
vanish at any point of `Σ(Y)` have the same zero scheme iff they differ by a unit of
`H⁰(Y, 𝒪_Y)`. -/
theorem zeroScheme_eq_iff_assocSec (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] (s₁ s₂ : Γ(L, ⊤))
    (h₁ : Disjoint (zeroSetOf L s₁) (Sigma Y)) (h₂ : Disjoint (zeroSetOf L s₂) (Sigma Y)) :
    Stacks.Chow.zeroSchemeOfSection Y L s₁ = Stacks.Chow.zeroSchemeOfSection Y L s₂ ↔
      AssocSec L s₁ s₂ := by
  constructor
  · intro heq
    obtain ⟨u, hu⟩ := Lsim.exists_smul_eq L s₁ s₂ h₁ heq
    obtain ⟨v, hv⟩ := Lsim.exists_smul_eq L s₂ s₁ h₂ heq.symm
    have h1 := Lsim.mul_eq_one_of_smul_eq L s₁ s₂ h₁ u v hu hv
    have h2 := Lsim.mul_eq_one_of_smul_eq L s₂ s₁ h₂ v u hv hu
    exact ⟨⟨u, v, h2, h1⟩, hu.symm⟩
  · rintro ⟨u, rfl⟩
    exact (Lsim.zeroScheme_eq_of_unit L s₁ u).symm

/-- **Lemma 8.3.7 (1).** `Y` reduced, projective over a field `k`; `B ⊊ Y` closed irreducible
and disjoint from `Σ(Y)`. For each `m ≥ 1`, `Γ_B(Y, L, m)` is contained in a single
`H⁰(Y, 𝒪_Y)ˣ`-orbit. -/
theorem assocSec_of_mem_gammaEq {k : Type u} [Field k] (g : Y ⟶ Spec (.of k))
    [IsProper g] [LocallyOfFiniteType g] (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] (B : Set Y)
    (hB : IsClosed B) (hirr : IsIrreducible B) (hne : B ≠ Set.univ)
    (hSig : Disjoint B (Sigma Y)) (m : ℕ) (hm : 1 ≤ m) {s₁ s₂ : Γ(tpow Y L m, ⊤)}
    (h₁ : s₁ ∈ GammaEq L B m) (h₂ : s₂ ∈ GammaEq L B m) : AssocSec (tpow Y L m) s₁ s₂ :=
  Lsim.assocSec_of_zeroSet_eq (tpow Y L m) g B hirr hSig hB h₁ h₂

/-- **Lemma 8.3.7 (2).** `Γ_{⊂B}(Y, L, m)/H⁰(Y, 𝒪_Y)ˣ` is finite, for `B ⊊ Y` closed and disjoint
from `Σ(Y)`. -/
theorem finite_orbits_gammaSub {k : Type u} [Field k] (g : Y ⟶ Spec (.of k))
    [IsProper g] [LocallyOfFiniteType g] (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] (B : Set Y)
    (hB : IsClosed B) (hne : B ≠ Set.univ) (hSig : Disjoint B (Sigma Y)) (m : ℕ) (hm : 1 ≤ m) :
    ∃ T : Finset Γ(tpow Y L m, ⊤), ∀ s ∈ GammaSub L B m, ∃ t ∈ T, AssocSec (tpow Y L m) t s := by
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g (Y := Spec (.of k))
  exact Lsim.finite_orbits (tpow Y L m) g B hB hSig

end

/-! ### The sets `R^W_V(D, L, m)` (book 8.3.9) -/

section RSet

variable {X W V : Scheme.{u}} (L : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

/-- `R^W_V(D, L, m)`: the image of `Γ_{W ∩ D}(W, L|_W, m)` in `H⁰(V, L^m|_V)`, for `iW : W ⟶ X`
(the closed integral subscheme `W`), `iV : V ⟶ W` (the 0-dimensional subscheme `V`) and the
closed subset `D ⊂ X`. -/
def RSet (iW : W ⟶ X) (iV : V ⟶ W) (D : Set X) (m : ℕ) :
    Set Γ((Scheme.Modules.pullback iV).obj ((Scheme.Modules.pullback iW).obj (tpow X L m)), ⊤) :=
  {t | ∃ s : Γ((Scheme.Modules.pullback iW).obj (tpow X L m), ⊤),
    zeroSetOf _ s = iW ⁻¹' D ∧ t = resSec iV _ s}

/-- The units of `Γ(W, 𝒪_W)` act on sections over `V` through `iV^♯`. -/
def AssocRes (iV : V ⟶ W) (N : V.Modules) (t₁ t₂ : Γ(N, ⊤)) : Prop :=
  ∃ u : Γ(W, ⊤)ˣ, t₂ = (iV.appTop.hom (u : Γ(W, ⊤))) • t₁

/-- **Proposition 8.3.10 (1)** (orbit part). `X` projective, `W ⊂ X` closed integral (reduced
projective over a field), `s ∈ H⁰(X, L^r)` with `D = Z(s)`, `D ∩ W` irreducible, proper in `W`
and disjoint from `Σ(W)`. Then for all `m ≥ 1` the set `R^W_V(D, L, m)` is contained in a single
`H⁰(W, 𝒪_W)ˣ`-orbit (restricted to `V`); the other statements of 8.3.10 involve powers of `s`
(see the module docstring). -/
theorem rSet_single_orbit {k : Type u} [Field k] (g : W ⟶ Spec (.of k)) [IsProper g]
    [LocallyOfFiniteType g] [IsReduced W] [IsLocallyNoetherian W] (iW : W ⟶ X) (iV : V ⟶ W)
    (D : Set X) (hD : IsClosed D)
    (hirr : IsIrreducible (iW ⁻¹' D)) (hne : iW ⁻¹' D ≠ Set.univ)
    (hSig : Disjoint (iW ⁻¹' D) (Sigma W)) (m : ℕ) (hm : 1 ≤ m)
    {t₁ t₂ : Γ((Scheme.Modules.pullback iV).obj ((Scheme.Modules.pullback iW).obj (tpow X L m)), ⊤)}
    (h₁ : t₁ ∈ RSet L iW iV D m) (h₂ : t₂ ∈ RSet L iW iV D m) :
    AssocRes iV _ t₁ t₂ := by
  obtain ⟨s₁, hs₁, rfl⟩ := h₁
  obtain ⟨s₂, hs₂, rfl⟩ := h₂
  have hB : IsClosed (iW ⁻¹' D) := hD.preimage iW.continuous
  obtain ⟨u, hu⟩ := Lsim.assocSec_of_zeroSet_eq _ g (iW ⁻¹' D) hirr hSig hB hs₁ hs₂
  refine ⟨u, ?_⟩
  rw [hu]
  exact Lsim.resSec_smul iV _ _ _

end RSet

end KLOS

end
