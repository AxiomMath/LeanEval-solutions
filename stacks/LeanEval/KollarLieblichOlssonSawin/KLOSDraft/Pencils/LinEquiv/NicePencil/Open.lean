module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.ZariskiBasic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Vanishing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.NonCartierProof.Regular
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GeomInt.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.Main

set_option maxSynthPendingDepth 3

/-!
# Bertini for pairs of sections vanishing at a point: the proved inputs of `exists_nice_pencil`

Fix a normal projective variety `X` of dimension `d + 1 ≥ 2` over `k` (char `0`, `k` algebraically
closed in `K(X)`), a basis-ample divisor `A` and a closed regular point `x₀`.  For `m ≥ 1`,
`V = V_m(x₀) ⊂ L k (m A)` is the space of sections of `𝒪(mA)` vanishing at `x₀`
(`IsVanSub`: functions `g ∈ L(mA)` with `g = 0` or `x₀ ∈ Supp (div g + mA)`).

* `exists_vanSub` (basic): that set is a `k`-subspace (`x₀` regular, so `mA` is Cartier at `x₀`
  with local equation `e`; `V = {g ∈ L(mA) | g e ∈ 𝔪_{x₀}}`).
* `open_isPair` (Bertini 10.1.15 + 10.1.16(1) for `c = 2`; `bertini_tuple_irreducible`,
  `bertini_irreducible`): for `m ≫ 0` and `(s, t)` in a nonempty Zariski-open subset of `V × V`,
  `s, t` is a pair (`HP647.IsPair`: independent, no common component, `k(t/s)` algebraically closed).
* `open_genpos` (Bertini 10.1.16 for `Z = closure y`, `y ∈ A'`): for general `(s, t)` the pencil is
  in general position (6.4.5) for each `y ∈ A'`.
* `open_geomint` (Bertini 10.1.15/16 for the generic member of the pencil, spreading out): for
  general `(s, t)` all but finitely many `Z(t - c s)`, `c ∈ k`, are geometrically integral prime
  divisors.

The three `open_*` statements are about *every* subspace `V` satisfying `IsVanSub` and the same
`m₀`, so they can be combined (Zariski-open sets meet over the infinite field `k`), see
`exists_bertini_pair` in `Bertini.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

theorem isFin_nsmul {D : Div X} (h : D.IsFin) (n : ℕ) : (n • D).IsFin :=
  h.subset fun y hy => by
    simp only [Function.mem_support] at hy ⊢
    intro h0; apply hy; simp [h0]

theorem isFin_of_linEquiv [IsProper f] (hX : NPVar X k f) {D D' : Div X} (h : LinEquiv X D D')
    (h' : D'.IsFin) : D.IsFin := by
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hp : {x : CodimOne X | (D - D') x ≠ 0}.Finite := IsPrincipal.finite_support h
  refine (h'.union hp).subset fun y hy => ?_
  simp only [Function.mem_support, Set.mem_union, Set.mem_setOf_eq, Pi.sub_apply] at hy ⊢
  by_contra hc
  push Not at hc
  apply hy; omega

/-- `V` is the space of sections of `𝒪(E)` vanishing at `x₀`. -/
def IsVanSub (k : Type u) [Field k] [Algebra k X.functionField] (E : Div X) (x₀ : X)
    (V : Submodule k X.functionField) : Prop :=
  ∀ g : X.functionField, g ∈ V ↔ g ∈ L k E ∧ (g = 0 ∨ x₀ ∈ (divisorOf g + E).supp)

/-- The sections of `𝒪(E)` vanishing at a regular point `x₀` form a subspace (`E` is Cartier at
the regular point `x₀`, `Vanishing.lean`). -/
theorem exists_vanSub [IsProper f] (hX : NPVar X k f) (E : Div X) (hE : E.IsFin)
    (x₀ : X) (hreg : IsRegularLocalRing (X.presheaf.stalk x₀)) :
    letI := functionFieldAlgebra f
    ∃ V : Submodule k X.functionField, IsVanSub k E x₀ V := by
  letI := functionFieldAlgebra f
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hκ : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  have hz : IsCartierAt E x₀ := NCP.isCartierAt_of_isRegPt' hreg hE
  have hmem : ∀ g : X.functionField, g ∈ L k E → g ≠ 0 → Div.IsEffective (divisorOf g + E) :=
    fun g hg hg0 => ((mem_L k hκ).1 hg).resolve_left hg0
  refine ⟨{ carrier := {g | g ∈ L k E ∧ (g = 0 ∨ x₀ ∈ (divisorOf g + E).supp)}
            zero_mem' := ⟨zero_mem _, Or.inl rfl⟩
            add_mem' := ?_
            smul_mem' := ?_ }, fun g => Iff.rfl⟩
  · rintro g h ⟨hgL, hg⟩ ⟨hhL, hh⟩
    refine ⟨add_mem hgL hhL, ?_⟩
    by_cases hg0 : g = 0
    · simpa [hg0] using hh
    by_cases hh0 : h = 0
    · simpa [hh0] using hg
    by_cases hgh : g + h = 0
    · exact Or.inl hgh
    right
    exact mem_supp_add hz hg0 hh0 hgh (hmem g hgL hg0) (hmem h hhL hh0)
      (hmem _ (add_mem hgL hhL) hgh) (hg.resolve_left hg0) (hh.resolve_left hh0)
  · rintro c g ⟨hgL, hg⟩
    refine ⟨(L k E).smul_mem c hgL, ?_⟩
    by_cases hc : c = 0
    · left; simp [hc]
    by_cases hg0 : g = 0
    · left; simp [hg0]
    right
    rw [divisorOf_smul k hκ hc]
    exact hg.resolve_left hg0

/-- **Bertini, pairs**: `s, t` general in `V_m(x₀)` form a pair. -/
theorem open_isPair [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (A : Div X) (hA : IsBasisAmple X A) (x₀ : X)
    (hcl : IsClosed ({x₀} : Set X)) (hreg : IsRegularLocalRing (X.presheaf.stalk x₀)) :
    letI := functionFieldAlgebra f
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule k X.functionField,
      IsVanSub k (m • A) x₀ V → ∃ U : Set (V × V), IsZariskiOpen (k := k) U ∧ U.Nonempty ∧
        ∀ p ∈ U, HP647.IsPair k (m • A) (p.1 : X.functionField) (p.2 : X.functionField) :=
  IsPairProof.open_isPair' hX d hd1 hdX A hA x₀ hcl hreg

/-- **Bertini, general position**: the pencil spanned by general `s, t` is in general position for
finitely many prime divisors. -/
theorem open_genpos [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (A : Div X) (hA : IsBasisAmple X A) (x₀ : X)
    (hcl : IsClosed ({x₀} : Set X)) (hreg : IsRegularLocalRing (X.presheaf.stalk x₀))
    (A' : Finset (CodimOne X)) (hxA : ∀ y ∈ A', x₀ ∉ closure ({y.1} : Set X)) :
    letI := functionFieldAlgebra f
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule k X.functionField,
      IsVanSub k (m • A) x₀ V → ∃ U : Set (V × V), IsZariskiOpen (k := k) U ∧ U.Nonempty ∧
        ∀ p ∈ U, HP647.IsPair k (m • A) (p.1 : X.functionField) (p.2 : X.functionField) →
          ∀ y ∈ A', InGeneralPosition
            (algTPencil (HP647.pairField (k := k) (p.1 : X.functionField) (p.2 : X.functionField)))
            (HP647.pairBase (m • A) (p.1 : X.functionField) (p.2 : X.functionField)) y.1 :=
  GenPos.genpos_main hX d hd1 hdX A hA x₀ hcl hreg A' hxA

/-- **Bertini, members**: for general `s, t` all but finitely many `Z(t - c s)` are geometrically
integral prime divisors. -/
theorem open_geomint [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (A : Div X) (hA : IsBasisAmple X A) (x₀ : X)
    (hcl : IsClosed ({x₀} : Set X)) (hreg : IsRegularLocalRing (X.presheaf.stalk x₀)) :
    letI := functionFieldAlgebra f
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule k X.functionField,
      IsVanSub k (m • A) x₀ V → ∃ U : Set (V × V), IsZariskiOpen (k := k) U ∧ U.Nonempty ∧
        ∀ p ∈ U, HP647.IsPair k (m • A) (p.1 : X.functionField) (p.2 : X.functionField) →
          ∃ Bad : Set k, Bad.Finite ∧ ∀ c : k, c ∉ Bad → ∃ Y : CodimOne X, IsGeomIntegralDiv f Y ∧
            divisorOf ((p.2 : X.functionField) - algebraMap k X.functionField c *
              (p.1 : X.functionField)) + m • A = Div.ofSet {Y} :=
  GeomInt.open_geomint_aux hX d hd1 hdX A hA x₀ hcl hreg

end KLOS.NicePencil

end
