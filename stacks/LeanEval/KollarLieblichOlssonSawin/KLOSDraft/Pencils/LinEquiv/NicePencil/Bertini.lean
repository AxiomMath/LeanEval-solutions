module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.Open
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.Point
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.Pair
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ZariskiTuple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.PencilDefs

set_option maxSynthPendingDepth 3

/-!
# Bertini input for `exists_nice_pencil` (divisor-level statement)

A *good pair* on a normal projective variety `X` of dimension `d + 1 ≥ 2` over `k` (char `0`,
`k` algebraically closed in `K(X)`): two general sections `s, t` of `|E|`, `E = mA` with `A` ample
and `m ≫ 0`, vanishing at a prescribed closed regular point `x₀ ∉ W`.  Book 10.1.15/10.1.16 (+ the
irreducibility of the generic member of the pencil, i.e. of `X_{k(λ)}`):

* `s, t ∈ L(E)` are independent, have no common component (`Z(s) ∩ Z(t)` has codimension `2`,
  `bertini_tuple_irreducible` with `c = 2`) and `k(t/s)` is algebraically closed in `K(X)`
  (`bertini_irreducible`: `IsPair`);
* `x₀ ∈ Z(s) ∩ Z(t)`, a closed point at which `X` is regular (`bertini_16_regular`), `x₀ ∉ W`;
* the pencil is in general position for the finitely many prime divisors `y ∈ A`
  (`closure {y} ∩ Z(s) ∩ Z(t)` has codimension `2` in `closure {y}`; `y` lies in no member);
* all but finitely many members `Z(t - c s)`, `c ∈ k`, are geometrically integral prime divisors
  (generic geometric integrality of `Z(t - λ s) ⊂ X_{k(λ)}` spreads out to a nonempty open of `𝔸¹`).

The Bertini inputs are the proved lemmas of `Open.lean`; here they are combined.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

/-- **Bertini for a pair of general sections** (see the module docstring). -/
theorem exists_bertini_pair [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (A : Finset (CodimOne X)) (W : Set X)
    (hW : IsCodimTwo W) :
    letI := functionFieldAlgebra f
    ∃ (E : Div X) (s t : X.functionField), IsQCartier E ∧ HP647.IsPair k E s t ∧
      (∃ x₀ ∈ HP647.pairBase E s t, IsClosed ({x₀} : Set X) ∧
        IsRegularLocalRing (X.presheaf.stalk x₀) ∧ x₀ ∉ W) ∧
      (∀ y ∈ A, InGeneralPosition (algTPencil (HP647.pairField (k := k) s t))
        (HP647.pairBase E s t) y.1) ∧
      ∃ Bad : Set k, Bad.Finite ∧ ∀ c : k, c ∉ Bad → ∃ Y : CodimOne X, IsGeomIntegralDiv f Y ∧
        divisorOf (t - algebraMap k X.functionField c * s) + E = Div.ofSet {Y} := by
  letI := functionFieldAlgebra f
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  haveI := hX.charZero
  haveI : Infinite k := CharZero.infinite k
  obtain ⟨x₀, hcl, hreg, hxW'⟩ := exists_closed_regular_not_mem' hX (W ∪ ⋃ y ∈ A, closure ({y.1} : Set X))
    (hW.1.union (isClosed_biUnion_finset fun y _ => isClosed_closure))
    (by
      rintro (h | h)
      · have hmax : IsMax (genericPoint X) := fun b _ => genericPoint_specializes b
        have := hW.2 _ h
        rw [Order.coheight_eq_zero.mpr hmax] at this; exact absurd this (by simp)
      · obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.1 h
        have h1 : y.1 ⤳ genericPoint X := specializes_iff_mem_closure.2 h
        have hmax : IsMax (genericPoint X) := fun b _ => genericPoint_specializes b
        have h2 : genericPoint X ≤ y.1 := h1
        have hmy : IsMax y.1 := fun c hc => le_trans (hmax (le_trans h2 hc)) h2
        have := y.2
        rw [Order.coheight_eq_zero.mpr hmy] at this; exact absurd this (by simp))
  have hxW : x₀ ∉ W := fun h => hxW' (Or.inl h)
  have hxA : ∀ y ∈ A, x₀ ∉ closure ({y.1} : Set X) := fun y hy h =>
    hxW' (Or.inr (Set.mem_iUnion₂.2 ⟨y, hy, h⟩))
  obtain ⟨H, hHfin, hH⟩ := exists_isAmpleDiv_deg hX
  obtain ⟨m₁, A₀, hm₁, hA₀, hlin, hA₀q⟩ := HP647.exists_basisAmple_of_isAmpleDiv hX H hH
  have hfinA : A₀.IsFin := isFin_of_linEquiv hX hlin (isFin_nsmul hHfin m₁)
  obtain ⟨a, ha1, ha⟩ := open_isPair hX d hd1 hdX A₀ hA₀ x₀ hcl hreg
  obtain ⟨b, hb1, hb⟩ := open_genpos hX d hd1 hdX A₀ hA₀ x₀ hcl hreg A hxA
  obtain ⟨c, hc1, hc⟩ := open_geomint hX d hd1 hdX A₀ hA₀ x₀ hcl hreg
  set m := max (max a b) c with hm
  have hma : a ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hmb : b ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hmc : c ≤ m := le_max_right _ _
  have hm1 : 1 ≤ m := le_trans ha1 hma
  have hAm : IsBasisAmple X (m • A₀) := hA₀.smul hm1
  have hκ : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  have hfinm : (m • A₀).IsFin := isFin_nsmul hfinA m
  haveI : FiniteDimensional k (L k (m • A₀)) := finiteDimensional_L hX.normal f hX.proj k hκ hAm
  obtain ⟨V, hV⟩ := exists_vanSub hX (m • A₀) hfinm x₀ hreg
  haveI : FiniteDimensional k V :=
    Submodule.finiteDimensional_of_le (fun g hg => ((hV g).1 hg).1)
  obtain ⟨U₁, hU₁, hne₁, h₁⟩ := ha m hma V hV
  obtain ⟨U₂, hU₂, hne₂, h₂⟩ := hb m hmb V hV
  obtain ⟨U₃, hU₃, hne₃, h₃⟩ := hc m hmc V hV
  obtain ⟨p, hp12, hp3⟩ := IsZariskiOpen.nonempty_inter (hU₁.inter hU₂) hU₃
    (IsZariskiOpen.nonempty_inter hU₁ hU₂ hne₁ hne₂) hne₃
  obtain ⟨hp1, hp2⟩ := hp12
  have hpair := h₁ p hp1
  have hsV : (p.1 : X.functionField) ∈ V := p.1.2
  have hs0 := NicePencil.pair_ne_zero_left hpair
  have htV : (p.2 : X.functionField) ∈ V := p.2.2
  have ht0 := NicePencil.pair_ne_zero_right hpair
  have hxs := ((hV _).1 hsV).2.resolve_left hs0
  have hxt := ((hV _).1 htV).2.resolve_left ht0
  exact ⟨m • A₀, p.1, p.2, HP647.isQCartier_nsmul hA₀q hm1, hpair, ⟨x₀, ⟨hxs, hxt⟩, hcl, hreg, hxW⟩,
    h₂ p hp2 hpair, h₃ p hp3 hpair⟩

end KLOS.NicePencil

end
