module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.General
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.Prime
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.SepFix
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.LargeRatio
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ClosedPtsVanish

set_option maxSynthPendingDepth 3

/-!
# Step B2 of book 6.4.7: pairs in `L(E ⊗ I_p)` separating `p` from `q`

For closed points `p ≠ q` let `V_p ⊆ L(E)` be the subspace of sections vanishing at `p`.  Then:

* `exists_vanishSubspace`: `V_p` is a subspace (the kernel of evaluation at `p`);
* `exists_mem_not_vanish`: `E` very ample separates `p` from `q`: some `s ∈ V_p` is nonzero at `q`
  (and `dim V_p ≥ 2`);
* `genV_prime`: a general `t ∈ V_p` has `div t + E = [y₀]` with `y₀` geometrically integral
  (Bertini 10.1.15 geometric form for `V_p`, which is mobile — its base locus is `{p}` — and has
  image dimension `≥ 2` (`RatioTrdeg`, only for `E` sufficiently ample, see
  `exists_large_ratioTrdeg`); general members of `V_p` are geometrically reduced off `p`
  (`bertini_16_geomReduced`, `W = I_p`));
* `genV_linearIndependent`, `genV_not_vanish`: general pairs of `V_p` are independent, a general
  `s ∈ V_p` does not vanish at `q`;
* mobility and non-compositeness follow as in `General.lean` (`mobile_of_prime`,
  `relClosed_of_prime`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.HP647.Leaf



variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- The subspace `V_p ⊆ L(E)` of sections vanishing at the closed point `p` (including `0`). -/
theorem exists_vanishSubspace (hX : NPVar X k f) (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E) (p : X) (hp : IsClosed ({p} : Set X)),
    ∃ V : Submodule k (L k E), ∀ s : L k E,
      s ∈ V ↔ (s : X.functionField) = 0 ∨ p ∈ (divisorOf (s : X.functionField) + E).supp := by
  letI := functionFieldAlgebra f
  intro S Mo p hp
  refine ⟨Mo.toSheafModel.vanishAt p, fun s => ?_⟩
  by_cases hs : (s : X.functionField) = 0
  · have : s = 0 := Subtype.ext hs
    simp [this]
  · rw [Mo.toSheafModel.mem_vanishAt_iff_mem_supp p (f := s) (fun h => hs (by simp [h]))]
    simp [hs]

/-- General pairs in `V_p` are linearly independent. -/
theorem genV_linearIndependent (hX : NPVar X k f) (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E) (V : Submodule k (L k E)) (hV2 : 2 ≤ Module.finrank k V),
    haveI := Mo.toSheafModel.finiteDimensional
    Bertini.IsGeneral (k := k) (V := V × V)
      (fun p => LinearIndependent k ![((p.1 : L k E) : X.functionField),
        ((p.2 : L k E) : X.functionField)]) := by
  letI := functionFieldAlgebra f
  intro S Mo V hV2
  haveI := Mo.toSheafModel.finiteDimensional
  haveI := hX.charZero
  haveI : Infinite k := CharZero.infinite k
  exact isGeneral_linearIndependent_pair_map ((Submodule.subtype (L k E)) ∘ₗ V.subtype)
    (Subtype.val_injective.comp Subtype.val_injective) hV2

/-- A general `t ∈ V_p` has `div t + E = [y₀]`, `y₀` a geometrically integral prime divisor
(book 10.1.15 geometric form for the mobile system `V_p` of image dimension `≥ 2`, and general
members of `V_p` are geometrically reduced off the codimension-`≥ 2` base locus `{p}`). -/
theorem genV_prime (hX : NPVar X k f) (hdim : 2 ≤ topologicalKrullDim X) (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E) (p : X) (hp : IsClosed ({p} : Set X))
    (V : Submodule k (L k E))
    (hV : ∀ s : L k E, s ∈ V ↔
      (s : X.functionField) = 0 ∨ p ∈ (divisorOf (s : X.functionField) + E).supp)
    (hR : RatioTrdeg V),
    haveI := Mo.toSheafModel.finiteDimensional
    Bertini.IsGeneral (k := k) (V := V)
      (fun t => ∃ y₀ : CodimOne X, divisorOf ((t : L k E) : X.functionField) + E = Div.ofSet {y₀} ∧
        IsGeomIntegralDiv f y₀) := by
  letI := functionFieldAlgebra f
  intro S Mo p hp V hV hR
  exact gen_prime_of_ratio hX hdim E S Mo {p} (Set.finite_singleton p) (by simpa using hp) V
    (fun s => by simpa using hV s) hR

/-- **Sufficiently ample multiples have `dim φ_{V_p} ≥ 2`** (this is where `E` has to be ample
enough).  If `A = d₀ E₀` is very ample then for `n ≥ 2` (say) the projection of `X ⊂ ℙ(L(nA)^∨)` from
`p` has image of dimension `dim X ≥ 2`: a positive-dimensional fibre of the projection lies in a line
through `p`, so `X` would contain a line through `p`, but `(nA · C) ≥ n ≥ 2` for every curve `C`
(no lines).  Alternatively Stacks 0FD5 (`exists_bound_generatesOffSupport_and_isImmersion`): for `n`
large `V_p(nA)` defines an immersion of `X ∖ {p}`, so the ratios generate `K(X)`, of transcendence
degree `dim X ≥ 2`. -/
theorem exists_large_ratioTrdeg (hX : NPVar X k f) (hdim : 2 ≤ topologicalKrullDim X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (D : Div X) (hD : D.IsLocPrincipal)
    (hE : ∀ n : ℕ, 1 ≤ n → Nonempty (VeryAmpleModel S (n • D)))
    (p : X) (hp : IsClosed ({p} : Set X)),
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ n →
      ∀ V : Submodule k (L k (n • D)), (∀ s : L k (n • D),
        s ∈ V ↔ (s : X.functionField) = 0 ∨
          p ∈ (divisorOf (s : X.functionField) + n • D).supp) → RatioTrdeg V :=
  exists_large_family hX hdim

/-- Separation for large multiples (Stacks 0FD5), in the form used by the assembly. -/
theorem exists_sep_of_large' (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (D : Div X) (hD : D.IsLocPrincipal)
    (hE : ∀ n : ℕ, 1 ≤ n → Nonempty (VeryAmpleModel S (n • D)))
    (p : X) (hp : IsClosed ({p} : Set X)),
    ∃ n₀ : ℕ, ∀ n : ℕ, 1 ≤ n → n₀ ≤ n → ∀ q : X, q ≠ p →
      ∃ s : L k (n • D), (s : X.functionField) ≠ 0 ∧
        p ∈ (divisorOf (s : X.functionField) + n • D).supp ∧
        q ∉ (divisorOf (s : X.functionField) + n • D).supp := by
  letI := functionFieldAlgebra f
  intro S D hD hE p hp
  obtain ⟨m₀, h⟩ := exists_sep_of_large hX S D hD (fun m hm => (hE m hm).some) p hp
  refine ⟨m₀, fun n hn hmn q hq => ?_⟩
  obtain ⟨s, hsv, hs0, hsq⟩ := h n hn hmn q hq
  exact ⟨s, hs0, ((((hE n hn).some).toSheafModel.mem_vanishAt_iff_mem_supp p (f := s) (fun h => hs0 (by simp [h]))).1 hsv), hsq⟩

/-- **Step B2** (assembly). -/
theorem exists_pair_separating' (hX : NPVar X k f) (hdim : 2 ≤ topologicalKrullDim X) (E : Div X)
    (p q : X) (hp : IsClosed ({p} : Set X)) (hq : IsClosed ({q} : Set X)) (hpq : p ≠ q) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E),
    (∀ V : Submodule k (L k E), (∀ s : L k E, s ∈ V ↔
      (s : X.functionField) = 0 ∨ p ∈ (divisorOf (s : X.functionField) + E).supp) →
      RatioTrdeg V ∧ ∃ s ∈ V, (s : X.functionField) ≠ 0 ∧
        q ∉ (divisorOf (s : X.functionField) + E).supp) →
    ∃ s t : X.functionField, IsPair k E s t ∧ p ∈ pairBase E s t ∧ q ∉ pairBase E s t := by
  letI := functionFieldAlgebra f
  intro S Mo hR
  haveI := Mo.toSheafModel.finiteDimensional
  haveI := hX.charZero
  haveI : Infinite k := CharZero.infinite k
  haveI : IsProper f := hX.isProper
  obtain ⟨V, hV⟩ := exists_vanishSubspace hX E S Mo p hp
  obtain ⟨hRV, hsep⟩ := hR V hV
  have hV2 := RatioTrdeg.two_le_finrank hX E S Mo V hRV
  have hP := genV_prime hX hdim E S Mo p hp V hV hRV
  have h := ((genV_linearIndependent hX E S Mo V hV2).and
    ((isGeneral_comp_fst (W := V) hP).and (isGeneral_comp_snd (V := V) hP))).and
    (isGeneral_comp_fst (W := V) (genV_not_vanish_of_sep hX E S Mo q V hsep))
  obtain ⟨c, ⟨hli, ⟨y₁, h1, -⟩, ⟨y₂, h2, hg2⟩⟩, hq'⟩ := h.exists
  have hmob := mobile_of_prime hX E _ _ hli y₁ y₂ h1 h2
  have hrc := relClosed_of_prime hX E _ _ hli hmob (c.1 : L k E).2 (c.2 : L k E).2 y₂ h2 hg2
  have hs0 : ((c.1 : L k E) : X.functionField) ≠ 0 := hli.ne_zero 0
  have ht0 : ((c.2 : L k E) : X.functionField) ≠ 0 := hli.ne_zero 1
  refine ⟨_, _, ⟨(c.1 : L k E).2, (c.2 : L k E).2, hli, hmob, hrc⟩, ?_, ?_⟩
  · exact ⟨((hV _).1 c.1.2).resolve_left hs0, ((hV _).1 c.2.2).resolve_left ht0⟩
  · exact fun h => hq' h.1

end KLOS.HP647.Leaf

end
