module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Pairs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.BasisAmple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Unique
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.General
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.Separating
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.StepA
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.StepC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.VeryAmple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Degree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField

set_option maxSynthPendingDepth 3

/-!
# Leaves of book 6.4.7 (`HP_proportional`, `HP_complete`, `HP_ample`), cluster P-deg

Notation: `HP f H` = non-composite algebraic t-pencils with `ℚ`-Cartier fibres linearly similar to
the ample `ℚ`-Cartier divisor `H`.  We fix a very ample model `Mo : VeryAmpleModel S E` with
`E ~ m H` (`exists_veryAmple_for_HP`, assembled from `exists_basisAmple_of_isAmpleDiv`,
`isConstantField_of_npVar`, `KLOS.exists_kStr`, `VeryAmpleAux.exists_veryAmpleModel'`).

* `pairPencil_mem_HP` (Step A, pencil theory, no Bertini): a pair `s, t ∈ L(E)` with `IsPair`
  gives `algTPencil k(t/s) ∈ HP`, and its base locus is `Z(s) ∩ Z(t)`.
* `exists_pair_general` (Step B1, Bertini 10.1.15/16 applied to `L(E)`, `IsGeneral.and`):
  for finitely many points there is a pair in general position for all of them.
* `exists_pair_separating` (Step B2, Bertini for `L(E ⊗ I_p)`): for closed `p ≠ q` there is a pair
  with `p ∈ Z(s) ∩ Z(t)`, `q ∉ Z(s) ∩ Z(t)`.
* `tDeg_cycleDegree_of_HP` (Step C, books 6.2.6 + 6.4.3 + 6.4.4): `tDeg` of a member of `HP` is
  proportional to `deg_{𝒪(E)}` on curves missing the base locus.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HP647

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

section Prelim

variable [IsIntegral X] [IsLocallyNoetherian X]

theorem isCartierAt_nsmul {D : Div X} {x : X} (h : IsCartierAt D x) (d : ℕ) :
    IsCartierAt (d • D) x := by
  induction d with
  | zero => exact ⟨1, one_ne_zero, fun y _ => by simp⟩
  | succ n ih =>
    obtain ⟨g, hg0, hg⟩ := h
    obtain ⟨g', hg0', hg'⟩ := ih
    refine ⟨g' * g, mul_ne_zero hg0' hg0, fun y hy => ?_⟩
    rw [Scheme.ord_mul hg0' hg0, hg' y hy, hg y hy, succ_nsmul]
    rfl

theorem isQCartier_nsmul {D : Div X} (h : IsQCartier D) {d : ℕ} (hd : 0 < d) :
    IsQCartier (d • D) := by
  obtain ⟨m, hm, hmD⟩ := h
  refine ⟨m, hm, fun x => ?_⟩
  have := isCartierAt_nsmul (hmD x) d
  rwa [smul_comm] at this

/-- An ample `ℚ`-Cartier divisor has a multiple linearly equivalent to an effective ample divisor
(`IsBasisAmple`, i.e. `E` is the divisor of a section of an ample line bundle with the topology
basis property), which is `ℚ`-Cartier. -/
theorem exists_basisAmple_of_isAmpleDiv (hX : NPVar X k f) (H : Div X) (hH : IsAmpleDiv H) :
    ∃ (m : ℕ) (E : Div X), 1 ≤ m ∧ IsBasisAmple X E ∧ LinEquiv X E (m • H) ∧ IsQCartier E := by
  haveI := hX.isProper
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact BasisAmple.exists_basisAmple_aux H hH

/-- The constant field of an `NPVar` is `k`: a rational function without poles is a constant. -/
theorem isConstantField_of_npVar (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    IsConstantField X k :=
  KLOS.Pdeg.isConstantField_of_npVar' hX

/-- A very ample model `𝒪(E)` of a divisor `E ~ m H`, `m ≥ 1`, with `E` `ℚ`-Cartier. -/
theorem exists_veryAmple_for_HP (hX : NPVar X k f) (H : Div X) (hH : IsAmpleDiv H) :
    letI := functionFieldAlgebra f
    ∃ (S : KStr X k) (E : Div X) (m : ℕ), 1 ≤ m ∧ LinEquiv X E (m • H) ∧ IsQCartier E ∧
      Nonempty (VeryAmpleModel S E) := by
  letI := functionFieldAlgebra f
  obtain ⟨m, E₀, hm, hba, hlin, hq⟩ := exists_basisAmple_of_isAmpleDiv hX H hH
  have hc := isConstantField_of_npVar hX
  haveI := hX.charZero
  obtain ⟨S⟩ := exists_kStr (κ := k) hX.normal f hX.proj hc
  obtain ⟨d₀, hd₀, hv⟩ := VeryAmpleAux.exists_veryAmpleModel' S hX.normal hc hba
  refine ⟨S, (1 * d₀) • E₀, d₀ * m, Nat.mul_pos hd₀ hm, ?_, ?_, hv 1 le_rfl⟩
  · rw [one_mul, mul_smul]
    exact LinEquiv.nsmul d₀ hlin
  · rw [one_mul]; exact isQCartier_nsmul hq hd₀

/-- The ample family used by `HP_complete`, `HP_ample`: a locally principal `ℚ`-Cartier `D ~ m H`
all of whose multiples `n D` (`n ≥ 1`) are very ample (same `κ`-structure `S`). -/
theorem exists_ample_family (hX : NPVar X k f) (H : Div X) (hH : IsAmpleDiv H) :
    letI := functionFieldAlgebra f
    ∃ (S : KStr X k) (D : Div X) (m : ℕ), 1 ≤ m ∧ LinEquiv X D (m • H) ∧
      IsQCartier D ∧ D.IsLocPrincipal ∧ ∀ n : ℕ, 1 ≤ n → Nonempty (VeryAmpleModel S (n • D)) := by
  letI := functionFieldAlgebra f
  obtain ⟨m, E₀, hm, hba, hlin, hq⟩ := exists_basisAmple_of_isAmpleDiv hX H hH
  have hc := isConstantField_of_npVar hX
  haveI := hX.charZero
  haveI := isNormal_of_isNormalScheme hX.normal
  obtain ⟨S⟩ := exists_kStr (κ := k) hX.normal f hX.proj hc
  obtain ⟨d₀, hd₀, hv⟩ := VeryAmpleAux.exists_veryAmpleModel' S hX.normal hc hba
  refine ⟨S, d₀ • E₀, d₀ * m, Nat.mul_pos hd₀ hm, ?_, isQCartier_nsmul hq hd₀,
    hba.isLocPrincipal.nsmul d₀, fun n hn => ?_⟩
  · rw [mul_smul]; exact LinEquiv.nsmul d₀ hlin
  · obtain ⟨Mo⟩ := hv n hn
    rw [← mul_smul]
    exact ⟨Mo⟩

end Prelim

section Pencil

variable [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- **Step A.** A pair `s, t ∈ L(E)` with `IsPair` (independent, no fixed component, `k(t/s)`
algebraically closed in `K(X)`) spans the pencil `F = k(t/s)` of transcendence degree one whose
fibres are the divisors `div P(t,s) + (deg P) E` (`P` irreducible binary form), which are
`ℚ`-Cartier and linearly equivalent to `(deg P) E ~ (deg P) m H`; its base locus is
`Z(s) ∩ Z(t)`. -/
theorem pairPencil_mem_HP (hX : NPVar X k f) (H E : Div X) (m : ℕ) (hm : 1 ≤ m)
    (hE : LinEquiv X E (m • H)) (hEq : IsQCartier E) (s t : X.functionField)
    (hst : letI := functionFieldAlgebra f; IsPair k E s t) :
    letI := functionFieldAlgebra f
    algTPencil (pairField (k := k) s t) ∈ HP f H ∧ PencilField.IsPencil f (pairField (k := k) s t) ∧
      pBase f (pairField (k := k) s t) = pairBase E s t := by
  exact Leaf.pairPencil_mem_HP' hX H E m hm hE hEq s t hst

/-- **Step B1** (Bertini).  `E` very ample.  For finitely many points `z` there is a pair
`s, t ∈ L(E)` (non-composite, mobile) such that the pencil is in general position for all `z`.
The conditions on `(s,t)` are "general" (`Bertini.IsGeneral` on `L(E) × L(E)`): `k(t/s)`
algebraically closed by Bertini 10.1.15 applied to the generic member over `k(λ)`; `z ⊄` fibre
because `V = L(E)` is very ample (a general projection to `ℙ¹` is non-constant on every positive
dimensional subvariety); `closure z ∩ Z(s) ∩ Z(t)` of codimension `≥ 2` in `closure z`
(10.1.16 with `W = ∅`, `Z_i = closure z`). -/
theorem exists_pair_general (hX : NPVar X k f) (hdim : 2 ≤ topologicalKrullDim X) (E : Div X)
    (Z : Finset X)
    (hE : letI := functionFieldAlgebra f; ∃ S : KStr X k, Nonempty (VeryAmpleModel S E)) :
    letI := functionFieldAlgebra f
    ∃ s t : X.functionField, IsPair k E s t ∧ ∀ z ∈ Z,
      InGeneralPosition (algTPencil (pairField (k := k) s t)) (pairBase E s t) z := by
  letI := functionFieldAlgebra f
  obtain ⟨S, ⟨Mo⟩⟩ := hE
  exact Leaf.exists_pair_general' hX hdim E Z S Mo

/-- **Step B2** (Bertini).  `E` very ample, `p ≠ q` closed points: pairs in `L(E ⊗ I_p)` that are
general (non-composite by 10.1.15 for `V_p = H⁰(𝒪(E) ⊗ I_p)`, whose base locus is `{p}`,
of codimension `≥ 2`) vanish at `p`, and do not both vanish at `q` as `E` separates points. -/
theorem exists_pair_separating (hX : NPVar X k f) (hdim : 2 ≤ topologicalKrullDim X) (E : Div X)
    (p q : X)
    (hp : IsClosed ({p} : Set X)) (hq : IsClosed ({q} : Set X)) (hpq : p ≠ q)
    (hE : letI := functionFieldAlgebra f; ∃ S : KStr X k, ∃ _ : VeryAmpleModel S E,
      ∀ V : Submodule k (L k E), (∀ s : L k E, s ∈ V ↔
        (s : X.functionField) = 0 ∨ p ∈ (divisorOf (s : X.functionField) + E).supp) →
        Leaf.RatioTrdeg V ∧ ∃ s ∈ V, (s : X.functionField) ≠ 0 ∧
          q ∉ (divisorOf (s : X.functionField) + E).supp) :
    letI := functionFieldAlgebra f
    ∃ s t : X.functionField, IsPair k E s t ∧ p ∈ pairBase E s t ∧ q ∉ pairBase E s t := by
  letI := functionFieldAlgebra f
  obtain ⟨S, Mo, hR⟩ := hE
  exact Leaf.exists_pair_separating' hX hdim E p q hp hq hpq S Mo hR

/-- **Step B2, family form.**  For closed points `p ≠ q` (and `dim X ≥ 2`) there are a *sufficiently
ample* multiple `E` of the ample divisor `H` (`E ~ m H`, `ℚ`-Cartier) and a pair `s, t ∈ L(E)` as in
`exists_pair_separating`.  (`E` must depend on `p`: for a merely very ample `E` the statement is
false, e.g. `X` the quadric cone, `E` the hyperplane class and `p` the vertex.) -/
theorem exists_pair_separating_family (hX : NPVar X k f) (hdim : 2 ≤ topologicalKrullDim X)
    (H : Div X) (hH : IsAmpleDiv H) (p q : X)
    (hp : IsClosed ({p} : Set X)) (hq : IsClosed ({q} : Set X)) (hpq : p ≠ q) :
    letI := functionFieldAlgebra f
    ∃ (E : Div X) (m : ℕ), 1 ≤ m ∧ LinEquiv X E (m • H) ∧ IsQCartier E ∧
      ∃ s t : X.functionField, IsPair k E s t ∧ p ∈ pairBase E s t ∧ q ∉ pairBase E s t := by
  letI := functionFieldAlgebra f
  haveI := hX.charZero
  obtain ⟨S, D, m, hm, hlin, hq0, hD, hv⟩ := exists_ample_family hX H hH
  obtain ⟨n₀, hn₀⟩ := Leaf.exists_large_ratioTrdeg hX hdim S D hD hv p hp
  obtain ⟨n₁, hn₁⟩ := Leaf.exists_sep_of_large' hX S D hD hv p hp
  set n := max (max n₀ n₁) 1 with hn
  have hn1 : 1 ≤ n := le_max_right _ _
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn1' : n₁ ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨Mo⟩ := hv n hn1
  refine ⟨n • D, n * m, Nat.mul_pos hn1 hm, ?_,
    isQCartier_nsmul hq0 hn1, ?_⟩
  · have := LinEquiv.nsmul n hlin
    rwa [← mul_smul] at this
  · refine exists_pair_separating hX hdim _ p q hp hq hpq ⟨S, Mo, fun V hV => ⟨hn₀ n hn0 hn1 V hV, ?_⟩⟩
    obtain ⟨s, hs0, hps, hsq⟩ := hn₁ n hn1 hn1' q (Ne.symm hpq)
    exact ⟨s, (hV s).2 (Or.inr hps), hs0, hsq⟩

/-- **Step C** (books 6.2.6 + 6.4.3 + 6.4.4; the heart of `HP_proportional`).  `L = 𝒪(E)`, `E ~ m H`.
A non-composite pencil `F` whose fibre divisors are `ℚ`-Cartier and linearly similar to `H` has
`q · tDeg = p · deg_L` on curves missing the base locus, with `p, q` independent of the curve.
Proof sketch: by 6.2.4 (`fieldDeg_eq_iSup_card`, `dense_completelySplit`) `tDeg(c)` is the degree
of `C = closure c → C_F` (a morphism as `C ∩ B = ∅`); the fibres are linearly equivalent, so for
a general fibre `Δ` (reduced, as `F` is non-composite) `tDeg(c) = (C · Δ)`; and
`m₁ Δ ~ m₂ H`, `E ~ m H` give `m₁ m (C · Δ) = m₂ (C · E) = m₂ deg_L(C)`. -/
theorem tDeg_cycleDegree_of_HP (hX : NPVar X k f) (H E : Div X) (m : ℕ) (hm : 1 ≤ m)
    (hE : LinEquiv X E (m • H)) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : SheafModel S E) (F : PencilField f)
    (hF : F.IsPencil f) (hrc : F.IsRelClosed f)
    (hfib : ∀ y, pVertical f F y → IsQCartier (fibreDiv F y) ∧ LinSimilar (fibreDiv F y) H),
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ c : X, IsCurvePt c → Disjoint (closure {c}) (pBase f F) →
      (q : ℕ∞) * tDeg (pTPencil f F) c = ((p * (cycleDegree k f Mo.M c).toNat : ℕ) : ℕ∞) :=
  Leaf.tDeg_cycleDegree_of_HP' hX H E m hm hE

end Pencil

end KLOS.HP647

end
