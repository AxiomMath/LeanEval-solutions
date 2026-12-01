module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Pairs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PairPlaces
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.Trdeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.Places

set_option maxSynthPendingDepth 3

/-!
# Algebra of a pair of sections with prime divisors (book 6.4.7, Step B)

Shared by `Leaf/General.lean` and `Leaf/Separating.lean`.  Let `s, t ∈ L(E)` be linearly
independent and suppose that `div t + E = [y₂]` is a single prime divisor of multiplicity one
(and likewise for `s`).  Then:

* `mobile_of_prime`: `s, t` have no common component (otherwise `y₁ = y₂`, so `div (s/t) = 0`,
  `s/t` is a constant);
* `relClosed_of_prime`: if moreover `y₂` is geometrically integral, `k(t/s)` is algebraically closed
  in `K(X)`.  Proof sketch: `u = t/s`, `ord_{y₂}(u) = 1` (mobile), so `V₀ = k(u) ∩ 𝒪_{y₂}` is the
  `u`-adic valuation ring of `k(u)` (residue field `k`).  If `a ∈ K(X)` is algebraic over `k(u)`, put
  `F₁ = k(u)(a)`, `d = [F₁ : k(u)]`.  `W = F₁ ∩ 𝒪_{y₂}` is a valuation ring of `F₁` over `V₀` with
  ramification index `1` (`ord_{y₂}(u) = 1`) and residue field algebraic over `k` inside `κ(y₂)`, hence
  equal to `k` (`y₂` geometrically integral, char 0: `k` is algebraically closed in `κ(y₂)`).  So
  `e(W/V₀) = f(W/V₀) = 1`.  Every other place `W'` of `F₁` over `V₀` is of the form `F₁ ∩ 𝒪_{y'}`
  for a prime divisor `y'` (`exists_vertical_of_place`, EXTERNAL: properness + normality), and then
  `ord_{y'}(u) > 0`, i.e. `y' ∈ Supp(div t + E) = {y₂}`, so `W' = W`.  By the fundamental identity
  `∑ e_i f_i = d` (`Ideal.sum_ramification_inertia`), `d = 1`, i.e. `a ∈ k(u)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- **EXTERNAL (N-V3, surjectivity of vertical divisors onto places).**  `X` normal projective
variety, `F ⊂ K(X)` a pencil field (`trdeg 1`) and `V ≠ F` a valuation subring of `F` containing `k`:
there is a prime divisor `y` of `X` with `F ∩ 𝒪_{X,y} = V`.  Proof: the closure `Γ ⊂ X × C` of the
graph of `X ⇢ C` (`C` the smooth projective model of `F/k`) is proper over `C`, hence `Γ → C` is
surjective; the fibre `Γ_c` over the closed point `c ↔ V` is a Cartier divisor, all of whose
components have dimension `dim X - 1`; the fibre of `Γ → X` over a point of the base locus (codimension
`≥ 2`) is `{x} × C` (Zariski's main theorem, `X` normal), so no component of `Γ_c` lies over the base
locus, hence each maps birationally onto a prime divisor of `X`. -/
theorem exists_vertical_of_place (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) :
    letI := functionFieldAlgebra f
    ∀ V : ValuationSubring F, (∀ c : k, algebraMap k F c ∈ V) → V ≠ ⊤ →
    ∃ y : CodimOne X, pVertical f F y ∧
      (∀ a : F, a ∈ V ↔ (a : X.functionField) ∈ pRing f F y.1) :=
  exists_vertical_of_place_aux hX F hF

/-- No common component for a linearly independent pair of "prime" members. -/
theorem mobile_of_prime (hX : NPVar X k f) (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (s t : X.functionField), LinearIndependent k ![s, t] →
      ∀ y₁ y₂ : CodimOne X, divisorOf s + E = Div.ofSet {y₁} → divisorOf t + E = Div.ofSet {y₂} →
        ∀ y : CodimOne X, ¬ (0 < divisorOf s y + E y ∧ 0 < divisorOf t y + E y) := by
  letI := functionFieldAlgebra f
  intro s t hli y₁ y₂ hs ht y ⟨h1, h2⟩
  have hs0 : s ≠ 0 := by
    intro h; have := hli.ne_zero 0; simp [h] at this
  have ht0 : t ≠ 0 := by
    intro h; have := hli.ne_zero 1; simp [h] at this
  have e1 : y = y₁ := by
    have := congrFun hs y
    simp only [Pi.add_apply, Div.ofSet] at this
    by_contra hne
    simp [hne] at this
    omega
  have e2 : y = y₂ := by
    have := congrFun ht y
    simp only [Pi.add_apply, Div.ofSet] at this
    by_contra hne
    simp [hne] at this
    omega
  have hy : y₁ = y₂ := e1.symm.trans e2
  subst hy
  have hdiv : divisorOf s = divisorOf t := by
    funext z
    have h1 := congrFun hs z
    have h2 := congrFun ht z
    simp only [Pi.add_apply] at h1 h2
    omega
  have hc := KLOS.Pdeg.isConstantField_of_npVar' hX
  have heff : Div.IsEffective (divisorOf (s / t)) := by
    intro z
    have : divisorOf (s / t) z = divisorOf s z - divisorOf t z := by
      simp only [divisorOf, div_eq_mul_inv]
      rw [Scheme.ord_mul hs0 (inv_ne_zero ht0), ord_inv ht0]; ring
    rw [this, hdiv]; simp
  obtain ⟨c, hc⟩ := (hc _).1 (Or.inl heff)
  have hst : s = c • t := by
    rw [Algebra.smul_def, hc]; field_simp
  have := (LinearIndependent.pair_iff.1 hli) 1 (-c) (by
    rw [one_smul, neg_smul, hst]; simp)
  exact one_ne_zero this.1

/-- `k(t/s)` is algebraically closed in `K(X)` when `div t + E` is a geometrically integral prime
divisor of multiplicity one and `s, t` have no common component. -/
theorem relClosed_of_prime (hX : NPVar X k f) [IsProper f] (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (s t : X.functionField), LinearIndependent k ![s, t] →
      (∀ y : CodimOne X, ¬ (0 < divisorOf s y + E y ∧ 0 < divisorOf t y + E y)) →
      s ∈ L k E → t ∈ L k E →
      ∀ y₂ : CodimOne X, divisorOf t + E = Div.ofSet {y₂} → IsGeomIntegralDiv f y₂ →
        ∀ a : X.functionField, IsAlgebraic (pairField (k := k) s t) a →
          a ∈ pairField (k := k) s t := by
  letI := functionFieldAlgebra f
  intro s t hli hmob hsL htL y₂ hdt hgeom a ha
  haveI := Pcore.instNormal hX
  have hκ := KLOS.Pdeg.isConstantField_of_npVar' hX
  have hs0 : s ≠ 0 := by
    intro h; have := hli.ne_zero 0; simp [h] at this
  have ht0 : t ≠ 0 := by
    intro h; have := hli.ne_zero 1; simp [h] at this
  have hsE := ((mem_L k hκ).1 hsL).resolve_left hs0
  have hu0 : t / s ≠ 0 := div_ne_zero ht0 hs0
  have hordu : ∀ y : CodimOne X, X.ord (t / s) y.1 =
      (divisorOf t y + E y) - (divisorOf s y + E y) := by
    intro y
    rw [div_eq_mul_inv, Scheme.ord_mul ht0 (inv_ne_zero hs0), Pcore.ord_inv' hs0]
    simp only [divisorOf]; ring
  have hy2 : divisorOf t y₂ + E y₂ = 1 := by
    have := congrFun hdt y₂
    simpa [Div.ofSet] using this
  have hne : ∀ y : CodimOne X, y ≠ y₂ → divisorOf t y + E y = 0 := by
    intro y hy
    have := congrFun hdt y
    simpa [Div.ofSet, hy] using this
  have ord1 : X.ord (t / s) y₂.1 = 1 := by
    rw [hordu]
    have h1 := hmob y₂
    have h2 := hsE y₂
    simp only [Pi.add_apply] at h1 h2
    omega
  have posiff : ∀ y : CodimOne X, 0 < X.ord (t / s) y.1 → y = y₂ := by
    intro y hy
    by_contra hne'
    rw [hordu, hne y hne'] at hy
    have h2 := hsE y
    simp only [Pi.add_apply] at h2
    omega
  have hutr : Transcendental k (t / s) := by
    intro halg
    obtain ⟨c, hc⟩ := hX.algClosed _ halg
    have := Pcore.ord_algebraMap_k hX c y₂.1
    rw [← hc] at ord1
    omega
  set F : PencilField f := pairField (k := k) s t with hFdef
  have huF : t / s ∈ F := IntermediateField.mem_adjoin_simple_self k (t / s)
  have hF : F.IsPencil f := KLOS.Plin.trdeg_adjoin_simple hutr
  have hlift : PlaceLift hX := fun F' hF' V hk hV =>
    haveI := hX.isProper
    exists_vertical_of_place hX F' hF' V hk hV
  exact mem_of_alg hX F y₂ a hlift hgeom hF ⟨t / s, huF⟩ ord1 posiff
    ((mem_V0_iff hX F y₂ _).2 (Or.inr (by simp only; omega))) ha

end KLOS.HP647.Leaf

end
