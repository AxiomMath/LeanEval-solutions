module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Linearity.Linear
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Linearity.Place
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Assembly657.Bridges
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.RationalMembers
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.E13
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Final
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Conic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Assembly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.Connected
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.Main

set_option maxSynthPendingDepth 3

/-!
# Nodes of cluster P-lin (book 6.1.12, 6.1.13, 6.5.1–6.5.9)

Standing hypotheses: `NPVar X k f` (normal, projective, char 0, `k` algebraically closed in
`K(X)`), `d ≥ 1`, `dim X = d + 1`, `L` ample invertible, weight `w = degree k f d L`.
See `blueprint/B-Plin.md` for the dependency graph. Statement conventions:

* a reduced divisor is given by its finite set `S` of components, as `Div.ofSet S`;
* "`F` is an (algebraic) pencil" means `k ⊂ F ⊂ K(X)`, `trdeg_k F = 1`; its t-pencil is
  `algTPencil F` (members = fibres minus base locus, connected components);
* the book's hypothesis "`D_μ` smooth along a geometrically irreducible `W ⊂ D_μ`" (6.5.4/6.5.5,
  6.1.13 (2)) is used in the only form needed in 6.5.7, `W` = a component `y` of `D_μ` that is
  geometrically integral (then smoothness along `y` is automatic in char 0).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-! ### Rationality and linearity tests -/

/-- **Book 6.1.12 (rationality test, Abhyankar).** A non-composite pencil with a smooth closed
base point has a parameter curve of genus `0`. -/
theorem isRationalPencil_of_smoothBasePoint (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 → IsNonComposite F →
      HasSmoothBasePoint F → IsRationalPencil F :=
  isRationalPencil_of_smoothBasePoint' hX

/-- **Book 6.1.13 (2) / 6.5.4 (1),(2).** If a vertical prime divisor `y` is geometrically integral,
it lies over a `k`-rational point of the parameter curve. -/
theorem isKRational_of_isGeomIntegralDiv (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 → IsNonComposite F →
      ∀ y : CodimOne X, IsVertical F y → IsGeomIntegralDiv f y → IsKRational F y := by
  intro F hF _ y hv hy
  haveI := hX.charZero
  exact isKRational_aux (f := f) hX.normal F hF y hv hy

/-- **E10 / book 6.5.4 (3).** A genus-`0` pencil with a `k`-rational vertical divisor is linear
(a smooth conic with a `k`-point is `ℙ¹`). -/
theorem isLinearPencil_of_isKRational (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 → IsRationalPencil F →
      ∀ y : CodimOne X, IsVertical F y → IsKRational F y → IsLinearPencil F := by
  intro F _ hrat y _ hK
  exact isLinearPencil_of_isKRational_aux (f := f) hX.normal (by haveI := hX.charZero; exact two_ne_zero) F hrat y hK

/-! ### Members of pencils (6.5.1 – 6.5.6) -/

/-- **Book 6.5.1 (Fact, linear case) + positivity of `deg`.** A true member of a linear
non-composite pencil which is a member of the t-pencil (fibre minus base locus connected) is a generically minimal member for an ample degree function. -/
theorem isGenMinMember_of_isTrueMember (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 → IsNonComposite F →
      IsLinearPencil F → ∀ S, S ∈ algTPencil F → IsTrueMember F S →
        IsGenMinMember (degree k f d L) (algTPencil F) S :=
  fun F hF hnc hlin S hSm hS => TrueMembers.isGenMinMember_aux hX d hdX L hL F hF hnc hlin S hS hSm

/-- **E13.** Two true members of a linear pencil (reduced fibres over `k`-points of `ℙ¹`) are
linearly equivalent: their difference is `div ((t - t₁)/(t - t₂))`. -/
theorem linEquiv_of_isTrueMember (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 → IsNonComposite F →
      IsLinearPencil F → ∀ S₁ S₂, IsTrueMember F S₁ → IsTrueMember F S₂ →
        LinEquiv X (Div.ofSet S₁) (Div.ofSet S₂) :=
  fun F _ _ hlin S₁ S₂ h₁ h₂ => TrueMembers.linEquiv_aux hX F hlin S₁ S₂ h₁ h₂

/-- **Book 6.5.3.** For a rational non-composite pencil there is a cofinite set `Λ*` of generically
minimal members which are pairwise linearly equivalent (irreducible fibres over the closed points
of least degree, `1` or `2`, of the genus-`0` curve). -/
theorem exists_cofinite_linEquiv_gmin (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 → IsNonComposite F →
      IsRationalPencil F →
      ∃ Λ : Set (Set (CodimOne X)), Λ ⊆ gminMembers (degree k f d L) (algTPencil F) ∧
        (gminMembers (degree k f d L) (algTPencil F) \ Λ).Finite ∧
        ∀ D₁ ∈ Λ, ∀ D₂ ∈ Λ, LinEquiv X (Div.ofSet D₁) (Div.ofSet D₂) :=
  fun F hF hnc hrat => TrueMembers.exists_cofinite_aux hX d hdX L hL F hF hnc hrat

/-- **Book 6.5.5, degree comparison.** In a linear non-composite pencil, a generically minimal member
of `algTPencil F` having a `k`-rational vertical component is a true member (it is the whole reduced
fibre, generically reduced: compare `deg S = genmin` with the degree of a true member, using
`deg` invariance under `~` and positivity of `deg`). -/
theorem isTrueMember_of_isGenMinMember (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 → IsNonComposite F →
      IsLinearPencil F → ∀ S, IsGenMinMember (degree k f d L) (algTPencil F) S →
        (∃ y ∈ S, IsVertical F y ∧ IsKRational F y) → IsTrueMember F S :=
  fun F hF hnc hlin S hS hy => TrueMembers.isTrueMember_aux hX d hdX L hL F hF hnc hlin S hS hy

/-- **Book 6.5.5 (true membership test).** A generically minimal member of a rational non-composite
pencil having a geometrically integral component (= generically smooth along a geometrically
irreducible `W`) is a true member of a *linear* pencil. -/
theorem isLinearPencil_and_isTrueMember (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 → IsNonComposite F →
      IsRationalPencil F → ∀ S, IsGenMinMember (degree k f d L) (algTPencil F) S →
        (∃ y ∈ S, IsGeomIntegralDiv f y) → IsLinearPencil F ∧ IsTrueMember F S := by
  letI := functionFieldAlgebra f
  intro F hF hnc hrat S hS ⟨y, hyS, hy⟩
  obtain ⟨y0, -, hSdef⟩ := hS.1
  have hv : IsVertical F y := by rw [hSdef] at hyS; exact hyS.1
  have hkr := isKRational_of_isGeomIntegralDiv hX F hF hnc y hv hy
  have hlin := isLinearPencil_of_isKRational hX F hF hrat y hv hkr
  exact ⟨hlin, isTrueMember_of_isGenMinMember hX d hd1 hdX L hL F hF hnc hlin S hS ⟨y, hyS, hv, hkr⟩⟩

/-- **Book 6.5.6 (connectedness lemma).** For reduced divisors `A₁, A₂` without common component and
an algebraic t-pencil in general position for their components, cofinitely many members `D₁ ≠ D₂`
have `(A_i ∪ D_i) ∖ R` connected, `R = (A₁ ∪ D₁) ∩ (A₂ ∪ D₂)`. -/
theorem exists_cofinite_connected (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 →
      ∀ (A₁ A₂ : Set (CodimOne X)), A₁.Finite → A₂.Finite → Disjoint A₁ A₂ →
      ∀ B, IsTPencilWith (algTPencil F) B →
        (∀ y ∈ A₁ ∪ A₂, InGeneralPosition (algTPencil F) B y.1) →
        ∃ Λ : Set (Set (CodimOne X)), Λ ⊆ algTPencil F ∧ (algTPencil F \ Λ).Finite ∧
          ∀ D₁ ∈ Λ, ∀ D₂ ∈ Λ, D₁ ≠ D₂ →
            IsConnected (tSupp (A₁ ∪ D₁) \ (tSupp (A₁ ∪ D₁) ∩ tSupp (A₂ ∪ D₂))) ∧
            IsConnected (tSupp (A₂ ∪ D₂) \ (tSupp (A₁ ∪ D₁) ∩ tSupp (A₂ ∪ D₂))) := by
  letI := functionFieldAlgebra f
  intro F hF A₁ A₂ h₁ h₂ hdis B hB hgp
  exact Plin.cofinite_connected hX d hd1 hdX F hF A₁ A₂ h₁ h₂ hdis B hB hgp

/-- **Core of book 6.5.7 (b) (pencil spanned by `F₁ - F₂ = div h`).** If `S₁ ~ S₂` are reduced
without common component, each with a geometrically integral component, and `S_i ∖ R` are connected
(`R = S₁ ∩ S₂`), then `S₁, S₂` are true members of a linear non-composite pencil (the pencil of the
rational function `h`, Stein-factorised; the geometrically integral components force `deg h = 1`). -/
theorem exists_linearPencil_of_linEquiv (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ S₁ S₂ : Set (CodimOne X), S₁.Finite → S₂.Finite → Disjoint S₁ S₂ →
      LinEquiv X (Div.ofSet S₁) (Div.ofSet S₂) →
      (∃ y ∈ S₁, IsGeomIntegralDiv f y) → (∃ y ∈ S₂, IsGeomIntegralDiv f y) →
      IsConnected (tSupp S₁ \ (tSupp S₁ ∩ tSupp S₂)) →
      IsConnected (tSupp S₂ \ (tSupp S₁ ∩ tSupp S₂)) →
      ∃ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 ∧ IsNonComposite F ∧
        IsLinearPencil F ∧ S₁ ∈ algTPencil F ∧ S₂ ∈ algTPencil F ∧
        IsTrueMember F S₁ ∧ IsTrueMember F S₂ :=
  Plin.exists_linearPencil_of_linEquiv' hX

/-! ### Book 6.5.7, 6.5.9 -/

/-- **Book 6.5.7 (a)**: `P(A₁, A₂) ⇒ A₁ ~ A₂` (`P` = `LinTop (IsAlgTPencil f) (degree k f d L)`).
Proof: `exists_nice_pencil` gives a nice `D`; apply `P`; `exists_nice_pencil` members `c₁, c₂`;
`F_i = A_i ∪ D_{c_i}` generically minimal in some `𝒢 = algTPencil F'` (`algTPencil_eq_of_nonComposite`);
`isRationalPencil_of_smoothBasePoint`; `isLinearPencil_and_isTrueMember`;
`linEquiv_of_isTrueMember` for `F_1 ~ F_2` and for `D_{c₁} ~ D_{c₂}`; subtract. -/
theorem linEquiv_of_linTop (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L)
    (S₁ S₂ : Set (CodimOne X)) (h₁ : S₁.Finite) (h₂ : S₂.Finite) (hd : Disjoint S₁ S₂)
    (h : LinTop (IsAlgTPencil f) (degree k f d L) S₁ S₂) :
    LinEquiv X (Div.ofSet S₁) (Div.ofSet S₂) := by
  classical
  letI := functionFieldAlgebra f
  by_cases hS : S₁ = ∅ ∧ S₂ = ∅
  · obtain ⟨rfl, rfl⟩ := hS
    exact LinEquiv.refl _
  obtain ⟨W, hW, hP⟩ := h
  obtain ⟨F, hF, hnc, hlin, hsm, B, hB, hgp, hnB, E, hEfin, hE⟩ :=
    exists_nice_pencil hX d hd1 hdX (h₁.toFinset ∪ h₂.toFinset) W hW
  have hgp' : ∀ y ∈ S₁ ∪ S₂, InGeneralPosition (algTPencil F) B y.1 := by
    intro y hy
    apply hgp
    rcases hy with hy | hy <;> simp [hy]
  obtain ⟨Λ, hΛg, hΛfin, hΛ⟩ := hP (algTPencil F) B ⟨F, hF, rfl⟩ hB hgp' hnB
  obtain ⟨F₀, hF₀fin, hF₀⟩ := hB.inter_eq
  have hinf : ({D ∈ algTPencil F | ∃ y ∈ D, IsKRational F y} \ (E ∪ F₀)).Infinite :=
    (kRationalMembers_infinite hX F hF hlin).diff (hEfin.union hF₀fin)
  have hsub : (({D ∈ algTPencil F | ∃ y ∈ D, IsKRational F y} \ (E ∪ F₀)) \
      (gminMembers (degree k f d L) (algTPencil F) \ Λ)) ⊆ Λ := by
    intro D hD
    by_contra hDΛ
    refine hD.2 ⟨?_, hDΛ⟩
    exact isGenMinMember_of_isTrueMember hX d hd1 hdX L hL F hF hnc hlin D hD.1.1.1
      (hE D hD.1.1.1 (fun h => hD.1.2 (Or.inl h)) hD.1.1.2).1
  have hinf2 := hinf.diff hΛfin
  obtain ⟨D₁, hD₁, D₂, hD₂, hne⟩ := (hinf2).nontrivial
  have hD₁Λ := hsub hD₁
  have hD₂Λ := hsub hD₂
  have hD₁E : D₁ ∉ E := fun h => hD₁.1.2 (Or.inl h)
  have hD₂E : D₂ ∉ E := fun h => hD₂.1.2 (Or.inl h)
  have hD₁F : D₁ ∉ F₀ := fun h => hD₁.1.2 (Or.inr h)
  have hD₂F : D₂ ∉ F₀ := fun h => hD₂.1.2 (Or.inr h)
  have hD₁m : D₁ ∈ algTPencil F := hD₁.1.1.1
  have hD₂m : D₂ ∈ algTPencil F := hD₂.1.1.1
  have hD₁k := hD₁.1.1.2
  have hD₂k := hD₂.1.1.2
  obtain ⟨𝒢, ⟨F2, hF2, h𝒢⟩, hG1, hG2⟩ := hΛ D₁ hD₁Λ D₂ hD₂Λ hne
  subst h𝒢
  obtain ⟨F', hF', hnc', hEq⟩ := algTPencil_eq_of_nonComposite hX F2 hF2
  have hT : IsTPencil (algTPencil F2) := isTPencil_of_isAlgTPencil hX ⟨F2, hF2, rfl⟩
  rw [hEq] at hT hG1 hG2
  obtain ⟨B', hB'⟩ := hT
  have hbase' : pencilBase F' = B' := pencilBase_eq_of_isTPencilWith hX F' hF' B' hB'
  have hbase : pencilBase F = B := pencilBase_eq_of_isTPencilWith hX F hF B hB
  have hS1D : ∀ D ∈ algTPencil F, Disjoint S₁ D := fun D hD =>
    Set.disjoint_left.mpr fun y hy hyD =>
      not_mem_of_inGeneralPosition (one_le_height_codimOne hX d hd1 hdX y)
        (hgp' y (Or.inl hy)) hD hyD
  have hS2D : ∀ D ∈ algTPencil F, Disjoint S₂ D := fun D hD =>
    Set.disjoint_left.mpr fun y hy hyD =>
      not_mem_of_inGeneralPosition (one_le_height_codimOne hX d hd1 hdX y)
        (hgp' y (Or.inr hy)) hD hyD
  have hne12 : S₁ ∪ D₁ ≠ S₂ ∪ D₂ := by
    intro heq
    have hnon : ∃ y, y ∈ S₁ ∨ y ∈ S₂ := by
      by_contra hc
      push Not at hc
      exact hS ⟨Set.eq_empty_of_forall_notMem fun y hy => (hc y).1 hy,
        Set.eq_empty_of_forall_notMem fun y hy => (hc y).2 hy⟩
    obtain ⟨y, hy | hy⟩ := hnon
    · have : y ∈ S₂ ∪ D₂ := heq ▸ Or.inl hy
      rcases this with h2 | h2
      · exact Set.disjoint_left.mp hd hy h2
      · exact Set.disjoint_left.mp (hS1D D₂ hD₂m) hy h2
    · have : y ∈ S₁ ∪ D₁ := heq ▸ Or.inl hy
      rcases this with h2 | h2
      · exact Set.disjoint_left.mp hd h2 hy
      · exact Set.disjoint_left.mp (hS2D D₁ hD₁m) hy h2
  obtain ⟨x, hxB, hxc, hxr⟩ := hsm
  rw [hbase] at hxB
  have hxD₁ : x ∈ tSupp D₁ ∩ tSupp D₂ := by
    rw [hF₀ D₁ hD₁m D₂ hD₂m hD₁F hD₂F hne]; exact hxB
  have hxG : x ∈ tSupp (S₁ ∪ D₁) ∩ tSupp (S₂ ∪ D₂) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hxD₁.1
      exact Set.mem_iUnion₂.mpr ⟨z, Or.inr hz, hxz⟩
    · obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hxD₁.2
      exact Set.mem_iUnion₂.mpr ⟨z, Or.inr hz, hxz⟩
  have hxB' : x ∈ B' := hB'.inter_subset _ hG1.1 _ hG2.1 hne12 hxG
  have hsm' : HasSmoothBasePoint F' := ⟨x, hbase' ▸ hxB', hxc, hxr⟩
  have hrat := isRationalPencil_of_smoothBasePoint hX F' hF' hnc' hsm'
  obtain ⟨y1, hy1, hy1g⟩ := (hE D₁ hD₁m hD₁E hD₁k).2
  obtain ⟨y2, hy2, hy2g⟩ := (hE D₂ hD₂m hD₂E hD₂k).2
  have hy1m : y1 ∈ S₁ ∪ D₁ := Or.inr (by rw [hy1]; rfl)
  have hy2m : y2 ∈ S₂ ∪ D₂ := Or.inr (by rw [hy2]; rfl)
  obtain ⟨-, htm1⟩ := isLinearPencil_and_isTrueMember hX d hd1 hdX L hL F' hF' hnc' hrat _ hG1
    ⟨y1, hy1m, hy1g⟩
  obtain ⟨hlin', htm2⟩ := isLinearPencil_and_isTrueMember hX d hd1 hdX L hL F' hF' hnc' hrat _ hG2
    ⟨y2, hy2m, hy2g⟩
  have hGG := linEquiv_of_isTrueMember hX F' hF' hnc' hlin' _ _ htm1 htm2
  have hDD := linEquiv_of_isTrueMember hX F hF hnc hlin D₁ D₂ (hE D₁ hD₁m hD₁E hD₁k).1
    (hE D₂ hD₂m hD₂E hD₂k).1
  rw [Div.ofSet_union_of_disjoint (hS1D D₁ hD₁m), Div.ofSet_union_of_disjoint (hS2D D₂ hD₂m)]
    at hGG
  exact LinEquiv.add_cancel hGG hDD

/-- **Book 6.5.7 (b)** (repaired: each `A_i` has a geometrically integral component):
`A₁ ~ A₂ ⇒ P(A₁, A₂)` with `W = Sing X`. Proof: `isRationalPencil_of_smoothBasePoint`,
`exists_cofinite_linEquiv_gmin`, `exists_cofinite_connected`, `exists_linearPencil_of_linEquiv`,
`isGenMinMember_of_isTrueMember`, `algTPencil_eq_of_nonComposite`. -/
theorem linTop_of_isGenPair (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L)
    (S₁ S₂ : Set (CodimOne X)) (h : IsGenPair f S₁ S₂) :
    LinTop (IsAlgTPencil f) (degree k f d L) S₁ S₂ := by
  classical
  letI := functionFieldAlgebra f
  obtain ⟨hf1, hf2, hdis, hlin, ⟨y1, hy1S, hy1⟩, ⟨y2, hy2S, hy2⟩⟩ := h
  obtain ⟨W, hW, hWx⟩ := exists_codimTwo_singular hX
  refine ⟨W, hW, ?_⟩
  intro 𝒟 B hAlg hB hgp hnB
  obtain ⟨F2, hF2, rfl⟩ := hAlg
  obtain ⟨F', hF', hnc', hEq⟩ := algTPencil_eq_of_nonComposite hX F2 hF2
  rw [hEq] at hB hgp ⊢
  have hbase : pencilBase F' = B := pencilBase_eq_of_isTPencilWith hX F' hF' B hB
  obtain ⟨x, hxB, hxc, hxr⟩ := hWx B hB.codimTwo hnB
  have hsm' : HasSmoothBasePoint F' := ⟨x, hbase ▸ hxB, hxc, hxr⟩
  have hrat := isRationalPencil_of_smoothBasePoint hX F' hF' hnc' hsm'
  obtain ⟨Λ₁, hΛ₁g, hΛ₁fin, hΛ₁eq⟩ :=
    exists_cofinite_linEquiv_gmin hX d hd1 hdX L hL F' hF' hnc' hrat
  obtain ⟨Λ₂, hΛ₂sub, hΛ₂fin, hΛ₂c⟩ :=
    exists_cofinite_connected hX d hd1 hdX F' hF' S₁ S₂ hf1 hf2 hdis B hB hgp
  have hS1D : ∀ D ∈ algTPencil F', Disjoint S₁ D := fun D hD =>
    Set.disjoint_left.mpr fun y hy hyD =>
      not_mem_of_inGeneralPosition (one_le_height_codimOne hX d hd1 hdX y)
        (hgp y (Or.inl hy)) hD hyD
  have hS2D : ∀ D ∈ algTPencil F', Disjoint S₂ D := fun D hD =>
    Set.disjoint_left.mpr fun y hy hyD =>
      not_mem_of_inGeneralPosition (one_le_height_codimOne hX d hd1 hdX y)
        (hgp y (Or.inr hy)) hD hyD
  refine ⟨Λ₁ ∩ Λ₂, fun D hD => hΛ₁g hD.1, ?_, ?_⟩
  · refine (hΛ₁fin.union hΛ₂fin).subset ?_
    intro D hD
    by_cases h1 : D ∈ Λ₁
    · right
      refine ⟨hD.1.1, fun h2 => hD.2 ⟨h1, h2⟩⟩
    · left
      exact ⟨hD.1, h1⟩
  · intro D₁ hD₁ D₂ hD₂ hne
    have hD₁m : D₁ ∈ algTPencil F' := (hΛ₁g hD₁.1).1
    have hD₂m : D₂ ∈ algTPencil F' := (hΛ₁g hD₂.1).1
    have hconn := hΛ₂c D₁ hD₁.2 D₂ hD₂.2 hne
    have hDD := hΛ₁eq D₁ hD₁.1 D₂ hD₂.1
    have hdisD := algTPencil_disjoint hX F' hF' D₁ hD₁m D₂ hD₂m hne
    have hdisG : Disjoint (S₁ ∪ D₁) (S₂ ∪ D₂) := by
      rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
      exact ⟨⟨hdis, hS1D D₂ hD₂m⟩, ⟨(hS2D D₁ hD₁m).symm, hdisD⟩⟩
    have hfin1 : (S₁ ∪ D₁).Finite := hf1.union (hB.finite_nonempty D₁ hD₁m).1
    have hfin2 : (S₂ ∪ D₂).Finite := hf2.union (hB.finite_nonempty D₂ hD₂m).1
    have hGG : LinEquiv X (Div.ofSet (S₁ ∪ D₁)) (Div.ofSet (S₂ ∪ D₂)) := by
      rw [Div.ofSet_union_of_disjoint (hS1D D₁ hD₁m), Div.ofSet_union_of_disjoint (hS2D D₂ hD₂m)]
      exact LinEquiv.add hlin hDD
    obtain ⟨F3, hF3, hnc3, hlin3, hm1, hm2, htm1, htm2⟩ :=
      exists_linearPencil_of_linEquiv hX _ _ hfin1 hfin2 hdisG hGG
        ⟨y1, Or.inl hy1S, hy1⟩ ⟨y2, Or.inl hy2S, hy2⟩ hconn.1 hconn.2
    exact ⟨algTPencil F3, ⟨F3, hF3, rfl⟩,
      isGenMinMember_of_isTrueMember hX d hd1 hdX L hL F3 hF3 hnc3 hlin3 _ hm1 htm1,
      isGenMinMember_of_isTrueMember hX d hd1 hdX L hL F3 hF3 hnc3 hlin3 _ hm2 htm2⟩

/-- **Book 6.5.9\*.** Principal divisors are generated by the `Div.ofSet S₁ - Div.ofSet S₂` with
`(S₁, S₂)` a generating pair (reduced, finite, disjoint, `~`, each with a geometrically integral
component). Uses Bertini (E1, 10.1.15/16) and E13. -/
theorem mem_closure_genPairs (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (D : Div X) (hD : IsPrincipal X D) :
    D ∈ AddSubgroup.closure
      {E : Div X | ∃ S₁ S₂ : Set (CodimOne X), IsGenPair f S₁ S₂ ∧
        E = Div.ofSet S₁ - Div.ofSet S₂} :=
  mem_genSub_of_isPrincipal hX d hd1 hdX hD

end KLOS

end
