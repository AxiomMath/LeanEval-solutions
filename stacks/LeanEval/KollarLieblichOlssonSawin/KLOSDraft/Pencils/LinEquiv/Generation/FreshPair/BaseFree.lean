module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Ample
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODLocPrinc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Avoid
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField

set_option maxSynthPendingDepth 3

/-!
# `|nA - P|` is base point free off `P` for `n ≫ 0` (elementary, from the topological-basis
property of an ample divisor)

By compactness, `X ∖ closure P` is covered by finitely many `X ∖ Supp E_i` with `E_i ∈ |m_i A|`;
each `E_i` contains `P` (its complement misses `closure P`).  For `n ≥ max m_i` and `y ≠ P`, pick
`i` with `y ∉ Supp E_i` and multiply a section of `E_i` by a section of `|(n - m_i) A|` not
vanishing at `y`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.FreshPair

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- An ample divisor is base point free in every multiple, at the level of rational functions. -/
theorem exists_eff_nonvanishing {A : Div X} (hA : IsBasisAmple X A) (r : ℕ) (y : CodimOne X) :
    ∃ h : X.functionField, h ≠ 0 ∧ (∀ x, 0 ≤ (divisorOf h + r • A) x) ∧
      (divisorOf h + r • A) y = 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨1, one_ne_zero, fun x => ?_, ?_⟩
    · simp [divisorOf, ord_one]
    · simp [divisorOf, ord_one]
  obtain ⟨E, hEy⟩ := hA.2.1 r hr y.1
  obtain ⟨h, h0, hh⟩ := E.2.2
  have hdiv : ∀ x : CodimOne X, (divisorOf h + r • A) x = E.1 x := fun x => by
    have := hh x
    show X.ord h x.1 + (r • A) x = E.1 x
    simp only [Pi.sub_apply] at this
    omega
  refine ⟨h, h0, fun x => by rw [hdiv x]; exact E.2.1 x, ?_⟩
  rw [hdiv y]
  by_contra hne
  exact hEy (Set.mem_biUnion (x := y) hne (subset_closure rfl))

theorem exists_residual_aux [IsNormal X] [TopologicalSpace.NoetherianSpace X] {A : Div X}
    (hA : IsBasisAmple X A) (P : CodimOne X) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ x : X, x ∉ closure {P.1} →
      ∃ g : X.functionField, g ≠ 0 ∧
        (∀ z, 0 ≤ (divisorOf g + (n • A - Div.ofSet {P})) z) ∧
        ∀ y : CodimOne X, y.1 = x → (divisorOf g + (n • A - Div.ofSet {P})) y = 0 := by
  set U₀ : Set X := (closure {P.1})ᶜ with hU₀
  have hU₀open : IsOpen U₀ := isClosed_closure.isOpen_compl
  -- basic opens inside `U₀`
  let ι : Type u := {p : Σ m : ℕ, LinSys X (m • A) // 1 ≤ p.1 ∧ (p.2.1.supp)ᶜ ⊆ U₀}
  let U : ι → Set X := fun p => (p.1.2.1.supp)ᶜ
  have hUopen : ∀ p, IsOpen (U p) := fun p => hA.2.2.isOpen ⟨p.1.1, p.2.1, p.1.2, rfl⟩
  have hcover : U₀ ⊆ ⋃ p, U p := by
    intro x hx
    obtain ⟨B, ⟨m, hm, E, rfl⟩, hxB, hBU⟩ := hA.2.2.exists_subset_of_mem_open hx hU₀open
    exact Set.mem_iUnion.2 ⟨⟨⟨m, E⟩, hm, hBU⟩, hxB⟩
  obtain ⟨t, ht⟩ := (TopologicalSpace.NoetherianSpace.isCompact U₀).elim_finite_subcover U hUopen hcover
  refine ⟨t.sup (fun p => p.1.1) + 1, Nat.le_add_left _ _, fun n hn x hx => ?_⟩
  obtain ⟨p, hpt, hxp⟩ := Set.mem_iUnion₂.1 (ht (show x ∈ U₀ from hx))
  obtain ⟨⟨m, E⟩, hm1, hEU⟩ := p
  have hmn : m ≤ n := by
    have : m ≤ t.sup (fun p => p.1.1) := Finset.le_sup (f := fun p : ι => p.1.1) hpt
    omega
  have hEy : ∀ y : CodimOne X, y.1 = x → E.1 y = 0 := by
    intro y hy
    by_contra hne
    exact hxp (hy ▸ Set.mem_biUnion (x := y) hne (subset_closure rfl))
  -- `E ≥ P`
  have hEP : 1 ≤ E.1 P := by
    have hPE : P.1 ∈ E.1.supp := by
      by_contra hPn
      exact (hEU hPn) (subset_closure rfl)
    obtain ⟨y', hy', hPy'⟩ := Set.mem_iUnion₂.1 hPE
    by_cases hyy : y' = P
    · subst hyy
      have h1 := E.2.1 y'
      have h2 := Function.mem_support.1 hy'
      omega
    · exact absurd (specializes_iff_mem_closure.2 hPy')
        (not_specializes_codimOne y'.2 P.2 (fun h => hyy (Subtype.ext h)))
  obtain ⟨h, h0, hh⟩ := E.2.2
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : CodimOne X, (∃ y : CodimOne X, y.1 = x) → y₀.1 = x := by
    by_cases hex : ∃ y : CodimOne X, y.1 = x
    · obtain ⟨y, hy⟩ := hex
      exact ⟨y, fun _ => hy⟩
    · exact ⟨P, fun h => absurd h hex⟩
  obtain ⟨h', h0', hh', hh'y⟩ := exists_eff_nonvanishing hA (n - m) y₀
  have hnm : n • A = m • A + (n - m) • A := by
    rw [← add_smul]; congr 1; omega
  have hdivE : ∀ z : CodimOne X, divisorOf h z + (m • A) z = E.1 z := fun z => by
    have := hh z
    show X.ord h z.1 + (m • A) z = E.1 z
    simp only [Pi.sub_apply] at this
    omega
  have key : ∀ z : CodimOne X, (divisorOf (h * h') + n • A) z =
      E.1 z + (divisorOf h' + (n - m) • A) z := fun z => by
    have e1 := hdivE z
    have e2 : divisorOf (h * h') z = divisorOf h z + divisorOf h' z :=
      Scheme.ord_mul (x := z.1) h0 h0'
    have e3 : (n • A) z = (m • A) z + ((n - m) • A) z := by rw [hnm]; rfl
    simp only [Pi.add_apply]
    omega
  refine ⟨h * h', mul_ne_zero h0 h0', fun z => ?_, fun y hy => ?_⟩
  · have k := key z
    have e := hh' z
    have := E.2.1 z
    have hP1 : (if z = P then (1 : ℤ) else 0) ≤ E.1 z := by
      split_ifs with hzP
      · subst hzP; exact hEP
      · exact E.2.1 z
    have hs : Div.ofSet ({P} : Set (CodimOne X)) z = if z = P then 1 else 0 := by
      simp [Div.ofSet]
    simp only [Pi.add_apply, Pi.sub_apply] at k e ⊢
    omega
  · have hyy0 : y = y₀ := Subtype.ext (by rw [hy, hy₀ ⟨y, hy⟩])
    subst hyy0
    have k := key y
    have hEy0 := hEy y hy
    have hyP : y ≠ P := fun hyP => by
      -- `y.1 = x ∉ closure {P.1}` but `y = P`
      exact hx (hy ▸ hyP ▸ subset_closure rfl)
    have hs : Div.ofSet ({P} : Set (CodimOne X)) y = 0 := by
      simp [Div.ofSet, hyP]
    simp only [Pi.add_apply, Pi.sub_apply] at k hh'y ⊢
    omega

theorem exists_residual_base_free [IsNormal X] [TopologicalSpace.NoetherianSpace X] {A : Div X}
    (hA : IsBasisAmple X A) (P : CodimOne X) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ y : CodimOne X, y ≠ P →
      ∃ g : X.functionField, g ≠ 0 ∧
        (∀ x, 0 ≤ (divisorOf g + (n • A - Div.ofSet {P})) x) ∧
        (divisorOf g + (n • A - Div.ofSet {P})) y = 0 := by
  obtain ⟨n₀, hn₀, h⟩ := exists_residual_aux hA P
  refine ⟨n₀, hn₀, fun n hn y hyP => ?_⟩
  have hyU : y.1 ∉ closure {P.1} := fun hcl =>
    not_specializes_codimOne P.2 y.2 (fun h => hyP (Subtype.ext h.symm))
      (specializes_iff_mem_closure.2 hcl)
  obtain ⟨g, hg0, hge, hgy⟩ := h n hn y.1 hyU
  exact ⟨g, hg0, hge, hgy y rfl⟩

/-- There are nonzero sections of `𝒪(nA - P)` for `n ≫ 0` (the generic point is not on `P`). -/
theorem exists_residual_nonzero [IsNormal X] [TopologicalSpace.NoetherianSpace X] {A : Div X}
    (hA : IsBasisAmple X A) (P : CodimOne X) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ g : X.functionField, g ≠ 0 ∧
        ∀ x, 0 ≤ (divisorOf g + (n • A - Div.ofSet {P})) x := by
  obtain ⟨n₀, hn₀, h⟩ := exists_residual_aux hA P
  refine ⟨n₀, hn₀, fun n hn => ?_⟩
  have hη : genericPoint X ∉ closure {P.1} := fun hcl => by
    have h1 : P.1 ⤳ genericPoint X := specializes_iff_mem_closure.2 hcl
    have h2 : genericPoint X ⤳ P.1 := genericPoint_specializes P.1
    have h3 : genericPoint X = P.1 := (h2.antisymm h1).eq
    have h4 : Order.coheight (genericPoint X) = 0 := by
      refine Order.coheight_eq_zero.2 fun b _ => Scheme.le_iff_specializes.2 (genericPoint_specializes b)
    rw [h3, P.2] at h4
    exact one_ne_zero h4
  obtain ⟨g, hg0, hge, -⟩ := h n hn (genericPoint X) hη
  exact ⟨g, hg0, hge⟩

variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- **Serre vanishing**, elementary form: `𝒪(nA) ⊗ I_P` is globally generated away from `P` for
`n ≫ 0`. -/
theorem residual_base_free [IsProper f] (hX : NPVar X k f) {A : Div X} (hA : IsBasisAmple X A)
    (P : CodimOne X) :
    letI := functionFieldAlgebra f
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ y : CodimOne X, y ≠ P →
      ∃ g ∈ L k (n • A - Div.ofSet {P}), g ≠ 0 ∧
        (divisorOf g + (n • A - Div.ofSet {P})) y = 0 := by
  letI := functionFieldAlgebra f
  have hc : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : TopologicalSpace.NoetherianSpace X := by
    have := isNoetherian_of_isProjectiveHom hX.proj
    infer_instance
  obtain ⟨n₀, hn₀, h⟩ := exists_residual_base_free hA P
  refine ⟨n₀, hn₀, fun n hn y hy => ?_⟩
  obtain ⟨g, hg0, hge, hgy⟩ := h n hn y hy
  exact ⟨g, (mem_L k hc).2 (Or.inr hge), hg0, hgy⟩

end KLOS.FreshPair

end
