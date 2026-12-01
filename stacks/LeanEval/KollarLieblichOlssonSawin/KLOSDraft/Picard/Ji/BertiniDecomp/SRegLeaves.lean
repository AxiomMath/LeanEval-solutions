module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.GeometryBase

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Ji Lemma 2.13: reducible members through regular points
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow Stacks.Ample KLOS.Bertini

universe u

namespace KLOS.Ji

section Geometry

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

variable {L₀ : X.Modules} [IsInvertibleModule X L₀] {n d m : ℕ}
  {V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))}

variable [FiniteDimensional k V]

section SRegLeaves

/-- A reducible-at-a-regular-point member is reducible. -/
theorem not_irreducible_of_sReg {w : V} (h : SReg w) : ¬ IsIrreducible (locus w) := by
  obtain ⟨x, -, C₁, C₂, h₁, h₂, hne, -, -⟩ := h
  intro hirr
  have e : ∀ C : Set X, IsComp (locus w) C → C = locus w := fun C hC =>
    Set.Subset.antisymm hC.1.1 (hC.2 ⟨subset_rfl, hirr⟩ hC.1.1)
  exact hne ((e _ h₁).trans (e _ h₂).symm)

/-- **Leaf A+B** (Ji, proof of Lemma 2.13, first paragraph).  If `Z(w)` has two distinct
irreducible components through a regular point `x` of `X`, then it has such a pair through a regular
*closed* point `x'` and `w` lies in `{u ∈ 𝔪_{x'}² L_{x'}}`.
Proof: (A) at a regular point `x`, if the germ of `w` is `a • β` with `a ∈ 𝔪ₓ ∖ 𝔪ₓ²` then
`𝒪ₓ/(a)` is a regular local ring, hence a domain, so `Z(w)` has a single component through `x`
(components through `x` ↔ minimal primes of `𝒪ₓ/(a)`); so `a ∈ 𝔪ₓ²` (`a ∈ 𝔪ₓ` as `x ∈ Z(w)`).
(B) The regular locus is open, `closure {x} ∩ Reg` is a nonempty open subset of the closed subset
`closure {x}` of the finite-type `k`-scheme `X`; `X` is Jacobson, so it contains a closed point `x'`
of `X`; `x'` lies on `C₁ ∩ C₂`, and `w ∈ 𝔪ₓ'²` because the previous argument applies at `x'`. -/
theorem exists_closed_tangent_of_sReg (h : Setup213 f L₀ n d V) {w : V} (hw : SReg w) :
    ∃ x : X, IsClosed ({x} : Set X) ∧ KLOS.IsRegPt x ∧
      (w : Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))) ∈
        tanSub f (tensorPowModule X L₀ (d : ℤ)) x := by
  obtain ⟨x, hxr, C₁, C₂, h₁, h₂, hne, hx₁, hx₂⟩ := hw
  haveI := locallyOfFiniteType_of_isProjectiveHom h.npvar.proj
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (tensorPowModule X L₀ (d : ℤ)) := (inferInstance : IsInvertibleModule X _)
  have hcl : ∀ C : Set X, IsComp (locus w) C → IsClosed C := by
    intro C hC
    have hZ : IsClosed (locus w) := by
      have := (Stacks.Chow.zeroSchemeOfSection X (tensorPowModule X L₀ (d : ℤ)) (sec w)).support.2
      exact this
    have : closure C ⊆ C := hC.2 ⟨hZ.closure_subset_iff.mpr hC.1.1, hC.1.2.closure⟩ subset_closure
    exact closure_subset_iff_isClosed.mp this
  have hS : IsLocallyClosed (C₁ ∩ C₂ ∩ (singLocus X)ᶜ) :=
    (((hcl _ h₁).inter (hcl _ h₂)).isLocallyClosed).inter
      (isClosed_singLocus h).isOpen_compl.isLocallyClosed
  obtain ⟨x', ⟨⟨hx'1, hx'2⟩, hx'reg⟩, hx'cl⟩ :=
    nonempty_inter_closedPoints (Z := C₁ ∩ C₂ ∩ (singLocus X)ᶜ) ⟨x, ⟨⟨hx₁, hx₂⟩, fun hs => hs hxr⟩⟩ hS
  have hreg : KLOS.IsRegPt x' := not_not.mp hx'reg
  refine ⟨x', hx'cl, hreg, ?_⟩
  by_contra hnot
  exact hne (SReg.eq_of_isComp_of_not_tangent hreg (sec w) hnot h₁ h₂ hx'1 hx'2)

/-- The members of `V` singular at `x`: `V ⊓ {u ∈ 𝔪ₓ² L}`. -/
def tanV (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))) (x : X) :
    KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ)) :=
  V ⊓ tanSub f (tensorPowModule X L₀ (d : ℤ)) x

instance finiteDimensional_tanV (x : X) : FiniteDimensional k (tanV V x) :=
  Submodule.finiteDimensional_inf_left _ _

/-- **Sub-lemma C2a** (Ji Lemma 2.13, tangent system has base locus `{x}`).  For `y ≠ x`, some
member of `V` with germ in `𝔪ₓ²` at `x` does not vanish at `y`.
Route: `x` closed, `k` algebraically closed, `L₀` very ample from `s₀..s_N` (`h.veronese`): by
`KLOS.Ji.Tan.exists_jetOne_not_mem_zeroLocus` (WP5; its proof produces `a = s_j - c_j s_i` in the
span of the `s`) there is `a ∈ span (s)` with `a_x ∈ 𝔪ₓ L₀,ₓ` and `a(y) ≠ 0`; take a degree-`(d-2)`
monomial `m` in `s` not vanishing at `y` (`exists_monomial_nonvanishing`, for `d = 2`, `m = 1`).
Then `a² m` is a linear combination of degree-`d` monomials (so lies in `Veronese f s d ≤ V`; this
needs distributivity of `mulSec` and a lemma "span(s)·Veronese(e) ⊆ Veronese(e+1)"), has germ in
`𝔪ₓ² ` (stalk multiplication `KLOS.Ji.Tan.exists_stalkMul`), and does not vanish at `y`.
Size estimate: 3-4 h (the Veronese/product bookkeeping). -/
theorem exists_tanV_not_mem_zeroLocus [IsAlgClosed k] (h : Setup213 f L₀ n d V) (x : X)
    (hx : IsClosed ({x} : Set X)) (hr : KLOS.IsRegPt x) {y : X} (hy : y ≠ x) :
    ∃ w ∈ tanV V x, y ∉ KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ)) (w : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)) := by
  haveI := locallyOfFiniteType_of_isProjectiveHom h.npvar.proj
  obtain ⟨N, s, hs, him, hV⟩ := h.veronese
  exact KLOS.Ji.Tan.exists_tan_mem_of_veronese L₀ s hs him d h.two_le_d V hV hx hy

/-- **Leaf C2**: the base locus of `V ⊓ {u ∈ 𝔪ₓ² L₀^d}` is `{x}` (very ampleness of `L₀^{d-1}`,
`d ≥ 2` gives sections of `V₀ ⊆ V` in `𝔪ₓ² ∖ 𝔪ₓ³` generating `𝔪ₓ²` off `x`), a closed point of height
`n ≥ 2`, so of codimension `≥ 2`. -/
theorem tan_codimTwo [IsAlgClosed k] (h : Setup213 f L₀ n d V) (x : X)
    (hx : IsClosed ({x} : Set X)) (hr : KLOS.IsRegPt x) :
    IsCodimTwo (linSysBaseLocus (tanV V x)) := by
  haveI := h.npvar.irreducible
  haveI := locallyOfFiniteType_of_isProjectiveHom h.npvar.proj
  have hB : linSysBaseLocus (tanV V x) = {x} := by
    ext y
    constructor
    · intro hy
      by_contra hne
      obtain ⟨w, hw, hyw⟩ := exists_tanV_not_mem_zeroLocus h x hx hr hne
      exact hyw (hy w hw)
    · intro hy s hs
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      have hs2 := hs.2
      have h1 : ((tensorPowModule X L₀ (d : ℤ)).presheaf.Γgerm x).hom (s : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)) ∈
          KLOS.Ji.Tan.maxPowSmul (tensorPowModule X L₀ (d : ℤ)) x 1 :=
        KLOS.Ji.Tan.maxPowSmul_mono _ x (by norm_num : 1 ≤ 2) hs2
      exact (KLOS.Ji.Tan.zeroLocus_iff_germ_mem x _).2 h1
  refine ⟨by rw [hB]; exact hx, fun b hb => ?_⟩
  rw [hB] at hb
  rw [Set.mem_singleton_iff] at hb
  subst hb
  have hmin : IsMin b := by
    intro y hyb
    have hyb' : b ⤳ y := hyb
    have : y ∈ closure {b} := specializes_iff_mem_closure.1 hyb'
    rw [hx.closure_eq] at this
    exact (Set.mem_singleton_iff.1 this).symm ▸ le_rfl
  have hh : Order.height b = 0 := Order.height_eq_zero.2 hmin
  have h1 := KLOS.height_add_coheight_eq (f := f) b
  have : (n : ℕ∞) = Order.coheight b := by
    rw [h.dim_eq, hh] at h1
    have h2 : (((n : ℕ∞) : ℕ∞) : WithBot ℕ∞) = ((Order.coheight b : ℕ∞) : WithBot ℕ∞) := by
      rw [WithBot.coe_natCast]; simpa using h1
    exact WithBot.coe_injective h2
  rw [← this]
  exact_mod_cast h.two_le

/-- **Sub-lemma C1a** (Ji Lemma 2.12, `n = 2`): the field generated by the ratios of the members of
`V` singular at `x` is (up to algebraic extension) all of `K(X)`, i.e. the rational map defined by
`V ⊓ {u ∈ 𝔪ₓ²}` is generically finite (even birational).
Route: by WP6 (`KLOS.Ji.Tan.exists_ne_zero_mem_jetTwo`; needs `h⁰(L₀) ≠ 3`, else `d ≥ 3` by
`h.exc`) there is `0 ≠ t₀ ∈ Γ(L₀)` with `t₀ ∈ 𝔪ₓ² L₀,ₓ` (if `d ≥ 3` and `h⁰ = 3` then `X = ℙ²` and
`t₀ = ℓ²`).  Then `t₀ · Veronese(d-1) ⊆ tanV V x` (stalk multiplication
`KLOS.Ji.Tan.exists_stalkMul`; `t₀` has to be taken in the span of `s`), and the ratios of
`t₀ · (degree `d-1` monomials in `s`)` contain all `s_j / s_i` ⇒ generate `K(X)` by
`KLOS.Ji.Tan.adjoin_ratios_eq_top` (WP3).  Size estimate: 4-6 h. -/
theorem tan_ratios_algebraic [IsAlgClosed k] (h : Setup213 f L₀ n d V) (hn : n = 2) (x : X)
    (hx : IsClosed ({x} : Set X)) (hr : KLOS.IsRegPt x) :
    letI := h.npvar.isIntegral
    letI := KLOS.functionFieldAlgebra f
    ∃ t : Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ)), t ∈ tanV V x ∧
      genericPoint X ∉ KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ)) (t : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)) ∧
      Algebra.IsAlgebraic (Algebra.adjoin k (KLOS.Bertini.ImageDimAmple.ratios (tanV V x)
        (t : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)))) X.functionField := by
  haveI := h.npvar.isIntegral
  haveI := h.isProper
  haveI := locallyOfFiniteType_of_isProjectiveHom h.npvar.proj
  obtain ⟨N, s, hs, hci, hV⟩ := h.veronese
  have hdim : topologicalKrullDim X = 2 := by rw [h.dim_eq, hn]; rfl
  have hexc : 3 ≤ d ∨ ¬ Module.finrank k (⊤ : KLOS.Bertini.LinSys f L₀) = 3 := by
    rcases h.exc with h3 | h3
    · exact Or.inl h3
    · exact Or.inr fun h4 => h3 ⟨hn, h4⟩
  exact KLOS.Ji.Tan.tan_ratios_algebraic_aux hdim s hs hci hx hr h.two_le_d hexc V hV

/-- **Sub-lemma C1b** (Ji Lemma 2.12, `n ≥ 3`): the system `V ⊓ {u ∈ 𝔪ₓ²}` has image of dimension
`≥ 2`: there are `t ∈ tanV V x` not vanishing at the generic point and two algebraically
independent ratios `σ/t`, `σ ∈ tanV V x`.
Route: `tanV ⊇ {a a' m}` with `a, a' ∈ span(s)` vanishing at `x`, `m` a monomial of degree `d-2`
(as in `exists_tanV_not_mem_zeroLocus`).  With `a_0, …, a_{N-1}` a basis of the sections of `span s`
vanishing at `x` and `ρ_i = a_i / a_0`, the ratios of `a_0² · (monomials)` include `ρ_i ρ_j`, `ρ_i`
(for `d = 2`), so `trdeg k k(ρ_0..) = dim` of the image of `X ⇢ ℙ^{N-1}` (projection from `x`).
This is `≥ n - 1 ≥ 2`: the blow-up `Bl_x X → ℙ^{N-1}` is injective on the exceptional divisor
`ℙ(T_x X) ≅ ℙ^{n-1}` (since `X ⊂ ℙ^N` is smooth at `x`).  Size estimate: 6+ h. -/
theorem tan_ratios_trdeg_ge_two [IsAlgClosed k] (h : Setup213 f L₀ n d V) (hn : 3 ≤ n) (x : X)
    (hx : IsClosed ({x} : Set X)) (hr : KLOS.IsRegPt x) :
    letI := h.npvar.irreducible
    letI := KLOS.functionFieldAlgebra f
    ∃ t : Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ)), t ∈ tanV V x ∧
      genericPoint X ∉ KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ)) (t : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)) ∧
      ∃ z : Fin 2 → X.functionField,
        (∀ i, ∃ s ∈ tanV V x, KLOS.Bertini.Jouanolou.IsRatio (L := tensorPowModule X L₀ (d : ℤ))
          (t : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)) (s : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)) (z i)) ∧
        AlgebraicIndependent k z := by
  haveI := h.npvar.isIntegral
  haveI := locallyOfFiniteType_of_isProjectiveHom h.npvar.proj
  letI := KLOS.functionFieldAlgebra f
  obtain ⟨N, s, hs, him, hV⟩ := h.veronese
  have hk : (3 : Cardinal) ≤ Algebra.trdeg k X.functionField := by
    have := KLOS.Bertini.ImageDimAmple.le_trdeg_functionField' 3 (f := f)
      (by rw [h.dim_eq]; exact_mod_cast hn)
    exact_mod_cast this
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 + 1 := ⟨d - 2, by have := h.two_le_d; omega⟩
  exact KLOS.Ji.Tan.tan_ratios_of_veronese s hs him e V hV hx hk

/-- **Leaf C1** (Ji Lemma 2.12 consequence), `k` algebraically closed (so that closed points are
rational; for general `k` a closed point of degree `e ≥ 2` can have a system `{u ∈ 𝔪ₓ²}` that is
too small or consists of reducible members — e.g. cubics singular at a conjugate pair of points of
`ℙ²` are `ℓ ∪ conic` — and Ji works over `k̄`; the general case is by base change, see
`reducible_members_codim_two` in `Bertini.lean`, by descent from `k̄`).  For a regular closed point `x`, the system
`V ⊓ {u ∈ 𝔪ₓ² L}` ⊇ `Veronese ⊓ …` ⊇ `|B_x^{L₀}| · |L₀^{d-1}|` (sections of `L₀` vanishing at `x`,
times degree `d-1` monomials), which defines a birational map by Lemma 2.12 (`d ≥ 2`, and `d ≥ 3` in
the exceptional case), is not composed with a pencil. -/
theorem tan_imageDimGE [IsAlgClosed k] (h : Setup213 f L₀ n d V) (x : X)
    (hx : IsClosed ({x} : Set X)) (hr : KLOS.IsRegPt x) :
    letI := h.npvar.irreducible
    ImageDimGE 2 (tanV V x) := by
  haveI := h.npvar.isIntegral
  haveI := h.isProper
  haveI := locallyOfFiniteType_of_isProjectiveHom h.npvar.proj
  letI := KLOS.functionFieldAlgebra f
  rcases (by have := h.two_le; omega : n = 2 ∨ 3 ≤ n) with hn | hn
  · obtain ⟨t, ht, hη, halg⟩ := tan_ratios_algebraic h hn x hx hr
    have hr2 : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg k X.functionField := by
      refine KLOS.Bertini.ImageDimAmple.le_trdeg_functionField' 2 ?_ (f := f)
      rw [h.dim_eq, hn]
    haveI := halg
    obtain ⟨z, hzS, hzind⟩ := KLOS.Bertini.ImageDimAmple.exists_algIndep_of_algebraic
      (KLOS.Bertini.ImageDimAmple.ratios (tanV V x)
        (t : Γ(tensorPowModule X L₀ (d : ℤ), ⊤))) hr2
    exact KLOS.Bertini.ImageDimAmple.imageDimGE_of_isRatio_family _ ht hη z hzS hzind
  · obtain ⟨t, ht, hη, z, hz, hind⟩ := tan_ratios_trdeg_ge_two h hn x hx hr
    exact KLOS.Bertini.ImageDimAmple.imageDimGE_of_isRatio_family _ ht hη z hz hind

/-- **Leaf C** (Ji, proof of Lemma 2.13), `k` algebraically closed: the general member of
`V ⊓ {u ∈ 𝔪ₓ²}` is irreducible, for a regular closed point `x`.  This is
`bertini_irreducible_not_pencil` (Ji Thm 2.8) applied to the tangent system, using `tan_imageDimGE`
and `tan_codimTwo`. -/
theorem tan_isGeneral_irreducible [IsAlgClosed k] (h : Setup213 f L₀ n d V) (x : X)
    (hx : IsClosed ({x} : Set X)) (hr : KLOS.IsRegPt x) :
    IsGeneral (k := k) (V := tanV V x) (fun s => IsIrreducible (locus s)) := by
  haveI := h.npvar.charZero
  haveI := h.npvar.isIntegral
  haveI := h.isProper
  exact bertini_irreducible_not_pencil _ (tan_imageDimGE h x hx hr) (tan_codimTwo h x hx hr)

/-- `badTan` is a cone (`Z(c w) = Z(w)` for `c ≠ 0`, and `{u ∈ 𝔪ₓ²}` is a subspace). -/
theorem badTan_smul (w : V) (hw : w ∈ badTan V) {c : k} (hc : c ≠ 0) :
    c • w ∈ badTan V := by
  obtain ⟨x, hx, hr, ht, hn⟩ := hw
  refine ⟨x, hx, hr, ?_, ?_⟩
  · rw [Submodule.coe_smul]
    exact (tanSub f (tensorPowModule X L₀ (d : ℤ)) x).smul_mem c ht
  · rwa [KLOS.Bertini.Jouanolou.locus_smul _ w hc]

/-- The fibre of the bad set over the point `x`: members `w ∈ V` singular at `x` with `Z(w)`
reducible.  `badTan V` is the union of these over the regular closed points. -/
def badTanAt (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))) (x : X) : Set V :=
  {w | (w : Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))) ∈
      tanSub f (tensorPowModule X L₀ (d : ℤ)) x ∧ ¬ IsIrreducible (locus w)}

theorem badTan_eq_iUnion :
    badTan V = ⋃ x ∈ {x : X | IsClosed ({x} : Set X) ∧ KLOS.IsRegPt x}, badTanAt V x := by
  ext w
  simp only [badTan, badTanAt, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨x, hx, hr, ht, hn⟩; exact ⟨x, ⟨hx, hr⟩, ht, hn⟩
  · rintro ⟨x, ⟨hx, hr⟩, ht, hn⟩; exact ⟨x, hx, hr, ht, hn⟩

/-- **Leaf D1a (jets; Ji Lemma 2.12/2.13).**  For a regular closed point `x` (rational, `k`
algebraically closed), `V ⊓ {u ∈ 𝔪ₓ² L}` has codimension `≥ n + 1` in `V`: the evaluation map
`V → L_x / 𝔪ₓ² L_x` (a `k`-space of dimension `1 + dim 𝔪ₓ/𝔪ₓ² = n + 1`, `𝒪_{X,x}` regular of
dimension `n`) is surjective because `V ⊇ Veronese` and `L₀` very ample separates 1-jets at `x`
(`L₀^d`, `d ≥ 1`, is generated by `L₀^{d-1} ⊗ L₀`, and sections of `L₀` surject onto `L₀ ⊗ 𝒪/𝔪ₓ²`). -/
theorem finrank_tanV_add_le [IsAlgClosed k] (h : Setup213 f L₀ n d V) (x : X)
    (hx : IsClosed ({x} : Set X)) (hr : KLOS.IsRegPt x) :
    Module.finrank k (tanV V x) + (n + 1) ≤ Module.finrank k V := by
  haveI := h.npvar.isIntegral
  haveI := locallyOfFiniteType_of_isProjectiveHom h.npvar.proj
  have h1 := finrank_evalQuotient_eq_succ (f := f)
    (L := tensorPowModule X L₀ (d : ℤ)) (n := n) h.dim_eq hx hr
  have h2 := finrank_inf_tanSub_add_le V x
    (h.veronese.surjective_evalAll h.two_le_d hx)
  rw [h1] at h2
  exact h2

/-- **Dimension of a hypersurface in a linear subspace.**  If `ι : T → V` is an injective linear map
of finite-dimensional spaces, and `S ⊆ V` consists of images `ι t` of points where a nonzero
polynomial `F` (in the coordinates of `T`) vanishes, then the closure of `S` (in the coordinates of
`V`) has dimension `≤ dim T - 1`. -/
theorem ringKrullDim_vanishingIdeal_add_one_le {T V : Type*} [AddCommGroup T] [Module k T]
    [FiniteDimensional k T] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ι : T →ₗ[k] V) (hι : Function.Injective ι)
    (F : MvPolynomial (Fin (Module.finrank k T)) k) (hF : F ≠ 0) (S : Set V)
    (hS : ∀ w ∈ S, ∃ t, ι t = w ∧ MvPolynomial.eval (coords t) F = 0) :
    ringKrullDim (MvPolynomial (Fin (Module.finrank k V)) k ⧸
        MvPolynomial.vanishingIdeal k (coords (k := k) '' S)) + 1 ≤
      (Module.finrank k T : WithBot ℕ∞) := by
  classical
  let bT := Module.finBasis k T
  let bV := Module.finBasis k V
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_leftInverse_of_injective ι (LinearMap.ker_eq_bot.mpr hι)
  let M : Fin (Module.finrank k V) → Fin (Module.finrank k T) → k :=
    fun i j => bV.repr (ι (bT j)) i
  let N : Fin (Module.finrank k T) → Fin (Module.finrank k V) → k :=
    fun j i => bT.repr (ρ (bV i)) j
  have cT : ∀ (t : T) j, coords (k := k) t j = bT.repr t j := fun _ _ => rfl
  have cV : ∀ (v : V) i, coords (k := k) v i = bV.repr v i := fun _ _ => rfl
  have key1 : ∀ t i, coords (k := k) (ι t) i = ∑ j, M i j * coords (k := k) t j := by
    intro t i
    have : ι t = ∑ j, bT.repr t j • ι (bT j) := by
      conv_lhs => rw [← bT.sum_repr t]
      rw [map_sum]; simp only [map_smul]
    rw [cV, this]
    simp [M, mul_comm, cT]
  have key2 : ∀ t j, coords (k := k) t j = ∑ i, N j i * coords (k := k) (ι t) i := by
    intro t j
    have h1 : t = ρ (ι t) := (LinearMap.congr_fun hρ t).symm
    have h2 : ρ (ι t) = ∑ i, bV.repr (ι t) i • ρ (bV i) := by
      conv_lhs => rw [← bV.sum_repr (ι t)]
      rw [map_sum]; simp only [map_smul]
    rw [cT]
    conv_lhs => rw [h1, h2]
    simp [N, mul_comm, cV]
  have key3 : ∀ j l, ∑ i, N j i * M i l = if j = l then 1 else 0 := by
    intro j l
    have := key2 (bT l) j
    have e1 : coords (k := k) (bT l) j = if j = l then 1 else 0 := by
      simp [coords, bT, Finsupp.single_apply, eq_comm]
    rw [e1] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
  let P : Fin (Module.finrank k V) → MvPolynomial (Fin (Module.finrank k T)) k :=
    fun i => ∑ j, MvPolynomial.C (M i j) * MvPolynomial.X j
  let ψ : MvPolynomial (Fin (Module.finrank k V)) k →ₐ[k] MvPolynomial (Fin (Module.finrank k T)) k :=
    MvPolynomial.aeval P
  have hψsurj : Function.Surjective ψ := by
    intro Q
    have hX : ∀ j, ∃ R, ψ R = MvPolynomial.X j := by
      intro j
      refine ⟨∑ i, MvPolynomial.C (N j i) * MvPolynomial.X i, ?_⟩
      simp only [ψ, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, P,
        Algebra.algebraMap_eq_smul_one]
      simp only [MvPolynomial.smul_eq_C_mul, mul_one, Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ l, ∑ i, MvPolynomial.C (N j i) * (MvPolynomial.C (M i l) * (MvPolynomial.X l : MvPolynomial (Fin (Module.finrank k T)) k))
          = if j = l then MvPolynomial.X l else 0 := by
        intro l
        have := key3 j l
        calc _ = MvPolynomial.C (∑ i, N j i * M i l) * MvPolynomial.X l := by
              rw [map_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
          _ = _ := by rw [this]; split_ifs <;> simp
      simp [this]
    have : (ψ.range : Subalgebra k _) = ⊤ := by
      rw [eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      obtain ⟨R, hR⟩ := hX j
      exact ⟨R, hR⟩
    have hQ : Q ∈ ψ.range := by rw [this]; trivial
    exact hQ
  let φ : MvPolynomial (Fin (Module.finrank k V)) k →+* (MvPolynomial (Fin (Module.finrank k T)) k ⧸ Ideal.span {F}) :=
    (Ideal.Quotient.mk _).comp ψ.toRingHom
  have hφ : Function.Surjective φ :=
    (Ideal.Quotient.mk_surjective).comp hψsurj
  have hle : RingHom.ker φ ≤ MvPolynomial.vanishingIdeal k (coords (k := k) '' S) := by
    intro Pp hPp
    have h1 : ψ Pp ∈ Ideal.span {F} := by
      simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using hPp
    obtain ⟨G, hG⟩ := Ideal.mem_span_singleton'.mp h1
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨t, rfl, ht⟩ := hS w hw
    have ae : ∀ (c : Fin (Module.finrank k V) → k) (Q : MvPolynomial (Fin (Module.finrank k V)) k),
        MvPolynomial.aeval c Q = MvPolynomial.eval c Q := fun c Q => rfl
    have ae' : ∀ (c : Fin (Module.finrank k T) → k) (Q : MvPolynomial (Fin (Module.finrank k T)) k),
        MvPolynomial.aeval c Q = MvPolynomial.eval c Q := fun c Q => rfl
    have hev : MvPolynomial.aeval (coords (k := k) t) (ψ Pp) =
        MvPolynomial.aeval (coords (k := k) (ι t)) Pp := by
      have e1 : (ψ Pp) = MvPolynomial.bind₁ P Pp := rfl
      rw [e1, MvPolynomial.aeval_bind₁]
      have : (fun i => MvPolynomial.aeval (coords (k := k) t) (P i)) = coords (k := k) (ι t) := by
        funext i
        rw [key1]
        simp [P, map_sum, mul_comm]
      rw [this]
    rw [ae, ← ae, ← hev, ← hG, ae']
    simp [ht]
  have h2 := ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hle)
  have h3 := ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ)
  have hnz : F ∈ nonZeroDivisors (MvPolynomial (Fin (Module.finrank k T)) k) :=
    mem_nonZeroDivisors_of_ne_zero hF
  have h4 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnz
  have h5 : ringKrullDim (MvPolynomial (Fin (Module.finrank k T)) k) =
      (Module.finrank k T : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp
  rw [h5] at h4
  exact le_trans (add_le_add_left (h2.trans_eq h3) 1) h4

/-- **Leaf D1b (fibre dimension).**  If the general member of the linear system `tanV V x` is
irreducible and `dim_k tanV V x + (n+1) ≤ dim_k V`, then the closure of the reducible members of
`tanV V x` (as a subset of `V` in the coordinates of `V`) has dimension `≤ dim V - n - 2`.
Proof: the reducible members lie in `{F = 0} ∩ tanV V x` for a nonzero polynomial `F` in the
coordinates of `tanV V x` (`IsGeneral`), a proper closed subset of the linear subspace
`tanV V x ⊆ V` (an affine space of dimension `e ≤ dim V - n - 1`), hence of dimension `≤ e - 1`
(`MvPolynomial` quotient by a linear subspace is a polynomial ring in `e` variables; a hypersurface in
it has dimension `e - 1`). -/
theorem dim_badTanAt_le [IsAlgClosed k] (x : X)
    (hfin : Module.finrank k (tanV V x) + (n + 1) ≤ Module.finrank k V)
    (hgen : IsGeneral (k := k) (V := tanV V x) (fun s => IsIrreducible (locus s))) :
    ringKrullDim (MvPolynomial (Fin (Module.finrank k V)) k ⧸
        MvPolynomial.vanishingIdeal k (coords (k := k) '' (badTanAt V x))) + ((n + 2 : ℕ) : WithBot ℕ∞) ≤
      (Module.finrank k V : WithBot ℕ∞) :=
by
  obtain ⟨F, hF, hF'⟩ := hgen
  let ι : tanV V x →ₗ[k] V := Submodule.inclusion (inf_le_left : tanV V x ≤ V)
  have hι : Function.Injective ι := Submodule.inclusion_injective _
  have hS : ∀ w ∈ badTanAt V x, ∃ t : tanV V x, ι t = w ∧
      MvPolynomial.eval (coords (k := k) t) F = 0 := by
    intro w hw
    have hwt : (w : Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))) ∈
        tanV V x := Submodule.mem_inf.mpr ⟨w.2, hw.1⟩
    refine ⟨⟨w.1, hwt⟩, rfl, ?_⟩
    by_contra hne
    have h3 := hF' ⟨w.1, hwt⟩ hne
    exact hw.2 h3
  have i1 : FiniteDimensional k (tanV V x) := inferInstance
  have i2 : FiniteDimensional k V := inferInstance
  have key := @ringKrullDim_vanishingIdeal_add_one_le k _ (tanV V x) V _ _ i1 _ _ i2 ι hι F hF
    (badTanAt V x) hS
  have h2 : ((Module.finrank k (tanV V x) + (n + 1) : ℕ) : WithBot ℕ∞) ≤
      (Module.finrank k V : WithBot ℕ∞) := by exact_mod_cast hfin
  generalize ringKrullDim (MvPolynomial (Fin (Module.finrank k V)) k ⧸
        MvPolynomial.vanishingIdeal k (coords (k := k) '' (badTanAt V x))) = R at key ⊢
  calc R + ((n + 2 : ℕ) : WithBot ℕ∞) = (R + 1) + ((n + 1 : ℕ) : WithBot ℕ∞) := by
        rw [add_assoc]; congr 1
        rw [show n + 2 = 1 + (n + 1) by omega]; push_cast; rfl
    _ ≤ (Module.finrank k (tanV V x) : WithBot ℕ∞) + ((n + 1 : ℕ) : WithBot ℕ∞) :=
        add_le_add_left key _
    _ = ((Module.finrank k (tanV V x) + (n + 1) : ℕ) : WithBot ℕ∞) := by push_cast; rfl
    _ ≤ _ := h2

/-- **Leaf D1c(i-b) (the tangent incidence).**  There is a locally constructible `I ⊆ 𝔸(V; X)`
(the closed incidence `{(x, w) : w ∈ 𝔪ₓ² L}`, cut out by the vanishing of the universal 1-jet of the
universal section) whose rational points over regular closed points `x` are exactly the pairs
`(x, w)` with `w ∈ 𝔪ₓ² L` (`w ∈ tanSub x`). -/
theorem exists_tangent_incidence [IsAlgClosed k] (h : Setup213 f L₀ n d V) :
    ∃ I : Set (KLOS.Lsim.Avoid.TotalSpace f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
        (fun _ : Fin 1 => V)),
      Topology.IsLocallyConstructible I ∧
      ∀ x : X, IsClosed ({x} : Set X) → KLOS.IsRegPt x → ∀ w : V,
        KLOS.Lsim.Avoid.tupleSection f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
          (fun _ : Fin 1 => V) (fun _ => w) x ∈ I ↔
        (w : Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))) ∈
          tanSub f (tensorPowModule X L₀ (d : ℤ)) x := by
  haveI := h.isProper
  haveI := h.npvar.isIntegral
  exact ⟨KLOS.Ji.TanInc.tanIncidence f (tensorPowModule X L₀ (d : ℤ)) V,
    KLOS.Ji.TanInc.isLocallyConstructible_tanIncidence f (tensorPowModule X L₀ (d : ℤ)) V,
    fun x _ hr w => KLOS.Ji.TanInc.tupleSection_mem_tanIncidence_iff f
      (tensorPowModule X L₀ (d : ℤ)) V x hr w⟩

/-- **Leaf D1c(i) (constructibility of the incidence of reducible tangent members).**  There is a
locally constructible subset `R` of the universal total space `𝔸(Fin (dim V); X) = X × V`, lying over
the regular locus of `X`, whose fibre over each closed point `x` (the `k`-point `x` of `X` and the
`k`-rational member `w`: the point `tupleSection w x`) is `badTanAt V x` (for regular `x`).
Proof: `R = {(x, w) : x regular, w ∈ 𝔪ₓ² L, Z(w) reducible}`; the incidence `{(x,w) : w ∈ 𝔪ₓ² L}`
is closed (vanishing of the universal jets), `Reg` is open, and "reducible zero scheme" is the
complement of the `isLocallyConstructible_geometricallyIrreducible_fiber` locus (geometric
irreducibility = irreducibility at the rational points considered, `k` algebraically closed) for
the proper family of zero schemes over the incidence. -/
theorem exists_incidence_badTan [IsAlgClosed k] (h : Setup213 f L₀ n d V) :
    ∃ R : Set (KLOS.Lsim.Avoid.TotalSpace f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
        (fun _ : Fin 1 => V)),
      Topology.IsLocallyConstructible R ∧
      (∀ p ∈ R, KLOS.IsRegPt
        ((𝔸(KLOS.Lsim.Avoid.Idx f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
          (fun _ : Fin 1 => V); X) ↘ X) p)) ∧
      ∀ x : X, IsClosed ({x} : Set X) → ∀ w : V,
        KLOS.Lsim.Avoid.tupleSection f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
          (fun _ : Fin 1 => V) (fun _ => w) x ∈ R ↔ (KLOS.IsRegPt x ∧ w ∈ badTanAt V x) := by
  haveI := h.isProper
  haveI := KLOS.Ji.Abstract.noetherianSpace_of_proper f
  obtain ⟨I, hI, hIfib⟩ := exists_tangent_incidence h
  obtain ⟨S, hS, hSfib⟩ := exists_locus_irreducible_incidence f V
  have hreg : Topology.IsConstructible (singLocus X)ᶜ :=
    isConstructible_of_isOpen_noetherian (isClosed_singLocus h).isOpen_compl
  refine ⟨((𝔸(KLOS.Lsim.Avoid.Idx f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
          (fun _ : Fin 1 => V); X) ↘ X) ⁻¹' (singLocus X)ᶜ) ∩ I ∩ Sᶜ, ?_, ?_, ?_⟩
  · exact ((Scheme.Hom.isConstructible_preimage _ hreg).isLocallyConstructible.inter hI).inter hS.compl
  · intro p hp
    exact not_not.mp hp.1.1
  · intro x hx w
    have hover : (𝔸(KLOS.Lsim.Avoid.Idx f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
          (fun _ : Fin 1 => V); X) ↘ X) (KLOS.Lsim.Avoid.tupleSection f
          (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ)) (fun _ : Fin 1 => V) (fun _ => w) x) = x := by
      have := congrArg (fun g => g x) (KLOS.Lsim.Avoid.tupleSection_over f
        (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ)) (fun _ : Fin 1 => V) (fun _ => w))
      exact this
    simp only [Set.mem_inter_iff, Set.mem_preimage, hover, Set.mem_compl_iff, hSfib x w]
    constructor
    · rintro ⟨⟨hr, hi⟩, hn⟩
      have hr' : KLOS.IsRegPt x := not_not.mp hr
      exact ⟨hr', (hIfib x hx hr' w).1 hi, hn⟩
    · rintro ⟨hr, ht, hn⟩
      exact ⟨⟨fun hs => hs hr, (hIfib x hx hr w).2 ht⟩, hn⟩

/-- **Leaf D1c(ii) (fibre dimension theorem).**  Let `R` be a locally constructible subset of
`X × V` lying over the regular locus of the `n`-dimensional finite-type `k`-scheme `X` (`k`
algebraically closed, so closed points are rational), such that the fibre over every regular closed
point has coordinate-dimension `≤ dim V - n - 2`.  Then the set of members `w` lying in `R` over
some closed point has coordinate-dimension `≤ dim V - 2`.
Proof: closed points are dense in constructible subsets of the Jacobson scheme `X`, so by the fibre
dimension theorem (`KLOS.Chow.N2.dim_formula`, `dim_fibre_le`-style) `dim R̄ ≤ n + (dim V - n - 2)`;
the projection `KLOS.Lsim.Avoid.totalToParam` is proper (closed map, dimension does not increase),
and the set of `w` is contained in the image of `R̄`. -/
theorem dim_image_le_of_fibres [IsAlgClosed k] (h : Setup213 f L₀ n d V)
    {R : Set (KLOS.Lsim.Avoid.TotalSpace f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
        (fun _ : Fin 1 => V))}
    (hRlc : Topology.IsLocallyConstructible R)
    (hRreg : ∀ p ∈ R, KLOS.IsRegPt
        ((𝔸(KLOS.Lsim.Avoid.Idx f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
          (fun _ : Fin 1 => V); X) ↘ X) p))
    (hfib : ∀ x : X, IsClosed ({x} : Set X) → KLOS.IsRegPt x →
      ringKrullDim (MvPolynomial (Fin (Module.finrank k V)) k ⧸
        MvPolynomial.vanishingIdeal k (coords (k := k) ''
          {w : V | KLOS.Lsim.Avoid.tupleSection f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
            (fun _ : Fin 1 => V) (fun _ => w) x ∈ R})) + ((n + 2 : ℕ) : WithBot ℕ∞) ≤
      (Module.finrank k V : WithBot ℕ∞)) :
    ringKrullDim (MvPolynomial (Fin (Module.finrank k V)) k ⧸
        MvPolynomial.vanishingIdeal k (coords (k := k) ''
          {w : V | ∃ x : X, IsClosed ({x} : Set X) ∧
            KLOS.Lsim.Avoid.tupleSection f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
              (fun _ : Fin 1 => V) (fun _ => w) x ∈ R})) + 2 ≤
      (Module.finrank k V : WithBot ℕ∞) := by
  classical
  haveI := h.isProper
  have hpb : IsPullback (𝔸(KLOS.Lsim.Avoid.Idx f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
      (fun _ : Fin 1 => V); X) ↘ X) (KLOS.Lsim.Avoid.totalToParam f
      (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ)) (fun _ : Fin 1 => V)) f
      (𝔸(KLOS.Lsim.Avoid.Idx f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
      (fun _ : Fin 1 => V); Spec (.of k)) ↘ Spec (.of k)) :=
    (AffineSpace.isPullback_map (n := KLOS.Lsim.Avoid.Idx f
      (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ)) (fun _ : Fin 1 => V)) f).flip
  have hfib' : ∀ x : X, IsClosed ({x} : Set X) →
      topologicalKrullDim (R ∩ (𝔸(KLOS.Lsim.Avoid.Idx f
        (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ)) (fun _ : Fin 1 => V); X) ↘ X) ⁻¹' {x} :
        Set _) + (n : WithBot ℕ∞) + (2 : ℕ) ≤ (Module.finrank k V : ℕ) := by
    intro x hx
    by_cases hr : KLOS.IsRegPt x
    · refine le_trans ?_ (hfib x hx hr)
      have := dim_fibre_le_ringKrullDim f (tensorPowModule X L₀ (d : ℤ)) V hRlc x hx
      calc _ = _ + ((n + 2 : ℕ) : WithBot ℕ∞) := by
            push_cast; rw [add_assoc, add_comm (n : WithBot ℕ∞)]
        _ ≤ _ := add_le_add_left this _
    · have : (R ∩ (𝔸(KLOS.Lsim.Avoid.Idx f
        (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ)) (fun _ : Fin 1 => V); X) ↘ X) ⁻¹' {x}) =
          ∅ := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hp hpx
        exact hr (hpx ▸ hRreg p hp)
      rw [this]
      have h0 : topologicalKrullDim ↥(∅ : Set (KLOS.Lsim.Avoid.TotalSpace f
          (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ)) (fun _ : Fin 1 => V))) = ⊥ :=
        by
          haveI : IsEmpty (TopologicalSpace.IrreducibleCloseds (∅ : Set (KLOS.Lsim.Avoid.TotalSpace f
              (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ)) (fun _ : Fin 1 => V)))) :=
            ⟨fun s => s.isIrreducible.nonempty.some.2.elim⟩
          exact Order.krullDim_eq_bot
      rw [h0]; simp
  haveI : LocallyOfFiniteType (𝔸(KLOS.Lsim.Avoid.Idx f
    (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ)) (fun _ : Fin 1 => V); Spec (.of k)) ↘
    Spec (.of k)) := inferInstance
  have hS1 := dim_closure_add_le_of_closedPoint_fibres
    ((𝔸(KLOS.Lsim.Avoid.Idx f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
      (fun _ : Fin 1 => V); X) ↘ X) ≫ f) f _ rfl hRlc (n := n) (d := 2)
    (c := Module.finrank k V) (le_of_eq h.dim_eq) hfib'
  have hZc : IsClosed (KLOS.Lsim.Avoid.totalToParam f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
      (fun _ : Fin 1 => V) '' closure R) :=
    ((KLOS.Lsim.Avoid.totalToParam f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
      (fun _ : Fin 1 => V)).isClosedMap _ isClosed_closure)
  have hS3 := dim_image_le_of_isClosedMap
    ((𝔸(KLOS.Lsim.Avoid.Idx f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
      (fun _ : Fin 1 => V); X) ↘ X) ≫ f)
    (𝔸(KLOS.Lsim.Avoid.Idx f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
      (fun _ : Fin 1 => V); Spec (.of k)) ↘ Spec (.of k))
    (KLOS.Lsim.Avoid.totalToParam f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
      (fun _ : Fin 1 => V)) hpb.w.symm
    ((KLOS.Lsim.Avoid.totalToParam f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
      (fun _ : Fin 1 => V)).isClosedMap) (Z := closure R) isClosed_closure
  have hS2 := ringKrullDim_le_dim_of_tuplePoint_mem f (tensorPowModule X L₀ (d : ℤ)) V
    {w : V | ∃ x : X, IsClosed ({x} : Set X) ∧
      KLOS.Lsim.Avoid.tupleSection f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ))
        (fun _ : Fin 1 => V) (fun _ => w) x ∈ R}
    _ hZc (by
      rintro w ⟨x, hx, hxR⟩ y
      refine ⟨_, subset_closure hxR, ?_⟩
      have := congrArg (fun g => g x) (KLOS.Lsim.Avoid.tupleSection_comm f
        (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ)) (fun _ : Fin 1 => V) (fun _ => w))
      simp only [Scheme.Hom.comp_apply] at this
      rw [this, Subsingleton.elim (f x) y])
  calc _ ≤ _ + (2 : WithBot ℕ∞) := add_le_add_left (hS2.trans hS3) _
    _ ≤ _ := by exact_mod_cast hS1

/-- **Leaf D1c (the incidence / family dimension count; Ji Lemma 2.13, last paragraph).**
If the fibre of the bad set over each regular closed point has dimension `≤ dim V - n - 2`, then the
closure of `badTan V = ⋃ₓ badTanAt V x` has dimension `≤ dim V - 2` (`dim X = n`).
Proof: the set `R = {(x, w) : w ∈ 𝔪ₓ² L, Z(w) reducible}` in `𝔸(ι; X) = X × V` is locally
constructible (`isLocallyConstructible_geometricallyIrreducible_fiber` for the proper family of zero
schemes over the incidence `{(x,w) : w ∈ 𝔪ₓ² L}`, a closed subscheme defined by the universal jets
map), its fibres over closed points have dimension `≤ dim V - n - 2`, so `dim R̄ ≤ n + (dim V - n - 2)`
(fibre dimension theorem; `X` Jacobson so closed points are dense in constructible sets); the
projection `KLOS.Lsim.Avoid.totalToParam` to `𝔸(ι; Spec k)` is proper (closed map, dimension does
not increase) and its image contains `badTan V` (same incidence machinery as
`KLOS.Lsim.Avoid.exists_isOpen_avoid`).  Sub-steps: (i) constructibility of `R`, (ii) fibre dimension
theorem for a constructible subset of `X × 𝔸ᴺ` with rational-point fibres of dimension `≤ m` over
closed points of `X`. -/
theorem dim_badTan_le_of_fibre [IsAlgClosed k] (h : Setup213 f L₀ n d V)
    (hfib : ∀ x : X, IsClosed ({x} : Set X) → KLOS.IsRegPt x →
      ringKrullDim (MvPolynomial (Fin (Module.finrank k V)) k ⧸
        MvPolynomial.vanishingIdeal k (coords (k := k) '' (badTanAt V x))) + ((n + 2 : ℕ) : WithBot ℕ∞) ≤
      (Module.finrank k V : WithBot ℕ∞)) :
    ringKrullDim (MvPolynomial (Fin (Module.finrank k V)) k ⧸
        MvPolynomial.vanishingIdeal k (coords (k := k) '' (badTan V))) + 2 ≤
      (Module.finrank k V : WithBot ℕ∞) := by
  obtain ⟨R, hRlc, hRreg, hRfib⟩ := exists_incidence_badTan h
  have hS : badTan V = {w : V | ∃ x : X, IsClosed ({x} : Set X) ∧
      KLOS.Lsim.Avoid.tupleSection f (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ)) (fun _ : Fin 1 => V)
        (fun _ => w) x ∈ R} := by
    ext w
    rw [badTan_eq_iUnion]
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    constructor
    · rintro ⟨x, ⟨hx, hr⟩, hw⟩
      exact ⟨x, hx, (hRfib x hx w).2 ⟨hr, hw⟩⟩
    · rintro ⟨x, hx, hw⟩
      obtain ⟨hr, hw'⟩ := (hRfib x hx w).1 hw
      exact ⟨x, ⟨hx, hr⟩, hw'⟩
  rw [hS]
  refine dim_image_le_of_fibres h hRlc hRreg fun x hx hr => ?_
  have e : {w : V | KLOS.Lsim.Avoid.tupleSection f
      (fun _ : Fin 1 => tensorPowModule X L₀ (d : ℤ)) (fun _ : Fin 1 => V) (fun _ => w) x ∈ R} =
      badTanAt V x := by
    ext w
    exact (hRfib x hx w).trans ⟨fun a => a.2, fun a => ⟨hr, a⟩⟩
  rw [e]
  exact hfib x hx hr

/-- **Leaf D1 (incidence dimension count; Ji Lemma 2.13, last paragraph).**  If the general member
of `{u ∈ 𝔪ₓ²}` is irreducible for every regular closed point `x`, then the Zariski closure of
`badTan` in `W = Γ(L₀^d)` has dimension `≤ dim W - 2`.
Proof: let `U ⊆ X` be the regular locus.  The jets map `W ⊗ 𝒪_U → P¹_U(L₀^d)` is surjective onto the
rank-`(n+1)` principal-parts bundle (`L₀^d` very ample, so it separates 1-jets at all closed points,
Ji Lemma 2.12), so `I = {(x, w) : w ∈ 𝔪ₓ² L}` is a vector bundle over `U` of rank `N - n - 1`
(`N = dim W`), in particular irreducible of dimension `N - 1`.  The locus `R ⊆ I` of reducible
members is constructible (`isLocallyConstructible_geometricallyIrreducible_fiber` for the proper
family `Z → I`) and its fibre over each regular closed point is a proper subset of the fibre
(`hC`); since closed points are dense in the Jacobson scheme `U`, `R` is not dense in `I`, so
`dim R̄ ≤ N - 2`.  The projection of the closure of `R` in `𝔸(ι; X)` to `𝔸(ι; Spec k)` is proper
(`KLOS.Lsim.Avoid.totalToParam`), with image a closed set of dimension `≤ N - 2` containing
`badTan`.  Reference: `KLOS.Lsim.Avoid.exists_isOpen_avoid` (same incidence machinery).
(`k` algebraically closed, so that the closed points of `U` are rational.) -/
theorem dim_badTan_le_aux [IsAlgClosed k] (h : Setup213 f L₀ n d V)
    (hC : ∀ x : X, IsClosed ({x} : Set X) → KLOS.IsRegPt x →
      IsGeneral (k := k) (V := tanV V x)
        (fun s => IsIrreducible (locus s))) :
    ringKrullDim (MvPolynomial (Fin (Module.finrank k V)) k ⧸
        MvPolynomial.vanishingIdeal k (coords (k := k) '' (badTan V))) + 2 ≤
      (Module.finrank k V : WithBot ℕ∞) :=
  dim_badTan_le_of_fibre h fun x hx hr =>
    dim_badTanAt_le x (finrank_tanV_add_le h x hx hr) (hC x hx hr)

/-- **Leaf D2** (the algebraically closed case of the dimension count): `dim_badTan_le_aux` with
the Bertini hypothesis supplied by `tan_isGeneral_irreducible`. -/
theorem dim_badTan_le_of_algClosed [IsAlgClosed k] (h : Setup213 f L₀ n d V) :
    ringKrullDim (MvPolynomial (Fin (Module.finrank k V)) k ⧸
        MvPolynomial.vanishingIdeal k (coords (k := k) '' (badTan V))) + 2 ≤
      (Module.finrank k V : WithBot ℕ∞) :=
  dim_badTan_le_aux h fun x hx hr => tan_isGeneral_irreducible h x hx hr

/-- **Leaf D3 (descent to the algebraic closure)**: the dimension bound for general `k` (char `0`,
`k` algebraically closed in `K(X)`) follows from `dim_badTan_le_of_algClosed` over `K = k̄`.
Proof: `Setup213` is stable under base change to `K` (`X_K` is normal projective integral since `k`
is algebraically closed in `K(X)` and `char k = 0`; `L₀` stays very ample; `h⁰` is unchanged by flat
base change).  A `w ∈ badTan` is a `K`-point of `badTan(X_K)`: a closed point `x` of `X` with `w`
singular at `x` has a geometric point `x'` of `X_K` (regular, `κ(x)/k` separable) at which `w` is
singular, and `Z(w)_K` is reducible if `Z(w)` is (an irreducible `Z(w)_K` has irreducible image
`Z(w)`).  So the `K`-closure of `coords '' badTan` lies in the closure for `X_K`, of dimension
`≤ N - 2`, and `dim k[x]/I(S) ≤ dim K[x]/I_K(S)` (`k[x]/I(S) ⊗_k K` is a quotient of the latter,
and Krull dimension is preserved by the faithfully flat integral extension `⊗_k K`).  This uses the
Galois descent infrastructure of `KLOSDraft/Bertini/Descent.lean`. -/
theorem dim_badTan_le (h : Setup213 f L₀ n d V) :
    ringKrullDim (MvPolynomial (Fin (Module.finrank k V)) k ⧸
        MvPolynomial.vanishingIdeal k (coords (k := k) '' (badTan V))) + 2 ≤
      (Module.finrank k V : WithBot ℕ∞) := by
  obtain ⟨L, _, V', _, hV', φ, hinj, hspan, hdim, hbad, -⟩ :=
    exists_setup213_bc h (AlgebraicClosure k)
  haveI : IsAlgClosed (AlgebraicClosure k) := inferInstance
  have h1 := dim_badTan_le_of_algClosed hV'
  have h2 := ringKrullDim_le_of_semilinear_coords φ hinj hspan hdim (badTan V) (badTan V') hbad
  have h3 : ringKrullDim (MvPolynomial (Fin (Module.finrank k V)) k ⧸
        MvPolynomial.vanishingIdeal k (coords (k := k) '' (badTan V))) ≤
      ringKrullDim (MvPolynomial (Fin (Module.finrank (AlgebraicClosure k) V')) (AlgebraicClosure k) ⧸
        MvPolynomial.vanishingIdeal (AlgebraicClosure k)
          (coords (k := AlgebraicClosure k) '' (badTan V'))) :=
    h2
  simp only [hdim] at h1
  exact (add_le_add_left h3 2).trans h1

/-- **Tangent sections are generically irreducible** (Ji, first two paragraphs of the proof of
Lemma 2.13 + conormal incidence count): the set of `w` with `Z(w)` having two components through a
regular point of `X` is contained in a closed subset of codim `≥ 2`.  Proof: for a regular closed
point `x`, the system `{u ∈ 𝔪ₓ²}` contains `|B_x^{L₀}| + |L₀^{d-1}|`, which defines a birational
map (Ji Lemma 2.12), is not composed with a pencil and has base locus `{x}` of codim `n ≥ 2`; so its
general member is irreducible (`bertini_irreducible_not_pencil`); the incidence variety
`{(x, w) : w ∈ 𝔪ₓ²}` has dimension `dim W - 1`, and the reducible ones have fibres of codim `≥ 1`
in it. -/
theorem avoided_SReg [IsAlgClosed k] (h : Setup213 f L₀ n d V) :
    AvoidedByGeneralLine (k := k) {w : V | SReg w} := by
  refine (avoided_of_dim_le (badTan V) (fun w hw c hc => badTan_smul w hw hc)
    (dim_badTan_le_of_algClosed h)).mono ?_
  intro w hw
  obtain ⟨x, hx, hr, ht⟩ := exists_closed_tangent_of_sReg h hw
  exact ⟨x, hx, hr, ht, not_irreducible_of_sReg hw⟩

end SRegLeaves

end Geometry

end KLOS.Ji

end
