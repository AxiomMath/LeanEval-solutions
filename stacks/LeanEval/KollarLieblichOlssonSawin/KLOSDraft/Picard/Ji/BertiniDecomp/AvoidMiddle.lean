module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Helpers

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Ji Lemma 2.13: codimension-two avoidance for singular loci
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

/-- Members containing an `(n-2)`-dimensional (`≥ 1`-dimensional) closed subset `T` of `Sing X`
form a codimension `≥ 2` set (sections of the very ample `L₀^d` vanishing at two points of `T`
impose two independent conditions; there are finitely many components `T`). -/
theorem avoided_SCont [IsAlgClosed k] (h : Setup213 f L₀ n d V) (hn : 3 ≤ n) :
    AvoidedByGeneralLine (k := k) {w : V | SCont n w} := by
  haveI := h.npvar.charZero
  haveI : Infinite k := CharZero.infinite k
  have key : ∀ T ∈ {T : Set X | IsComp (singLocus X) T ∧
      topologicalKrullDim T = ((n - 2 : ℕ) : WithBot ℕ∞)},
      AvoidedByGeneralLine (k := k) {w : V | T ⊆ locus w} := by
    rintro T ⟨hT, hdim⟩
    have hnt : ¬ Subsingleton T := by
      intro hss
      have : topologicalKrullDim T ≤ 0 := by
        unfold topologicalKrullDim
        haveI : Subsingleton (TopologicalSpace.IrreducibleCloseds T) :=
          ⟨fun A B => by
            have hA := A.2.1
            have hB := B.2.1
            obtain ⟨a, ha⟩ := hA
            obtain ⟨b, hb⟩ := hB
            apply TopologicalSpace.IrreducibleCloseds.ext
            ext z
            constructor
            · intro hz; rwa [Subsingleton.elim z b]
            · intro hz; rwa [Subsingleton.elim z a]⟩
        exact Order.krullDim_nonpos_of_subsingleton
      rw [hdim] at this
      have h1 : (1 : WithBot ℕ∞) ≤ ((n - 2 : ℕ) : WithBot ℕ∞) := by
        exact_mod_cast (by omega : 1 ≤ n - 2)
      exact absurd (h1.trans this) (by norm_num)
    -- `T` is closed (a maximal irreducible subset of the closed set `Sing X`)
    have hTc : IsClosed T := by
      have hcl : closure T = T := by
        refine (hT.eq_of_subset ⟨?_, hT.prop.2.closure⟩ subset_closure).symm
        exact (isClosed_singLocus h).closure_subset_iff.2 hT.prop.1
      exact hcl ▸ isClosed_closure
    -- `X` is Jacobson, so the closed set `T` (not a singleton) has two distinct closed points
    haveI := h.isProper
    haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
    have hpts : ∃ x ∈ T, ∃ y ∈ T, IsClosed ({x} : Set X) ∧ IsClosed ({y} : Set X) ∧ x ≠ y := by
      by_contra hcon
      push Not at hcon
      apply hnt
      obtain ⟨⟨a, haT⟩⟩ : Nonempty T := by
        by_contra he
        exact hnt ⟨fun p => (he ⟨p⟩).elim⟩
      obtain ⟨c, ⟨hcT, hcc⟩⟩ := nonempty_inter_closedPoints (Z := T) ⟨a, haT⟩ hTc.isLocallyClosed
      have hsub : T ∩ closedPoints X ⊆ {c} := fun z ⟨hzT, hzc⟩ =>
        hcon z hzT c hcT hzc hcc
      have hTeq : T ⊆ {c} := by
        rw [← closure_inter_closedPoints hTc]
        exact (closure_mono hsub).trans (by rw [(show IsClosed ({c} : Set X) from hcc).closure_eq])
      exact ⟨fun p q => Subtype.ext ((hTeq p.2).trans (hTeq q.2).symm)⟩
    obtain ⟨x, hx, y, hy, hxc, hyc, hne⟩ := hpts
    have hs : x ∉ closure {y} := by
      rw [hyc.closure_eq]; exact hne
    exact (avoided_pair h hyc hs).mono fun w hw => ⟨hw hx, hw hy⟩
  refine ((AvoidedByGeneralLine.biUnion (h.finite_isComp_singLocus.subset fun T hT => hT.1) key)).mono ?_
  rintro w ⟨T, hT, hdim, hTw⟩
  exact Set.mem_biUnion ⟨hT, hdim⟩ hTw

/-- `n = 2`: `Sing X` is a finite set; for a singular point `x` the system of members through `x`
is not composed with a pencil (Ji Lemma 2.12) with base locus `{x}`, so by
`bertini_irreducible_not_pencil` its reducible members form a closed set of codimension `≥ 1` in
it, hence `≥ 2` in `W`. -/
theorem avoided_SPt [IsAlgClosed k] (h : Setup213 f L₀ n d V) (hn : n = 2) :
    AvoidedByGeneralLine (k := k) {w : V | SPt w} := by
  haveI := h.npvar.charZero
  haveI : Infinite k := CharZero.infinite k
  haveI : IsIntegral X := h.npvar.isIntegral
  haveI := h.isProper
  have key : ∀ x ∈ singLocus X, AvoidedByGeneralLine (k := k)
      {w : V | ∃ hw : w ∈ vanishingAt V x,
        ¬ IsIrreducible (locus (w : V))} := by
    intro x hx
    obtain ⟨hcl, hcod⟩ := h.singPt_closed_codim_two hn hx
    haveI := finiteDimensional_vanSys (V := V) x
    have hB : IsCodimTwo (linSysBaseLocus (vanSys V x)) := by
      have : linSysBaseLocus (vanSys V x) = {x} := by
        ext y
        constructor
        · intro hy
          by_contra hne
          have hyx : y ∉ closure {x} := by rwa [hcl.closure_eq]
          obtain ⟨w, hxw, hyw⟩ := h.exists_mem_not_mem_locus hcl hyx
          exact hyw (hy _ ⟨w, hxw, rfl⟩)
        · rintro rfl s hs
          obtain ⟨w, hw, rfl⟩ := hs
          exact hw
      rw [this]
      exact ⟨hcl, fun b hb => by rw [Set.mem_singleton_iff.1 hb]; exact hcod⟩
    have hgen := bertini_irreducible_not_pencil (k := k) (vanSys V x)
      (imageDimGE_vanSys h hn hx) hB
    have hgen' := IsGeneral.of_linearEquiv (vanEquiv (f := f) (L₀ := L₀) (d := d) x) hgen
    have hne : vanishingAt V x ≠ ⊤ := by
      obtain ⟨w, hw⟩ := h.exists_not_mem_locus x
      intro htop
      exact hw ((mem_vanishingAt).1 (htop ▸ Submodule.mem_top (x := w)))
    exact avoided_bad_of_general (vanishingAt V x) hne
      (fun v => IsIrreducible (locus (v : V))) hgen'
      (fun c hc v hv => by
        show IsIrreducible (locus (c • (v : V)))
        rwa [locus_smul_of_ne_zero hc])
  refine ((AvoidedByGeneralLine.biUnion (h.finite_singLocus hn) key)).mono ?_
  rintro w ⟨x, hx, hxw, hirr⟩
  exact Set.mem_biUnion hx ⟨hxw, hirr⟩

/-- **Ji Lemma 2.13 (assembled)**, `k` algebraically closed (the general case is deduced by
descent in `Bertini.lean`): the reducible members of `Γ(X, L₀^d)` lie in a closed subset of
codimension `≥ 2`, in the form `AvoidedByGeneralLine`. -/
theorem avoided_reducible [IsAlgClosed k] (h : Setup213 f L₀ n d V) :
    AvoidedByGeneralLine (k := k) {w : V | ¬ IsIrreducible (locus w)} := by
  have hunion : AvoidedByGeneralLine (k := k) ({w : V | SReg w} ∪
      ({w | 3 ≤ n ∧ SCont n w} ∪ {w | n = 2 ∧ SPt w})) := by
    refine (avoided_SReg h).union (AvoidedByGeneralLine.union ?_ ?_)
    · by_cases hn : 3 ≤ n
      · exact (avoided_SCont h hn).mono fun w hw => hw.2
      · exact isGeneral_true _ fun _ _ _ _ hmem => hn hmem.1
    · by_cases hn : n = 2
      · exact (avoided_SPt h hn).mono fun w hw => hw.2
      · exact isGeneral_true _ fun _ _ _ _ hmem => hn hmem.1
  exact hunion.mono fun w hw => not_irreducible_subset h w hw

/-- Normality transfers along an isomorphism of schemes. -/
theorem isNormal_of_isIso {Y Z : Scheme.{u}} (g : Y ⟶ Z) [IsIso g] [hZ : IsNormal Z] :
    IsNormal Y := by
  haveI : IsOpenImmersion g := inferInstance
  refine ⟨fun y => ?_, fun y => ?_⟩
  · haveI : IsIso (g.stalkMap y) := ((IsOpenImmersion.iff_isIso_stalkMap (f := g)).1 inferInstance).2 y
    let e := (asIso (g.stalkMap y)).commRingCatIsoToRingEquiv
    haveI := hZ.stalk_isDomain (g y)
    exact e.symm.toMulEquiv.isDomain _
  · haveI : IsIso (g.stalkMap y) := ((IsOpenImmersion.iff_isIso_stalkMap (f := g)).1 inferInstance).2 y
    let e := (asIso (g.stalkMap y)).commRingCatIsoToRingEquiv
    haveI := hZ.stalk_normal (g y)
    exact IsIntegrallyClosed.of_equiv e

/-- The member `Z(w)` of `|L₀^d|`, as a scheme, is normal.  (We require `w ≠ 0`: the "member"
`Z(0) = X` is not a divisor, and all the dimension statements about members need `w ≠ 0`.) -/
def MemberNormal (w : V) : Prop :=
  w ≠ 0 ∧ IsNormal (zeroSubscheme (tensorPowModule X L₀ (d : ℤ)) (sec w))

/-- The complete intersection of the members `τ 0, …, τ (j-1)` is reducible (or empty). -/
def CIReducible {j : ℕ} (τ : Fin j → V) : Prop :=
  ¬ IsIrreducible (⋂ i, KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ)) (sec (τ i)))

/-- Scaling a section by a nonzero scalar does not change the member's normality. -/
theorem memberNormal_smul {c : k} (hc : c ≠ 0) (σ : V) : MemberNormal (c • σ) ↔ MemberNormal σ := by
  have hu : IsUnit (Stacks.Bertini.baseRingHom k f c) := (isUnit_iff_ne_zero.2 hc).map _
  have hsec : sec (c • σ) = (show Γ(X, ⊤) from Stacks.Bertini.baseRingHom k f c) • sec σ := rfl
  have e : zeroSchemeOfSection X (tensorPowModule X L₀ (d : ℤ)) (sec (c • σ)) =
      zeroSchemeOfSection X (tensorPowModule X L₀ (d : ℤ)) (sec σ) := by
    rw [hsec, Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme,
      Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme, Stacks.Divisors.zeroScheme_smul_of_isUnit _ _ hu]
  unfold MemberNormal
  have h2 : IsNormal (zeroSchemeOfSection X (tensorPowModule X L₀ (d : ℤ)) (sec (c • σ))).subscheme ↔
    IsNormal (zeroSchemeOfSection X (tensorPowModule X L₀ (d : ℤ)) (sec σ)).subscheme := by
    rw [e]
  exact and_congr (smul_ne_zero_iff.trans (by simp [hc])) h2

/-- `CIReducible` only depends on the tuple up to nonzero scalars in each component. -/
theorem ciReducible_congr_smul {j : ℕ} {τ τ' : Fin j → V} (hτ : ∀ i, ∃ c : k, c ≠ 0 ∧ τ' i = c • τ i) :
    CIReducible τ' ↔ CIReducible τ := by
  unfold CIReducible
  have : ∀ i, KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ)) (sec (τ' i)) =
      KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ)) (sec (τ i)) := by
    intro i
    obtain ⟨c, hc, h⟩ := hτ i
    rw [h]
    exact locus_smul_of_ne_zero hc (τ i)
  simp only [this]

theorem ciReducible_smul {j : ℕ} {c : k} (hc : c ≠ 0) (τ : Fin j → V) :
    CIReducible (c • τ) ↔ CIReducible τ :=
  ciReducible_congr_smul fun i => ⟨c, hc, rfl⟩

/-- The complete system `Γ(X, L₀^d)` is base point free (`L₀` very ample, `d ≥ 1`: the `d`-th powers
of the generating sections of `L₀` lie in `Γ(L₀^d)`). -/
theorem isBaseFree_Wd (h : Setup213 f L₀ n d V) : IsBaseFree V := fun x =>
  h.veronese.exists_not_mem_zeroLocus (by have := h.two_le_d; omega) x

/-- The zero section vanishes everywhere. -/
theorem locus_zero (x : X) : x ∈ locus (0 : V) (L := tensorPowModule X L₀ (d : ℤ)) := by
  have hle : zeroSchemeOfSection X (tensorPowModule X L₀ (d : ℤ)) (sec (0 : V)) = ⊥ := by
    have h0 : sec (0 : V) = 0 := rfl
    rw [h0]
    refine le_antisymm ?_ bot_le
    calc _ ≤ Scheme.IdealSheafData.ofIdeals (X := X)
          (fun U => (⊥ : X.IdealSheafData).ideal U) := Scheme.IdealSheafData.ofIdeals_mono (by
            intro U
            refine Ideal.span_le.2 ?_
            rintro a ⟨φ, rfl⟩
            rw [map_zero, map_zero]
            exact Ideal.zero_mem _)
      _ = ⊥ := Scheme.IdealSheafData.ofIdeals_ideal ⊥
  show x ∈ (zeroSchemeOfSection X (tensorPowModule X L₀ (d : ℤ)) (sec (0 : V))).support
  rw [hle]; simp; trivial

/-- A nonzero member exists, so "`w ≠ 0`" is a general condition. -/
theorem isGeneral_ne_zero (h : Setup213 f L₀ n d V) : IsGeneral (k := k) (V := V) (· ≠ 0) := by
  haveI := h.npvar.irreducible
  obtain ⟨w, hw⟩ := h.exists_not_mem_locus (genericPoint X)
  have hw0 : w ≠ 0 := fun h0 => hw (h0 ▸ locus_zero _)
  obtain ⟨i, hi⟩ : ∃ i, coords (k := k) w i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hw0
    apply (Module.finBasis k V).repr.injective
    ext j
    simpa [coords] using hall j
  refine ⟨MvPolynomial.X i, MvPolynomial.X_ne_zero i, fun s hs h0 => ?_⟩
  subst h0
  simp [coords] at hs

/-- **Bertini for normality** (Ji Thm 2.10 / [GK19, Cor 3.4], book 10.1.2): the general member of
the base point free system `Γ(X, L₀^d)` on the normal variety `X` is normal. -/
theorem isGeneral_memberNormal (h : Setup213 f L₀ n d V) :
    IsGeneral (k := k) (V := V) MemberNormal := by
  haveI := h.npvar.charZero
  haveI := h.isProper
  haveI : IsNormal X := KLOS.isNormal_of_isNormalScheme h.npvar.normal
  have hbot : IsNormal (⊥ : X.IdealSheafData).subscheme :=
    isNormal_of_isIso (⊥ : X.IdealSheafData).subschemeι
  have := KLOS.Bertini.bertini_normal f (L := tensorPowModule X L₀ (d : ℤ)) V (isBaseFree_Wd h) ⊥ hbot
  refine (this.and (isGeneral_ne_zero h)).mono fun w hw => ⟨hw.2, ?_⟩
  have := hw.1
  rwa [bot_sup_eq] at this

/-- **Constructibility of the reducible complete-intersection locus** (EGA IV 9.7.7 + descent
from `k̄`, here `k = k̄`).  The set of tuples `τ ∈ V^j` whose complete intersection
`⋂ Z(τ i)` is reducible (or empty) is a constructible subset of `V^j`.

Math: `isLocallyConstructible_geometricallyIrreducible_fiber` (`Bertini/Tuple/Family/Spread.lean`)
for the universal complete intersection `univMap : UnivScheme f L V → ParamSpace f L V`
(`Linkage/.../MixedFamily.lean`: `geometricallyIrreducible_fiber_iff` identifies its fibre over
the `k`-point `tupleCoords τ` with `GI f (tupleIdealD …)`), then: constructible subsets of
`𝔸(ι; Spec k)` have Boolean-combination-of-polynomial-zero-set `k`-points
(`IsZConstr`), and for `k = k̄` geometric irreducibility is irreducibility of the support.
Size estimate: 1 day (scheme-to-points bridge for `Topology.IsConstructible` on `𝔸ᴺ` is the
only new ingredient). -/
theorem isZConstr_ciReducible [IsAlgClosed k] (h : Setup213 f L₀ n d V) (j : ℕ) :
    IsZConstr (k := k) {τ : Fin j → V | CIReducible τ} := by
  haveI := h.isProper
  exact isZConstr_not_irreducible_tuple f (fun _ : Fin j => tensorPowModule X L₀ (d : ℤ))
    (fun _ => V)

/-- The set of `σ` with irreducible member `Z(σ)` is constructible (the `j = 1` case of
`isZConstr_ciReducible`). -/
theorem isZConstr_irreducible [IsAlgClosed k] (h : Setup213 f L₀ n d V) :
    IsZConstr (k := k) {σ : V | IsIrreducible (locus σ)} := by
  have h1 := (isZConstr_ciReducible h 1).compl.preimage_linear
    (LinearMap.pi (fun _ : Fin 1 => (LinearMap.id : V →ₗ[k] V)))
  convert h1 using 1
  ext σ
  simp [CIReducible, locus]
  rw [Set.iInter_const]

/-- **Dimension count, normal part** (Ji, proof of Cor 2.15).  If for each `σ` with `Z(σ)` normal
the fibre `B_σ = {τ' | Z(σ) ∩ Z(τ') reducible}` is avoided by a general line of `W^{m+1}` (codim `≥ 2`
in `W^{m+1}`), then the total set `{(σ, τ') | Z(σ) normal, reducible}` has codimension `≥ 2` in
`W^{m+2}`.  Proof: constructibility of the (geometrically) reducible locus in the universal family
(EGA IV 9.7.7, Chevalley, descent from `k̄`) and the fibre-dimension theorem. -/
theorem count_normal [IsAlgClosed k] (h : Setup213 f L₀ n d V) {m : ℕ} (hm : m + 2 ≤ n - 1)
    (N : Set V) (hNc : IsZConstr (k := k) N) (hNcone : ∀ σ ∈ N, ∀ c : k, c ≠ 0 → c • σ ∈ N)
    (hfib : ∀ σ : V, σ ∈ N → AvoidedByGeneralLine (k := k)
      {τ' : Fin (m + 1) → V | CIReducible (Fin.cons σ τ' : Fin (m + 2) → V)}) :
    AvoidedByGeneralLine (k := k)
      {τ : Fin (m + 2) → V | τ 0 ∈ N ∧ CIReducible τ} := by
  classical
  set S : Set (Fin (m + 2) → V) := {τ | τ 0 ∈ N ∧ CIReducible τ} with hSdef
  have hSc : IsZConstr (k := k) S := by
    have h1 : IsZConstr (k := k) ((LinearMap.proj (R := k) (φ := fun _ : Fin (m + 2) => V) 0) ⁻¹'
        N) := hNc.preimage_linear _
    exact h1.inter (isZConstr_ciReducible h (m + 2))
  have hcone : ∀ τ ∈ S, ∀ c : k, c ≠ 0 → c • τ ∈ S := fun τ hτ c hc =>
    ⟨hNcone _ hτ.1 c hc, (ciReducible_smul hc τ).2 hτ.2⟩
  refine avoided_of_fibres (consEquiv k V (m + 1)) S hSc hcone 0 2 (by norm_num) ?_ ?_
  · simpa using closureDim_le_finrank (k := k) _
  · intro σ
    have hfibS : {u : Fin (m + 1) → V | consEquiv k V (m + 1) (σ, u) ∈ S} =
        {u | σ ∈ N ∧ CIReducible (Fin.cons σ u : Fin (m + 2) → V)} := by
      ext u; simp [hSdef]
    have hav : AvoidedByGeneralLine (k := k)
        {u : Fin (m + 1) → V | consEquiv k V (m + 1) (σ, u) ∈ S} := by
      rw [hfibS]
      by_cases hσ : σ ∈ N
      · simpa [hσ] using hfib σ hσ
      · simpa [hσ] using avoidedByGeneralLine_empty (k := k) (W := Fin (m + 1) → V)
    have hcone' : ∀ u ∈ {u : Fin (m + 1) → V | consEquiv k V (m + 1) (σ, u) ∈ S},
        ∀ c : k, c ≠ 0 → c • u ∈ {u : Fin (m + 1) → V | consEquiv k V (m + 1) (σ, u) ∈ S} := by
      intro u hu c hc
      rw [hfibS] at hu ⊢
      refine ⟨hu.1, (ciReducible_congr_smul (fun i => ?_)).2 hu.2⟩
      refine Fin.cases ⟨1, one_ne_zero, ?_⟩ (fun j => ⟨c, hc, ?_⟩) i <;> simp
    have := closureDim_add_two_le_of_avoided _ (hSc.fibre (consEquiv k V (m + 1)) σ) hcone' hav
    exact_mod_cast this

/-- **Fibre claim, irreducible (possibly non-normal) first member** (Bertini irreducibility,
iterated, on the irreducible variety `Z(σ)` of dimension `n - 1`, for the base point free system
`W|_{Z(σ)}`, which embeds `Z(σ)`): the general `(m+1)`-tuple cuts an irreducible complete
intersection since `m + 1 ≤ n - 2 = dim Z(σ) - 1`. -/
theorem fibre_generic_irreducible [IsAlgClosed k] (h : Setup213 f L₀ n d V) {m : ℕ} (hm : m + 2 ≤ n - 1)
    (σ : V) (hσ : IsIrreducible (locus σ)) :
    IsGeneral (k := k) (V := Fin (m + 1) → V)
      (fun τ' => ¬ CIReducible (Fin.cons σ τ' : Fin (m + 2) → V)) := by
  haveI := h.isProper
  haveI := h.npvar.charZero
  haveI : IsIntegral X := h.npvar.isIntegral
  have hamp : Scheme.Modules.IsAmple X (tensorPowModule X L₀ (d : ℤ)) :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).2
      (Stacks.AmplePowers.isAmple_tensorPowModule_of_isAmple L₀ d (by have := h.two_le_d; omega)
        ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L₀).1
          (isAmple_of_isVeryAmpleModule h.veryAmple)))
  have hZcl : IsClosed (locus σ) := (zeroSchemeOfSection X _ (sec σ)).support.isClosed
  have hdim : (((m + 1 + 1 : ℕ)) : WithBot ℕ∞) ≤ topologicalKrullDim (locus σ) := by
    have hD : IsIrreducible (((⊥ : X.IdealSheafData).support : TopologicalSpace.Closeds X) :
        Set X) := by
      have : ((⊥ : X.IdealSheafData).support : Set X) = Set.univ := by simp
      rw [this]; exact IrreducibleSpace.isIrreducible_univ X
    have hsup : ((⊥ : X.IdealSheafData).support : Set X) = Set.univ := by simp
    have := Tuple.Proved.dim_inter_zeroLocus_ge (f := f) hamp (⊥ : X.IdealSheafData) hD n
      (by omega) (by rw [hsup, (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq]; exact h.dim_eq) (sec σ)
    rw [hsup, Set.univ_inter] at this
    refine le_trans ?_ this
    exact_mod_cast (by omega : m + 1 + 1 ≤ n - 1)
  have key := TupleIrred.isGeneral_irreducible_inter_tuple (f := f) hamp V (isBaseFree_Wd h)
    (locus σ) hZcl hσ (m + 1) hdim
  refine key.mono fun τ' hτ' hred => ?_
  apply hred
  convert hτ' using 1
  ext x
  simp only [Set.mem_iInter, Set.mem_inter_iff, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  rfl

/-- **Dimension count, non-normal part** (Ji: "the locus of non-normal `H₁` is contained in a
codimension `1` subset by Bertini's theorem"): non-normal members lie in a hypersurface of `W`
(`isGeneral_memberNormal`) with proper fibres, so the total set has codimension `≥ 2`. Same
constructibility input as `count_normal`. -/
theorem count_nonnormal [IsAlgClosed k] (h : Setup213 f L₀ n d V) {m : ℕ} (hm : m + 2 ≤ n - 1)
    (N : Set V) (hNc : IsZConstr (k := k) N) (hNcone : ∀ σ ∈ N, ∀ c : k, c ≠ 0 → c • σ ∈ N)
    (hN : IsGeneral (k := k) (V := V) (· ∈ N))
    (hfib : ∀ σ : V, IsIrreducible (locus σ) → IsGeneral (k := k)
      (V := Fin (m + 1) → V)
      (fun τ' => ¬ CIReducible (Fin.cons σ τ' : Fin (m + 2) → V))) :
    AvoidedByGeneralLine (k := k)
      {τ : Fin (m + 2) → V |
        IsIrreducible (locus (τ 0)) ∧ τ 0 ∉ N ∧ CIReducible τ} := by
  classical
  set S : Set (Fin (m + 2) → V) :=
    {τ | IsIrreducible (locus (τ 0)) ∧ τ 0 ∉ N ∧ CIReducible τ} with hSdef
  have hSc : IsZConstr (k := k) S := by
    have h1 : IsZConstr (k := k) ((LinearMap.proj (R := k) (φ := fun _ : Fin (m + 2) => V) 0) ⁻¹'
        {σ : V | IsIrreducible (locus σ)}) := (isZConstr_irreducible h).preimage_linear _
    have h2 : IsZConstr (k := k) ((LinearMap.proj (R := k) (φ := fun _ : Fin (m + 2) => V) 0) ⁻¹'
        Nᶜ) := hNc.compl.preimage_linear _
    exact h1.inter (h2.inter (isZConstr_ciReducible h (m + 2)))
  have hcone : ∀ τ ∈ S, ∀ c : k, c ≠ 0 → c • τ ∈ S := by
    intro τ hτ c hc
    refine ⟨?_, fun hn => hτ.2.1 (by
      have := hNcone _ hn c⁻¹ (inv_ne_zero hc)
      simpa [smul_smul, inv_mul_cancel₀ hc] using this), (ciReducible_smul hc τ).2 hτ.2.2⟩
    have : (c • τ) 0 = c • τ 0 := rfl
    rw [this, locus_smul_of_ne_zero hc]; exact hτ.1
  obtain ⟨F, hF0, hF⟩ := hN
  refine avoided_of_fibres (consEquiv k V (m + 1)) S hSc hcone 1 1 (by norm_num) ?_ ?_
  · refine closureDim_add_one_le_of_zeroSet F hF0 ?_
    rintro σ ⟨u, hu⟩
    by_contra hne
    exact hu.2.1 (hF σ hne)
  · intro σ
    by_cases hσ : IsIrreducible (locus σ)
    · obtain ⟨G, hG0, hG⟩ := hfib σ hσ
      refine closureDim_add_one_le_of_zeroSet G hG0 ?_
      intro u hu
      by_contra hne
      exact hG u hne (by simpa using hu.2.2)
    · refine closureDim_add_one_le_of_zeroSet (1 : MvPolynomial _ k) one_ne_zero ?_
      intro u hu
      exact absurd (by simpa using hu.1) hσ

/-- Irreducibility of a subset is detected after applying a topological embedding. -/
theorem isIrreducible_image_iff_of_isEmbedding {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {e : α → β} (he : Topology.IsEmbedding e) (s : Set α) :
    IsIrreducible (e '' s) ↔ IsIrreducible s := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => h.image _ he.continuous.continuousOn⟩
  · simpa using h.nonempty
  · intro u v hu hv ⟨x, hxs, hxu⟩ ⟨y, hys, hyv⟩
    obtain ⟨u', hu', rfl⟩ := he.isInducing.isOpen_iff.1 hu
    obtain ⟨v', hv', rfl⟩ := he.isInducing.isOpen_iff.1 hv
    obtain ⟨_, ⟨z, hzs, rfl⟩, hzu, hzv⟩ := h.isPreirreducible u' v' hu' hv'
      ⟨e x, ⟨x, hxs, rfl⟩, hxu⟩ ⟨e y, ⟨y, hys, rfl⟩, hyv⟩
    exact ⟨z, hzs, hzu, hzv⟩

/-- The member `H = Z(σ)` of `|L₀^d|`, as a scheme. -/
abbrev memberScheme (σ : V) : Scheme.{u} :=
  zeroSubscheme (tensorPowModule X L₀ (d : ℤ)) (sec σ)

/-- The closed immersion `Z(σ) ↪ X`. -/
abbrev memberι (σ : V) : memberScheme (L₀ := L₀) σ ⟶ X :=
  (zeroSchemeOfSection X (tensorPowModule X L₀ (d : ℤ)) (sec σ)).subschemeι

/-- The restricted line bundle `L₀|_H`. -/
abbrev memberLine (σ : V) : (memberScheme (L₀ := L₀) σ).Modules :=
  (Scheme.Modules.pullback (memberι (L₀ := L₀) σ)).obj L₀

open KLOS.Ji.CIA in
/-- Restriction `Γ(X, L^d) → Γ(Z, (ι^*L)^d)` of sections along `ι : Z ⟶ X`, as a `k`-linear map. -/
def restrictLinGen (f : X ⟶ Spec (.of k)) (L : X.Modules) [IsInvertibleModule X L] (d : ℕ)
    {Z : Scheme.{u}} (ι : Z ⟶ X) :
    Stacks.Bertini.globalSections k f (tensorPowModule X L (d : ℤ)) →ₗ[k]
      Stacks.Bertini.globalSections k (ι ≫ f)
        (tensorPowModule Z ((Scheme.Modules.pullback ι).obj L) (d : ℤ)) where
  toFun t := (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso ι L d).hom.val.app
    (Opposite.op ⊤) (resSec ι _ t)
  map_add' s t := by
    exact (congrArg (ConcreteCategory.hom ((Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso ι L d).hom.val.app
        (Opposite.op ⊤))) (resSec_add' ι (tensorPowModule X L (d : ℤ)) s t)).trans
      (map_add (ConcreteCategory.hom ((Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso ι L d).hom.val.app (Opposite.op ⊤))) _ _)
  map_smul' c t := by
    have h := resSec_algebraMap_smul' f ι (tensorPowModule X L (d : ℤ)) c t
    have h2 := ((Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso ι L d).hom.val.app (Opposite.op ⊤)).hom.map_smul
      (algebraMapΓ (ι ≫ f) c) (resSec ι (tensorPowModule X L (d : ℤ)) t)
    refine Eq.trans (congrArg (ConcreteCategory.hom ((Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso ι L d).hom.val.app
        (Opposite.op ⊤))) h) ?_
    exact h2

/-- **Restriction data** (`ci_restriction_data'` of `CIRestrict.lean`, for `a = 1`): the restricted
system `V_H = ρ(V) ⊆ Γ(H, (L₀|_H)^d)` contains the Veronese system, and the zero locus of `ρ t`
in `H` maps onto `Z(σ) ∩ Z(t)`. -/
theorem restrict_data (h : Setup213 f L₀ n d V) (σ : V) :
    ∃ (VY : KLOS.Bertini.LinSys (memberι (L₀ := L₀) σ ≫ f)
        (tensorPowModule (memberScheme (L₀ := L₀) σ) (memberLine (L₀ := L₀) σ) (d : ℤ)))
      (ρ : V →ₗ[k] VY), Function.Surjective ρ ∧
      ContainsVeronese (memberι (L₀ := L₀) σ ≫ f) (memberLine (L₀ := L₀) σ) d VY ∧
      ∀ t : V, memberι (L₀ := L₀) σ ''
        KLOS.Bertini.zeroLocus (tensorPowModule (memberScheme (L₀ := L₀) σ) (memberLine (L₀ := L₀) σ) (d : ℤ))
          (sec (ρ t)) = locus σ ∩ locus t := by
  open KLOS.Ji.CIA in
  obtain ⟨N, s, hs, hci, hle⟩ := h.veronese
  set ι := memberι (L₀ := L₀) σ with hι
  haveI : IsClosedImmersion ι := inferInstance
  have hs' : Stacks.ProjectiveFromSections.GeneratesStalks (fun i => resSec ι L₀ (s i)) := by
    have := AlgebraicGeometry.generatesStalks_pullbackGlobalSections' ι L₀ s hs
    simpa only [resSec_eq_pullbackGlobalSections] using this
  have hci' : IsClosedImmersion (Stacks.ProjectiveFromSections.toProjectiveSpaceOver
      (fun i => resSec ι L₀ (s i)) hs' (ι ≫ f)) := by
    have hc := Stacks.ProjectiveFromSections.comp_toProjectiveSpaceOver (u := 𝟙 _) s hs f
      (g := ι) (f' := ι ≫ f) (by simp) (by simpa only [resSec_eq_pullbackGlobalSections] using hs')
    simp only [resSec_eq_pullbackGlobalSections] at hs' ⊢
    rw [AlgebraicGeometry.projectiveSpaceOverMap_id, Category.comp_id] at hc
    rw [hc]
    infer_instance
  let r := restrictLinGen f L₀ d ι
  let VY := V.map r
  have hmem : ∀ v : V, r v ∈ VY := fun v => ⟨v, v.2, rfl⟩
  refine ⟨VY, (r.comp V.subtype).codRestrict VY (fun v => hmem v), ?_, ⟨N, fun i => resSec ι L₀ (s i), hs', hci', ?_⟩, ?_⟩
  · rintro ⟨y, v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro t ⟨u, hu, ht⟩
    obtain ⟨u₀, hu₀, hu₀'⟩ := pullbackTensorPow_exists_monomial ι L₀ s d u hu
    subst ht
    refine ⟨u₀, hle (Submodule.subset_span ⟨u₀, hu₀, rfl⟩), ?_⟩
    exact hu₀'.symm
  · intro t
    haveI : IsInvertibleModule (memberScheme (L₀ := L₀) σ)
        (tensorPowModule (memberScheme (L₀ := L₀) σ) (memberLine (L₀ := L₀) σ) (d : ℤ)) :=
      inferInstance
    let e : (Scheme.Modules.pullback ι).obj (tensorPowModule X L₀ (d : ℤ)) ≅
        tensorPowModule (memberScheme (L₀ := L₀) σ) (memberLine (L₀ := L₀) σ) (d : ℤ) :=
      Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso ι L₀ d
    have key := range_zeroScheme_iso_resSec ι (tensorPowModule X L₀ (d : ℤ)) e (sec t)
    have hz : ∀ (M : X.Modules) [IsInvertibleModule X M] (a : Γ(M, ⊤)),
        KLOS.zeroSetOf M a = KLOS.Bertini.zeroLocus M a := fun M _ a =>
      KLOS.Link.Lift.compl_nonvanishingLocus_eq M a
    have hr : Set.range ι = locus σ := by
      have := KLOS.Ji.CIA.range_zeroScheme_subschemeι' (tensorPowModule X L₀ (d : ℤ)) (sec σ)
      rw [hz] at this
      exact this
    have hs : sec ((r.comp V.subtype).codRestrict VY (fun v => hmem v) t) =
        e.hom.app ⊤ (resSec ι _ (sec t)) := rfl
    rw [hs, ← hr]
    have hlt : locus t = KLOS.zeroSetOf (tensorPowModule X L₀ (d : ℤ)) (sec t) :=
      (hz _ _).symm
    rw [hlt, ← key]
    have e1 := Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme (memberScheme (L₀ := L₀) σ)
      (tensorPowModule (memberScheme (L₀ := L₀) σ) (memberLine (L₀ := L₀) σ) (d : ℤ))
      (e.hom.app ⊤ (resSec ι _ (sec t)))
    unfold KLOS.Bertini.zeroLocus
    rw [e1, ← Scheme.IdealSheafData.range_subschemeι]
    ext x
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨_, ⟨w, rfl⟩, rfl⟩

/-- `dim Z(σ) = n - 1` for `σ ≠ 0` (for `σ = 0`, `Z(σ) = X`). -/
theorem restrict_dim [IsAlgClosed k] (h : Setup213 f L₀ n d V) (hn : 3 ≤ n)
    (σ : V) (hσ0 : σ ≠ 0) (hσ : MemberNormal σ) :
    topologicalKrullDim (memberScheme (L₀ := L₀) σ) = ((n - 1 : ℕ) : WithBot ℕ∞) := by
  haveI := h.isProper
  haveI := h.npvar.irreducible
  haveI := h.npvar.isIntegral
  haveI := h.npvar.isLocallyNoetherian
  haveI := locallyOfFiniteType_of_isProjectiveHom h.npvar.proj
  have hamp : Scheme.Modules.IsAmple X (tensorPowModule X L₀ (d : ℤ)) :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).2
      (Stacks.AmplePowers.isAmple_tensorPowModule_of_isAmple L₀ d (by have := h.two_le_d; omega)
        ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L₀).1
          (isAmple_of_isVeryAmpleModule h.veryAmple)))
  have hs : sec σ ≠ 0 := fun h0 => hσ0 (Subtype.ext h0)
  have hr : Set.range (memberι (L₀ := L₀) σ) = locus σ := by
    have := KLOS.Ji.CIA.range_zeroScheme_subschemeι' (tensorPowModule X L₀ (d : ℤ)) (sec σ)
    have hz : KLOS.zeroSetOf (tensorPowModule X L₀ (d : ℤ)) (sec σ) =
        KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ)) (sec σ) :=
      KLOS.Link.Lift.compl_nonvanishingLocus_eq _ _
    rw [hz] at this
    exact this
  have hemb : Topology.IsEmbedding (memberι (L₀ := L₀) σ) :=
    (memberι (L₀ := L₀) σ).isClosedEmbedding.isEmbedding
  calc topologicalKrullDim (memberScheme (L₀ := L₀) σ)
      = topologicalKrullDim (Set.range (memberι (L₀ := L₀) σ)) :=
        IsHomeomorph.topologicalKrullDim_eq _ (hemb.toHomeomorph).isHomeomorph
    _ = topologicalKrullDim (locus σ) := by rw [hr]
    _ = _ := Comp.dim_zeroLocus (f := f) hamp hs h.two_le h.dim_eq

/-- A very ample line bundle on an `n`-dimensional projective variety has at least `n + 1`
independent global sections (`X ↪ ℙᴺ` forces `N ≥ n`, and the sections `sᵢ` are independent
because `X` is nondegenerate in a minimal embedding). -/
theorem finrank_sections_ge (h : Setup213 f L₀ n d V) :
    n + 1 ≤ Module.finrank k (⊤ : KLOS.Bertini.LinSys f L₀) := by
  haveI := h.isProper
  exact finrank_top_linSys_ge L₀ h.veryAmple h.dim_eq

/-- **Negative twists of an ample line bundle have no sections** (`X` integral, proper over a
field, of dimension `≥ 1`): `Γ(X, L^{j}) = 0` for `j ≤ -1`.  (Stacks 0FD7 gives this for `j ≪ 0`;
for a nonzero `u ∈ Γ(L^j)` the power `u^N ∈ Γ(L^{jN})` is nonzero as `X` is integral.) -/
theorem sections_negTwist_eq_zero {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    [IsProper f] [IsIntegral X] (hdim : 1 ≤ topologicalKrullDim X)
    (L : X.Modules) [IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L) (j : ℤ)
    (hj : j ≤ -1) (u : Γ(tensorPowModule X L j, ⊤)) : u = 0 :=
  KLOS.Ji.NegTwist.sections_negTwist_eq_zero f hdim L hL j hj u

/-- **A section of `L` vanishing on the zero scheme of a nonzero `σ ∈ Γ(L^d)` is `σ · u`** with
`u ∈ Γ(L^{1-d})`.  Packaged: if `Γ(L^{1-d}) = 0` then `s = 0`. -/
theorem eq_zero_of_resSec_zeroSubscheme_eq_zero {X : Scheme.{u}} [IsIntegral X]
    (L : X.Modules) [IsInvertibleModule X L] (d : ℕ) (hd : 1 ≤ d)
    (hneg : ∀ u : Γ(tensorPowModule X L (1 - (d : ℤ)), ⊤), u = 0)
    (σ : Γ(tensorPowModule X L (d : ℤ), ⊤)) (hσ : σ ≠ 0) (s : Γ(L, ⊤))
    (hs : resSec (zeroSchemeOfSection X (tensorPowModule X L (d : ℤ)) σ).subschemeι L s = 0) :
    s = 0 := by
  obtain ⟨u, hu⟩ := exists_mulSec_eq_of_resSec_zeroSubscheme_eq_zero L d hd σ hσ s hs
  rw [hneg u, mulSec_eq_app, map_zero] at hu
  have h0 : (tensorPowModuleOneIso X L).inv.app ⊤ s = 0 := hu.symm
  have := congrArg ((tensorPowModuleOneIso X L).hom.app ⊤) h0
  rw [← ConcreteCategory.comp_apply] at this
  simpa using this

/-- **Restriction of sections of `L₀` to a normal member is injective** (`d ≥ 2`, `H = Z(σ)`
integral): a section `s` of `L₀` with `s|_H = 0` is `σ · u` with `u ∈ Γ(X, L₀^{1-d}) = 0`
(`Γ(L₀^{-m}) = 0` for `m ≥ 1`, `X` integral proper of dimension `≥ 1`, `L₀` ample). -/
theorem resSec_memberι_eq_zero [IsAlgClosed k] (h : Setup213 f L₀ n d V) (hn : 3 ≤ n)
    (σ : V) (hσ : MemberNormal σ) (s : Stacks.Bertini.globalSections k f L₀)
    (hs : resSec (memberι (L₀ := L₀) σ) L₀ (show Γ(L₀, ⊤) from s) = 0) : s = 0 := by
  haveI := h.isProper
  haveI : IsIntegral X := h.npvar.isIntegral
  have hamp : Stacks.Ample.IsAmple X L₀ :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L₀).1
      (isAmple_of_isVeryAmpleModule h.veryAmple)
  have hd := h.two_le_d
  have hdim : 1 ≤ topologicalKrullDim X := by
    rw [h.dim_eq]; exact_mod_cast (by omega : 1 ≤ n)
  have hneg : ∀ u : Γ(tensorPowModule X L₀ (1 - (d : ℤ)), ⊤), u = 0 := fun u =>
    sections_negTwist_eq_zero (f := f) hdim L₀ hamp _ (by omega) u
  have hσ0 : sec σ ≠ 0 := fun h0 => hσ.1 (Subtype.ext h0)
  have key : (show Γ(L₀, ⊤) from s) = 0 :=
    eq_zero_of_resSec_zeroSubscheme_eq_zero L₀ d (by omega) hneg (sec σ) hσ0 _ hs
  exact key

/-- For `d ≥ 2` and `H = Z(σ)` integral, restriction `Γ(X, L₀) → Γ(H, L₀|_H)` is injective
(a section `s` vanishing on `H` is `σ·u` with `u ∈ Γ(L₀^{1-d}) = 0`), so `h⁰(L₀) ≤ h⁰(L₀|_H)`. -/
theorem finrank_sections_le_restrict [IsAlgClosed k] (h : Setup213 f L₀ n d V) (hn : 3 ≤ n)
    (σ : V) (hσ : MemberNormal σ)
    (hfin : Module.Finite k (⊤ : KLOS.Bertini.LinSys (memberι (L₀ := L₀) σ ≫ f) (memberLine (L₀ := L₀) σ))) :
    Module.finrank k (⊤ : KLOS.Bertini.LinSys f L₀) ≤
      Module.finrank k (⊤ : KLOS.Bertini.LinSys (memberι (L₀ := L₀) σ ≫ f) (memberLine (L₀ := L₀) σ)) := by
  let r : Stacks.Bertini.globalSections k f L₀ →ₗ[k]
      Stacks.Bertini.globalSections k (memberι (L₀ := L₀) σ ≫ f) (memberLine (L₀ := L₀) σ) :=
    { toFun := fun s => resSec (memberι (L₀ := L₀) σ) L₀ (show Γ(L₀, ⊤) from s)
      map_add' := fun s t => KLOS.Ji.CIA.resSec_add' _ L₀ _ _
      map_smul' := fun c s => KLOS.Ji.CIA.resSec_algebraMap_smul' f _ L₀ c _ }
  let r' : (⊤ : KLOS.Bertini.LinSys f L₀) →ₗ[k] (⊤ : KLOS.Bertini.LinSys (memberι (L₀ := L₀) σ ≫ f)
      (memberLine (L₀ := L₀) σ)) :=
    (r.comp (⊤ : KLOS.Bertini.LinSys f L₀).subtype).codRestrict _ (fun _ => Submodule.mem_top)
  refine LinearMap.finrank_le_finrank_of_injective (f := r') ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro s hs0
  have hs : resSec (memberι (L₀ := L₀) σ) L₀ (show Γ(L₀, ⊤) from s.1) = 0 := by
    have := congrArg Subtype.val hs0
    exact this
  exact Subtype.ext (resSec_memberι_eq_zero h hn σ hσ _ hs)

/-- `H = Z(σ)` is an `NPVar` for normal `σ` and `n ≥ 3` (connectedness of ample divisors,
`hartshorne_ample_section`; normal + connected ⇒ integral; `k` algebraically closed). -/
theorem restrict_npvar [IsAlgClosed k] (h : Setup213 f L₀ n d V) (hn : 3 ≤ n)
    (σ : V) (hσ0 : σ ≠ 0) (hσ : MemberNormal σ) :
    NPVar (memberScheme (L₀ := L₀) σ) k (memberι (L₀ := L₀) σ ≫ f) := by
  haveI := h.isProper
  haveI := h.npvar.charZero
  haveI := h.npvar.irreducible
  haveI : IsIntegral X := h.npvar.isIntegral
  have hamp : Scheme.Modules.IsAmple X (tensorPowModule X L₀ (d : ℤ)) :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).2
      (Stacks.AmplePowers.isAmple_tensorPowModule_of_isAmple L₀ d (by have := h.two_le_d; omega)
        ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L₀).1
          (isAmple_of_isVeryAmpleModule h.veryAmple)))
  set ι := memberι (L₀ := L₀) σ with hι
  haveI : IsClosedImmersion ι := inferInstance
  have hdimH := restrict_dim h (by omega) σ hσ0 hσ
  have hrange : Set.range ι.base = KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ)) (sec σ) :=
    Scheme.IdealSheafData.range_subschemeι _
  have hZ : topologicalKrullDim (KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ)) (sec σ)) =
      ((n - 1 : ℕ) : WithBot ℕ∞) := by
    rw [← hrange, ← Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion ι]
    exact hdimH
  have hconn := Hart.connected_of_hartshorne f hamp (sec σ) (m := n) (by omega) h.dim_eq hZ
    ∅ isClosed_empty (Set.empty_subset _) (
      KLOS.Bertini.topologicalKrullDim_empty_lt _ _)
  rw [Set.diff_empty, ← hrange] at hconn
  have hcs : ConnectedSpace (memberScheme (L₀ := L₀) σ) := by
    have h1 : _root_.IsPreconnected (Set.univ : Set (memberScheme (L₀ := L₀) σ)) := by
      rw [← ι.isClosedEmbedding.isInducing.isPreconnected_image, Set.image_univ]
      exact hconn.isPreconnected
    haveI : Nonempty (memberScheme (L₀ := L₀) σ) := by
      obtain ⟨y, x, _⟩ := hconn.nonempty
      exact ⟨x⟩
    haveI : PreconnectedSpace (memberScheme (L₀ := L₀) σ) := ⟨h1⟩
    exact { toPreconnectedSpace := inferInstance, toNonempty := inferInstance }
  have hproj : KLOS.LeanEvalDefs.IsProjectiveHom (ι ≫ f) := by
    obtain ⟨m, i, hi, hf⟩ := h.npvar.proj
    exact ⟨m, ι ≫ i, inferInstance, by rw [Category.assoc, ← hf]⟩
  have hnorm : IsNormal (memberScheme (L₀ := L₀) σ) := hσ.2
  haveI : IsLocallyNoetherian (memberScheme (L₀ := L₀) σ) :=
    isLocallyNoetherian_of_isProjectiveHom' hproj
  haveI : IsIntegral (memberScheme (L₀ := L₀) σ) :=
    Stacks.Chow.isIntegral_of_connectedSpace_of_isNormal
  haveI : IrreducibleSpace (memberScheme (L₀ := L₀) σ) := inferInstance
  refine ⟨h.npvar.charZero, inferInstance, isNormalScheme_of_isNormal _, hproj, ?_⟩
  letI := functionFieldAlgebra (memberι (L₀ := L₀) σ ≫ f)
  intro a ha
  have hint : _root_.IsIntegral k a := ha.isIntegral
  exact (minpoly.degree_eq_one_iff).1
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint))

/-- The exceptional case `(ℙ², 𝒪(1))` does not occur for `Z(σ)`: `h⁰(L₀|_H) ≥ h⁰(L₀) ≥ n + 1 ≥ 4`. -/
theorem restrict_exc [IsAlgClosed k] (h : Setup213 f L₀ n d V) (hn : 3 ≤ n)
    (σ : V) (hσ : MemberNormal σ) :
    3 ≤ d ∨ ¬ (n - 1 = 2 ∧
      Module.finrank k (⊤ : KLOS.Bertini.LinSys (memberι (L₀ := L₀) σ ≫ f) (memberLine (L₀ := L₀) σ)) = 3) := by
  right
  rintro ⟨-, h3⟩
  haveI : Module.Finite k (⊤ : KLOS.Bertini.LinSys (memberι (L₀ := L₀) σ ≫ f) (memberLine (L₀ := L₀) σ)) :=
    Module.finite_of_finrank_pos (by omega)
  have h1 := finrank_sections_ge h
  have h2 := finrank_sections_le_restrict h hn σ hσ inferInstance
  omega

/-- **Restriction of the setup to a normal member** (Ji, proof of Cor 2.15).  For `σ ∈ V` with
`H = Z(σ)` normal and `n ≥ 3`, the member `H` (with the line bundle `L₀|_H`, structure map
`H → X → Spec k`) together with the restricted system `V_H = ρ(V) ⊆ Γ(H, (L₀|_H)^d)` satisfies
`Setup213` in dimension `n - 1`, `ρ : V → V_H` is surjective (we *define* `V_H` as the image), and
the complete intersection of `σ` with `τ'₀,…,τ'ₘ` is reducible iff the complete intersection of the
restrictions `ρ τ'ᵢ` on `H` is.

Math: (i) `H` is a normal projective scheme, connected (an ample divisor on a projective variety of
dimension `≥ 2` is connected: Hartshorne III.7.9 / `hartshorne_ample_section`), hence integral;
k is algebraically closed in its function field since `H_{k̄}` is again connected and normal
(`GeomIrrNPVar`); `dim H = n - 1`.  (ii) `L₀|_H` is very ample and `V_H ⊇ Veronese` by
`KLOS.Ji.CIA.ci_restriction_data'` (`CIRestrict.lean`).  (iii) `Setup213.exc` for `H` (only relevant
for `n - 1 = 2`): `d ≥ 3` or, if `d = 2`, `(H, L₀|_H) ≠ (ℙ², 𝒪(1))` as `deg H = d · deg X ≥ 2`.
(iv) the supports of `Z_H(ρ τ')` map homeomorphically (closed immersion) onto
`Z(σ) ∩ Z(τ')`, and irreducibility is invariant under homeomorphisms onto closed subsets. -/
theorem exists_restricted_setup [IsAlgClosed k] (h : Setup213 f L₀ n d V) (hn : 3 ≤ n)
    (σ : V) (hσ0 : σ ≠ 0) (hσ : MemberNormal σ) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)) (L : Y.Modules) (_ : IsInvertibleModule Y L)
      (VY : KLOS.Bertini.LinSys g (tensorPowModule Y L (d : ℤ))) (_ : Setup213 g L (n - 1) d VY)
      (ρ : V →ₗ[k] VY), Function.Surjective ρ ∧
      ∀ (m : ℕ) (τ' : Fin (m + 1) → V),
        CIReducible (Fin.cons σ τ' : Fin (m + 2) → V) ↔ CIReducible (fun i => ρ (τ' i)) := by
  obtain ⟨VY, ρ, hρ, hver, hloc⟩ := restrict_data h σ
  refine ⟨memberScheme (L₀ := L₀) σ, memberι (L₀ := L₀) σ ≫ f, memberLine (L₀ := L₀) σ, inferInstance,
    VY, ⟨restrict_npvar h hn σ hσ0 hσ, ?_, ?_, ?_, hver, h.two_le_d, restrict_exc h hn σ hσ⟩, ρ, hρ, ?_⟩
  · exact (restrict_npvar h hn σ hσ0 hσ).isProper
  · have := h.two_le; omega
  · exact restrict_dim h hn σ hσ0 hσ
  · intro m τ'
    have hinj : Function.Injective (memberι (L₀ := L₀) σ) :=
      (memberι (L₀ := L₀) σ).isClosedEmbedding.injective
    have hemb := (memberι (L₀ := L₀) σ).isClosedEmbedding.isEmbedding
    have himg : memberι (L₀ := L₀) σ '' (⋂ i : Fin (m + 1), KLOS.Bertini.zeroLocus
          (tensorPowModule (memberScheme (L₀ := L₀) σ) (memberLine (L₀ := L₀) σ) (d : ℤ))
          (sec (ρ (τ' i)))) =
        ⋂ i : Fin (Nat.succ m + 1), KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ))
          (sec ((Fin.cons σ τ' : Fin (m + 2) → V) i)) := by
      rw [hinj.injOn.image_iInter_eq]
      ext x
      simp only [Set.mem_iInter, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      simp only [hloc, Set.mem_inter_iff]
      simp only [locus]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩
        exact ⟨a, b, fun i => (c i).2⟩
      · rintro ⟨a, b, c⟩
        exact ⟨⟨a, b⟩, fun i => ⟨a, c i⟩⟩
    unfold CIReducible
    rw [← himg]
    exact not_congr (isIrreducible_image_iff_of_isEmbedding hemb _)

/-- Prepending the zero section does not change the complete intersection (`Z(0) = X`). -/
theorem ciReducible_cons_zero {m : ℕ} (τ' : Fin (m + 1) → V) :
    CIReducible (Fin.cons (0 : V) τ' : Fin (m + 2) → V) ↔ CIReducible τ' := by
  unfold CIReducible
  have : (⋂ i : Fin (m + 2), KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ))
      (sec ((Fin.cons (0 : V) τ' : Fin (m + 2) → V) i))) =
      ⋂ i : Fin (m + 1), KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ)) (sec (τ' i)) := by
    ext x
    simp only [Set.mem_iInter, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    exact ⟨fun h => h.2, fun h => ⟨mem_locus_zero x, h⟩⟩
  rw [this]

/-- **Fibre claim, normal first member**, modulo the induction hypothesis `ih` for the member
`H = Z(σ)` (Setup213 of dimension `n - 1`, tuples of length `m + 1`). -/
theorem fibre_thin_normal_aux [IsAlgClosed k] (h : Setup213 f L₀ n d V) {m : ℕ} (hm : m + 2 ≤ n - 1)
    (σ : V) (hσ0 : σ ≠ 0) (hσ : MemberNormal σ)
    (ih : ∀ {Y : Scheme.{u}} {g : Y ⟶ Spec (.of k)} {L : Y.Modules} [IsInvertibleModule Y L]
      {VY : KLOS.Bertini.LinSys g (tensorPowModule Y L (d : ℤ))} [FiniteDimensional k VY],
      Setup213 g L (n - 1) d VY →
        AvoidedByGeneralLine (k := k) {τ : Fin (m + 1) → VY | CIReducible τ}) :
    AvoidedByGeneralLine (k := k)
      {τ' : Fin (m + 1) → V | CIReducible (Fin.cons σ τ' : Fin (m + 2) → V)} := by
  obtain ⟨Y, g, L, _, VY, hY, ρ, hρ, hiff⟩ := exists_restricted_setup h (by omega) σ hσ0 hσ
  haveI : FiniteDimensional k VY := Module.Finite.of_surjective ρ hρ
  haveI : Infinite k := by haveI := h.npvar.charZero; exact CharZero.infinite k
  have hA := ih hY
  let π : (Fin (m + 1) → V) →ₗ[k] (Fin (m + 1) → VY) := LinearMap.pi fun i => ρ ∘ₗ LinearMap.proj i
  have hπ : Function.Surjective π := by
    intro t
    choose v hv using fun i => hρ (t i)
    exact ⟨v, funext fun i => hv i⟩
  exact IsGeneral.mono (Glue.lineAvoid_comap (k := k) π hπ hA)
    fun st hst a b hab hmem => hst a b hab ((hiff m _).1 hmem)

/-- **Cor 2.15, tuple form** (`1 ≤ r ≤ n - 1`), `k` algebraically closed: by strong induction on `n`; the induction passes from
`X` to the normal member `H = Z(σ)` with the restricted system (`exists_restricted_setup`). -/
theorem avoided_ci_tuple (n : ℕ) :
    ∀ {X : Scheme.{u}} {k : Type u} [Field k] [IsAlgClosed k] {f : X ⟶ Spec (.of k)} {L₀ : X.Modules}
      [IsInvertibleModule X L₀] {d : ℕ} {V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))}
      [FiniteDimensional k V], Setup213 f L₀ n d V → ∀ {r : ℕ}, 1 ≤ r → r ≤ n - 1 →
      AvoidedByGeneralLine (k := k) {τ : Fin r → V | CIReducible τ} := by
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro X k _ _ f L₀ _ d V _ h r
  induction r using Nat.strong_induction_on with
  | _ r ihr =>
  intro hr hrn
  haveI : Infinite k := by haveI := h.npvar.charZero; exact CharZero.infinite k
  have hP1 : AvoidedByGeneralLine (k := k)
      {τ : Fin r → V | ¬ IsIrreducible (locus (τ ⟨0, hr⟩))} := by
    have hred : AvoidedByGeneralLine (k := k)
        {w : V | ¬ IsIrreducible (locus w)} := avoided_reducible h
    have hsurj : Function.Surjective
        (LinearMap.proj (R := k) (φ := fun _ : Fin r => V) ⟨0, hr⟩) :=
      fun w => ⟨fun _ => w, rfl⟩
    exact Glue.lineAvoid_comap (k := k) _ hsurj hred
  obtain ⟨m, rfl⟩ | rfl : (∃ m, r = m + 2) ∨ r = 1 :=
    if h2 : 2 ≤ r then Or.inl ⟨r - 2, by omega⟩ else Or.inr (by omega)
  swap
  · refine hP1.mono fun τ hτ hirr => hτ ?_
    convert hirr using 1
    ext x
    simp [locus]
  obtain ⟨F, hF0, hF⟩ := isGeneral_memberNormal h
  have hNc : IsZConstr (k := k) (homCone F) := IsZConstr.homCone F
  have hNcone : ∀ σ ∈ homCone F, ∀ c : k, c ≠ 0 → c • σ ∈ homCone F :=
    fun σ hσ c hc => homCone_smul hσ hc
  have hNmem : ∀ σ ∈ homCone F, MemberNormal σ := by
    intro σ hσ
    obtain ⟨c, hc, hc'⟩ := exists_smul_eval_ne_zero hσ
    exact (memberNormal_smul hc σ).1 (hF _ hc')
  have hP2 := count_nonnormal h hrn (homCone F) hNc hNcone (by
      obtain ⟨i₀, hi₀⟩ := exists_component_ne_zero hF0
      exact ⟨MvPolynomial.homogeneousComponent i₀ F, hi₀, fun σ hσ => ⟨i₀, hσ⟩⟩)
    (fun σ hσ => fibre_generic_irreducible h hrn σ hσ)
  have hP3 := count_normal h hrn (homCone F) hNc hNcone (fun σ hσN => by
    have hσ := hNmem σ hσN
    by_cases hσ0 : σ = 0
    · -- `Z(0) = X`: the fibre is Cor 2.15 for `m + 1` members (inner induction on `r`)
      subst hσ0
      refine (ihr (m + 1) (by omega) (by omega) (by omega)).mono fun τ' hτ' => ?_
      simpa [ciReducible_cons_zero] using hτ'
    · exact fibre_thin_normal_aux h hrn σ hσ0 hσ
        (fun {Y g L _ VY _} hY => ihn (n - 1) (by have := h.two_le; omega) hY (by omega) (by
          have := hY.two_le; omega)))
  refine (hP1.union (hP2.union hP3)).mono fun τ hτ => ?_
  by_cases h0 : IsIrreducible (locus (τ 0))
  · by_cases hn : τ 0 ∈ homCone F
    · exact Or.inr (Or.inr ⟨hn, hτ⟩)
    · exact Or.inr (Or.inl ⟨h0, hn, hτ⟩)
  · exact Or.inl h0

/-- **Fibre claim, normal first member** (Ji, proof of Cor 2.15, "`H₁` normal ⟹ codimension `≥ 2`
by hypothesis").  For `σ ∈ W` with `H = Z(σ)` normal, the `(m+1)`-tuples `τ'` of further members
such that `H ∩ Z(τ')` is reducible are avoided by a general line of `W^{m+1}`.  Proof: induction
hypothesis (`avoided_ci_tuple` in dimension `n - 1`) applied to `H` with the restricted system
(`exists_restricted_setup`), pulled back along the surjection `V → V_H`. -/
theorem fibre_thin_normal [IsAlgClosed k] (h : Setup213 f L₀ n d V) {m : ℕ} (hm : m + 2 ≤ n - 1)
    (σ : V) (hσ0 : σ ≠ 0) (hσ : MemberNormal σ) :
    AvoidedByGeneralLine (k := k)
      {τ' : Fin (m + 1) → V | CIReducible (Fin.cons σ τ' : Fin (m + 2) → V)} :=
  fibre_thin_normal_aux h hm σ hσ0 hσ fun {Y g L _ VY _} hY =>
    avoided_ci_tuple (n - 1) hY (by omega) (by have := hY.two_le; omega)

/-- **Ji Cor 2.15** (`2 ≤ r ≤ n - 1`): the reducible complete intersections of `r` members lie in a
closed subset of codimension `≥ 2` of `Wʳ`, in the form: for a general pair `(s, t)` of `r`-tuples
all members `a s + b t` of the line have irreducible complete intersection.  Proof (Ji): split by
the first member `H₁ = Z(τ 0)`: reducible `H₁` (codim `≥ 2` by `avoided_reducible`); irreducible
non-normal `H₁` (a hypersurface in `W`, with proper fibres); normal `H₁` (fibres of codim `≥ 2` by
induction); the last two by dimension counts. -/
theorem avoided_ci_reducible [IsAlgClosed k] (h : Setup213 f L₀ n d V) {r : ℕ} (hr : 1 < r) (hrn : r ≤ n - 1) :
    IsGeneral (k := k)
      (V := (Fin r → V) × (Fin r → V))
      (fun st => ∀ a b : k, (a, b) ≠ (0, 0) →
        IsIrreducible (⋂ i, KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ))
          (sec (a • st.1 i + b • st.2 i)))) := by
  have key : AvoidedByGeneralLine (k := k) {τ : Fin r → V | CIReducible τ} :=
    avoided_ci_tuple n h (by omega) hrn
  refine IsGeneral.mono key fun st hst a b hab => ?_
  by_contra hc
  exact hst a b hab hc

end Geometry

end KLOS.Ji

end
