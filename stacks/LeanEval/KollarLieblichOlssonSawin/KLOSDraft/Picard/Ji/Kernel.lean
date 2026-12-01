module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Linear
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PnIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelB2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelB3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelCart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Kernel.B1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelC2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamily
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelBertini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelZero

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Ji, step S3: assembly for finitely generated `k` (stub; see `blueprint/B-ji.md`)

`lefschetz_cl_hypersurface_dense_fg` is `Ji.lefschetz_cl_hypersurface_dense` for `k` essentially of
finite type over `ℚ`.  It is reduced (`isDenseSet_of_forall_subspace`, proved in `Ji/Linear.lean`)
to the existence of a family `G` of subspaces `V₀ ⊆ V` with dense union and good dense sets
inside each `V₀` (`exists_good_subspaces`).

**Intended proof of `exists_good_subspaces`** (Ji §3).  `G` = the `n`-dimensional subspaces
`V₀ = ⟨σ₁,…,σₙ⟩ ⊆ Γ(L)` (`n = dim X ≥ 3`) such that
 1. the base locus `B = Z(σ₁,…,σₙ)` is finite and inside the regular locus, and the rational map
    `φ₀ : X ⇢ ℙⁿ⁻¹` is dominant (dimension count for sections of the very ample `L₀^d`);
 2. `V₀` meets the Bertini-generic set of `V` in a generic subset (`Ji/Bertini.lean`: every
    preimage `q⁻¹(Δ)` of a prime divisor of `ℙⁿ⁻¹` is irreducible).
`⋃ G` is dense in `V` (a nonzero polynomial on `V` does not vanish identically on some such `V₀`).
For `V₀ ∈ G` let `q : X' → ℙⁿ⁻¹` be the normalised graph closure (`Ji/Graph.lean`,
`exists_graphClosure`), `T → U ⊊ ℙⁿ⁻¹` its smooth locus.  `neron_specialization_Pn`
(`Ji/NeronLines.lean`) gives a set `D₀` of rational points `b ∈ U(k)` dense in every nonempty open
of `U` with `ker(Pic T → Pic T_b)` torsion; the corresponding linear forms `D ⊆ V₀ᵛ` are dense
(`IsDenseSet` for the cone over `D₀`).  `isDenseSet_iUnion_ker` (L1) shows `⋃_{b∈D} ker b ⊆ V₀`
is dense.  For `s ∈ ker b` with `Z(s)` Bertini-good, `Z(s) ⊇ C_b` and `Cl X → Cl Z(s) → Pic C_b`
factors through `Cl T`, so `kernel_generic_fibre` + `cl_graph_kernel` + torsion of the kernel of
`Pic T → Pic T_b` give `LefschetzGood Z(s)`; finally `IsGenericSet.isDenseSet_inter`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k]

section GoodSubspaces

open CategoryTheory.Limits KLOS.Neron

variable [IsIntegral X] [IsLocallyNoetherian X] {f : X ⟶ Spec (.of k)}
  (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀] {d : ℕ}
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPowModule X L₀ (d : ℤ))]

/-- **Bertini-good sections** (the hypotheses of `lefschetzGood_of_goodFibre` that depend only on
the section `s`): `Z(s)` is an integral normal projective hypersurface of dimension `dim X - 1 ≥ 1`
along whose codimension-one points finitely supported divisors of `X` are Cartier, and there is a
finitely supported divisor `H` of the class of `L = L₀^d` missing the generic point of `Z(s)`. -/
def BertiniGood (f : X ⟶ Spec (.of k)) (s : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)) : Prop :=
  let Z := (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ)) s)
  ∃ (_ : IsIntegral Z.subscheme) (_ : IsLocallyNoetherian Z.subscheme),
    IsNormalScheme Z.subscheme ∧ topologicalKrullDim X = topologicalKrullDim Z.subscheme + 1 ∧
    1 ≤ topologicalKrullDim Z.subscheme ∧ IsProper (Z.subschemeι ≫ f) ∧
    (∀ D : Div X, D.IsFin → Z.subschemeι (genericPoint Z.subscheme) ∉ D.supp →
      ∀ w : CodimOne Z.subscheme, IsCartierAt D (Z.subschemeι w.1)) ∧
    ∃ H : Div X, HasDivClass (tensorPowModule X L₀ (d : ℤ)) H ∧ H.IsFin ∧
      Z.subschemeι (genericPoint Z.subscheme) ∉ H.supp

/-- `L₀` very ample and `d ≥ 1` give `L₀^d` ample. -/
theorem isAmple_tpow_of_veryAmple (hL₀ : IsVeryAmpleModule f L₀) (hd : 1 ≤ d) :
    Scheme.Modules.IsAmple X (tensorPowModule X L₀ (d : ℤ)) :=
  isAmple_tpow_of_veryAmple' L₀ hL₀ hd

variable (V : Submodule k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))))

/-- `BertiniGood` without the Cartier condition (which is `hCart_generic`, `KernelCart.lean`). -/
def BertiniGoodNC (f : X ⟶ Spec (.of k)) (s : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)) : Prop :=
  let Z := (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ)) s)
  ∃ (_ : IsIntegral Z.subscheme) (_ : IsLocallyNoetherian Z.subscheme),
    IsNormalScheme Z.subscheme ∧ topologicalKrullDim X = topologicalKrullDim Z.subscheme + 1 ∧
    1 ≤ topologicalKrullDim Z.subscheme ∧ IsProper (Z.subschemeι ≫ f) ∧
    ∃ H : Div X, HasDivClass (tensorPowModule X L₀ (d : ℤ)) H ∧ H.IsFin ∧
      Z.subschemeι (genericPoint Z.subscheme) ∉ H.supp

/-- **(c4a) Bertini part, without Cartier** (book 10.1; `Bertini/*`): the sections with `Z(s)`
integral, normal, of dimension `dim X - 1 ≥ 1`, projective, with a finite divisor of the class of
`L` missing the generic point, form a generic set of `V`. -/
theorem exists_bertiniGoodNC_generic [Infinite k] [CharZero k] [IsProper f] (hX : NPVar X k f)
    (hdim : 3 ≤ topologicalKrullDim X) (hL₀ : IsVeryAmpleModule f L₀) (hd : 2 ≤ d) (hV : ContainsVeronese f L₀ d V) :
    ∃ B : Set V, IsGenericSet (k := k) B ∧
      ∀ s ∈ B, BertiniGoodNC L₀ f ((s : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)) :=
  bertiniNC_generic_aux L₀ V hX hdim hL₀ hd hV

/-- **(c4) Bertini part.**  The set of Bertini-good sections contains a generic set of `V`. -/
theorem exists_bertiniGood_generic [Infinite k] [CharZero k] [IsProper f] (hX : NPVar X k f)
    (hdim : 3 ≤ topologicalKrullDim X) (hL₀ : IsVeryAmpleModule f L₀) (hd : 2 ≤ d) (hV : ContainsVeronese f L₀ d V) :
    ∃ B : Set V, IsGenericSet (k := k) B ∧
      ∀ s ∈ B, BertiniGood L₀ f ((s : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)) := by
  obtain ⟨B₀, hB₀, hNC⟩ := exists_bertiniGoodNC_generic L₀ V hX hdim hL₀ hd hV
  obtain ⟨B, hB, hBB₀, hC⟩ := hCart_generic L₀ V hX hdim hL₀ hd hV B₀ hB₀
    (fun s hs => (hNC s hs).1)
  refine ⟨B, hB, fun s hs => ?_⟩
  obtain ⟨i1, i2, h1, h2, h3, h4, H⟩ := hNC s (hBB₀ hs)
  obtain ⟨_, hcart⟩ := hC s hs
  exact ⟨i1, i2, h1, h2, h3, h4, hcart, H⟩

/-- A subspace `V₀ = ⟨σ₀,…,σ_m⟩ ⊆ V` is **admissible** for the generic set `B` if its sections cut out
a normalised graph closure `q : X' → ℙᵐ` with finite regular base locus and irreducible preimages of
prime divisors, with a smooth family of curves `T → U ⊊ ℙᵐ` inside, `Pic U` torsion, and
`B ∩ V₀` generic in `V₀`. -/
def Admissible (B : Set V) (V₀ : Submodule k V) : Prop :=
  ∃ (m : ℕ) (σ : Fin (m + 1) → V) (X' : Scheme.{u}) (p : X' ⟶ X)
    (q : X' ⟶ projectiveSpaceOver m (Spec (.of k))) (_ : IsIntegral X') (_ : IsLocallyNoetherian X')
    (U T : Scheme.{u}) (j : U ⟶ Pn k m) (π : T ⟶ U) (ιT : T ⟶ X'),
    1 ≤ m ∧ LinearIndependent k σ ∧ Submodule.span k (Set.range σ) = V₀ ∧
    IsGraphClosure (fun i => (σ i).1) f X' p q ∧ IsCodimTwo (baseLocus (fun i => (σ i).1)) ∧
    (∀ x ∈ baseLocus (fun i => (σ i).1), IsRegularLocalRing (X.presheaf.stalk x)) ∧
    SettingPn k m U T j π ∧ IsOpenImmersion ιT ∧ ιT ≫ q = π ≫ j ≫ (pnIso k m).hom ∧
    (∀ x : U.picardGroup, IsOfFinAddOrder x) ∧
    (∀ y : projectiveSpaceOver m (Spec (.of k)), coheight y = 1 → IsIrreducible (q ⁻¹' closure {y})) ∧
    IsGenericSet (k := k) {s : V₀ | (s : V) ∈ B}

/-- **(c1) Existence of admissible subspaces** (dimension count, Ji Lemma 3.2): admissible
subspaces have dense union in `V`. -/
theorem exists_admissible_family [Infinite k] [CharZero k] [IsProper f] (hX : NPVar X k f)
    (hdim : 3 ≤ topologicalKrullDim X) (hL₀ : IsVeryAmpleModule f L₀) (hd : 2 ≤ d) (hV : ContainsVeronese f L₀ d V)
    (B : Set V) (hB : IsGenericSet (k := k) B) :
    ∃ G : Set (Submodule k V), (∀ V₀ ∈ G, Admissible L₀ V B V₀) ∧
      IsDenseSet (k := k) (⋃ V₀ ∈ G, (V₀ : Set V)) := by
  obtain ⟨m, hm2, hdim'⟩ := exists_dim_succ hX hdim
  haveI : FiniteDimensional k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))) :=
    KLOS.Lefschetz.finiteDimensional_globalSections' _
  haveI : FiniteDimensional k V := inferInstance
  obtain ⟨S, hS, hSg⟩ := exists_generic_good_tuples (L₀ := L₀) (d := d) hX hm2 hdim' hL₀ hd V hV
  obtain ⟨S', hS', hS'g⟩ := exists_generic_span_inter (m := m) B hB
  have hSS := KLOS.Lefschetz.IsGenericSet.inter hS hS'
  refine ⟨(fun τ => Submodule.span k (Set.range τ)) '' (S ∩ S'), ?_, ?_⟩
  · rintro V₀ ⟨τ, ⟨hτS, hτS'⟩, rfl⟩
    obtain ⟨hli, hfin, hreg, hdom, hcl⟩ := hSg τ hτS
    haveI : IsDominant (graphMap (L := tensorPowModule X L₀ (d : ℤ)) (fun i => (τ i).1) f) := hdom
    obtain ⟨X', p, q, hG, hqd, hfib⟩ := exists_graphClosure (L := tensorPowModule X L₀ (d : ℤ))
      (fun i => (τ i).1) hX (by omega) hdim' hfin hreg
    obtain ⟨hirr, U₀, hU₀, hconn⟩ := hcl X' p q hG
    haveI := hG.isIntegral
    haveI := hG.isProper_p
    haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
    haveI : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian (p ≫ f)
    haveI := hG.isProper_q
    obtain ⟨U, T, j, π, ιT, hS0, hιT, hcomm, hPic⟩ :=
      exists_settingPn hX (by omega) p q hG.isNormal hG.over_k hfib U₀ hU₀ hconn
    have hc2 : IsCodimTwo (baseLocus (L := tensorPowModule X L₀ (d : ℤ)) (fun i => (τ i).1)) :=
      isCodimTwo_of_finite hX hdim (isClosed_baseLocus _) hfin
    refine ⟨m, τ, X', p, q, hG.isIntegral, inferInstance, U, T, j, π, ιT, ?_, hli, rfl, hG, hc2,
      hreg, hS0, hιT, hcomm, hPic, hirr, hS'g τ hτS' hli⟩
    omega
  · have := isDenseSet_iUnion_span_range (k := k) _ (isDenseSet_of_isGenericSet hSS)
    simpa [Set.biUnion_image] using this

end GoodSubspaces

/-- **Bridge between the two models of projective space.** `Graph.lean` uses
`projectiveSpaceOver m (Spec k)` while `NeronLines.lean` uses `Pn k m = Proj k[X₀,…,X_m]`; they
are isomorphic over `Spec k`.  (proved in `PnIso.lean`.) -/
theorem nonempty_pnIso (k : Type u) [Field k] (m : ℕ) :
    ∃ e : Pn k m ≅ projectiveSpaceOver m (Spec (.of k)),
      e.hom ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = Pn.toSpec k m :=
  pnIso_exists k m

section FibreFactorisation

open CategoryTheory.Limits KLOS.Neron

variable {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L] {f : X ⟶ Spec (.of k)} {m : ℕ}
  {σ : Fin (m + 1) → Γ(L, ⊤)} {X' : Scheme.{u}} {p : X' ⟶ X}
  {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}

/-! #### Split of (b) into (b1)–(b3)

Common data: `D : Div X` finitely supported, not containing the generic point of `Z`, with
`D|_Z` principal; `H : Div X` a divisor with `HasDivClass L H` (so `H ∼ L`); `C_b` the fibre
`T_b ⟶ X'` of `q` over the good point, assumed integral with `ι_b = fibreι ≫ ιT` a closed
immersion. -/

/-! (b1) is proved in `Kernel/B1.lean` as `strictTransform_restrict_fibre'` (conclusion: some lift
`D'` of a divisor linearly equivalent to `D`, with `D'|_{C_b}` principal and `ξ_{C_b} ∉ D'.supp`). -/

/-! (b2) and (b3) are proved (modulo their own bridging lemmas) in `KernelB2.lean`, `KernelB3.lean`:
`exists_multiple_linEquiv_hyperplane'` (with the extra hypotheses `D'.IsFin` and `hirr`; the original
statement was false without them) and `eq_zero_of_isPrincipal_restrict_smul'`. -/

/-- **(b) Factorisation through a good fibre** (Ji §3, end of the proof of Thm 3.1).  Let
`q : X' ⟶ ℙ^m` be the normalised graph closure of `σ`, `U ⊆ ℙ^m` the open over which `q` is a
smooth family of curves with geometrically connected fibres (`SettingPn`, `T = q⁻¹ U`, transported
along `e : Pn ≅ ℙ^m`), and `b` a rational point of `U` with `ker (Pic T → Pic T_b)` torsion
(`SpecKerTorsion`) and `Pic U` torsion (`hPic`).  If `Z ⊆ X` is an integral normal hypersurface
(`ι : Z ⟶ X` a closed immersion) containing the image of the fibre `T_b`, then `Z` satisfies the
Lefschetz condition `LefschetzGoodAux`: a divisor `D` of `X` whose restriction to `Z` is principal
has a multiple that is principal on `X`.

Intended proof: let `D'` be the strict transform of `D` on `X'` (`cl_graph_kernel`, `p` is an
isomorphism in codimension one); on `T` (regular) `D'` is Cartier and `D'|_{T_b} = D|_{Z}|_{C_b}`
is principal, so its class is torsion in `Pic T`; by `pic_restrict_ker_torsion` and the
irreducibility of the fibres over prime divisors (`Bertini.lean`) together with
`kernel_generic_fibre` a multiple `mD'` is `F + q^*O(a)` with `F` exceptional; push forward by `p`
(`pushDiv`).  The remaining `q^*O(a) ↦ aL` term is killed by ampleness of `L` on `Z`
(`O_Z(aL)` principal forces `a = 0`).

Proof: (b1) gives the strict transform `D'` with principal restriction to `C_b`, (b2) gives
`n D - a H` principal on `X`, `KernelGlue` shows `a H|_Z` is then principal, and (b3) forces `a = 0`.

Added hypotheses (relative to the first draft): `L` ample with `H ∼ L`, `H` finitely supported
and missing the generic point of `Z`, `Z` projective of dimension `≥ 1`, integrality/closed
immersion of the good fibre `C_b`, and `hCart`: finitely supported divisors of `X` missing the
generic point of `Z` are Cartier at the images of the codimension-one points of `Z`
(regularity of `X` along `Z` in codimension one; not proved here). -/
theorem lefschetzGood_of_goodFibre [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral X'] [IsLocallyNoetherian X']
    (hX : NPVar X k f) (hG : IsGraphClosure σ f X' p q) (hB : IsCodimTwo (baseLocus σ))
    (e : Pn k m ≅ projectiveSpaceOver m (Spec (.of k)))
    {U T : Scheme.{u}} (j : U ⟶ Pn k m) {π : T ⟶ U} (hS : SettingPn k m U T j π)
    (ιT : T ⟶ X') (hιT : IsOpenImmersion ιT) (hcomm : ιT ≫ q = π ≫ j ≫ e.hom)
    (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x)
    (u : RatPt (j ≫ Pn.toSpec k m)) (hu : SpecKerTorsion π u.1)
    {Z : Scheme.{u}} (ι : Z ⟶ X) [IsClosedImmersion ι] [IsIntegral Z] [IsLocallyNoetherian Z]
    (hZ : IsNormalScheme Z) (hdim : topologicalKrullDim X = topologicalKrullDim Z + 1)
    (hcont : ∃ g : fibre π u.1 ⟶ Z, g ≫ ι = fibreι π u.1 ≫ ιT ≫ p)
    [IsIntegral (fibre π u.1)] [IsLocallyNoetherian (fibre π u.1)]
    [IsClosedImmersion (fibreι π u.1 ≫ ιT)]
    (hL : Scheme.Modules.IsAmple X L) (H : Div X) (hH : HasDivClass L H) (hHfin : H.IsFin)
    (hξH : ι (genericPoint Z) ∉ H.supp) (hZ1 : 1 ≤ topologicalKrullDim Z)
    (hproj : IsProper (ι ≫ f))
    (hBreg : ∀ x ∈ baseLocus σ, IsRegularLocalRing (X.presheaf.stalk x))
    (hCart : ∀ D : Div X, D.IsFin → ι (genericPoint Z) ∉ D.supp →
      ∀ w : CodimOne Z, IsCartierAt D (ι w.1))
    (hirr : ∀ y : projectiveSpaceOver m (Spec (.of k)), coheight y = 1 →
      IsIrreducible (q ⁻¹' closure {y})) :
    LefschetzGood ι := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : IsNormal Z := isNormal_of_isNormalScheme hZ
  refine ⟨inferInstance, inferInstance, hZ, fun D hDfin hξ => ⟨hCart D hDfin hξ, fun hD => ?_⟩⟩
  obtain ⟨D', hlin, hD'fin, hξD, hDp⟩ :=
    strictTransform_restrict_fibre' hX hG hB j hS e ιT hιT hcomm u ι hcont hBreg hZ D hDfin hξ hD
  obtain ⟨n, a, hn, hprin⟩ :=
    exists_multiple_linEquiv_hyperplane' hk hX hG hB j hS e ιT hιT hcomm hPic u hu hirr H hH D' hD'fin hξD hDp
  have hprin' : IsPrincipal X (n • D - a • H) := by
    have h1 : n • D - a • H = (n • pushDiv p D' - a • H) - n • (pushDiv p D' - D) := by
      ext x; simp [sub_eq_add_neg]; ring
    rw [h1]
    exact IsPrincipal.sub hprin (isPrincipal_nsmul' hlin n)
  have ha : a = 0 := eq_zero_of_isPrincipal_restrict_smul' hX.normal hL H hH ι hZ hZ1 hproj hξH a
    (Glue.isPrincipal_restrict_smul_of_isPrincipal ι D H hDfin hHfin (hCart D hDfin hξ)
      (hCart H hHfin hξH) hξ hξH n a hprin' hD)
  subst ha
  exact ⟨n, hn, by simpa using hprin'⟩

/-! #### Facts about the good fibre `T_u` (bridging lemmas for `lefschetzGood_of_goodFibre`) -/

/-- **The fibre `T_u` is integral.**  `π : T ⟶ U` is smooth of relative dimension one with
geometrically connected fibres (`SettingPn`), so the fibre over a rational point is a smooth,
connected, hence integral curve over `k`. -/
theorem fibre_isIntegral {U T : Scheme.{u}} (j : U ⟶ Pn k m) {π : T ⟶ U}
    (hS : SettingPn k m U T j π) (u : RatPt (j ≫ Pn.toSpec k m)) : IsIntegral (fibre π u.1) :=
  haveI := hS.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  fibre_isIntegral_of_smooth π hS.connected u.1

/-- **The fibre `T_u` is locally noetherian** (it is smooth, hence of finite type, over `k`). -/
theorem fibre_isLocallyNoetherian {U T : Scheme.{u}} (j : U ⟶ Pn k m) {π : T ⟶ U}
    (hS : SettingPn k m U T j π) (u : RatPt (j ≫ Pn.toSpec k m)) :
    IsLocallyNoetherian (fibre π u.1) :=
  haveI := hS.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  fibre_isLocallyNoetherian_of_smooth π u.1

/-- **The fibre `T_u ⟶ X'` is a closed immersion.**  `ιT : T ⟶ X'` is an open immersion over
`ℙᵐ`, and since `T ⟶ U` is proper and `X'` is integral, `T = q⁻¹(U)`; so `T_u ⟶ X'` is the base
change of the closed immersion `u : Spec k ⟶ ℙᵐ` along `q`. -/
theorem fibre_isClosedImmersion [IsIntegral X'] (hG : IsGraphClosure σ f X' p q)
    {U T : Scheme.{u}} (j : U ⟶ Pn k m) {π : T ⟶ U} (hS : SettingPn k m U T j π)
    (ιT : T ⟶ X') (hιT : IsOpenImmersion ιT) (hcomm : ιT ≫ q = π ≫ j ≫ (pnIso k m).hom)
    (u : RatPt (j ≫ Pn.toSpec k m)) : IsClosedImmersion (fibreι π u.1 ≫ ιT) := by
  haveI := hS.isOpenImmersion
  haveI : IsProper π := isProper_of_isProjectiveMorphism π hS.projective
  haveI : IsProper q := hG.isProper_q
  haveI : IrreducibleSpace X' := inferInstance
  haveI : Nonempty T := by
    have h : ConnectedSpace (pullback π u.1 : Scheme.{u}) := hS.connected k u.1
    obtain ⟨z⟩ := h.toNonempty
    exact ⟨(pullback.fst π u.1) z⟩
  have hw : IsClosedImmersion (u.1 ≫ j ≫ (pnIso k m).hom) := by
    refine isClosedImmersion_of_comp_eq_id
      (projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k)) _ ?_
    have h1 : (pnIso k m).hom ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) =
        Pn.toSpec k m := by
      rw [Pn.toSpec_eq]
      exact Stacks.AlgebraicGeometry.ProjPolyChart.projCompare_fst k m
    have h2 : u.1 ≫ j ≫ Pn.toSpec k m = 𝟙 _ := u.2
    simpa only [Category.assoc, h1] using h2
  exact isClosedImmersion_fibreι_comp q (j ≫ (pnIso k m).hom) ιT π hcomm u.1 (by simpa using hw)

end FibreFactorisation

section C2

open CategoryTheory.Limits KLOS.Neron

variable [IsIntegral X] [IsLocallyNoetherian X] {f : X ⟶ Spec (.of k)}
  (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀] {d : ℕ}
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPowModule X L₀ (d : ℤ))]
  (V : Submodule k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))))

/-- **The fibre `q⁻¹(u)` lies in `Z(s)` for `s ∈ ker φ_c`.**  Let `u` be a rational point of
`U ⊆ ℙᵐ` with homogeneous coordinates `c₀` and let `s = Σ lᵢ σᵢ` with `Σ lᵢ c₀ᵢ = 0`.  On `X'` the
pull-backs `p^*σᵢ` factor through the graph map as `q^*(Xᵢ)` times a common section, and
`pnIso` matches the coordinate `Xᵢ` of `Proj k[X₀,…,X_m]` with the `i`-th coordinate of `q`; hence on
the fibre `q⁻¹(u)` the `σᵢ` are proportional to `c₀ᵢ`, `p^* s` vanishes there, and the fibre
`T_u ⟶ X' ⟶ X` factors through the zero scheme `Z(s)`. -/
theorem fibre_subset_zeroScheme_of_mem_ker {m : ℕ} (σ : Fin (m + 1) → V) {X' : Scheme.{u}}
    {p : X' ⟶ X} {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))} [IsIntegral X']
    (hG : IsGraphClosure (fun i => (σ i).1) f X' p q) {U T : Scheme.{u}} (j : U ⟶ Pn k m) {π : T ⟶ U} (hS : SettingPn k m U T j π)
    (ιT : T ⟶ X') (hιT : IsOpenImmersion ιT) (hcomm : ιT ≫ q = π ≫ j ≫ (pnIso k m).hom)
    (u : RatPt (j ≫ Pn.toSpec k m)) (c₀ : Fin (m + 1) → k) (hc : IsCoordsOf c₀ (ratPtOfOpen j u))
    (l : Fin (m + 1) → k) (hl : ∑ i, l i * c₀ i = 0) :
    ∃ g : fibre π u.1 ⟶ (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ)) ((∑ i, l i • σ i).1)).subscheme,
      g ≫ (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ)) ((∑ i, l i • σ i).1)).subschemeι =
        fibreι π u.1 ≫ ιT ≫ p := by
  haveI := fibre_isIntegral j hS u
  haveI := fibre_isLocallyNoetherian j hS u
  haveI := fibre_isClosedImmersion hG j hS ιT hιT hcomm u
  haveI := hG.isProper_p
  haveI : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian p
  have h := fibre_factors_zeroScheme (L := tensorPowModule X L₀ (d : ℤ)) (f := f)
    (σ := fun i => (show Γ(tensorPowModule X L₀ (d : ℤ), ⊤) from (σ i).1)) hG j π ιT hcomm u c₀ hc l hl
  have hs : ((∑ i, l i • σ i : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)) =
      ∑ i, bsc f (l i) • (show Γ(tensorPowModule X L₀ (d : ℤ), ⊤) from (σ i).1) := by
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    rfl
  rw [hs]
  exact h

/-- **(c2) Density of good sections inside an admissible subspace** (Ji S1–S3 for fixed `V₀`):
Néron over `ℙᵐ` (`neron_specialization_Pn`) gives dense good rational points, `Coords.lean` turns
them into a dense set of linear forms on `V₀`, `isDenseSet_iUnion_ker` (L1) into a dense set of
sections vanishing on a good fibre, `lefschetzGood_of_goodFibre` makes them Lefschetz-good, and
`B ∩ V₀` generic gives the intersection. -/
theorem dense_good_of_admissible [Infinite k] [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    [IsProper f] (hX : NPVar X k f) (hdim : 3 ≤ topologicalKrullDim X)
    (hL₀ : IsVeryAmpleModule f L₀) (hd : 2 ≤ d) (B : Set V)
    (hBg : ∀ s ∈ B, BertiniGood L₀ f ((s : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤)))
    (V₀ : Submodule k V) (hV₀ : Admissible L₀ V B V₀) :
    IsDenseSet (k := k) {s : V₀ |
      LefschetzGood (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ))
        ((s : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤))).subschemeι} := by
  obtain ⟨m, σ, X', p, q, hI, hLN, U, T, j, π, ιT, hm, hli, hspan, hG, hB, hBreg, hS, hιT, hcomm, hPic,
    hirr, hgen⟩ := hV₀
  haveI : FiniteDimensional k V₀ := by
    rw [← hspan]; exact FiniteDimensional.span_of_finite k (Set.finite_range σ)
  have hfin : Module.finrank k V₀ = m + 1 := by
    rw [← hspan, finrank_span_eq_card hli]; simp
  obtain ⟨D, hD, hDp⟩ := exists_dense_forms hk hm hS hPic V₀ σ hli hspan
  have hker := isDenseSet_iUnion_ker (by omega) D hD
  refine (hgen.isDenseSet_inter hker).mono ?_
  rintro s ⟨hsB, hs⟩
  obtain ⟨φ, hφ, hsφ⟩ := Set.mem_iUnion₂.1 hs
  obtain ⟨u, c₀, hu, hc, hex⟩ := hDp φ hφ
  obtain ⟨l, hl1, hl2⟩ := hex s hsφ
  obtain ⟨g, hg⟩ := fibre_subset_zeroScheme_of_mem_ker L₀ V σ hG j hS ιT hιT hcomm u c₀ hc l hl2
  have hs' : ((s : V)) = ∑ i, l i • σ i := hl1
  haveI := hI
  haveI := hLN
  haveI := fibre_isIntegral j hS u
  haveI := fibre_isLocallyNoetherian j hS u
  haveI := fibre_isClosedImmersion hG j hS ιT hιT hcomm u
  have key : ∀ t : Γ(tensorPowModule X L₀ (d : ℤ), ⊤), t = (∑ i, l i • σ i).1 →
      BertiniGood L₀ f t → LefschetzGood (Stacks.Divisors.zeroScheme X
        (tensorPowModule X L₀ (d : ℤ)) t).subschemeι := by
    intro t ht hBt
    subst ht
    obtain ⟨hZi, hZn, hZnorm, hdim', hdim1, hproj, hCart, H, hH, hHfin, hξH⟩ := hBt
    haveI := hZi
    haveI := hZn
    exact lefschetzGood_of_goodFibre hk hX hG hB (pnIso k m) j hS ιT hιT hcomm hPic u hu _ hZnorm
      hdim' ⟨g, hg⟩ (isAmple_tpow_of_veryAmple L₀ hL₀ (by omega)) H hH hHfin hξH hdim1 hproj hBreg hCart
      hirr
  exact key _ (congrArg Subtype.val hs') (hBg _ hsB)

end C2

/-- **Good subspaces** (Ji §3, assembly of S0–S3, see the module docstring): there is a family `G`
of subspaces of `V` with dense union such that in each `V₀ ∈ G` the set of good hypersurface
sections is dense. -/
theorem exists_good_subspaces [Infinite k] [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    {f : X ⟶ Spec (.of k)} (hX : NPVar X k f)
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (hdim : 3 ≤ topologicalKrullDim X)
    (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀]
    (hL₀ : IsVeryAmpleModule f L₀) {d : ℕ} (hd : 2 ≤ d)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPowModule X L₀ (d : ℤ))]
    (V : Submodule k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))))
    (hV : ContainsVeronese f L₀ d V) :
    ∃ G : Set (Submodule k V),
      IsDenseSet (k := k) (⋃ V₀ ∈ G, (V₀ : Set V)) ∧
      ∀ V₀ ∈ G, IsDenseSet (k := k) {s : V₀ |
        LefschetzGood (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ))
          ((s : V).1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤))).subschemeι} := by
  obtain ⟨B, hB, hBg⟩ := exists_bertiniGood_generic L₀ V hX hdim hL₀ hd hV
  obtain ⟨G, hGa, hG⟩ := exists_admissible_family L₀ V hX hdim hL₀ hd hV B hB
  exact ⟨G, hG, fun V₀ hV₀ => dense_good_of_admissible L₀ V hk hX hdim hL₀ hd B hBg V₀ (hGa V₀ hV₀)⟩

/-- **Ji's theorem for finitely generated `k`** (`lefschetz_cl_hypersurface_dense` with
`Algebra.EssFiniteType ℚ k`). -/
theorem lefschetz_cl_hypersurface_dense_fg [Infinite k] [CharZero k]
    (hk : Algebra.EssFiniteType ℚ k) {f : X ⟶ Spec (.of k)} (hX : NPVar X k f)
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (hdim : 3 ≤ topologicalKrullDim X)
    (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀]
    (hL₀ : IsVeryAmpleModule f L₀) {d : ℕ} (hd : 2 ≤ d)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPowModule X L₀ (d : ℤ))]
    (V : Submodule k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))))
    (hV : ContainsVeronese f L₀ d V) :
    IsDenseSet (k := k) {s : V |
      LefschetzGood (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ))
        (s.1 : Γ(tensorPowModule X L₀ (d : ℤ), ⊤))).subschemeι} := by
  obtain ⟨G, hG, hS⟩ := exists_good_subspaces hk hX hdim L₀ hL₀ hd V hV
  exact isDenseSet_of_forall_subspace G hG _ hS

end KLOS.Ji

end
