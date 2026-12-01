module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PicRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Bertini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Calculus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelB2A1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelB2V2

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Ji, (b2): torsion of the kernel of `Pic T → Pic T_b` and the structure of `Cl X'`

**WARNING (statement problem).**  `Kernel.lean : exists_multiple_linEquiv_hyperplane` is FALSE as
stated, for two independent reasons (see the docstring of `exists_multiple_linEquiv_hyperplane'`
below, which carries the two missing hypotheses `hDfin` and `hirr`):

* `D'` is an arbitrary function `CodimOne X' → ℤ` (no finite support), but principal divisors have
  finite support;
* the statement has no genericity hypothesis, so the preimage `q⁻¹(Δ)` of a prime divisor `Δ` of
  `ℙᵐ` outside `U` may be reducible, and then a component `Γ` of it (which restricts to `0` on
  every good fibre) need not satisfy `n p_*Γ ∼ a H`.  Counterexample: `X = X' = Bl_pt(ℙ¹×ℙ¹)`,
  `p = id`, `q = pr₁`, `L = q^*O(1)`, `σ = q^*(x₀, x₁)`, `m = 1`, `U = ℙ¹ ∖ {0}`,
  `D' = E` the exceptional curve, `H = F` the fibre class; `Pic X = ℤ³` with basis `h₁, h₂, e`
  and `F = h₁`, `E = e`, so `n E ∼ a F` forces `n = 0`.

The corrected statement adds `hDfin : D'.IsFin` and `hirr` (the conclusion of
`Bertini.irreducible_fibre_over_divisor`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-! ### Elementary divisor algebra -/

section PushDiv

variable {X' : Scheme.{u}} {p : X' ⟶ X}

theorem pushDiv_apply_of (D : Div X') (i : CodimOne X) (h : ∃ i' : CodimOne X', p i'.1 = i.1) :
    pushDiv p D i = D h.choose := by
  simp only [pushDiv, dif_pos h]

theorem pushDiv_apply_of_not (D : Div X') (i : CodimOne X) (h : ¬ ∃ i' : CodimOne X', p i'.1 = i.1) :
    pushDiv p D i = 0 := by
  simp only [pushDiv, dif_neg h]

theorem pushDiv_add (D₁ D₂ : Div X') : pushDiv p (D₁ + D₂) = pushDiv p D₁ + pushDiv p D₂ := by
  funext i
  by_cases h : ∃ i' : CodimOne X', p i'.1 = i.1
  · simp only [pushDiv_apply_of _ _ h, Pi.add_apply]
  · rw [pushDiv_apply_of_not _ _ h, Pi.add_apply, pushDiv_apply_of_not _ _ h,
      pushDiv_apply_of_not _ _ h, add_zero]

theorem pushDiv_neg (D : Div X') : pushDiv p (-D) = - pushDiv p D := by
  funext i
  by_cases h : ∃ i' : CodimOne X', p i'.1 = i.1
  · simp only [pushDiv_apply_of _ _ h, Pi.neg_apply]
  · rw [pushDiv_apply_of_not _ _ h, Pi.neg_apply, pushDiv_apply_of_not _ _ h, neg_zero]

theorem pushDiv_sub (D₁ D₂ : Div X') : pushDiv p (D₁ - D₂) = pushDiv p D₁ - pushDiv p D₂ := by
  rw [sub_eq_add_neg, pushDiv_add, pushDiv_neg, sub_eq_add_neg]

theorem pushDiv_nsmul (n : ℕ) (D : Div X') : pushDiv p (n • D) = n • pushDiv p D := by
  funext i
  by_cases h : ∃ i' : CodimOne X', p i'.1 = i.1
  · rw [pushDiv_apply_of _ _ h, Pi.smul_apply, Pi.smul_apply, pushDiv_apply_of _ _ h]
  · rw [pushDiv_apply_of_not _ _ h, Pi.smul_apply, pushDiv_apply_of_not _ _ h, smul_zero]

theorem pushDiv_zsmul (n : ℤ) (D : Div X') : pushDiv p (n • D) = n • pushDiv p D := by
  funext i
  by_cases h : ∃ i' : CodimOne X', p i'.1 = i.1
  · rw [pushDiv_apply_of _ _ h, Pi.smul_apply, Pi.smul_apply, pushDiv_apply_of _ _ h]
  · rw [pushDiv_apply_of_not _ _ h, Pi.smul_apply, pushDiv_apply_of_not _ _ h, smul_zero]

theorem pushDiv_zero : pushDiv p (0 : Div X') = 0 := by
  funext i
  by_cases h : ∃ i' : CodimOne X', p i'.1 = i.1
  · rw [pushDiv_apply_of _ _ h]; rfl
  · rw [pushDiv_apply_of_not _ _ h]; rfl

end PushDiv

section GoodMod

variable [IsIntegral X] [IsLocallyNoetherian X]

theorem isPrincipal_nsmul' {D : Div X} (h : IsPrincipal X D) (n : ℕ) : IsPrincipal X (n • D) := by
  induction n with
  | zero => simpa using IsPrincipal.zero (X := X)
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem isPrincipal_zsmul' {D : Div X} (h : IsPrincipal X D) (c : ℤ) : IsPrincipal X (c • D) := by
  rcases c with n | n
  · simpa using isPrincipal_nsmul' h n
  · rw [negSucc_zsmul]; exact (isPrincipal_nsmul' h _).neg

/-- `D` is torsion in `Cl(X) / ⟨H⟩`: `n D ∼ a H` for some `n > 0`. -/
def GoodMod (H D : Div X) : Prop :=
  ∃ (n : ℕ) (a : ℤ), 0 < n ∧ IsPrincipal X (n • D - a • H)

theorem GoodMod.zero (H : Div X) : GoodMod H 0 :=
  ⟨1, 0, one_pos, by simpa using IsPrincipal.zero (X := X)⟩

theorem GoodMod.add {H D₁ D₂ : Div X} (h₁ : GoodMod H D₁) (h₂ : GoodMod H D₂) :
    GoodMod H (D₁ + D₂) := by
  obtain ⟨n₁, a₁, hn₁, p₁⟩ := h₁
  obtain ⟨n₂, a₂, hn₂, p₂⟩ := h₂
  refine ⟨n₁ * n₂, n₂ * a₁ + n₁ * a₂, Nat.mul_pos hn₁ hn₂, ?_⟩
  have := (isPrincipal_nsmul' p₁ n₂).add (isPrincipal_nsmul' p₂ n₁)
  convert this using 1
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul, zsmul_eq_mul]
  push_cast
  ring

theorem GoodMod.zsmul {H D : Div X} (h : GoodMod H D) (c : ℤ) : GoodMod H (c • D) := by
  obtain ⟨n, a, hn, p⟩ := h
  refine ⟨n, c * a, hn, ?_⟩
  have := isPrincipal_zsmul' p c
  convert this using 1
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul, zsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

theorem GoodMod.sum {H : Div X} {ι : Type*} (s : Finset ι) (D : ι → Div X)
    (h : ∀ i ∈ s, GoodMod H (D i)) : GoodMod H (∑ i ∈ s, D i) := by
  induction s using Finset.induction_on with
  | empty => simpa using GoodMod.zero H
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A divisor with support in the finite set `S` is the corresponding finite sum of prime divisors. -/
theorem eq_sum_primeDiv (G : Div X) (S : Finset (CodimOne X)) (hS : ∀ x, G x ≠ 0 → x ∈ S) :
    G = ∑ x ∈ S, G x • primeDiv x := by
  funext y
  simp only [Finset.sum_apply, Pi.smul_apply, primeDiv, Pi.single_apply, smul_eq_mul]
  by_cases hy : y ∈ S
  · rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd hy h
  · rw [Finset.sum_eq_zero]
    · by_contra hne; exact hy (hS y hne)
    · intro b hb; have : y ≠ b := fun h => hy (h ▸ hb)
      rw [if_neg this, mul_zero]

end GoodMod

section Main

open CategoryTheory.Limits KLOS.Neron

variable {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L] {f : X ⟶ Spec (.of k)} {m : ℕ}
  {σ : Fin (m + 1) → Γ(L, ⊤)} {X' : Scheme.{u}} {p : X' ⟶ X}
  {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}

/-! #### Sorried geometric inputs -/

/-- **(A1) Torsion of `Pic T → Pic T_b` gives a multiple of `D'` principal on `T`.**
`T` is regular (smooth over the open `U ⊆ ℙᵐ`), so the finite Weil divisor `D'|_T` is Cartier and
defines a class `c ∈ Cl T = Pic T`.  Its image in `Pic T_b = Cl T_b` is the class of
`D'|_{T_b}` (restriction of Cartier divisors is `restrictDiv`; `T_b` is a regular curve), which
is `0` by `hD`.  By `hu` (`SpecKerTorsion`) `c` is torsion, so `n c = 0`: there is `g ∈ K(X')ˣ`
with `ord_x g = n D'(x)` for every codimension-one point `x` of `X'` lying in `T` (`K(T) = K(X')`
and `ord` is computed in the local ring, Stacks 0BE9/0AZE for `Cl = Pic` on regular schemes).

**WARNING (statement problem; now corrected by `hξD`, and PROVED in `KernelB2A1.lean`).**  Without
`hξD` the statement was FALSE, and so was `exists_multiple_linEquiv_hyperplane'`.  `restrictDiv ι D'` (with
`ι = fibreι π u.1 ≫ ιT`) is the junk value `0` whenever `D'` has a component through the generic
point `ξ = ι (genericPoint (fibre π u.1))` of the fibre (then no unit `g` of `𝒪_{X',ξ}` can have
`ord_y g = D' y` for a component `y ∋ ξ`), so `hD` is then vacuous.  Counterexample (`m = 1`, or
`m ≥ 2` with `C × Δ_b` below): `k = ℚ`, `C` an elliptic curve with `P - P₀` of infinite order,
`X' = X = C × ℙᵐ`, `p = id`, `q = pr₂`, `T = C × U` with `U = ℙᵐ ∖ (hyperplane)`, `u = b ∈ U(k)`,
`Δ_b ∋ b` a hypersurface, `D' = (P - P₀) × ℙᵐ + C × Δ_b`.  Then `hD` holds by the junk value,
`hu` holds (`Pic T = Pic C`, restriction to a fibre is injective), but `n D'|_T` principal would give
(`C × Δ_b` is principal on `T` since `Pic U = 0`) `n (P - P₀)` principal on `C`, impossible.
**Corrected statement:** add the hypothesis
`hξ : (fibreι π u.1 ≫ ιT).base (genericPoint (fibre π u.1)) ∉ D'.supp`
(as in `LefschetzGoodAux`) to this lemma and to `exists_multiple_linEquiv_hyperplane'`; the strict
transform `D'` produced in `Kernel.lean` must then also be shown to miss `ξ`. -/
theorem exists_principal_multiple_on_T
    [IsIntegral X'] [IsLocallyNoetherian X']
    {U T : Scheme.{u}} (j : U ⟶ Pn k m) {π : T ⟶ U} (hS : SettingPn k m U T j π)
    (e : Pn k m ≅ projectiveSpaceOver m (Spec (.of k)))
    (ιT : T ⟶ X') (hιT : IsOpenImmersion ιT) (hcomm : ιT ≫ q = π ≫ j ≫ e.hom)
    (u : RatPt (j ≫ Pn.toSpec k m)) (hu : SpecKerTorsion π u.1)
    [IsIntegral (fibre π u.1)] [IsLocallyNoetherian (fibre π u.1)]
    [IsClosedImmersion (fibreι π u.1 ≫ ιT)]
    (D' : Div X') (hDfin : D'.IsFin)
    (hξD : (fibreι π u.1 ≫ ιT) (genericPoint (fibre π u.1)) ∉ D'.supp)
    (hD : IsPrincipal (fibre π u.1) (restrictDiv (fibreι π u.1 ≫ ιT) D')) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : X'.functionField, g ≠ 0 ∧
      ∀ x : CodimOne X', x.1 ∈ Set.range ιT.base → X'.ord g x.1 = (n : ℤ) * D' x :=
  A1.exists_principal_multiple j hS ιT hιT u hu D' hDfin hξD hD

/-- **(V0) Finitely many prime divisors of `X'` miss `T`.**  `X' ∖ T` is a proper closed subset of
the noetherian space `X'` (`X'` is proper over `ℙᵐ`), so has finitely many irreducible components,
and a codimension-one point of `X'` lying in it is the generic point of a component. -/
theorem finite_codimOne_not_mem_range
    [IsIntegral X'] [IsLocallyNoetherian X'] (hG : IsGraphClosure σ f X' p q)
    {U T : Scheme.{u}} (j : U ⟶ Pn k m) {π : T ⟶ U} (hS : SettingPn k m U T j π)
    (ιT : T ⟶ X') (hιT : IsOpenImmersion ιT) :
    {x : CodimOne X' | x.1 ∉ Set.range ιT.base}.Finite := by
  haveI := hG.isProper_q
  haveI : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace q
  haveI : IsNoetherian X' := ⟨⟩
  haveI : TopologicalSpace.NoetherianSpace X' := IsNoetherian.noetherianSpace
  haveI : Nonempty T := ⟨(hS.surjective_base (Classical.choice hS.nonempty)).choose⟩
  have hZ : IsClosed (Set.range ιT.base)ᶜ := (ιT.isOpenEmbedding.isOpen_range).isClosed_compl
  obtain ⟨S, hSfin, hScl, hSc, hSU⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  have hgen : ∀ C ∈ S, ∃ g, IsGenericPoint g C := fun C hC =>
    QuasiSober.sober (hSc C hC) (hScl C hC)
  choose! g hg using hgen
  refine Set.Finite.of_finite_image (f := Subtype.val) ((hSfin.image g).subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x.1 ∈ (Set.range ιT.base)ᶜ := hx
  rw [hSU] at hx'
  obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.1 hx'
  refine ⟨C, hC, ?_⟩
  by_contra hne
  have hxg : x.1 < g C := by
    have hsp : g C ⤳ x.1 := (hg C hC).specializes_iff_mem.2 hxC
    refine lt_of_le_not_ge hsp ?_
    intro h
    exact hne (hsp.antisymm h).eq
  have hgC : g C ∈ (Set.range ιT.base)ᶜ := by
    rw [hSU]; exact Set.mem_sUnion.2 ⟨C, hC, (hg C hC).mem⟩
  obtain ⟨t⟩ := (inferInstance : Nonempty T)
  have hη : (genericPoint X') ∈ Set.range ιT.base := by
    have hne : (Set.range ιT.base).Nonempty := ⟨_, t, rfl⟩
    obtain ⟨y, hy⟩ := hne
    exact (genericPoint_specializes y).mem_open ιT.isOpenEmbedding.isOpen_range hy
  have hlt : g C < genericPoint X' := by
    refine lt_of_le_not_ge (genericPoint_specializes _) ?_
    intro h
    exact hgC (((genericPoint_specializes _).antisymm h).eq ▸ hη)
  have h1 := Order.coheight_add_one_le hxg
  have h2 := Order.coheight_add_one_le hlt
  have hx1 : coheight x.1 = 1 := x.2
  have h3 : (1:ℕ∞) + 1 ≤ coheight x.1 := by
    calc (1:ℕ∞) + 1 ≤ (coheight (genericPoint X') + 1) + 1 := by gcongr; exact le_add_self
      _ ≤ coheight (g C) + 1 := by gcongr
      _ ≤ coheight x.1 := h1
  rw [hx1] at h3
  norm_num at h3

/-! #### Helpers for (V1) -/

theorem preimage_subset_range_ιT
    [IsIntegral X'] (hq : IsProper q)
    {U T : Scheme.{u}} (j : U ⟶ Pn k m) {π : T ⟶ U} (hS : SettingPn k m U T j π)
    (e : Pn k m ≅ projectiveSpaceOver m (Spec (.of k)))
    (ιT : T ⟶ X') (hιT : IsOpenImmersion ιT) (hcomm : ιT ≫ q = π ≫ j ≫ e.hom)
    (z : X') (hz : q.base z ∈ Set.range (j ≫ e.hom).base) : z ∈ Set.range ιT.base := by
  haveI := hS.isOpenImmersion
  haveI := hιT
  haveI : IsOpenImmersion (j ≫ e.hom) := inferInstance
  haveI := hq
  haveI : IsProper π := isProper_of_isProjectiveMorphism π hS.projective
  set g : U ⟶ projectiveSpaceOver m (Spec (.of k)) := j ≫ e.hom with hg
  set V : X'.Opens := q ⁻¹ᵁ g.opensRange with hV
  have hVrange : Set.range V.ι.base = q.base ⁻¹' Set.range g.base := by
    rw [Scheme.Opens.range_ι]; rfl
  have hsub : Set.range ιT.base ⊆ Set.range V.ι.base := by
    rintro _ ⟨t, rfl⟩
    rw [hVrange]
    refine ⟨π.base t, ?_⟩
    have := congrArg (fun f => f.base t) hcomm
    simpa using this.symm
  have hsub2 : Set.range (V.ι ≫ q).base ⊆ Set.range g.base := by
    rintro _ ⟨v, rfl⟩
    have : V.ι.base v ∈ Set.range V.ι.base := ⟨v, rfl⟩
    rw [hVrange] at this
    exact this
  let ι' : T ⟶ (V : Scheme) := IsOpenImmersion.lift V.ι ιT hsub
  let q' : (V : Scheme) ⟶ U := IsOpenImmersion.lift g (V.ι ≫ q) hsub2
  have hι' : ι' ≫ V.ι = ιT := IsOpenImmersion.lift_fac _ _ _
  have hq' : q' ≫ g = V.ι ≫ q := IsOpenImmersion.lift_fac _ _ _
  have hπ : ι' ≫ q' = π := by
    rw [← cancel_mono g, Category.assoc, hq', ← Category.assoc, hι', hcomm]
  haveI : IsOpenImmersion ι' := by
    haveI : IsOpenImmersion (ι' ≫ V.ι) := by rw [hι']; exact hιT
    exact IsOpenImmersion.of_comp ι' V.ι
  haveI : IsSeparated (V.ι ≫ q) := inferInstance
  haveI : IsSeparated (q' ≫ g) := by rw [hq']; infer_instance
  haveI : IsSeparated q' := IsSeparated.of_comp q' g
  haveI : UniversallyClosed (ι' ≫ q') := by rw [hπ]; infer_instance
  haveI : UniversallyClosed ι' := UniversallyClosed.of_comp_of_isSeparated ι' q'
  have hclosed : IsClosed (Set.range ι'.base) := ι'.isClosedMap.isClosed_range
  have hopen : IsOpen (Set.range ι'.base) := ι'.isOpenEmbedding.isOpen_range
  haveI : Nonempty T := ⟨(hS.surjective_base (Classical.choice hS.nonempty)).choose⟩
  haveI : Nonempty (V : Scheme) := ⟨ι'.base (Classical.choice ‹Nonempty T›)⟩
  haveI : IsIntegral (V : Scheme) := isIntegral_of_isOpenImmersion V.ι
  haveI : PreconnectedSpace (V : Scheme) := inferInstance
  have hall : Set.range ι'.base = Set.univ := by
    rcases isClopen_iff.1 (⟨hclosed, hopen⟩ : IsClopen (Set.range ι'.base)) with h | h
    · exfalso
      obtain ⟨t⟩ := ‹Nonempty T›
      have : ι'.base t ∈ Set.range ι'.base := ⟨t, rfl⟩
      rw [h] at this; exact this
    · exact h
  have hzV : z ∈ Set.range V.ι.base := by
    rw [hVrange]; exact hz
  obtain ⟨v, rfl⟩ := hzV
  have : v ∈ Set.range ι'.base := by rw [hall]; trivial
  obtain ⟨t, rfl⟩ := this
  refine ⟨t, ?_⟩
  rw [← hι']; rfl

theorem coheight_lt_top_of_locNoeth {Y : Scheme.{u}} [IsLocallyNoetherian Y] (z : Y) :
    coheight z < ⊤ := by
  have h := ringKrullDim_stalk_eq_coheight z
  have h2 : ringKrullDim (Y.presheaf.stalk z) < ⊤ := ringKrullDim_lt_top
  rw [h] at h2
  exact WithBot.coe_lt_coe.1 h2

theorem exists_codimOne_above_aux {Y : Scheme.{u}} :
    ∀ (n : ℕ) (z : Y), coheight z = n + 1 → ∃ y, z ≤ y ∧ coheight y = 1 := by
  intro n
  induction n with
  | zero => intro z hz; exact ⟨z, le_rfl, by simpa using hz⟩
  | succ n ih =>
    intro z hz
    obtain ⟨-, ⟨w, hw, hwc⟩, -⟩ := Order.coheight_eq_coe_add_one_iff.1 hz
    obtain ⟨y, hy, hyc⟩ := ih w hwc
    exact ⟨y, hw.le.trans hy, hyc⟩

theorem exists_codimOne_above {Y : Scheme.{u}} [IsLocallyNoetherian Y] (z : Y)
    (hz : ¬ IsMax z) : ∃ y, z ≤ y ∧ coheight y = 1 := by
  have h0 : coheight z ≠ 0 := Order.coheight_ne_zero.2 hz
  have h1 := coheight_lt_top_of_locNoeth z
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h1.ne
  cases n with
  | zero => exact absurd (by rw [← hn]; rfl) h0
  | succ n => exact exists_codimOne_above_aux n z (by rw [← hn]; push_cast; rfl)


/-- **(V1) Vertical prime divisors outside `T` are the full preimages of prime divisors of `ℙᵐ`.**
First `T = q⁻¹(U)`: `T → U` is proper (`SettingPn.projective`) and `ιT : T → q⁻¹ U` is an open
immersion over `U`, hence also a closed immersion, and `q⁻¹ U` is irreducible, so
`range ιT = q⁻¹(range (j ≫ e))`.  Thus `x ∉ range ιT` has `q x ∉ U`, in particular `q x` is not
the generic point of `ℙᵐ`; let `Δ ⊆ ℙᵐ ∖ U` be a prime divisor containing `closure {q x}` (a
proper closed irreducible subset of the regular scheme `ℙᵐ` lies in one).  Then `closure {x}` is a
codimension-one irreducible closed subset of `q⁻¹ Δ`, which is irreducible by `hirr` and
has codimension `1` (Krull: `Δ` is Cartier), so `closure {x} = q⁻¹ Δ`. -/
theorem exists_preimage_divisor
    [IsIntegral X'] [IsLocallyNoetherian X'] (hG : IsGraphClosure σ f X' p q)
    {U T : Scheme.{u}} (j : U ⟶ Pn k m) {π : T ⟶ U} (hS : SettingPn k m U T j π)
    (e : Pn k m ≅ projectiveSpaceOver m (Spec (.of k)))
    (ιT : T ⟶ X') (hιT : IsOpenImmersion ιT) (hcomm : ιT ≫ q = π ≫ j ≫ e.hom)
    (hirr : ∀ y : projectiveSpaceOver m (Spec (.of k)), coheight y = 1 →
      IsIrreducible (q ⁻¹' closure {y}))
    (x : CodimOne X') (hx : x.1 ∉ Set.range ιT.base) :
    ∃ y : projectiveSpaceOver m (Spec (.of k)), coheight y = 1 ∧
      closure {x.1} = q ⁻¹' closure {y} := by
  haveI : IsIntegral (Pn k m) := isIntegral_Pn
  haveI : IsIntegral (projectiveSpaceOver m (Spec (.of k))) := isIntegral_of_isOpenImmersion e.inv
  haveI := hS.isOpenImmersion
  haveI := hιT
  have hqU := preimage_subset_range_ιT hG.isProper_q j hS e ιT hιT hcomm
  set g := j ≫ e.hom with hg
  haveI : IsOpenImmersion g := inferInstance
  obtain ⟨u0⟩ := hS.nonempty
  have hηg : genericPoint (projectiveSpaceOver m (Spec (.of k))) ∈ Set.range g.base :=
    (genericPoint_specializes (g.base u0)).mem_open g.isOpenEmbedding.isOpen_range ⟨u0, rfl⟩
  have hnot : q.base x.1 ∉ Set.range g.base := fun h => hx (hqU x.1 h)
  have hne : q.base x.1 ≠ genericPoint (projectiveSpaceOver m (Spec (.of k))) :=
    fun h => hnot (h ▸ hηg)
  have hnm : ¬ IsMax (q.base x.1) := by
    intro hmax
    exact hne (((genericPoint_specializes (q.base x.1)).antisymm
      (hmax (genericPoint_specializes (q.base x.1)))).eq).symm
  obtain ⟨y, hxy, hy⟩ := exists_codimOne_above (q.base x.1) hnm
  refine ⟨y, hy, ?_⟩
  have hxy' : q.base x.1 ∈ closure {y} := specializes_iff_mem_closure.1 hxy
  set W := q.base ⁻¹' closure {y} with hW
  have hWcl : IsClosed W := isClosed_closure.preimage q.continuous
  obtain ⟨w, hw⟩ := QuasiSober.sober (hirr y hy) hWcl
  have hxW : x.1 ∈ W := hxy'
  have hwx : w ⤳ x.1 := hw.specializes_iff_mem.2 hxW
  have hwη : w ≠ genericPoint X' := by
    intro h
    have hu : closure {w} = Set.univ := by
      rw [h]; exact (genericPoint_spec X').def
    have hWuniv : W = Set.univ := hw.def.symm.trans hu
    obtain ⟨u1, hu1⟩ := hηg
    obtain ⟨t, ht⟩ := hS.surjective_base u1
    have hqt : q.base (ιT.base t) = genericPoint (projectiveSpaceOver m (Spec (.of k))) := by
      have := congrArg (fun f => f.base t) hcomm
      simp only [Scheme.Hom.comp_base, TopCat.comp_app] at this
      rw [this]; simp [ht, ← hu1, hg]
    have hmem : ιT.base t ∈ W := by rw [hWuniv]; trivial
    have hmem' : genericPoint (projectiveSpaceOver m (Spec (.of k))) ∈ closure {y} := by
      rw [← hqt]; exact hmem
    have hyη : y = genericPoint (projectiveSpaceOver m (Spec (.of k))) :=
      ((specializes_iff_mem_closure.2 hmem').antisymm (genericPoint_specializes y)).eq
    have : coheight y = 0 := by
      rw [hyη]; exact Order.coheight_eq_zero.2 (isMax_top (α := _))
    rw [this] at hy; exact absurd hy (by decide)
  have hxw : x.1 = w := by
    by_contra hne'
    have hxw : x.1 < w := by
      refine lt_of_le_not_ge hwx ?_
      intro h
      exact hne' (hwx.antisymm h).eq.symm
    have hlt : w < genericPoint X' := by
      refine lt_of_le_not_ge (genericPoint_specializes _) ?_
      intro h
      exact hwη ((genericPoint_specializes _).antisymm h).eq.symm
    have h1 := Order.coheight_add_one_le hxw
    have h2 := Order.coheight_add_one_le hlt
    have hx1 : coheight x.1 = 1 := x.2
    have h3 : (1:ℕ∞) + 1 ≤ coheight x.1 := by
      calc (1:ℕ∞) + 1 ≤ (coheight (genericPoint X') + 1) + 1 := by gcongr; exact le_add_self
        _ ≤ coheight w + 1 := by gcongr
        _ ≤ coheight x.1 := h1
    rw [hx1] at h3
    norm_num at h3
  rw [hxw, hw.def]

/-- **(V2a) The geometric core of (V2): a rational function on `X'` cutting out a multiple of `Γ`
modulo a hyperplane section.**  `Δ = closure {y}` is the prime divisor `V(F)` of `ℙᵐ`
(`F` irreducible homogeneous of degree `d`, `ℙᵐ` is a UFD), `Γ = closure {x} = q⁻¹ Δ`.  Pick `a`
with `σ_a ≠ 0` (it exists as `B` has codimension `≥ 2`) and let `H₀ = div σ_a` on `X`, a divisor
with `HasDivClass L H₀`.  Put `g = q^*(F/x_a^d) ∈ K(X')ˣ` (nonzero because `q⁻¹ Δ ≠ X'`).
At a codimension-one point `x'` of `X'` with `p x' = i` of codimension one, `p` is a local
isomorphism and `q^*(x_l/x_j) = σ_l/σ_j` for `σ_j(i) ≠ 0`, so `ord_{x'} g = ord_{x'}(F(σ)/σ_j^d)
- d · ord_i(σ_a/σ_j)`.  The first term is `0` for `x' ≠ x` (as `q x' ∈ Δ ⇒ x' ∈ Γ ⇒ x' = x`,
both of codimension one), and is `n = ord_x (q^*(F/x_j^d)) ≥ 1` for `x' = x` (when `x` is
non-exceptional; `n > 0` as `F/x_j^d` is a nonzero element of the maximal ideal of
`O_{ℙ,q x}`, `q^*` local, `O_{X',x}` a DVR).  Hence `ord_{x'} g = n δ_{x x'} - d H₀(i)`.
(Existential in `H₀` to avoid defining `div σ_a`.) -/
theorem exists_function_vertical_relation [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral X'] [IsLocallyNoetherian X']
    (hX : NPVar X k f) (hG : IsGraphClosure σ f X' p q) (hB : IsCodimTwo (baseLocus σ))
    (x : CodimOne X') (y : projectiveSpaceOver m (Spec (.of k))) (hy : coheight y = 1)
    (hxy : closure {x.1} = q ⁻¹' closure {y}) :
    ∃ H₀ : Div X, HasDivClass L H₀ ∧ ∃ (n : ℕ) (a : ℤ) (g : X'.functionField), 0 < n ∧ g ≠ 0 ∧
      ∀ (x' : CodimOne X') (i : CodimOne X), p x'.1 = i.1 →
        X'.ord g x'.1 = (n : ℤ) * primeDiv x x' - a * H₀ i :=
  exists_function_vertical_relation_core hX hG hB x y hy hxy

/-- Every codimension-one point of `X` has a codimension-one preimage in `X'`
(`p` is an isomorphism over `X ∖ B`, and `B` has codimension `≥ 2`). -/
theorem exists_codimOne_preimage (hG : IsGraphClosure σ f X' p q) (hB : IsCodimTwo (baseLocus σ))
    (i : CodimOne X) : ∃ i' : CodimOne X', p i'.1 = i.1 := by
  haveI := hG.isIso_over
  have hi : i.1 ∈ (baseFreeOpen σ : Set X) := by
    intro h
    have := hB.2 i.1 h
    rw [i.2] at this
    norm_num at this
  set U := baseFreeOpen σ with hU
  let u0 : (U : Scheme) := ⟨i.1, hi⟩
  let v : (p ⁻¹ᵁ U : Scheme) := (inv (p ∣_ U)).base u0
  have hv : (p ∣_ U).base v = u0 := by
    have := congrArg (fun g => g.base u0) (IsIso.inv_hom_id (p ∣_ U))
    simp only [Scheme.Hom.comp_base, TopCat.comp_app, Scheme.Hom.id_base, TopCat.id_app] at this
    exact this
  have hz : p ((p ⁻¹ᵁ U).ι.base v) = i.1 := by
    have := congrArg (fun g => g.base v) (morphismRestrict_ι p U)
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at this
    rw [← this, hv]; rfl
  refine ⟨⟨(p ⁻¹ᵁ U).ι.base v, ?_⟩, hz⟩
  rw [coheight_eq_of_isOpenImmersion (p ⁻¹ᵁ U).ι, ← coheight_eq_of_isOpenImmersion (p ∣_ U), hv,
    ← coheight_eq_of_isOpenImmersion U.ι]
  exact i.2

/-- **(V2) The pull-back of a prime divisor of `ℙᵐ` pushes forward to a multiple of `H` modulo
principal divisors.**  Let `Δ = closure {y}` be a prime divisor of `ℙᵐ` with `q⁻¹ Δ = Γ`
irreducible, `Γ = closure {x}`.  `Δ` is Cartier on `ℙᵐ`, so `q^*Δ` is an effective Cartier divisor
on `X'` with support `Γ`, i.e. `q^*Δ = e Γ` with `e ≥ 1`.  `Δ ∼ d·{x₀ = 0}` in `Pic ℙᵐ = ℤ`, hence
`e Γ ∼ d q^*{x₀ = 0}` on `X'`.  Push forward by `p` (`cl_graph_kernel`, `p` is an isomorphism in
codimension one): `p_* q^*{x₀=0}` is the divisor of the section `σ₀` (they agree off the
exceptional locus `p⁻¹ B`, `B` of codimension `≥ 2`; some `σᵢ ≠ 0` since `B` has codimension
`≥ 2`), whose class is that of `L`, i.e. `H` (`hH`).  So `e p_*Γ ∼ d H`. -/
theorem goodMod_pushDiv_primeDiv [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral X'] [IsLocallyNoetherian X']
    (hX : NPVar X k f) (hG : IsGraphClosure σ f X' p q) (hB : IsCodimTwo (baseLocus σ))
    (H : Div X) (hH : HasDivClass L H)
    (x : CodimOne X') (y : projectiveSpaceOver m (Spec (.of k))) (hy : coheight y = 1)
    (hxy : closure {x.1} = q ⁻¹' closure {y}) :
    GoodMod H (pushDiv p (primeDiv x)) := by
  obtain ⟨H₀, hH₀, n, a, g, hn, hg0, hg⟩ :=
    exists_function_vertical_relation hX hG hB x y hy hxy
  have hprinc : IsPrincipal X (pushDiv p (divisorOf g)) :=
    (cl_graph_kernel σ hG hB).1 _ ⟨g, hg0, fun x => rfl⟩
  have heq : pushDiv p (divisorOf g) = n • pushDiv p (primeDiv x) - a • H₀ := by
    funext i
    obtain ⟨i', hi'⟩ := exists_codimOne_preimage hG hB i
    have h : ∃ i' : CodimOne X', p i'.1 = i.1 := ⟨i', hi'⟩
    rw [pushDiv_apply_of _ _ h, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, pushDiv_apply_of _ _ h]
    simp only [divisorOf, nsmul_eq_mul, smul_eq_mul]
    exact hg _ i h.choose_spec
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hlin : IsPrincipal X (H₀ - H) := KLOS.HasDivClass.linEquiv hH₀ hH
  refine ⟨n, a, hn, ?_⟩
  have h2 : n • pushDiv p (primeDiv x) - a • H =
      (n • pushDiv p (primeDiv x) - a • H₀) + a • (H₀ - H) := by
    rw [smul_sub]; abel
  rw [h2, ← heq]
  exact hprinc.add (isPrincipal_zsmul' hlin a)

/-- **Vertical divisors outside `T` are torsion modulo `H`** (assembly of V0–V2). -/
theorem goodMod_pushDiv_of_not_mem_range [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral X'] [IsLocallyNoetherian X']
    (hX : NPVar X k f) (hG : IsGraphClosure σ f X' p q) (hB : IsCodimTwo (baseLocus σ))
    {U T : Scheme.{u}} (j : U ⟶ Pn k m) {π : T ⟶ U} (hS : SettingPn k m U T j π)
    (e : Pn k m ≅ projectiveSpaceOver m (Spec (.of k)))
    (ιT : T ⟶ X') (hιT : IsOpenImmersion ιT) (hcomm : ιT ≫ q = π ≫ j ≫ e.hom)
    (hirr : ∀ y : projectiveSpaceOver m (Spec (.of k)), coheight y = 1 →
      IsIrreducible (q ⁻¹' closure {y}))
    (H : Div X) (hH : HasDivClass L H) (G : Div X')
    (hGs : ∀ x : CodimOne X', G x ≠ 0 → x.1 ∉ Set.range ιT.base) :
    GoodMod H (pushDiv p G) := by
  have hfin := finite_codimOne_not_mem_range hG j hS ιT hιT
  have hGS : ∀ x, G x ≠ 0 → x ∈ hfin.toFinset := fun x hx =>
    hfin.mem_toFinset.2 (hGs x hx)
  have hsum : pushDiv p G = ∑ x ∈ hfin.toFinset, G x • pushDiv p (primeDiv x) := by
    have h1 := eq_sum_primeDiv G hfin.toFinset hGS
    have h2 : ∀ (S : Finset (CodimOne X')), pushDiv p (∑ x ∈ S, G x • primeDiv x) =
        ∑ x ∈ S, G x • pushDiv p (primeDiv x) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using pushDiv_zero
      | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pushDiv_add,
          pushDiv_zsmul, ih]
    rw [← h2, ← h1]
  rw [hsum]
  refine GoodMod.sum _ _ fun x hx => GoodMod.zsmul ?_ _
  have hx' : x.1 ∉ Set.range ιT.base := hfin.mem_toFinset.1 hx
  obtain ⟨y, hy, hxy⟩ := exists_preimage_divisor hG j hS e ιT hιT hcomm hirr x hx'
  exact goodMod_pushDiv_primeDiv hX hG hB H hH x y hy hxy

/-- **(b2) corrected.**  `exists_multiple_linEquiv_hyperplane` of `Kernel.lean` with the two
missing hypotheses `hDfin` (a Weil divisor has finite support; principal divisors do, so the
conclusion is false for `D'` of infinite support) and `hirr` (preimages of prime divisors of `ℙᵐ`
irreducible; holds for general `σ` by `irreducible_fibre_over_divisor`; without it the statement
fails, see the counterexample in the module docstring).  `hPic` and `hD'` are not needed. -/
theorem exists_multiple_linEquiv_hyperplane' [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral X'] [IsLocallyNoetherian X']
    (hX : NPVar X k f) (hG : IsGraphClosure σ f X' p q) (hB : IsCodimTwo (baseLocus σ))
    {U T : Scheme.{u}} (j : U ⟶ Pn k m) {π : T ⟶ U} (hS : SettingPn k m U T j π)
    (e : Pn k m ≅ projectiveSpaceOver m (Spec (.of k)))
    (ιT : T ⟶ X') (hιT : IsOpenImmersion ιT) (hcomm : ιT ≫ q = π ≫ j ≫ e.hom)
    (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x)
    (u : RatPt (j ≫ Pn.toSpec k m)) (hu : SpecKerTorsion π u.1)
    [IsIntegral (fibre π u.1)] [IsLocallyNoetherian (fibre π u.1)]
    [IsClosedImmersion (fibreι π u.1 ≫ ιT)]
    (hirr : ∀ y : projectiveSpaceOver m (Spec (.of k)), coheight y = 1 →
      IsIrreducible (q ⁻¹' closure {y}))
    (H : Div X) (hH : HasDivClass L H)
    (D' : Div X') (hDfin : D'.IsFin)
    (hξD : (fibreι π u.1 ≫ ιT) (genericPoint (fibre π u.1)) ∉ D'.supp)
    (hD : IsPrincipal (fibre π u.1) (restrictDiv (fibreι π u.1 ≫ ιT) D')) :
    ∃ (n : ℕ) (a : ℤ), 0 < n ∧ IsPrincipal X (n • pushDiv p D' - a • H) := by
  obtain ⟨n₀, hn₀, g, hg0, hg⟩ :=
    exists_principal_multiple_on_T j hS e ιT hιT hcomm u hu D' hDfin hξD hD
  set G : Div X' := n₀ • D' - divisorOf g with hGdef
  have hGs : ∀ x : CodimOne X', G x ≠ 0 → x.1 ∉ Set.range ιT.base := by
    intro x hx hxT
    apply hx
    have := hg x hxT
    show (n₀ • D') x - X'.ord g x.1 = 0
    rw [this, Pi.smul_apply, nsmul_eq_mul, sub_self]
  obtain ⟨n, a, hn, hpr⟩ :=
    goodMod_pushDiv_of_not_mem_range hX hG hB j hS e ιT hιT hcomm hirr H hH G hGs
  have hprinc : IsPrincipal X (pushDiv p (divisorOf g)) :=
    (cl_graph_kernel σ hG hB).1 _ ⟨g, hg0, fun x => rfl⟩
  refine ⟨n * n₀, a, Nat.mul_pos hn hn₀, ?_⟩
  have h1 : n₀ • pushDiv p D' = pushDiv p G + pushDiv p (divisorOf g) := by
    rw [hGdef, pushDiv_sub, ← pushDiv_nsmul]; abel
  have h2 : (n * n₀) • pushDiv p D' - a • H =
      (n • pushDiv p G - a • H) + n • pushDiv p (divisorOf g) := by
    rw [mul_smul, h1, smul_add]; abel
  rw [h2]
  exact hpr.add (isPrincipal_nsmul' hprinc n)

end Main

end KLOS.Ji

end
