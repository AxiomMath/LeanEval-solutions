module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.AmpleCartier
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Ample
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.HyperplaneVal
public import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle

set_option maxSynthPendingDepth 3

/-!
# `IsAmpleDiv H ⇒` a multiple of `H` is linearly equivalent to a `IsBasisAmple` divisor
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.BasisAmple

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- Uniform version of `IsAmpleDiv (H)` on a quasi-compact scheme: a single exponent
`N ≥ 1` works for every point, both for the Cartier property of `N · [H]` and for the affine
open complements. -/
theorem exists_ample_data_div [CompactSpace X] (H : Div X)
    (hH : IsAmpleDiv H) :
    ∃ N : ℕ, 1 ≤ N ∧
      (∀ x : X, ∃ g : X.functionField, g ≠ 0 ∧
        ∀ y : CodimOne X, x ∈ closure {y.1} → X.ord g y.1 = N * H y) ∧
      (∀ x : X, ∃ f : X.functionField, f ≠ 0 ∧ 0 ≤ divisorOf f + N • H ∧
        ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
          (U : Set X) = (Div.supp (divisorOf f + N • H))ᶜ) := by
  choose n hn f hf0 hfpos U hUaff hxU hUeq using hH
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  have hN1 : 1 ≤ ∏ x ∈ t, n x := Nat.one_le_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun x _ => by have := hn x; omega)
  refine ⟨∏ x ∈ t, n x, hN1, fun x' => ?_, fun x' => ?_⟩
  all_goals
    obtain ⟨i, hit, hx'⟩ := by simpa using ht (Set.mem_univ x')
    have hdvd : n i ∣ ∏ x ∈ t, n x := Finset.dvd_prod_of_mem n hit
    obtain ⟨k, hk⟩ := hdvd
    have hnpos : 0 < n i := hn i
    have hkdiv : (∏ x ∈ t, n x) / n i = k := by rw [hk, Nat.mul_div_cancel_left _ hnpos]
    have hkpos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, mul_zero] at hk; omega
      · exact h0
    have hx'c : x' ∈ (Div.supp (divisorOf (f i) + n i • H))ᶜ := by
      rw [← hUeq i]; exact hx'
  · refine ⟨((f i)⁻¹) ^ ((∏ x ∈ t, n x) / n i), pow_ne_zero _ (inv_ne_zero (hf0 i)),
      fun y hy => ?_⟩
    have h1 := ord_eq_of_mem_ampleOpen hx'c y hy
    rw [ord_pow (inv_ne_zero (hf0 i)), ord_inv (hf0 i), h1, hkdiv, hk]
    push_cast
    ring
  · refine ⟨(f i) ^ ((∏ x ∈ t, n x) / n i), pow_ne_zero _ (hf0 i), ?_, U i, hUaff i, hx', ?_⟩
    · intro y
      have h0 := hfpos i y
      simp only [Pi.add_apply, divisorOf, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
        Pi.mul_apply, Pi.natCast_apply, Pi.zero_apply] at h0 ⊢
      rw [ord_pow (hf0 i), hkdiv, hk]
      push_cast
      nlinarith
    · rw [hUeq i]
      congr 1
      ext z
      simp only [Div.supp, Set.mem_iUnion, Function.mem_support, exists_prop]
      refine exists_congr fun y => and_congr_left fun _ => ?_
      have hval : (divisorOf (f i ^ ((∏ x ∈ t, n x) / n i)) + (∏ x ∈ t, n x) • H) y =
          k * (divisorOf (f i) + n i • H) y := by
        simp only [Pi.add_apply, divisorOf, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
          Pi.mul_apply, Pi.natCast_apply]
        rw [ord_pow (hf0 i), hkdiv, hk]
        push_cast
        ring
      rw [hval]
      have : (k : ℤ) ≠ 0 := by omega
      exact (mul_ne_zero_iff_left this).symm


/-- Two codimension-one points, one in the closure of the other, coincide. -/
theorem eq_of_mem_closure_codimOne {Z W : CodimOne X} (h : W.1 ∈ closure {Z.1}) : W = Z := by
  by_contra hne
  have hs : Z.1 ⤳ W.1 := specializes_iff_mem_closure.mpr h
  have hne' : W.1 ≠ Z.1 := fun h' => hne (Subtype.ext h')
  have hle : W.1 ≤ Z.1 := hs
  have hlt : W.1 < Z.1 := lt_of_le_not_ge hle (fun h' => hne' (hs.antisymm h').symm.eq)
  have := Order.coheight_strictAnti hlt (by rw [Z.2]; exact ENat.coe_lt_top 1)
  rw [Z.2, W.2] at this
  exact lt_irrefl _ this

theorem mem_supp_iff' {E : Div X} {x : X} :
    x ∈ E.supp ↔ ∃ Z : CodimOne X, E Z ≠ 0 ∧ x ∈ closure {Z.1} := by
  simp only [Div.supp, Set.mem_iUnion, Function.mem_support, exists_prop]

theorem codimOne_mem_supp_iff {E : Div X} {Z : CodimOne X} : Z.1 ∈ E.supp ↔ E Z ≠ 0 := by
  rw [mem_supp_iff']
  constructor
  · rintro ⟨W, hW, hmem⟩
    rw [eq_of_mem_closure_codimOne hmem]; exact hW
  · intro h
    exact ⟨Z, h, subset_closure rfl⟩

theorem mem_open_of_mem_closure {U : TopologicalSpace.Opens X} {y c : X} (hy : y ∈ U)
    (h : y ∈ closure {c}) : c ∈ U :=
  (specializes_iff_mem_closure.mpr h).mem_open U.isOpen hy

theorem codimOne_mem_iff {F : Div X} {U : TopologicalSpace.Opens X}
    (hU : (U : Set X) = (F.supp)ᶜ) (Z : CodimOne X) : Z.1 ∈ U ↔ F Z = 0 := by
  have : Z.1 ∈ (U : Set X) ↔ Z.1 ∈ (F.supp)ᶜ := by rw [hU]
  simpa [codimOne_mem_supp_iff] using this

theorem finite_ord_ne_zero [CompactSpace X] (a : X.functionField) :
    {Z : CodimOne X | X.ord a Z.1 ≠ 0}.Finite := by
  have h := Stacks.Chow.locallyFiniteSupport_ord X a
  choose V hV hfin using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover V (fun x _ => hV x)
  have hfin' : {z : X | X.ord a z ≠ 0}.Finite := by
    refine (Set.Finite.biUnion t.finite_toSet fun x _ => hfin x).subset fun z hz => ?_
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (ht.2 (Set.mem_univ z))
    exact Set.mem_iUnion₂.mpr ⟨x, hx, hzx, hz⟩
  exact Set.Finite.of_finite_image (hfin'.subset (by rintro _ ⟨Z, hZ, rfl⟩; exact hZ))
    Subtype.val_injective.injOn

theorem exists_pole_bound [CompactSpace X] (a : X.functionField) :
    ∃ B : ℕ, ∀ Z : CodimOne X, -X.ord a Z.1 ≤ B := by
  have hfin := finite_ord_ne_zero a
  refine ⟨∑ Z ∈ hfin.toFinset, (X.ord a Z.1).natAbs, fun Z => ?_⟩
  by_cases hZ : X.ord a Z.1 = 0
  · rw [hZ, neg_zero]; exact Int.natCast_nonneg _
  · have hmem : Z ∈ hfin.toFinset := by simpa using hZ
    have := Finset.single_le_sum (f := fun Z : CodimOne X => (X.ord a Z.1).natAbs)
      (fun _ _ => Nat.zero_le _) hmem
    omega

/-- The key local step of `exists_basisAmple_of_isAmpleDiv`: inside an affine `U = X ∖ Supp F`
and for `y ∈ O ∩ U`, a section of `r (div f₀ + N H)` has `y` in the complement of its support and
that complement inside `O`. -/
theorem exists_member [CompactSpace X] {H : Div X} {N : ℕ} {f₀ : X.functionField}
    (hf₀ : f₀ ≠ 0) {f : X.functionField} (hf0 : f ≠ 0) (hfpos : 0 ≤ divisorOf f + N • H)
    {U : TopologicalSpace.Opens X} (hUaff : IsAffineOpen U)
    (hUeq : (U : Set X) = (Div.supp (divisorOf f + N • H))ᶜ) {y : X} (hy : y ∈ U)
    {O : TopologicalSpace.Opens X} (hyO : y ∈ O) :
    ∃ (r : ℕ) (E : Div X), 1 ≤ r ∧ E.IsEffective ∧
      LinEquiv X E (r • (divisorOf f₀ + N • H)) ∧ y ∉ E.supp ∧ (E.supp)ᶜ ⊆ (O : Set X) := by
  set F : Div X := divisorOf f + N • H with hF
  obtain ⟨a, haO, hya⟩ := hUaff.exists_basicOpen_le ⟨y, hyO⟩ hy
  haveI : Nonempty U := ⟨⟨y, hy⟩⟩
  set aK := X.germToFunctionField U a with haK
  have hgerm : ∀ w (hw : w ∈ U), algebraMap (X.presheaf.stalk w) X.functionField
      (X.presheaf.germ U w hw a) = aK := fun w hw => X.algebraMap_germ_eq_germToFunctionField hw a
  have hloc : ∀ w (hw : w ∈ U), aK ∈ loc w := fun w hw => hgerm w hw ▸ algebraMap_mem_loc _ _
  have hunit : ∀ w (hw : w ∈ U), IsUnit (X.presheaf.germ U w hw a) → IsUnitAt w aK := by
    intro w hw hu
    have hne : X.presheaf.germ U w hw a ≠ 0 := hu.ne_zero
    rw [← hgerm w hw]
    exact (isUnitAt_algebraMap_iff hne).2 hu
  have hya' : IsUnit (X.presheaf.germ U y hy a) := (X.mem_basicOpen a y hy).1 hya
  have haK0 : aK ≠ 0 := by
    rw [← hgerm y hy]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hya'.ne_zero
  have hnn : ∀ Z : CodimOne X, Z.1 ∈ U → 0 ≤ X.ord aK Z.1 := fun Z hZ =>
    ord_nonneg_of_mem_loc Z.2 (hloc _ hZ)
  have hFZ : ∀ Z : CodimOne X, Z.1 ∈ U ↔ F Z = 0 := codimOne_mem_iff hUeq
  obtain ⟨B, hB⟩ := exists_pole_bound aK
  have hE_in : ∀ Z : CodimOne X, Z.1 ∈ U →
      X.ord aK Z.1 + ((B + 1 : ℕ) : ℤ) * F Z = X.ord aK Z.1 := fun Z hZ => by
    rw [(hFZ Z).1 hZ]; ring
  have hE_out : ∀ Z : CodimOne X, Z.1 ∉ U → 1 ≤ X.ord aK Z.1 + ((B + 1 : ℕ) : ℤ) * F Z := by
    intro Z hZ
    have h1 := hB Z
    have h3 : F Z ≠ 0 := fun h => hZ ((hFZ Z).2 h)
    have h4 : 0 ≤ F Z := hfpos Z
    have h5 : 1 ≤ F Z := by omega
    have : ((B + 1 : ℕ) : ℤ) ≤ ((B + 1 : ℕ) : ℤ) * F Z := by nlinarith
    simp only [Nat.cast_add, Nat.cast_one] at this ⊢
    omega
  refine ⟨B + 1, fun Z => X.ord aK Z.1 + (B + 1 : ℕ) * F Z, by omega, ?_, ?_, ?_, ?_⟩
  · -- effective
    intro Z
    have h1 := hB Z
    by_cases hZ : Z.1 ∈ U
    · have := (hFZ Z).1 hZ
      have h2 := hnn Z hZ
      simp only [this, mul_zero, add_zero]; exact h2
    · have h3 : F Z ≠ 0 := fun h => hZ ((hFZ Z).2 h)
      have h4 : 0 ≤ F Z := hfpos Z
      have h5 : 1 ≤ F Z := by omega
      have : ((B + 1 : ℕ) : ℤ) ≤ ((B + 1 : ℕ) : ℤ) * F Z := by nlinarith
      simp only [Nat.cast_add, Nat.cast_one] at this ⊢
      omega
  · -- linear equivalence
    refine ⟨aK * f ^ (B + 1) * ((f₀ ^ (B + 1))⁻¹),
      mul_ne_zero (mul_ne_zero haK0 (pow_ne_zero _ hf0)) (inv_ne_zero (pow_ne_zero _ hf₀)),
      fun Z => ?_⟩
    have e1 := Scheme.ord_mul (x := Z.1) (mul_ne_zero haK0 (pow_ne_zero (B + 1) hf0))
      (inv_ne_zero (pow_ne_zero (B + 1) hf₀))
    have e2 := Scheme.ord_mul (x := Z.1) haK0 (pow_ne_zero (B + 1) hf0)
    rw [e1, e2, ord_inv (pow_ne_zero _ hf₀), ord_pow hf0, ord_pow hf₀]
    simp only [hF, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, divisorOf, nsmul_eq_mul,
      smul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    ring
  · -- `y ∉ supp`
    rw [mem_supp_iff']
    rintro ⟨Z, hZ, hyZ⟩
    have hZU : Z.1 ∈ U := mem_open_of_mem_closure hy hyZ
    rw [hE_in Z hZU] at hZ
    have hu := hunit y hy hya'
    have hu' : IsUnitAt Z.1 aK := ⟨loc_mono hyZ hu.1, loc_mono hyZ hu.2⟩
    exact hZ (ord_eq_zero_of_isUnitAt hu')
  · -- support complement inside `O`
    intro w hw
    have hnot : ∀ Z : CodimOne X, w ∈ closure {Z.1} →
        X.ord aK Z.1 + ((B + 1 : ℕ) : ℤ) * F Z = 0 := by
      intro Z hZ
      by_contra hne
      exact hw (mem_supp_iff'.2 ⟨Z, hne, hZ⟩)
    have hwU : w ∈ U := by
      by_contra hwU
      have hwF : w ∈ F.supp := by
        have : w ∉ (U : Set X) := hwU
        rw [hUeq] at this
        simpa using this
      obtain ⟨Z, hZ, hwZ⟩ := mem_supp_iff'.1 hwF
      have hZU : Z.1 ∉ U := fun h => hZ ((hFZ Z).1 h)
      have := hE_out Z hZU
      rw [hnot Z hwZ] at this
      omega
    apply haO
    rw [X.mem_basicOpen a w hwU]
    by_contra hnu
    have hnu' : ¬ IsUnitAt w aK := by
      intro h
      have hne : X.presheaf.germ U w hwU a ≠ 0 := by
        intro h0
        apply haK0
        rw [← hgerm w hwU, h0, map_zero]
      rw [← hgerm w hwU] at h
      exact hnu ((isUnitAt_algebraMap_iff hne).1 h)
    obtain ⟨c, hc1, hwc, hcloc, hcnu⟩ := exists_coheight_one_of_not_isUnitAt (hloc w hwU) haK0 hnu'
    have hcU : c ∈ U := mem_open_of_mem_closure hwU hwc
    have hne : X.ord aK c ≠ 0 := fun h0 => hcnu ((ord_eq_zero_iff_isUnitAt hc1 hcloc haK0).1 h0)
    have := hnot ⟨c, hc1⟩ hwc
    rw [hE_in ⟨c, hc1⟩ hcU] at this
    exact hne this

theorem isClosed_supp_of_local [CompactSpace X] {E : Div X}
    (h : ∀ x : X, ∃ U : TopologicalSpace.Opens X, x ∈ U ∧ ∃ g : X.functionField, g ≠ 0 ∧
      ∀ Z : CodimOne X, Z.1 ∈ U → E Z = X.ord g Z.1) : IsClosed E.supp := by
  choose U hxU g hg0 hg using h
  have hfin : ∀ x, {Z : CodimOne X | E Z ≠ 0 ∧ Z.1 ∈ U x}.Finite := fun x =>
    (finite_ord_ne_zero (g x)).subset fun Z ⟨hZ, hZU⟩ => by
      change X.ord (g x) Z.1 ≠ 0
      rw [← hg x Z hZU]; exact hZ
  have hlf : LocallyFinite (fun Z : {Z : CodimOne X // E Z ≠ 0} => closure ({Z.1.1} : Set X)) := by
    intro x
    refine ⟨U x, (U x).isOpen.mem_nhds (hxU x), ?_⟩
    refine ((hfin x).preimage Subtype.val_injective.injOn (s := {Z : CodimOne X | E Z ≠ 0 ∧ Z.1 ∈ U x})).subset ?_
    rintro ⟨Z, hZ⟩ ⟨w, hw1, hw2⟩
    exact ⟨hZ, mem_open_of_mem_closure hw2 hw1⟩
  have heq : E.supp = ⋃ Z : {Z : CodimOne X // E Z ≠ 0}, closure ({Z.1.1} : Set X) := by
    ext w
    rw [mem_supp_iff']
    simp only [Set.mem_iUnion, Subtype.exists, exists_prop]
  rw [heq]
  exact hlf.isClosed_iUnion fun _ => isClosed_closure

theorem supp_nsmul' (E : Div X) {d : ℕ} (hd : 1 ≤ d) : (d • E).supp = E.supp := by
  ext w
  rw [mem_supp_iff', mem_supp_iff']
  refine exists_congr fun Z => and_congr_left fun _ => ?_
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  simp only [Pi.smul_apply, nsmul_eq_mul, ne_eq, mul_eq_zero, hd0, false_or]

/-- `IsAmpleDiv H` on a compact scheme gives a basis-ample divisor linearly equivalent to a
multiple of `H`. -/
theorem exists_basisAmple_aux [CompactSpace X] (H : Div X) (hH : IsAmpleDiv H) :
    ∃ (m : ℕ) (E : Div X), 1 ≤ m ∧ IsBasisAmple X E ∧ LinEquiv X E (m • H) ∧ IsQCartier E := by
  obtain ⟨N, hN, hcart, hdata⟩ := exists_ample_data_div H hH
  obtain ⟨f₀, hf₀0, hf₀pos, -⟩ := hdata (genericPoint X)
  have hE₀lin : LinEquiv X (divisorOf f₀ + N • H) (N • H) :=
    ⟨f₀, hf₀0, fun Z => by simp [divisorOf]⟩
  refine ⟨N, divisorOf f₀ + N • H, hN, ⟨hf₀pos, ?_, ?_⟩, hE₀lin, ?_⟩
  · -- base-point freeness
    intro m hm x
    obtain ⟨f, hf0, hfpos, U, hUaff, hxU, hUeq⟩ := hdata x
    refine ⟨⟨m • (divisorOf f + N • H), ?_, ?_⟩, ?_⟩
    · intro Z
      simpa using mul_nonneg (Int.natCast_nonneg m) (hfpos Z)
    · refine ⟨(f / f₀) ^ m, pow_ne_zero _ (div_ne_zero hf0 hf₀0), fun Z => ?_⟩
      rw [ord_pow (div_ne_zero hf0 hf₀0), div_eq_mul_inv, Scheme.ord_mul hf0 (inv_ne_zero hf₀0),
        ord_inv hf₀0]
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, divisorOf, nsmul_eq_mul, smul_eq_mul,
        Pi.mul_apply, Pi.natCast_apply]
      ring
    · show x ∉ (m • (divisorOf f + N • H)).supp
      rw [supp_nsmul' _ hm, ← Set.mem_compl_iff, ← hUeq]
      exact hxU
  · -- basis property
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨m, hm, E', rfl⟩
      refine (isClosed_supp_of_local ?_).isOpen_compl
      intro x
      obtain ⟨f, hf0, hfpos, U, hUaff, hxU, hUeq⟩ := hdata x
      obtain ⟨h, hh0, hh⟩ := E'.2.2
      refine ⟨U, hxU, h * f₀ ^ m * (f ^ m)⁻¹,
        mul_ne_zero (mul_ne_zero hh0 (pow_ne_zero _ hf₀0)) (inv_ne_zero (pow_ne_zero _ hf0)),
        fun Z hZ => ?_⟩
      have hF0 := (codimOne_mem_iff hUeq Z).1 hZ
      have h1 := hh Z
      rw [Scheme.ord_mul (mul_ne_zero hh0 (pow_ne_zero _ hf₀0)) (inv_ne_zero (pow_ne_zero _ hf0)),
        Scheme.ord_mul hh0 (pow_ne_zero _ hf₀0), ord_inv (pow_ne_zero _ hf0), ord_pow hf₀0,
        ord_pow hf0]
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, divisorOf, nsmul_eq_mul, smul_eq_mul,
        Pi.mul_apply, Pi.natCast_apply] at h1 hF0 ⊢
      nlinarith
    · intro y O hy hO
      obtain ⟨f, hf0, hfpos, U, hUaff, hyU, hUeq⟩ := hdata y
      obtain ⟨r, E, hr, heff, hlin, hyE, hEO⟩ :=
        exists_member (N := N) hf₀0 hf0 hfpos hUaff hUeq hyU (O := ⟨O, hO⟩) hy
      exact ⟨_, ⟨r, hr, ⟨E, heff, hlin⟩, rfl⟩, hyE, hEO⟩
  · -- Q-Cartier
    refine ⟨1, one_pos, fun x => ?_⟩
    obtain ⟨g, hg0, hg⟩ := hcart x
    refine ⟨f₀ * g, mul_ne_zero hf₀0 hg0, fun y hxy => ?_⟩
    rw [Scheme.ord_mul hf₀0 hg0, hg y hxy, one_smul]
    simp [divisorOf]

end KLOS.BasisAmple

end
