module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Vanishing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Ample
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingGeom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingAway
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingHartogs

set_option maxSynthPendingDepth 3

/-!
# Charts `X ∖ supp (div f + mD)` of an ample divisor (KLOS EF-15)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField]

/-- `X ∖ supp (div f + m D)`. -/
def nvLocus (D : Div X) (m : ℕ) (f : X.functionField) : Set X := (divisorOf f + m • D).suppᶜ

theorem mem_nvLocus_iff {D : Div X} {m : ℕ} {f : X.functionField} {x : X} :
    x ∈ nvLocus D m f ↔ ∀ y : CodimOne X, x ∈ closure {y.1} → (divisorOf f + m • D) y = 0 := by
  simp only [nvLocus, Set.mem_compl_iff, mem_supp_iff, not_exists, not_and]
  exact ⟨fun h y hy => by_contra fun h0 => h y h0 hy, fun h y h0 hy => h0 (h y hy)⟩

theorem supp_nsmul (E : Div X) {n : ℕ} (hn : 1 ≤ n) : (n • E).supp = E.supp := by
  have hd0 : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have : Function.support (n • E) = Function.support E := by
    ext y
    simp only [Function.mem_support, Pi.smul_apply, nsmul_eq_mul, ne_eq]
    show ¬ ((n : ℤ) * E y = 0) ↔ _
    simp only [mul_eq_zero, hd0, false_or]
  unfold Div.supp
  rw [this]

variable (D : Div X)

theorem divisorOf_mul_sr {f g : X.functionField} (hf : f ≠ 0) (hg : g ≠ 0) :
    divisorOf (f * g) = divisorOf f + divisorOf g := by
  funext y; exact Scheme.ord_mul hf hg

theorem nsmul_apply' (m : ℕ) (E : Div X) (c : CodimOne X) : (m • E) c = (m : ℤ) * E c := by
  simp [Pi.smul_apply]

theorem divisorOf_pow {f : X.functionField} (hf : f ≠ 0) (n : ℕ) :
    divisorOf (f ^ n) = n • divisorOf f := by
  induction n with
  | zero => funext y; simp [divisorOf, ord_one]
  | succ n ih => rw [pow_succ, divisorOf_mul_sr (pow_ne_zero n hf) hf, ih, succ_nsmul]

theorem divisorOf_inv {f : X.functionField} (hf : f ≠ 0) : divisorOf f⁻¹ = -divisorOf f := by
  funext y; exact ord_inv hf y.1

theorem eff_of_mem_L (hκ : IsConstantField X κ) {E : Div X} {f : X.functionField} (hf0 : f ≠ 0) (hf : f ∈ L κ E) :
    Div.IsEffective (divisorOf f + E) := ((mem_L κ hκ).1 hf).resolve_left hf0

theorem nvLocus_mul (hκ : IsConstantField X κ) {m n : ℕ} {f g : X.functionField} (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hf : f ∈ L κ (m • D)) (hg : g ∈ L κ (n • D)) :
    nvLocus D (m + n) (f * g) = nvLocus D m f ∩ nvLocus D n g := by
  have hEf := eff_of_mem_L (κ := κ) hκ hf0 hf
  have hEg := eff_of_mem_L (κ := κ) hκ hg0 hg
  have hsum : divisorOf (f * g) + (m + n) • D =
      (divisorOf f + m • D) + (divisorOf g + n • D) := by
    rw [divisorOf_mul_sr hf0 hg0, add_nsmul]; abel
  have key : ∀ y, (divisorOf (f * g) + (m + n) • D) y =
      (divisorOf f + m • D) y + (divisorOf g + n • D) y := fun y => by rw [hsum]; rfl
  ext x
  simp only [Set.mem_inter_iff, mem_nvLocus_iff, key]
  constructor
  · intro h
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · have := h y hy; have := hEf y; have := hEg y; omega
    · have := h y hy; have := hEf y; have := hEg y; omega
  · rintro ⟨h1, h2⟩ y hy
    rw [h1 y hy, h2 y hy]; rfl

theorem nvLocus_pow {m : ℕ} {f : X.functionField} (hf0 : f ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    nvLocus D (k * m) (f ^ k) = nvLocus D m f := by
  have : divisorOf (f ^ k) + (k * m) • D = k • (divisorOf f + m • D) := by
    rw [divisorOf_pow hf0, smul_add, mul_smul]
  unfold nvLocus
  rw [this, supp_nsmul _ hk]

theorem ord_eq_of_mem_nvLocus {n : ℕ} {g : X.functionField} {x : X} (hx : x ∈ nvLocus D n g)
    (y : CodimOne X) (hy : x ∈ closure {y.1}) : X.ord g y.1 = -((n • D) y) := by
  have := mem_nvLocus_iff.1 hx y hy
  simp only [Pi.add_apply, divisorOf] at this
  omega

/-- On `X ∖ supp (div g + nD)`, `f ∈ L(mD)` vanishes at `x` iff `f^n / g^m` is a nonunit. -/
theorem mem_nvLocus_iff_isUnit (hκ : IsConstantField X κ) {m n : ℕ} (hn : 1 ≤ n) {f g : X.functionField}
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hf : f ∈ L κ (m • D)) {x : X} (hx : x ∈ nvLocus D n g)
    (c : X.presheaf.stalk x)
    (hc : algebraMap (X.presheaf.stalk x) X.functionField c = f ^ n * (g ^ m)⁻¹) :
    x ∈ nvLocus D m f ↔ IsUnit c := by
  have hu0 : (g ^ m)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero m hg0)
  have hfn0 : f ^ n ≠ 0 := pow_ne_zero n hf0
  have hu : ∀ y : CodimOne X, x ∈ closure {y.1} → X.ord (g ^ m)⁻¹ y.1 = ((n * m) • D) y := by
    intro y hy
    have h1 := ord_eq_of_mem_nvLocus D hx y hy
    have e1 : divisorOf (g ^ m)⁻¹ y = -((m : ℤ) * X.ord g y.1) := by
      rw [divisorOf_inv (pow_ne_zero m hg0), divisorOf_pow hg0]
      simp [divisorOf]
    have e2 : ((n * m) • D) y = (n : ℤ) * m * D y := by
      simp [Pi.smul_apply]
    have e3 : (n • D) y = (n : ℤ) * D y := by simp [Pi.smul_apply]
    change divisorOf (g ^ m)⁻¹ y = _
    rw [e1, e2, h1, e3]; ring
  have hfeff : Div.IsEffective (divisorOf (f ^ n) + (n * m) • D) := by
    have : divisorOf (f ^ n) + (n * m) • D = n • (divisorOf f + m • D) := by
      rw [divisorOf_pow hf0, smul_add, mul_smul]
    rw [this]
    intro y
    simpa using mul_nonneg (Int.natCast_nonneg n) (eff_of_mem_L (κ := κ) hκ hf0 hf y)
  have key := mem_supp_iff_exists_mem_maximalIdeal hu0 hu hfn0 hfeff
  have hsupp : (divisorOf (f ^ n) + (n * m) • D).supp = (divisorOf f + m • D).supp := by
    have : divisorOf (f ^ n) + (n * m) • D = n • (divisorOf f + m • D) := by
      rw [divisorOf_pow hf0, smul_add, mul_smul]
    rw [this, supp_nsmul _ hn]
  have : x ∈ (divisorOf f + m • D).supp ↔ c ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    rw [← hsupp, key]
    constructor
    · rintro ⟨c', hc', e⟩
      have : c' = c := algebraMap_stalk_injective x (by rw [e, hc])
      rwa [← this]
    · intro h; exact ⟨c, h, hc⟩
  rw [nvLocus, Set.mem_compl_iff, this, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem codimOne_eq_of_mem_closure {y y' : X} (hy : coheight y = 1) (hy' : coheight y' = 1)
    (h : y ∈ closure ({y'} : Set X)) : y = y' := by
  have hle : y ≤ y' := Scheme.le_iff_specializes.2 (specializes_iff_mem_closure.2 h)
  by_contra hne
  have hnle : ¬ y' ≤ y := fun h' =>
    hne (((Scheme.le_iff_specializes.1 h').antisymm (Scheme.le_iff_specializes.1 hle)).eq)
  have hlt : y < y' := lt_of_le_not_ge hle hnle
  have := coheight_strictAnti hlt (by rw [hy']; exact WithTop.coe_lt_top _)
  rw [hy, hy'] at this
  exact absurd this (lt_irrefl _)

theorem exists_of_linSys (hκ : IsConstantField X κ) {n : ℕ} (E : LinSys X (n • D)) :
    ∃ g : X.functionField, g ≠ 0 ∧ g ∈ L κ (n • D) ∧ E.1 = divisorOf g + n • D := by
  obtain ⟨g, hg0, hg⟩ := E.2.2
  have hE : E.1 = divisorOf g + n • D := by
    funext y
    have := hg y
    simp only [Pi.sub_apply] at this
    simp only [Pi.add_apply, divisorOf]
    omega
  refine ⟨g, hg0, ?_, hE⟩
  rw [mem_L κ hκ]
  right
  rw [← hE]; exact E.2.1

theorem exists_nv_point (hκ : IsConstantField X κ) (hD : IsBasisAmple X D) {n : ℕ} (hn : 1 ≤ n)
    (x : X) : ∃ g : X.functionField, g ≠ 0 ∧ g ∈ L κ (n • D) ∧ x ∈ nvLocus D n g := by
  obtain ⟨E, hE⟩ := hD.2.1 n hn x
  obtain ⟨g, hg0, hg, hEg⟩ := exists_of_linSys D hκ E
  refine ⟨g, hg0, hg, ?_⟩
  rw [nvLocus, ← hEg]; exact hE

theorem exists_nv_subset (hκ : IsConstantField X κ) (hD : IsBasisAmple X D) {x : X}
    {W : Set X} (hW : IsOpen W) (hx : x ∈ W) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ g : X.functionField, g ≠ 0 ∧ g ∈ L κ (n • D) ∧ x ∈ nvLocus D n g ∧
      nvLocus D n g ⊆ W := by
  obtain ⟨U, ⟨n, hn, E, rfl⟩, hxU, hUW⟩ := hD.2.2.exists_subset_of_mem_open hx hW
  obtain ⟨g, hg0, hg, hEg⟩ := exists_of_linSys D hκ E
  refine ⟨n, hn, g, hg0, hg, ?_, ?_⟩ <;> rw [nvLocus, ← hEg]
  · exact hxU
  · exact hUW

theorem isOpen_nvLocus_pos (hκ : IsConstantField X κ) (hD : IsBasisAmple X D) {n : ℕ} (hn : 1 ≤ n)
    {g : X.functionField} (hg0 : g ≠ 0) (hg : g ∈ L κ (n • D)) : IsOpen (nvLocus D n g) :=
  hD.2.2.isOpen ⟨n, hn, toLinSys κ hκ (n • D) ⟨g, hg⟩ (fun h => hg0 (congrArg Subtype.val h)), rfl⟩

theorem ord_ratio_nonneg (hκ : IsConstantField X κ) {m n : ℕ} {f g : X.functionField}
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hf : f ∈ L κ (m • D)) {y : X} (hy : coheight y = 1)
    (hyg : y ∈ nvLocus D n g) : 0 ≤ X.ord (f ^ n * (g ^ m)⁻¹) y := by
  have hf' := eff_of_mem_L (κ := κ) hκ hf0 hf ⟨y, hy⟩
  have hg' := ord_eq_of_mem_nvLocus D hyg ⟨y, hy⟩ (subset_closure rfl)
  have h1 : X.ord (f ^ n * (g ^ m)⁻¹) y = (n : ℤ) * X.ord f y - (m : ℤ) * X.ord g y := by
    have e0 : X.ord (f ^ n * (g ^ m)⁻¹) y = divisorOf (f ^ n * (g ^ m)⁻¹) ⟨y, hy⟩ := rfl
    rw [e0, divisorOf_mul_sr (pow_ne_zero n hf0) (inv_ne_zero (pow_ne_zero m hg0)),
      Pi.add_apply, divisorOf_pow hf0, divisorOf_inv (pow_ne_zero m hg0), divisorOf_pow hg0]
    rw [Pi.neg_apply, nsmul_apply', nsmul_apply']
    show (n : ℤ) * X.ord f y + -((m : ℤ) * X.ord g y) = _
    ring
  rw [h1]
  rw [Pi.add_apply, nsmul_apply'] at hf'
  rw [nsmul_apply'] at hg'
  have hf'' : 0 ≤ X.ord f y + (m : ℤ) * D ⟨y, hy⟩ := hf'
  have h2 := mul_nonneg (Nat.cast_nonneg n : (0 : ℤ) ≤ n) hf''
  rw [hg']
  nlinarith

/-- `X ∖ supp (div f + mD)` as an open subscheme, given that it is open. -/
def nvOpen (D : Div X) (n : ℕ) (g : X.functionField) (h : IsOpen (nvLocus D n g)) : X.Opens :=
  ⟨nvLocus D n g, h⟩

theorem exists_basicOpen_eq (hκ : IsConstantField X κ) {m n : ℕ} (hn : 1 ≤ n)
    {f g : X.functionField} (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hf : f ∈ L κ (m • D))
    (hg : g ∈ L κ (n • D)) (hop : IsOpen (nvLocus D n g)) (hne : (nvLocus D n g).Nonempty) :
    ∃ s : Γ(X, nvOpen D n g hop), (X.basicOpen s : Set X) = nvLocus D n g ∩ nvLocus D m f := by
  haveI : Nonempty (nvOpen D n g hop) := by
    obtain ⟨x, hx⟩ := hne; exact ⟨⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := exists_section_of_ord_nonneg (nvOpen D n g hop) (f ^ n * (g ^ m)⁻¹)
    (fun y hy hy1 => ord_ratio_nonneg D hκ hf0 hg0 hf hy1 hy)
  refine ⟨s, ?_⟩
  ext x
  constructor
  · intro hx
    have hxU : x ∈ nvOpen D n g hop := X.basicOpen_le s hx
    refine ⟨hxU, ?_⟩
    have hx' : x ∈ X.basicOpen s := hx
    rw [Scheme.mem_basicOpen _ s x hxU] at hx'
    refine (mem_nvLocus_iff_isUnit D hκ hn hf0 hg0 hf hxU (X.presheaf.germ _ x hxU s) ?_).2 hx'
    rw [Scheme.algebraMap_germ_eq_germToFunctionField, hs]
  · rintro ⟨hxU, hxf⟩
    have hxU' : x ∈ nvOpen D n g hop := hxU
    show x ∈ X.basicOpen s
    rw [Scheme.mem_basicOpen _ s x hxU']
    refine (mem_nvLocus_iff_isUnit D hκ hn hf0 hg0 hf hxU (X.presheaf.germ _ x hxU' s) ?_).1 hxf
    rw [Scheme.algebraMap_germ_eq_germToFunctionField, hs]

/-- The affine opens `X ∖ supp (div g + nD)` form a basis. -/
theorem exists_affine_nv_subset (hκ : IsConstantField X κ) (hD : IsBasisAmple X D) {x : X}
    {W : X.Opens} (hx : x ∈ W) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ g : X.functionField, g ≠ 0 ∧ g ∈ L κ (n • D) ∧
      ∃ hop : IsOpen (nvLocus D n g), IsAffineOpen (nvOpen D n g hop) ∧ x ∈ nvLocus D n g ∧
        nvLocus D n g ⊆ W := by
  obtain ⟨h, hh0, hh, hxh⟩ := exists_nv_point D hκ hD (n := 1) le_rfl x
  have hhop := isOpen_nvLocus_pos D hκ hD (n := 1) le_rfl hh0 hh
  obtain ⟨V, hVaff, hxV, hVsub⟩ := exists_isAffineOpen_mem_and_subset
    (U := nvOpen D 1 h hhop ⊓ W) ⟨hxh, hx⟩
  obtain ⟨n, hn, g, hg0, hg, hxg, hgV⟩ := exists_nv_subset D hκ hD V.isOpen hxV
  have hgop := isOpen_nvLocus_pos D hκ hD hn hg0 hg
  obtain ⟨s, hs⟩ := exists_basicOpen_eq D hκ (m := n) (n := 1) le_rfl hg0 hh0 hg hh hhop
    ⟨x, hxh⟩
  have hVle : V ≤ nvOpen D 1 h hhop := fun z hz => (hVsub hz).1
  refine ⟨n, hn, g, hg0, hg, hgop, ?_, hxg, fun z hz => (hVsub (hgV hz)).2⟩
  have e : nvOpen D n g hgop =
      X.basicOpen (X.presheaf.map (homOfLE hVle).op s) := by
    apply TopologicalSpace.Opens.ext
    rw [Scheme.basicOpen_res]
    show nvLocus D n g = ((V ⊓ X.basicOpen s : X.Opens) : Set X)
    ext z
    simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe]
    constructor
    · intro hz
      have hzV := hgV hz
      have : z ∈ (X.basicOpen s : Set X) := by
        rw [hs]; exact ⟨hVle hzV, hz⟩
      exact ⟨hzV, this⟩
    · rintro ⟨hzV, hzs⟩
      have : z ∈ nvLocus D 1 h ∩ nvLocus D n g := by rw [← hs]; exact hzs
      exact this.2
  rw [e]
  exact hVaff.basicOpen _

theorem one_le_of_not_mem_nvLocus (hκ : IsConstantField X κ) {n : ℕ} {g : X.functionField}
    (hg0 : g ≠ 0) (hg : g ∈ L κ (n • D)) (c : CodimOne X) (hc : c.1 ∉ nvLocus D n g) :
    1 ≤ (divisorOf g + n • D) c := by
  rw [mem_nvLocus_iff] at hc
  push Not at hc
  obtain ⟨c', hcl, hne⟩ := hc
  have : c = c' := Subtype.ext (codimOne_eq_of_mem_closure c.2 c'.2 hcl)
  subst this
  have := eff_of_mem_L (κ := κ) hκ hg0 hg c
  omega

theorem exists_pow_mem_of_section [CompactSpace X] (hκ : IsConstantField X κ) {n : ℕ}
    {g : X.functionField} (hg0 : g ≠ 0) (hg : g ∈ L κ (n • D)) (hop : IsOpen (nvLocus D n g))
    (y : X.functionField)
    [Nonempty (nvOpen D n g hop)]
    (hy : ∃ s : Γ(X, nvOpen D n g hop), X.germToFunctionField (nvOpen D n g hop) s = y) :
    ∃ k : ℕ, y * g ^ k ∈ L κ ((k • n) • D) := by
  by_cases hy0 : y = 0
  · exact ⟨0, by simp [hy0]⟩
  obtain ⟨s, hs⟩ := hy
  have hnn : ∀ c : CodimOne X, c.1 ∈ nvLocus D n g → 0 ≤ X.ord y c.1 := by
    intro c hc
    have hc' : c.1 ∈ nvOpen D n g hop := hc
    refine (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord c.2 hy0).1 ⟨X.presheaf.germ (nvOpen D n g hop) c.1 hc' s, ?_⟩
    rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (U := nvOpen D n g hop), hs]
  have hfin : {c : CodimOne X | divisorOf y c ≠ 0}.Finite :=
    IsPrincipal.finite_support (X := X) (D := divisorOf y) ⟨y, hy0, fun x => rfl⟩
  refine ⟨∑ c ∈ hfin.toFinset, (divisorOf y c).natAbs, ?_⟩
  set k := ∑ c ∈ hfin.toFinset, (divisorOf y c).natAbs with hk
  have hgk : g ^ k ≠ 0 := pow_ne_zero _ hg0
  rw [mem_L κ hκ]
  right
  intro c
  have e1 : (divisorOf (y * g ^ k) + (k • n) • D) c =
      divisorOf y c + (k : ℤ) * (divisorOf g + n • D) c := by
    rw [divisorOf_mul_sr hy0 hgk, divisorOf_pow hg0]
    simp only [Pi.add_apply, nsmul_apply', smul_eq_mul]
    push_cast
    ring
  rw [e1]
  by_cases hc : c.1 ∈ nvLocus D n g
  · have h0 : (divisorOf g + n • D) c = 0 := mem_nvLocus_iff.1 hc c (subset_closure rfl)
    rw [h0]
    have := hnn c hc
    change 0 ≤ divisorOf y c at this
    omega
  · have h1 := one_le_of_not_mem_nvLocus D hκ hg0 hg c hc
    by_cases hS : divisorOf y c = 0
    · rw [hS]; positivity
    · have hmem : c ∈ hfin.toFinset := by simpa using hS
      have hle : (divisorOf y c).natAbs ≤ k :=
        Finset.single_le_sum (f := fun c => (divisorOf y c).natAbs) (fun _ _ => Nat.zero_le _) hmem
      have : -(divisorOf y c) ≤ (k : ℤ) := by omega
      nlinarith

theorem exists_section_of_pow_mem (hκ : IsConstantField X κ) {n : ℕ}
    {g : X.functionField} (hg0 : g ≠ 0) (hg : g ∈ L κ (n • D)) (hop : IsOpen (nvLocus D n g))
    [Nonempty (nvOpen D n g hop)] (y : X.functionField) (k : ℕ)
    (hk : y * g ^ k ∈ L κ ((k • n) • D)) :
    ∃ s : Γ(X, nvOpen D n g hop), X.germToFunctionField (nvOpen D n g hop) s = y := by
  by_cases hy0 : y = 0
  · exact ⟨0, by simp [hy0]⟩
  refine exists_section_of_ord_nonneg (nvOpen D n g hop) y (fun c hc hc1 => ?_)
  have hgk : g ^ k ≠ 0 := pow_ne_zero _ hg0
  have h1 := eff_of_mem_L (κ := κ) hκ (mul_ne_zero hy0 hgk) hk ⟨c, hc1⟩
  have e1 : (divisorOf (y * g ^ k) + (k • n) • D) ⟨c, hc1⟩ =
      divisorOf y ⟨c, hc1⟩ + (k : ℤ) * (divisorOf g + n • D) ⟨c, hc1⟩ := by
    rw [divisorOf_mul_sr hy0 hgk, divisorOf_pow hg0]
    simp only [Pi.add_apply, nsmul_apply', smul_eq_mul]
    push_cast
    ring
  have h0 : (divisorOf g + n • D) ⟨c, hc1⟩ = 0 := mem_nvLocus_iff.1 hc ⟨c, hc1⟩ (subset_closure rfl)
  rw [e1, h0] at h1
  simpa [divisorOf] using h1

/-- (EF-15) For an affine `X ∖ supp (div g + nD)`, its ring of sections is the degree-0
localization of the section ring at `g`. -/
theorem section_iff [CompactSpace X] (hκ : IsConstantField X κ) {n : ℕ}
    {g : X.functionField} (hg0 : g ≠ 0) (hg : g ∈ L κ (n • D)) (hop : IsOpen (nvLocus D n g))
    [Nonempty (nvOpen D n g hop)] (y : X.functionField) :
    (∃ s : Γ(X, nvOpen D n g hop), X.germToFunctionField (nvOpen D n g hop) s = y) ↔
      ∃ k : ℕ, y * g ^ k ∈ L κ ((k • n) • D) :=
  ⟨exists_pow_mem_of_section D hκ hg0 hg hop y, fun ⟨k, hk⟩ =>
    exists_section_of_pow_mem D hκ hg0 hg hop y k hk⟩

end KLOS

end
