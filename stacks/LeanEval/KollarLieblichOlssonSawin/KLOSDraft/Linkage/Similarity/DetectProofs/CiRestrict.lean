module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs

set_option maxSynthPendingDepth 3

/-!
# Restriction of divisors to a Lefschetz-good subscheme (glue for `detectsLinSim_of_lefGoodSet`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Order

universe u

namespace KLOS.Lsim

namespace CiR

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

variable {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X)

theorem mem_supp_iff (D : Div X) (x : X) :
    x ∈ D.supp ↔ ∃ y : CodimOne X, D y ≠ 0 ∧ x ∈ closure {y.1} := by
  simp only [Div.supp, Set.mem_iUnion, Function.mem_support]
  exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ => ⟨y, hy, h⟩⟩

theorem ξ_specializes (w : Zs) : ι (genericPoint Zs) ⤳ ι w :=
  (genericPoint_specializes w).map ι.continuous

theorem mem_closure_of_mem_closure_ξ {y : X} {w : Zs}
    (h : ι (genericPoint Zs) ∈ closure {y}) : ι w ∈ closure {y} :=
  ((ξ_specializes ι w).mem_closed isClosed_closure h)

/-- Units of the stalk at `ξ` realising a rational function with no zeros/poles through `ξ`. -/
theorem exists_unit_of_orders [IsNormal X] (D : Div X) (hξ : ι (genericPoint Zs) ∉ D.supp)
    (w : Zs) (f : X.functionField) (hf0 : f ≠ 0)
    (hf : ∀ y : CodimOne X, ι w ∈ closure {y.1} → X.ord f y.1 = D y) :
    ∃ g : X.presheaf.stalk (ι (genericPoint Zs)), IsUnit g ∧ stalkToFunctionField _ g = f := by
  have h0 : ∀ y : CodimOne X, ι (genericPoint Zs) ∈ closure {y.1} → X.ord f y.1 = 0 := by
    intro y hy
    rw [hf y (mem_closure_of_mem_closure_ξ ι hy)]
    by_contra hne
    exact hξ ((mem_supp_iff D _).2 ⟨y, hne, hy⟩)
  have hmem : ∀ z : X.functionField, z ≠ 0 → (∀ y : CodimOne X,
      ι (genericPoint Zs) ∈ closure {y.1} → 0 ≤ X.ord z y.1) →
      z ∈ (algebraMap (X.presheaf.stalk (ι (genericPoint Zs))) X.functionField).range := by
    intro z hz H
    refine Scheme.mem_range_algebraMap_stalk_of_forall_coheight_eq_one _ fun y hy hyx => ?_
    exact (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy hz).2
      (H ⟨y, hy⟩ (specializes_iff_mem_closure.1 hyx))
  obtain ⟨g1, hg1⟩ := hmem f hf0 fun y hy => (h0 y hy).ge
  obtain ⟨g2, hg2⟩ := hmem f⁻¹ (inv_ne_zero hf0) fun y hy => by
    rw [ord_inv hf0, h0 y hy]; simp
  have hmul : g1 * g2 = 1 := by
    apply (IsFractionRing.injective (X.presheaf.stalk (ι (genericPoint Zs))) X.functionField)
    rw [map_mul, map_one]
    change algebraMap _ _ g1 * algebraMap _ _ g2 = 1
    rw [hg1, hg2, mul_inv_cancel₀ hf0]
  exact ⟨g1, ⟨⟨g1, g2, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩, hg1⟩

theorem stf_injective {Y : Scheme.{u}} [IsIntegral Y] (x : Y) :
    Function.Injective (stalkToFunctionField x) :=
  IsFractionRing.injective (Y.presheaf.stalk x) Y.functionField

theorem stf_ne_zero {Y : Scheme.{u}} [IsIntegral Y] {x : Y} {a : Y.presheaf.stalk x} (ha : a ≠ 0) :
    stalkToFunctionField x a ≠ 0 := fun h => ha (stf_injective x (by rw [h, map_zero]))

section DVR

variable {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]

/-- In the DVR `𝒪_{Y,w}` (`w` of codimension one), an element has order `0` iff it is a unit. -/
theorem ord_stalk_eq_zero_iff {w : Y} (hw : coheight w = 1) {a : Y.presheaf.stalk w} (ha : a ≠ 0) :
    Y.ord (stalkToFunctionField w a) w = 0 ↔ IsUnit a := by
  have ha' := stf_ne_zero ha
  have hnn : 0 ≤ Y.ord (stalkToFunctionField w a) w :=
    (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hw ha').1 ⟨a, rfl⟩
  constructor
  · intro h0
    have hinv : (stalkToFunctionField w a)⁻¹ ∈
        (algebraMap (Y.presheaf.stalk w) Y.functionField).range := by
      refine (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hw (inv_ne_zero ha')).2 ?_
      rw [ord_inv ha', h0]; simp
    obtain ⟨b, hb⟩ := hinv
    have hmul : a * b = 1 := by
      apply stf_injective w
      rw [map_mul, map_one]
      change stalkToFunctionField w a * algebraMap _ _ b = 1
      rw [hb, mul_inv_cancel₀ ha']
    exact ⟨⟨a, b, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
  · intro hu
    obtain ⟨u, rfl⟩ := hu
    have h1 := stf_ne_zero (u.ne_zero)
    have h2 := stf_ne_zero (u⁻¹.ne_zero)
    have hsum : Y.ord (stalkToFunctionField w ↑u) w + Y.ord (stalkToFunctionField w ↑u⁻¹) w = 0 := by
      rw [← Scheme.ord_mul h1 h2, ← map_mul]
      simp [ord_one]
    have hnn2 : 0 ≤ Y.ord (stalkToFunctionField w ↑u⁻¹) w :=
      (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hw h2).1 ⟨_, rfl⟩
    omega

theorem ord_stalk_pos {w : Y} (hw : coheight w = 1) {a : Y.presheaf.stalk w} (ha : a ≠ 0)
    (hna : ¬ IsUnit a) : 0 < Y.ord (stalkToFunctionField w a) w := by
  have hnn : 0 ≤ Y.ord (stalkToFunctionField w a) w :=
    (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hw (stf_ne_zero ha)).1 ⟨a, rfl⟩
  have hne : Y.ord (stalkToFunctionField w a) w ≠ 0 := fun h => hna ((ord_stalk_eq_zero_iff hw ha).1 h)
  omega

end DVR

theorem stf_specializes {Y : Scheme.{u}} [IsIntegral Y] {x x' : Y} (h : x ⤳ x') (a : Y.presheaf.stalk x') :
    stalkToFunctionField x (Y.presheaf.stalkSpecializes h a) = stalkToFunctionField x' a := by
  unfold stalkToFunctionField
  rw [← CommRingCat.comp_apply, Y.presheaf.stalkSpecializes_comp]


section Img

variable [IsNormal X] [IsClosedImmersion ι]

theorem exists_lift (w : Zs) (g : X.presheaf.stalk (ι (genericPoint Zs))) (hg0 : g ≠ 0)
    (hord : ∀ y : CodimOne X, ι w ∈ closure {y.1} → 0 ≤ X.ord (stalkToFunctionField _ g) y.1) :
    ∃ h : X.presheaf.stalk (ι w), X.presheaf.stalkSpecializes (ξ_specializes ι w) h = g := by
  have hz : stalkToFunctionField _ g ≠ 0 := stf_ne_zero hg0
  have hmem : stalkToFunctionField _ g ∈
      (algebraMap (X.presheaf.stalk (ι w)) X.functionField).range := by
    refine Scheme.mem_range_algebraMap_stalk_of_forall_coheight_eq_one _ fun y hy hyx => ?_
    exact (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy hz).2
      (hord ⟨y, hy⟩ (specializes_iff_mem_closure.1 hyx))
  obtain ⟨h, hh⟩ := hmem
  refine ⟨h, stf_injective _ ?_⟩
  rw [stf_specializes]
  exact hh

theorem img_spec (w : Zs) (h : X.presheaf.stalk (ι w)) :
    (ι.stalkMap (genericPoint Zs)).hom (X.presheaf.stalkSpecializes (ξ_specializes ι w) h) =
      Zs.presheaf.stalkSpecializes (genericPoint_specializes w) ((ι.stalkMap w).hom h) := by
  have := Scheme.Hom.stalkSpecializes_stalkMap ι (genericPoint Zs) w (genericPoint_specializes w)
  exact congrArg (fun f => f.hom h) this

theorem spec_injective (w : Zs) :
    Function.Injective (X.presheaf.stalkSpecializes (ξ_specializes ι w)) := by
  intro a b hab
  apply stf_injective (ι w)
  have := congrArg (stalkToFunctionField (X := X) (ι (genericPoint Zs))) hab
  rwa [stf_specializes, stf_specializes] at this

/-- Stalk-wise value at `w` of the image of `g ∈ 𝒪_{X,ξ}` in `K(Zs)`. -/
def vz (w : Zs) (g : X.presheaf.stalk (ι (genericPoint Zs))) : ℤ :=
  Zs.ord ((ι.stalkMap (genericPoint Zs)).hom g : Zs.functionField) w

/-- `g` is a local equation of `D` at `w`: a unit of `𝒪_{X,ξ}` with the orders of `D`. -/
def IsLocEq (D : Div X) (w : Zs) (g : X.presheaf.stalk (ι (genericPoint Zs))) : Prop :=
  IsUnit g ∧ ∀ y : CodimOne X, ι w ∈ closure {y.1} → X.ord (stalkToFunctionField _ g) y.1 = D y

theorem img_ne_zero {g : X.presheaf.stalk (ι (genericPoint Zs))} (hg : IsUnit g) :
    ((ι.stalkMap (genericPoint Zs)).hom g : Zs.functionField) ≠ 0 :=
  (hg.map (ι.stalkMap (genericPoint Zs)).hom).ne_zero

theorem ord_unit_eq_zero [IsNormal X] (x : X) (h : X.presheaf.stalk x) (hu : IsUnit h)
    (y : CodimOne X) (hy : x ∈ closure {y.1}) : X.ord (stalkToFunctionField x h) y.1 = 0 := by
  have hsp : y.1 ⤳ x := specializes_iff_mem_closure.2 hy
  have hu' : IsUnit (X.presheaf.stalkSpecializes hsp h) := hu.map (X.presheaf.stalkSpecializes hsp).hom
  rw [← stf_specializes hsp]
  exact (ord_stalk_eq_zero_iff y.2 hu'.ne_zero).2 hu'

section Val

variable [IsNormal Zs]

/-- A unit of `𝒪_{X,ξ}` all of whose orders at the divisors through `ι w` vanish becomes a unit of
`𝒪_{Zs,w}`: its image in `K(Zs)` has order `0` at `w`. -/
theorem vz_unit_zero (w : CodimOne Zs) {u : X.presheaf.stalk (ι (genericPoint Zs))} (hu : IsUnit u)
    (hord : ∀ y : CodimOne X, ι w.1 ∈ closure {y.1} → X.ord (stalkToFunctionField _ u) y.1 = 0) :
    vz ι w.1 u = 0 := by
  obtain ⟨u', rfl⟩ := hu
  have hord' : ∀ y : CodimOne X, ι w.1 ∈ closure {y.1} →
      X.ord (stalkToFunctionField _ (↑u'⁻¹ : X.presheaf.stalk (ι (genericPoint Zs)))) y.1 = 0 := by
    intro y hy
    have h1 := stf_ne_zero (u'.ne_zero)
    have h2 := stf_ne_zero (u'⁻¹.ne_zero)
    have := Scheme.ord_mul (x := y.1) h2 h1
    rw [← map_mul, Units.inv_mul, map_one, ord_one, hord y hy] at this
    omega
  obtain ⟨h, hh⟩ := exists_lift ι w.1 _ u'.ne_zero fun y hy => (hord y hy).ge
  obtain ⟨h', hh'⟩ := exists_lift ι w.1 _ u'⁻¹.ne_zero fun y hy => (hord' y hy).ge
  have hmul : h * h' = 1 := by
    apply spec_injective ι w.1
    rw [map_mul, hh, hh', map_one, Units.mul_inv]
  have hunit : IsUnit h := ⟨⟨h, h', hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
  have ha : IsUnit ((ι.stalkMap w.1).hom h) := hunit.map _
  unfold vz
  rw [← hh, img_spec]
  exact (ord_stalk_eq_zero_iff w.2 ha.ne_zero).2 ha

theorem vz_eq (D : Div X) (w : CodimOne Zs) {g1 g2 : X.presheaf.stalk (ι (genericPoint Zs))}
    (h1 : IsLocEq ι D w.1 g1) (h2 : IsLocEq ι D w.1 g2) : vz ι w.1 g1 = vz ι w.1 g2 := by
  obtain ⟨u2, rfl⟩ := h2.1
  set u : X.presheaf.stalk (ι (genericPoint Zs)) := g1 * ↑u2⁻¹ with hu
  have hug : g1 = u * ↑u2 := by rw [hu, mul_assoc, Units.inv_mul, mul_one]
  have huu : IsUnit u := h1.1.mul (u2⁻¹).isUnit
  have hord : ∀ y : CodimOne X, ι w.1 ∈ closure {y.1} →
      X.ord (stalkToFunctionField _ u) y.1 = 0 := by
    intro y hy
    have := Scheme.ord_mul (x := y.1) (stf_ne_zero huu.ne_zero) (stf_ne_zero u2.ne_zero)
    rw [← map_mul, ← hug, h1.2 y hy, h2.2 y hy] at this
    omega
  have h0 := vz_unit_zero ι w huu hord
  unfold vz at h0 ⊢
  rw [hug, map_mul, Scheme.ord_mul (img_ne_zero ι huu) (img_ne_zero ι u2.isUnit), h0, zero_add]

theorem restrictDiv_eq (D : Div X) (w : CodimOne Zs) {g : X.presheaf.stalk (ι (genericPoint Zs))}
    (hg : IsLocEq ι D w.1 g) : restrictDiv ι D w = vz ι w.1 g := by
  unfold restrictDiv
  rw [dif_pos ⟨g, hg⟩]
  exact vz_eq ι D w (Classical.choose_spec (⟨g, hg⟩ : ∃ g, IsLocEq ι D w.1 g)) hg

theorem IsLocEq.mul {D1 D2 : Div X} {w : Zs} {g1 g2 : X.presheaf.stalk (ι (genericPoint Zs))}
    (h1 : IsLocEq ι D1 w g1) (h2 : IsLocEq ι D2 w g2) : IsLocEq ι (D1 + D2) w (g1 * g2) := by
  refine ⟨h1.1.mul h2.1, fun y hy => ?_⟩
  rw [map_mul, Scheme.ord_mul (stf_ne_zero h1.1.ne_zero) (stf_ne_zero h2.1.ne_zero), h1.2 y hy,
    h2.2 y hy]
  rfl

theorem IsLocEq.inv {D : Div X} {w : Zs} {u : (X.presheaf.stalk (ι (genericPoint Zs)))ˣ}
    (h : IsLocEq ι D w ↑u) : IsLocEq ι (-D) w ↑u⁻¹ := by
  refine ⟨(u⁻¹).isUnit, fun y hy => ?_⟩
  have h1 := stf_ne_zero u.ne_zero
  have h2 := stf_ne_zero u⁻¹.ne_zero
  have := Scheme.ord_mul (x := y.1) h2 h1
  rw [← map_mul, Units.inv_mul, map_one, ord_one, h.2 y hy] at this
  show _ = -D y
  omega

theorem IsLocEq.pow {D : Div X} {w : Zs} {g : X.presheaf.stalk (ι (genericPoint Zs))}
    (h : IsLocEq ι D w g) (n : ℕ) : IsLocEq ι (n • D) w (g ^ n) := by
  induction n with
  | zero =>
    refine ⟨by rw [pow_zero]; exact isUnit_one, fun y hy => ?_⟩
    simp [ord_one]
  | succ n ih =>
    have := ih.mul ι h
    rw [pow_succ]
    convert this using 1
    rw [succ_nsmul]

theorem vz_mul (w : CodimOne Zs) {g1 g2 : X.presheaf.stalk (ι (genericPoint Zs))}
    (h1 : IsUnit g1) (h2 : IsUnit g2) : vz ι w.1 (g1 * g2) = vz ι w.1 g1 + vz ι w.1 g2 := by
  unfold vz
  rw [map_mul, Scheme.ord_mul (img_ne_zero ι h1) (img_ne_zero ι h2)]

theorem vz_pow (w : CodimOne Zs) {g : X.presheaf.stalk (ι (genericPoint Zs))}
    (h : IsUnit g) (n : ℕ) : vz ι w.1 (g ^ n) = n * vz ι w.1 g := by
  induction n with
  | zero => simp [vz, ord_one]
  | succ n ih => rw [pow_succ, vz_mul ι w (h.pow n) h, ih]; push_cast; ring

theorem vz_inv (w : CodimOne Zs) (u : (X.presheaf.stalk (ι (genericPoint Zs)))ˣ) :
    vz ι w.1 ↑u⁻¹ = - vz ι w.1 ↑u := by
  have := vz_mul ι w u⁻¹.isUnit u.isUnit
  rw [Units.inv_mul] at this
  have h1 : vz ι w.1 (1 : X.presheaf.stalk (ι (genericPoint Zs))) = 0 := by simp [vz, ord_one]
  omega

theorem exists_locEq [IsNormal X] (D : Div X) (hξ : ι (genericPoint Zs) ∉ D.supp) (w : Zs)
    (hC : IsCartierAt D (ι w)) : ∃ g, IsLocEq ι D w g := by
  obtain ⟨f, hf0, hf⟩ := hC
  obtain ⟨g, hg, hgf⟩ := exists_unit_of_orders ι D hξ w f hf0 hf
  exact ⟨g, hg, fun y hy => by rw [hgf]; exact hf y hy⟩

theorem vz_pos (D : Div X) (hD : ∀ y, 0 ≤ D y) (w : CodimOne Zs)
    {g : X.presheaf.stalk (ι (genericPoint Zs))} (hg : IsLocEq ι D w.1 g)
    (y₀ : CodimOne X) (hy₀ : ι w.1 ∈ closure {y₀.1}) (hpos : 0 < D y₀) : 0 < vz ι w.1 g := by
  obtain ⟨h, hh⟩ := exists_lift ι w.1 g hg.1.ne_zero fun y hy => by rw [hg.2 y hy]; exact hD y
  have hnu : ¬ IsUnit h := by
    intro hu
    have h0 := ord_unit_eq_zero (ι w.1) h hu y₀ hy₀
    have h1 : stalkToFunctionField (ι w.1) h = stalkToFunctionField _ g := by
      rw [← hh, stf_specializes]
    rw [h1, hg.2 y₀ hy₀] at h0
    omega
  have hna : ¬ IsUnit ((ι.stalkMap w.1).hom h) := fun hu => hnu (isUnit_of_map_unit _ _ hu)
  have hne : (ι.stalkMap w.1).hom h ≠ 0 := by
    intro h0
    apply img_ne_zero ι hg.1
    rw [← hh, img_spec, h0, map_zero]
  unfold vz
  rw [← hh, img_spec]
  exact ord_stalk_pos w.2 hne hna

theorem restrictDiv_eq_zero_of_not_mem (D : Div X) (w : CodimOne Zs) (hw : ι w.1 ∉ D.supp) :
    restrictDiv ι D w = 0 := by
  have hl : IsLocEq ι D w.1 (1 : X.presheaf.stalk (ι (genericPoint Zs))) := by
    refine ⟨isUnit_one, fun y hy => ?_⟩
    have : D y = 0 := by
      by_contra hne
      exact hw ((mem_supp_iff D _).2 ⟨y, hne, hy⟩)
    rw [this, map_one, ord_one]
  rw [restrictDiv_eq ι D w hl]
  simp [vz, ord_one]

end Val

end Img

theorem withBot_add_one_ne_self (t : WithBot ℕ∞) (h1 : t ≠ ⊥) (h2 : t ≠ ⊤) : t + 1 ≠ t := by
  induction t using WithBot.recBotCoe with
  | bot => exact absurd rfl h1
  | coe t =>
    induction t using ENat.recTopCoe with
    | top => exact absurd rfl h2
    | coe n =>
      intro h
      have h' : (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) := by
        rw [← h]; norm_cast
      norm_cast at h'
      omega

theorem coheight_ne_one_of_between {Y : Scheme.{u}} [IsIntegral Y] {w wb : Y} (hwb : wb ⤳ w)
    (hne : wb ≠ w) (hη : wb ≠ genericPoint Y) : coheight w ≠ 1 := by
  have h1 : w < wb := lt_of_le_not_ge (Scheme.le_iff_specializes.2 hwb) fun h =>
    hne (((Scheme.le_iff_specializes.1 h).antisymm hwb).eq.symm)
  have h2 : wb < genericPoint Y := lt_of_le_not_ge
    (Scheme.le_iff_specializes.2 (genericPoint_specializes wb)) fun h =>
    hη ((Scheme.le_iff_specializes.1 h).antisymm (genericPoint_specializes wb)).eq
  have a1 := Order.coheight_add_one_le h1
  have a2 := Order.coheight_add_one_le h2
  intro h
  rw [h] at a1
  have a3 : (1 : ℕ∞) ≤ coheight wb := le_trans (by simp) a2
  generalize coheight wb = c at a1 a3
  induction c using ENat.recTopCoe with
  | top => simp at a1
  | coe n =>
    norm_cast at a1 a3
    omega

theorem supp_primeDiv (x : CodimOne X) (p : X) : p ∈ (primeDiv x).supp ↔ p ∈ closure {x.1} := by
  rw [mem_supp_iff]
  constructor
  · rintro ⟨y, hy, hp⟩
    have : y = x := by
      by_contra hne
      exact hy (by simp [primeDiv, Pi.single_apply, hne])
    exact this ▸ hp
  · intro hp
    exact ⟨x, by simp [primeDiv], hp⟩

theorem primeDiv_isFin (x : CodimOne X) : (primeDiv x).IsFin := by
  have : Function.support (primeDiv x) ⊆ {x} := by
    intro y hy
    by_contra hne
    exact hy (by simp [primeDiv, Pi.single_apply, show y ≠ x from hne])
  exact (Set.finite_singleton x).subset this

theorem mem_supp_of_ne {D D1 D2 : Div X} (h : ∀ y, D y ≠ 0 → D1 y ≠ 0 ∨ D2 y ≠ 0) {p : X}
    (hp : p ∈ D.supp) : p ∈ D1.supp ∨ p ∈ D2.supp := by
  obtain ⟨y, hy, hpy⟩ := (mem_supp_iff D p).1 hp
  rcases h y hy with h1 | h2
  · exact Or.inl ((mem_supp_iff D1 p).2 ⟨y, h1, hpy⟩)
  · exact Or.inr ((mem_supp_iff D2 p).2 ⟨y, h2, hpy⟩)

theorem isFin_of_ne {D D1 D2 : Div X} (h : ∀ y, D y ≠ 0 → D1 y ≠ 0 ∨ D2 y ≠ 0) (h1 : D1.IsFin)
    (h2 : D2.IsFin) : D.IsFin := by
  refine (h1.union h2).subset fun y hy => ?_
  exact h y hy

theorem isPrincipal_nsmul {D : Div X} (hD : IsPrincipal X D) (n : ℕ) : IsPrincipal X (n • D) := by
  induction n with
  | zero => simpa using IsPrincipal.zero (X := X)
  | succ n ih => rw [succ_nsmul]; exact ih.add hD

section Main

variable [IsNormal X] {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs]
  (ι : Zs ⟶ X) [IsClosedImmersion ι]

theorem range_eq_closure : Set.range ι = closure {ι (genericPoint Zs)} := by
  ext p
  constructor
  · rintro ⟨w, rfl⟩
    exact specializes_iff_mem_closure.1 (ξ_specializes ι w)
  · intro hp
    exact closure_minimal (t := Set.range ι) (Set.singleton_subset_iff.2 (⟨genericPoint Zs, rfl⟩ : ι (genericPoint Zs) ∈ Set.range ι))
      ι.isClosedEmbedding.isClosed_range hp

theorem ξ_not_mem_closure (hfin : topologicalKrullDim X ≠ ⊤) (x : CodimOne X)
    (hdim : topologicalKrullDim ↥(closure {x.1} ∩ Set.range ι) + 1 =
      topologicalKrullDim ↥(Set.range ι)) : ι (genericPoint Zs) ∉ closure {x.1} := by
  intro h
  have hsub : Set.range ι ⊆ closure {x.1} := by
    rw [range_eq_closure ι]
    exact closure_minimal (Set.singleton_subset_iff.2 h) isClosed_closure
  have heq : closure {x.1} ∩ Set.range ι = Set.range ι := Set.inter_eq_right.2 hsub
  have hd : topologicalKrullDim ↥(closure {x.1} ∩ Set.range ι) =
      topologicalKrullDim ↥(Set.range ι) := by rw [heq]
  rw [hd] at hdim
  have hle := topologicalKrullDim_subspace_le X (Set.range ι)
  have htop : topologicalKrullDim ↥(Set.range ι) ≠ ⊤ := fun h => hfin (top_le_iff.1 (h ▸ hle))
  have hbot : topologicalKrullDim ↥(Set.range ι) ≠ ⊥ := by
    rw [Ne, topologicalKrullDim_eq_bot_iff_isEmpty]
    exact fun hh => hh.false (⟨ι (genericPoint Zs), ⟨_, rfl⟩⟩ : ↥(Set.range ι))
  exact withBot_add_one_ne_self _ hbot htop hdim

theorem isPrincipal_of_restrict_zero [IsNormal Zs] (D : Div X) (h : ∀ w : CodimOne Zs, ι w.1 ∉ D.supp) :
    IsPrincipal Zs (restrictDiv ι D) :=
  ⟨1, one_ne_zero, fun w => by rw [restrictDiv_eq_zero_of_not_mem ι D w (h w)]; exact ord_one _⟩

theorem detects_aux (hfin : topologicalKrullDim X ≠ ⊤) (hlef : LefschetzGoodAux ι)
    (x : CodimOne X) (hne : (closure {x.1} ∩ Set.range ι).Nonempty)
    (hirr : IsIrreducible (closure {x.1} ∩ Set.range ι))
    (hdim : topologicalKrullDim ↥(closure {x.1} ∩ Set.range ι) + 1 =
      topologicalKrullDim ↥(Set.range ι)) : DetectsLinSim (Set.range ι) x := by
  obtain ⟨hZn, hC⟩ := hlef
  haveI : IsNormal Zs := isNormal_of_isNormalScheme hZn
  have hξx := ξ_not_mem_closure ι hfin x hdim
  intro D' hD' hfinD' hsupp
  have hD'nn : ∀ y, 0 ≤ D' y := fun y => hD' y
  have hξD' : ι (genericPoint Zs) ∉ D'.supp := fun h => by
    have : ι (genericPoint Zs) ∈ D'.supp ∩ Set.range ι := ⟨h, ⟨_, rfl⟩⟩
    rw [hsupp] at this
    exact hξx this.1
  have hξDx : ι (genericPoint Zs) ∉ (primeDiv x).supp := fun h => hξx ((supp_primeDiv x _).1 h)
  have hsupp' : ∀ w : Zs, ι w ∈ D'.supp ↔ ι w ∈ closure {x.1} := fun w => by
    constructor
    · intro h
      have : ι w ∈ D'.supp ∩ Set.range ι := ⟨h, ⟨w, rfl⟩⟩
      rw [hsupp] at this
      exact this.1
    · intro h
      have : ι w ∈ closure {x.1} ∩ Set.range ι := ⟨h, ⟨w, rfl⟩⟩
      rw [← hsupp] at this
      exact this.1
  by_cases hcase : ∃ w₀ : CodimOne Zs, ι w₀.1 ∈ closure {x.1}
  · obtain ⟨w₀, hw₀⟩ := hcase
    have hSc : IsClosed (closure {x.1} ∩ Set.range ι) :=
      isClosed_closure.inter ι.isClosedEmbedding.isClosed_range
    obtain ⟨b, hb⟩ := QuasiSober.sober hirr hSc
    have hbS : b ∈ closure {x.1} ∩ Set.range ι := hb.mem
    obtain ⟨wb, hwb⟩ := hbS.2
    have huniq : ∀ w : CodimOne Zs, ι w.1 ∈ closure {x.1} → w.1 = wb := by
      intro w hw
      by_contra hne
      have hwS : ι w.1 ∈ closure {x.1} ∩ Set.range ι := ⟨hw, ⟨_, rfl⟩⟩
      have hbsp : b ⤳ ι w.1 := specializes_iff_mem_closure.2 (by rw [hb.def]; exact hwS)
      have hsp : wb ⤳ w.1 := (ι.isClosedEmbedding.isInducing.specializes_iff).1 (hwb ▸ hbsp)
      have hηne : wb ≠ genericPoint Zs := by
        intro h
        apply hξx
        have : ι wb ∈ closure {x.1} := hwb ▸ hbS.1
        rwa [h] at this
      exact coheight_ne_one_of_between hsp (Ne.symm hne) hηne w.2
    obtain ⟨g1, hg1⟩ := exists_locEq ι D' hξD' w₀.1 ((hC D' hfinD' hξD').1 w₀)
    obtain ⟨g2, hg2⟩ := exists_locEq ι (primeDiv x) hξDx w₀.1
      ((hC _ (primeDiv_isFin x) hξDx).1 w₀)
    obtain ⟨u2, rfl⟩ := hg2.1
    have hDx_nn : ∀ y, 0 ≤ primeDiv x y := fun y => by
      by_cases h : y = x <;> simp [primeDiv, Pi.single_apply, h]
    obtain ⟨y₀, hy₀ne, hy₀⟩ := (mem_supp_iff D' _).1 ((hsupp' w₀.1).2 hw₀)
    have ha : 0 < vz ι w₀.1 g1 :=
      vz_pos ι D' hD'nn w₀ hg1 y₀ hy₀ (lt_of_le_of_ne (hD'nn y₀) (Ne.symm hy₀ne))
    have hc : 0 < vz ι w₀.1 ↑u2 :=
      vz_pos ι (primeDiv x) hDx_nn w₀ hg2 x hw₀ (by simp [primeDiv])
    set ca := (vz ι w₀.1 ↑u2).toNat with hca
    set aa := (vz ι w₀.1 g1).toNat with haa
    set D : Div X := ca • D' + aa • (-(primeDiv x)) with hD
    have hDne : ∀ y, D y ≠ 0 → D' y ≠ 0 ∨ primeDiv x y ≠ 0 := by
      intro y hy
      by_contra hcon
      push Not at hcon
      apply hy
      simp [hD, hcon.1, hcon.2]
    have hloc : IsLocEq ι D w₀.1 (g1 ^ ca * (↑u2⁻¹) ^ aa) :=
      (hg1.pow ι ca).mul ι ((hg2.inv ι).pow ι aa)
    have hvz : vz ι w₀.1 (g1 ^ ca * (↑u2⁻¹) ^ aa) = 0 := by
      rw [vz_mul ι w₀ (hg1.1.pow ca) ((u2⁻¹).isUnit.pow aa), vz_pow ι w₀ hg1.1,
        vz_pow ι w₀ (u2⁻¹).isUnit, vz_inv ι w₀ u2]
      have h1 : (ca : ℤ) = vz ι w₀.1 ↑u2 := Int.toNat_of_nonneg hc.le
      have h2 : (aa : ℤ) = vz ι w₀.1 g1 := Int.toNat_of_nonneg ha.le
      rw [h1, h2]; ring
    have hzero : ∀ w : CodimOne Zs, restrictDiv ι D w = 0 := by
      intro w
      by_cases hw : w.1 = wb
      · have : w = w₀ := Subtype.ext (hw.trans (huniq w₀ hw₀).symm)
        subst this
        rw [restrictDiv_eq ι D w hloc, hvz]
      · apply restrictDiv_eq_zero_of_not_mem
        intro hmem
        rcases mem_supp_of_ne hDne hmem with h | h
        · exact hw (huniq w ((hsupp' w.1).1 h))
        · exact hw (huniq w ((supp_primeDiv x _).1 h))
    have hDfin : D.IsFin := isFin_of_ne hDne hfinD' (primeDiv_isFin x)
    have hξD : ι (genericPoint Zs) ∉ D.supp := fun h => by
      rcases mem_supp_of_ne hDne h with h | h
      · exact hξD' h
      · exact hξDx h
    obtain ⟨m, hm, hmD⟩ := (hC D hDfin hξD).2
      ⟨1, one_ne_zero, fun w => by rw [hzero w, ord_one]⟩
    refine ⟨((m * ca : ℕ) : ℤ), ((m * aa : ℕ) : ℤ), ?_, ?_, ?_⟩
    · have : 0 < ca := by omega
      positivity
    · have : 0 < aa := by omega
      positivity
    · unfold LinEquiv
      convert hmD using 1
      ext y
      simp [hD, natCast_zsmul]
      ring
  · push Not at hcase
    have h1 := (hC D' hfinD' hξD').2 (isPrincipal_of_restrict_zero ι D' fun w hw =>
      hcase w ((hsupp' w.1).1 hw))
    have h2 := (hC (primeDiv x) (primeDiv_isFin x) hξDx).2 (isPrincipal_of_restrict_zero ι _
      fun w hw => hcase w ((supp_primeDiv x _).1 hw))
    obtain ⟨m, hm, hmD⟩ := h1
    obtain ⟨m', hm', hmD'⟩ := h2
    refine ⟨((m * m' : ℕ) : ℤ), ((m * m' : ℕ) : ℤ), by positivity, by positivity, ?_⟩
    have e1 : (((m * m' : ℕ) : ℤ)) • D' = m' • (m • D') := by
      rw [natCast_zsmul, mul_comm, mul_smul]
    have e2 : (((m * m' : ℕ) : ℤ)) • primeDiv x = m • (m' • primeDiv x) := by
      rw [natCast_zsmul, mul_smul]
    unfold LinEquiv
    rw [e1, e2]
    exact (isPrincipal_nsmul hmD m').sub (isPrincipal_nsmul hmD' m)

end Main

end CiR

end KLOS.Lsim

end
