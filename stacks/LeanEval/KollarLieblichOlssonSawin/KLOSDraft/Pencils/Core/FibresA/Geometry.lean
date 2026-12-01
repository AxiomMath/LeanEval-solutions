module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresA.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresA.Classify
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup

set_option maxSynthPendingDepth 3

/-!
# From local rings of `X` to the abstract classification
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.Pencils

/-- Integral closedness descends along `comap` of a field embedding. -/
theorem isIntegrallyClosed_comap {F K : Type*} [Field F] [Field K] (f : F →+* K) (S : Subring K)
    (hS : ∀ w : K, IsIntegral S w → w ∈ S) (z : F) (hz : IsIntegral (S.comap f) z) :
    z ∈ S.comap f := by
  obtain ⟨p, hpm, hp⟩ := hz
  let ψ : S.comap f →+* S := (f.comp (S.comap f).subtype).codRestrict S (fun x => x.2)
  have hψ : (algebraMap S K).comp ψ = f.comp (algebraMap (S.comap f) F) := by ext x; rfl
  have : IsIntegral S (f z) := by
    refine ⟨p.map ψ, hpm.map ψ, ?_⟩
    rw [eval₂_map, hψ, ← Polynomial.hom_eval₂, hp]
    simp
  exact hS _ this

section
variable {X : Scheme.{u}} [IsIntegral X]

/-- The local ring `𝒪_{X,x}` as a subring of `K(X)`. -/
abbrev Ox (X : Scheme.{u}) [IsIntegral X] (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

instance (x : X) : IsLocalRing (Ox X x) := by
  haveI : Nontrivial (Ox X x) := inferInstance
  exact IsLocalRing.of_surjective' (algebraMap (X.presheaf.stalk x) X.functionField).rangeRestrict
    (algebraMap (X.presheaf.stalk x) X.functionField).rangeRestrict_surjective

theorem Ox_integral [IsNormal X] (x : X) (w : X.functionField) (hw : IsIntegral (Ox X x) w) :
    w ∈ Ox X x := by
  haveI := IsNormal.stalk_normal x
  obtain ⟨p, hpm, hp⟩ := hw
  let φ := (algebraMap (X.presheaf.stalk x) X.functionField).rangeRestrict
  have hφ : Function.Surjective φ := RingHom.rangeRestrict_surjective _
  have hlift : p ∈ Polynomial.lifts φ := (Polynomial.lifts_iff_coeff_lifts p).2 fun n => hφ _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hpm
  have hint : IsIntegral (X.presheaf.stalk x) w := by
    refine ⟨q, hqm, ?_⟩
    have : (algebraMap (Ox X x) X.functionField).comp φ =
        algebraMap (X.presheaf.stalk x) X.functionField := by ext y; rfl
    rw [← this, ← eval₂_map, hq]
    exact hp
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := X.functionField)).1 hint
  exact ⟨y, hy⟩

end

theorem mem_Ox_generic {X : Scheme.{u}} [IsIntegral X] (z : X.functionField) :
    z ∈ Ox X (genericPoint X) :=
  ⟨z, by
    simp [RingHom.algebraMap_toAlgebra, TopCat.Presheaf.stalkSpecializes_refl]⟩

section
variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k] (f : X ⟶ Spec (.of k))

theorem functionFieldAlgebra_mem_Ox (x : X) (c : k) :
    @algebraMap k X.functionField _ _ (functionFieldAlgebra f) c ∈ Ox X x := by
  have hx : x ∈ (⊤ : X.Opens) := trivial
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨x, hx⟩⟩
  refine ⟨X.presheaf.germ ⊤ x hx (f.appTop ((Scheme.ΓSpecIso (.of k)).inv c)), ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField X hx]
  rfl

end

end KLOS.Pencils

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- **Dichotomy.** If `F ∩ 𝒪_{X,x} ⊆ F ∩ 𝒪_{X,y}` for a vertical codimension-one `y`, then either
the two rings coincide or `F ∩ 𝒪_{X,x}` consists of elements algebraic over `k`. -/
theorem pRing_eq_or_algebraic (hX : NPVar X k f) (F : PencilField f) (hF : F.IsPencil f)
    {x : X} {y : CodimOne X} (hy : pVertical f F y) (h : pRing f F x ≤ pRing f F y.1) :
    pRing f F x = pRing f F y.1 ∨
      ∀ r ∈ pRing f F x, (letI := functionFieldAlgebra f; IsAlgebraic k r) := by
  haveI := isNormal_of_isNormalScheme hX.normal
  haveI := hX.isLocallyNoetherian
  letI := functionFieldAlgebra f
  haveI : CharZero k := hX.charZero
  haveI : IsLocallyNoetherian X := hX.isLocallyNoetherian
  let v := Scheme.valuationAt y.1 y.2
  let Rx : Subring F := (Pencils.Ox X x).comap (algebraMap F X.functionField)
  let V : ValuationSubring F := (v.comap (algebraMap F X.functionField)).valuationSubring
  have hVmem : ∀ z : F, z ∈ V ↔ v (z : X.functionField) ≤ 1 := fun z => Iff.rfl
  have hvle : ∀ z : X.functionField, v z ≤ 1 ↔ z ∈ Pencils.Ox X y.1 := fun z =>
    Scheme.valuationAt_le_one_iff y.2 z
  have hxF : ∀ z : F, z ∈ Rx ↔ (z : X.functionField) ∈ Pencils.Ox X x := fun z => Iff.rfl
  have hyV : ∀ z : F, z ∈ V ↔ (z : X.functionField) ∈ Pencils.Ox X y.1 := fun z => by
    rw [hVmem, hvle]
  have hring : ∀ (w : X.functionField) (z : F), (z : X.functionField) = w →
      (w ∈ pencilRing F x ↔ z ∈ Rx) := by
    rintro w z rfl
    unfold pencilRing
    rw [Subring.mem_inf, hxF]
    exact ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩
  have hringy : ∀ (w : X.functionField) (z : F), (z : X.functionField) = w →
      (w ∈ pencilRing F y.1 ↔ z ∈ V) := by
    rintro w z rfl
    unfold pencilRing
    rw [Subring.mem_inf, hyV]
    exact ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩
  have hV : V ≠ ⊤ := by
    intro htop
    apply hy
    refine le_antisymm inf_le_left fun w hw => ?_
    have := (hringy w ⟨w, hw⟩ rfl).2 (htop ▸ ValuationSubring.mem_top _)
    exact this
  have hkV : ∀ c : k, algebraMap k F c ∈ V := fun c =>
    (hyV _).2 (Pencils.functionFieldAlgebra_mem_Ox f y.1 c)
  have hk : ∀ c : k, algebraMap k F c ∈ Rx := fun c =>
    (hxF _).2 (Pencils.functionFieldAlgebra_mem_Ox f x c)
  have hint : ∀ z : F, IsIntegral Rx z → z ∈ Rx := fun z hz =>
    Pencils.isIntegrallyClosed_comap (algebraMap F X.functionField) (Pencils.Ox X x)
      (Pencils.Ox_integral x) z hz
  have hRV : Rx ≤ V.toSubring := fun z hz => by
    have : (z : X.functionField) ∈ pencilRing F x := (hring _ z rfl).2 hz
    exact (hringy _ z rfl).1 (h this)
  rcases Pencils.eq_or_algebraic hF V hV hkV Rx hk hint hRV with h1 | h2
  · left
    ext w
    constructor
    · intro hw
      have hwF : w ∈ F := hw.1
      have h3 : (⟨w, hwF⟩ : F) ∈ V.toSubring := by
        rw [← h1]; exact (hring w ⟨w, hwF⟩ rfl).1 hw
      exact (hringy w ⟨w, hwF⟩ rfl).2 h3
    · intro hw
      have hwF : w ∈ F := hw.1
      have h3 : (⟨w, hwF⟩ : F) ∈ Rx := by
        rw [h1]; exact (hringy w ⟨w, hwF⟩ rfl).1 hw
      exact (hring w ⟨w, hwF⟩ rfl).2 h3
  · right
    intro r hr
    have := h2 ⟨r, hr.1⟩ ((hring r ⟨r, hr.1⟩ rfl).1 hr)
    obtain ⟨q, hq0, hq⟩ := this
    refine ⟨q, hq0, ?_⟩
    have h4 := congrArg (algebraMap F X.functionField) hq
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply] at h4
    exact h4

/-- Algebraic elements over `k` lie in every local ring. -/
theorem algebraic_mem_Ox (hX : NPVar X k f) (y : X) {r : X.functionField}
    (hr : letI := functionFieldAlgebra f; IsAlgebraic k r) : r ∈ Pencils.Ox X y := by
  haveI := isNormal_of_isNormalScheme hX.normal
  letI := functionFieldAlgebra f
  obtain ⟨p, hpm, hp⟩ := hr.isIntegral
  let ψ : k →+* Pencils.Ox X y := (algebraMap k X.functionField).codRestrict _
    (Pencils.functionFieldAlgebra_mem_Ox f y)
  apply Pencils.Ox_integral y
  refine ⟨p.map ψ, hpm.map ψ, ?_⟩
  rw [eval₂_map]
  exact hp

/-- If all elements of `F ∩ 𝒪_{X,x}` are algebraic over `k`, then `x` lies in every fibre. -/
theorem mem_pFibre_of_algebraic (hX : NPVar X k f) (F : PencilField f) {x : X}
    (h : ∀ r ∈ pRing f F x, (letI := functionFieldAlgebra f; IsAlgebraic k r))
    (y : CodimOne X) : x ∈ pFibre f F y := by
  intro r hr
  exact ⟨hr.1, algebraic_mem_Ox hX y.1 (h r hr)⟩

/-- A function transcendental over `k` has a pole along some prime divisor (algebraic Hartogs,
`Γ(X, 𝒪_X)` finite over `k`). -/
theorem exists_pole (hX : NPVar X k f) {t : X.functionField}
    (ht : letI := functionFieldAlgebra f; Transcendental k t) :
    ∃ y : CodimOne X, t ∉ Pencils.Ox X y.1 := by
  haveI := isNormal_of_isNormalScheme hX.normal
  haveI := hX.isLocallyNoetherian
  haveI := hX.isProper
  by_contra hcon
  push Not at hcon
  have hall : ∀ x : X, t ∈ Pencils.Ox X x := fun x =>
    Scheme.mem_range_algebraMap_stalk_of_forall_coheight_eq_one x
      (fun y hy _ => hcon ⟨y, hy⟩)
  obtain ⟨b, hb⟩ := Scheme.exists_globalSection_of_forall_mem_range_stalk hall
  letI : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  haveI : Module.Finite k Γ(X, ⊤) := finite_constantField f
  letI := functionFieldAlgebra f
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  letI : Algebra Γ(X, ⊤) X.functionField := (X.presheaf.germ ⊤ (genericPoint X) trivial).hom.toAlgebra
  haveI : IsScalarTower k Γ(X, ⊤) X.functionField := IsScalarTower.of_algebraMap_eq fun c => rfl
  have hint : IsIntegral k b := Algebra.IsIntegral.isIntegral b
  have hint' : IsIntegral k (algebraMap Γ(X, ⊤) X.functionField b) := hint.algebraMap
  have : algebraMap Γ(X, ⊤) X.functionField b = t := hb
  rw [this] at hint'
  obtain ⟨c, hc⟩ := hX.algClosed t hint'.isAlgebraic
  apply ht
  rw [← hc]
  exact isAlgebraic_algebraMap c

theorem Ox_mem_or_inv_mem [IsNormal X] [IsLocallyNoetherian X] (y : CodimOne X)
    (z : X.functionField) : z ∈ Pencils.Ox X y.1 ∨ z⁻¹ ∈ Pencils.Ox X y.1 := by
  rw [← Scheme.valuationAt_le_one_iff y.2, ← Scheme.valuationAt_le_one_iff y.2, map_inv₀]
  rcases le_total (Scheme.valuationAt y.1 y.2 z) 1 with h | h
  · exact Or.inl h
  · exact Or.inr (inv_le_one_of_one_le₀ h)

/-- There are two vertical prime divisors lying over different places. -/
theorem exists_two_places (hX : NPVar X k f) (F : PencilField f) (hF : F.IsPencil f) :
    ∃ y1 y2 : CodimOne X, pVertical f F y1 ∧ pVertical f F y2 ∧
      pRing f F y1.1 ≠ pRing f F y2.1 := by
  haveI := isNormal_of_isNormalScheme hX.normal
  haveI := hX.isLocallyNoetherian
  letI := functionFieldAlgebra f
  have hne : Algebra.trdeg k F ≠ 0 := by
    have : Algebra.trdeg k F = 1 := hF
    rw [this]; exact one_ne_zero
  obtain ⟨t, ht⟩ : ∃ t : F, ¬ IsAlgebraic k t := by
    by_contra h
    push Not at h
    exact hne (trdeg_eq_zero_iff.2 ⟨h⟩)
  have hT : Transcendental k (t : X.functionField) := fun h =>
    ht ((isAlgebraic_algebraMap_iff (R := k) (S := F) (A := X.functionField) (a := t)
        Subtype.val_injective).1 h)
  have hT' : Transcendental k ((t : X.functionField)⁻¹) := fun h => hT (IsAlgebraic.inv_iff.1 h)
  obtain ⟨y1, h1⟩ := exists_pole hX hT
  obtain ⟨y2, h2⟩ := exists_pole hX hT'
  have hTF : (t : X.functionField) ∈ F := t.2
  have hTF' : (t : X.functionField)⁻¹ ∈ F := F.inv_mem hTF
  have hv1 : pVertical f F y1 := fun h => h1 (by
    have : (t : X.functionField) ∈ pencilRing F y1.1 := by rw [h]; exact hTF
    exact this.2)
  have hv2 : pVertical f F y2 := fun h => h2 (by
    have : (t : X.functionField)⁻¹ ∈ pencilRing F y2.1 := by rw [h]; exact hTF'
    exact this.2)
  refine ⟨y1, y2, hv1, hv2, fun h => ?_⟩
  have hy2 : (t : X.functionField) ∈ Pencils.Ox X y2.1 := by
    rcases Ox_mem_or_inv_mem y2 (t : X.functionField) with h | h
    · exact h
    · exact absurd h h2
  have : (t : X.functionField) ∈ pRing f F y2.1 := ⟨hTF, hy2⟩
  rw [← h] at this
  exact h1 this.2

/-- Maximality of the trace rings (the proof of `pRing_eq_of_le`). -/
theorem pRing_eq_of_le_aux (hX : NPVar X k f) (F : PencilField f)
    {y y' : CodimOne X} (hy : pVertical f F y)
    (h : pRing f F y'.1 ≤ pRing f F y.1) : pRing f F y'.1 = pRing f F y.1 := by
  haveI := isNormal_of_isNormalScheme hX.normal
  haveI := hX.isLocallyNoetherian
  letI := functionFieldAlgebra f
  refine le_antisymm h fun a ha => ?_
  by_contra hna
  rw [Pencils.mem_pencilRing_iff] at ha hna
  have hb : 1 < Scheme.valuationAt y'.1 y'.2 a := by
    by_contra hle; exact hna ⟨ha.1, not_lt.1 hle⟩
  have hle : F.toSubalgebra.toSubring ≤ pencilRing F y.1 :=
    Pencils.le_of_maximal (Scheme.valuationAt y'.1 y'.2) F.toSubalgebra.toSubring
      (fun a ha => F.inv_mem ha) (pencilRing F y.1) inf_le_left (fun c hc hv => by
        have : c ∈ pencilRing F y'.1 := (Pencils.mem_pencilRing_iff F y' c).2 ⟨hc, hv⟩
        exact h this) a ((Pencils.mem_pencilRing_iff F y a).2 ha) hb
  exact hy (le_antisymm inf_le_left hle)

end KLOS

end
