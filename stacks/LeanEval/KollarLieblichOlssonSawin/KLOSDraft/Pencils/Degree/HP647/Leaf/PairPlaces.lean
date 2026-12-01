module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PairDVR
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PairConst
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.DedekindCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.Trdeg

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Places of a finite extension of `F = k(u)` over `V₀ = F ∩ 𝒪_{X,y₂}`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

section Setup

variable (hX : NPVar X k f) (F : PencilField f) (y₂ : CodimOne X) (a : X.functionField)

/-- `F(a)` as an intermediate field over `F`. -/
abbrev Lfld : IntermediateField ↥F X.functionField := IntermediateField.adjoin ↥F {a}

/-- The (EXTERNAL) lifting of places of a pencil field to vertical prime divisors
(`exists_vertical_of_place`). -/
def PlaceLift (hX : NPVar X k f) : Prop :=
  letI := functionFieldAlgebra f
  ∀ F : PencilField f, F.IsPencil f → ∀ V : ValuationSubring ↥F,
    (∀ c : k, algebraMap k ↥F c ∈ V) → V ≠ ⊤ →
    ∃ y : CodimOne X, pVertical f F y ∧
      ∀ b : ↥F, b ∈ V ↔ (b : X.functionField) ∈ pRing f F y.1

/-- The integral closure of `V₀ = F ∩ 𝒪_{X,y₂}` in `F(a)`. -/
abbrev Sint : Type u := integralClosure (V0 hX F y₂) ↥(Lfld F a)

/-- `F(a)` as a pencil field. -/
def Lk : PencilField f :=
  letI := functionFieldAlgebra f
  (Lfld F a).restrictScalars k

theorem Lfld_isPencil (hF : F.IsPencil f) (ha : IsAlgebraic ↥F a) :
    (Lk F a).IsPencil f := by
  letI := functionFieldAlgebra f
  unfold PencilField.IsPencil
  haveI : FiniteDimensional ↥F ↥(Lfld F a) :=
    IntermediateField.adjoin.finiteDimensional ha.isIntegral
  haveI : FaithfulSMul ↥F ↥(Lfld F a) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap ↥F ↥(Lfld F a)).injective
  haveI : Algebra.IsAlgebraic ↥F ↥(Lfld F a) := Algebra.IsAlgebraic.of_finite _ _
  haveI : FaithfulSMul k (↥F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k (↥F)).injective
  have h := trdeg_add_eq k (↥F) (A := ↥(Lfld F a))
  have h0 : Algebra.trdeg (↥F) ↥(Lfld F a) = 0 := trdeg_eq_zero_iff.2 inferInstance
  rw [h0, add_zero] at h
  have hF1 : Algebra.trdeg k (↥F) = 1 := hF
  rw [hF1] at h
  exact h.symm

theorem prime_char (hlift : PlaceLift hX) (hF : F.IsPencil f) (π : ↥F)
    (hπ : X.ord (π : X.functionField) y₂.1 = 1)
    (hπy : ∀ y : CodimOne X, 0 < X.ord (π : X.functionField) y.1 → y = y₂)
    (hπV : π ∈ V0 hX F y₂) (ha : IsAlgebraic ↥F a)
    (P : Ideal (Sint hX F y₂ a)) [hP : P.IsPrime] (hP0 : P ≠ ⊥)
    (hπP : algebraMap (V0 hX F y₂) (Sint hX F y₂ a) ⟨π, hπV⟩ ∈ P) :
    (∀ x : Sint hX F y₂ a, x ∈ P ↔ ((x.1 : ↥(Lfld F a)) : X.functionField) = 0 ∨
        0 < X.ord ((x.1 : ↥(Lfld F a)) : X.functionField) y₂.1) ∧
    (∀ x : Sint hX F y₂ a, ((x.1 : ↥(Lfld F a)) : X.functionField) = 0 ∨
        0 ≤ X.ord ((x.1 : ↥(Lfld F a)) : X.functionField) y₂.1) := by
  letI := functionFieldAlgebra f
  haveI := hX.charZero
  haveI := isDVR_V0 hX F y₂ π hπ
  haveI : FiniteDimensional ↥F ↥(Lfld F a) :=
    IntermediateField.adjoin.finiteDimensional ha.isIntegral
  haveI : IsDedekindDomain (Sint hX F y₂ a) :=
    integralClosure.isDedekindDomain (V0 hX F y₂) ↥F ↥(Lfld F a)
  haveI : IsFractionRing (Sint hX F y₂ a) ↥(Lfld F a) :=
    integralClosure.isFractionRing_of_finite_extension ↥F _
  let v : IsDedekindDomain.HeightOneSpectrum (Sint hX F y₂ a) := ⟨P, hP, hP0⟩
  let W : ValuationSubring ↥(Lfld F a) := (v.valuation ↥(Lfld F a)).valuationSubring
  have hWmem : ∀ z : ↥(Lfld F a), z ∈ W ↔ v.valuation ↥(Lfld F a) z ≤ 1 := fun z =>
    Valuation.mem_valuationSubring_iff _ _
  have hvS : ∀ x : Sint hX F y₂ a,
      v.valuation ↥(Lfld F a) (x.1 : ↥(Lfld F a)) = v.intValuation x := fun x =>
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap v x
  have hSW : ∀ x : Sint hX F y₂ a, (x.1 : ↥(Lfld F a)) ∈ W := fun x =>
    (hWmem _).2 (by rw [hvS]; exact v.intValuation_le_one x)
  have hk : ∀ c : k, algebraMap k ↥(Lfld F a) c ∈ W := by
    intro c
    have hcV : algebraMap k ↥F c ∈ V0 hX F y₂ := by
      rw [mem_V0_iff]
      by_cases hc : c = 0
      · left; simp [hc]
      · right
        have := Pcore.ord_algebraMap_k hX c y₂.1
        exact this.ge
    have := hSW (algebraMap (V0 hX F y₂) (Sint hX F y₂ a) ⟨algebraMap k ↥F c, hcV⟩)
    convert this using 1
    apply Subtype.ext
    rfl
  have hvne : ∀ z : ↥(Lfld F a), z ≠ 0 → v.valuation ↥(Lfld F a) z ≠ 0 := fun z hz =>
    (Valuation.ne_zero_iff _).2 hz
  have hinvW : ∀ z : ↥(Lfld F a), z ≠ 0 → (z⁻¹ ∈ W ↔ 1 ≤ v.valuation ↥(Lfld F a) z) := by
    intro z hz
    rw [hWmem, map_inv₀]
    exact inv_le_one₀ (zero_lt_iff.2 (hvne z hz))
  have hWtop : W ≠ ⊤ := by
    obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    intro htop
    have hx1 : (x.1 : ↥(Lfld F a)) ≠ 0 := fun h => hx0 (Subtype.ext h)
    have h1 : (x.1 : ↥(Lfld F a))⁻¹ ∈ W := by rw [htop]; trivial
    rw [hinvW _ hx1, hvS] at h1
    have h2 := (v.intValuation_lt_one_iff_mem x).2 hxP
    exact absurd h2 (not_lt.2 h1)
  obtain ⟨y', -, hy'⟩ := hlift (Lk F a) (Lfld_isPencil F a hF ha) W hk hWtop
  have hmemW : ∀ b : ↥(Lfld F a), b ≠ 0 →
      (b ∈ W ↔ 0 ≤ X.ord (b : X.functionField) y'.1) := by
    intro b hb
    have hb' : (b : X.functionField) ≠ 0 := by simpa using hb
    refine (hy' b).trans ?_
    rw [Pcore.mem_pRing_iff hX (Lk F a) y' hb']
    exact ⟨fun h => h.2, fun h => ⟨b.2, h⟩⟩
  have hπ0 : (π : X.functionField) ≠ 0 := by
    intro h; rw [h] at hπ; simp at hπ
  have hy2 : y' = y₂ := by
    apply hπy
    set s0 := algebraMap (V0 hX F y₂) (Sint hX F y₂ a) ⟨π, hπV⟩ with hs0
    have hs0L : (s0.1 : ↥(Lfld F a)) ≠ 0 := by
      intro h
      have : ((s0.1 : ↥(Lfld F a)) : X.functionField) = (π : X.functionField) := rfl
      rw [h] at this; exact hπ0 (by simpa using this.symm)
    have hlt := (v.intValuation_lt_one_iff_mem s0).2 hπP
    have h1 : (s0.1 : ↥(Lfld F a)) ∈ W := hSW s0
    have h2 : (s0.1 : ↥(Lfld F a))⁻¹ ∉ W := by
      rw [hinvW _ hs0L, hvS]; exact not_le.2 hlt
    have e : ((s0.1 : ↥(Lfld F a)) : X.functionField) = (π : X.functionField) := rfl
    have g1 := (hmemW _ hs0L).1 h1
    have g2 : ¬ 0 ≤ X.ord (((s0.1 : ↥(Lfld F a))⁻¹ : ↥(Lfld F a)) : X.functionField) y'.1 := by
      intro h; exact h2 ((hmemW _ (inv_ne_zero hs0L)).2 h)
    rw [show (((s0.1 : ↥(Lfld F a))⁻¹ : ↥(Lfld F a)) : X.functionField) =
      ((s0.1 : ↥(Lfld F a)) : X.functionField)⁻¹ from rfl, e, Pcore.ord_inv' hπ0] at g2
    rw [e] at g1
    omega
  subst hy2
  refine ⟨fun x => ?_, fun x => ?_⟩
  · by_cases hx : (x.1 : ↥(Lfld F a)) = 0
    · have : x = 0 := Subtype.ext hx
      subst this
      simp [hx]
    · have hx' : ((x.1 : ↥(Lfld F a)) : X.functionField) ≠ 0 := by simpa using hx
      rw [← v.intValuation_lt_one_iff_mem]
      simp only [hx', false_or]
      have h3 := (hmemW _ (inv_ne_zero hx))
      rw [hinvW _ hx, hvS] at h3
      have h4 : (x.1 : ↥(Lfld F a))⁻¹ ≠ 0 := inv_ne_zero hx
      have h5 := Pcore.ord_inv' hx' y'.1
      rw [show (((x.1 : ↥(Lfld F a))⁻¹ : ↥(Lfld F a)) : X.functionField) =
        ((x.1 : ↥(Lfld F a)) : X.functionField)⁻¹ from rfl, h5] at h3
      rw [← not_le, h3]
      omega
  · by_cases hx : (x.1 : ↥(Lfld F a)) = 0
    · left; simp [hx]
    · right
      exact (hmemW _ hx).1 (hSW x)

theorem mem_of_alg (hlift : PlaceLift hX) (hgeom : IsGeomIntegralDiv f y₂) (hF : F.IsPencil f)
    (π : ↥F) (hπ : X.ord (π : X.functionField) y₂.1 = 1)
    (hπy : ∀ y : CodimOne X, 0 < X.ord (π : X.functionField) y.1 → y = y₂)
    (hπV : π ∈ V0 hX F y₂) (ha : IsAlgebraic ↥F a) : a ∈ F := by
  letI := functionFieldAlgebra f
  haveI := hX.charZero
  haveI := isDVR_V0 hX F y₂ π hπ
  haveI : FiniteDimensional ↥F ↥(Lfld F a) :=
    IntermediateField.adjoin.finiteDimensional ha.isIntegral
  haveI : CharZero ↥F := inferInstance
  haveI : PerfectField ↥F := PerfectField.ofCharZero
  haveI : Algebra.IsAlgebraic ↥F ↥(Lfld F a) := Algebra.IsAlgebraic.of_finite _ _
  haveI : Algebra.IsSeparable ↥F ↥(Lfld F a) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : IsDedekindDomain (Sint hX F y₂ a) :=
    integralClosure.isDedekindDomain (V0 hX F y₂) ↥F ↥(Lfld F a)
  haveI : IsFractionRing (Sint hX F y₂ a) ↥(Lfld F a) :=
    integralClosure.isFractionRing_of_finite_extension ↥F _
  haveI : Module.Finite (V0 hX F y₂) (Sint hX F y₂ a) :=
    IsIntegralClosure.finite (V0 hX F y₂) ↥F ↥(Lfld F a) (Sint hX F y₂ a)
  have hπ0 : (π : X.functionField) ≠ 0 := by
    intro h; rw [h] at hπ; simp at hπ
  let π' : V0 hX F y₂ := ⟨π, hπV⟩
  have hπ'ne : π' ≠ 0 := fun h => hπ0 (by simpa [π'] using congrArg (fun z : V0 hX F y₂ => ((z : ↥F) : X.functionField)) h)
  have hπ'm : π' ∈ IsLocalRing.maximalIdeal (V0 hX F y₂) := by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    have := V0_ord_eq_zero_of_isUnit hX F y₂ π' (by simpa using hu)
    have e : ((π' : ↥F) : X.functionField) = (π : X.functionField) := rfl
    rw [e] at this
    omega
  have hp0 : IsLocalRing.maximalIdeal (V0 hX F y₂) ≠ (⊥ : Ideal (V0 hX F y₂)) := fun h =>
    hπ'ne (by have := hπ'm; rw [h] at this; exact Ideal.mem_bot.1 this)
  have hinj : Function.Injective (algebraMap (V0 hX F y₂) (Sint hX F y₂ a)) := by
    intro x y hxy
    have h1 := congrArg (fun z : Sint hX F y₂ a => (z.1 : ↥(Lfld F a))) hxy
    have h2 : algebraMap ↥F ↥(Lfld F a) (x : ↥F) = algebraMap ↥F ↥(Lfld F a) (y : ↥F) := h1
    exact Subtype.ext ((algebraMap ↥F ↥(Lfld F a)).injective h2)
  obtain ⟨P, hPmax, hPc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := Sint hX F y₂ a) (IsLocalRing.maximalIdeal (V0 hX F y₂))
    (fun x hx => by
      have : x = 0 := hinj (by rw [map_zero]; exact hx)
      rw [this]; exact Ideal.zero_mem _)
  haveI hPprime : P.IsPrime := hPmax.isPrime
  have hπP : algebraMap (V0 hX F y₂) (Sint hX F y₂ a) π' ∈ P := by
    rw [← Ideal.mem_comap, ← Ideal.under_def, hPc]; exact hπ'm
  have hSπne : algebraMap (V0 hX F y₂) (Sint hX F y₂ a) π' ≠ 0 := fun h =>
    hπ'ne (hinj (by rw [h, map_zero]))
  have hP0 : P ≠ ⊥ := fun h => hSπne (by rw [h] at hπP; exact Ideal.mem_bot.1 hπP)
  obtain ⟨hchar, hnn⟩ := prime_char hX F y₂ a hlift hF π hπ hπy hπV ha P hP0 hπP
  have hle : (IsLocalRing.maximalIdeal (V0 hX F y₂)).map (algebraMap (V0 hX F y₂) (Sint hX F y₂ a))
      ≤ P := Ideal.map_le_iff_le_comap.2 (le_of_eq hPc.symm)
  have huniq : ∀ Q : Ideal (Sint hX F y₂ a), Q.IsPrime → Q ≠ ⊥ → Q = P := by
    intro Q hQ hQ0
    have hQc : Q.comap (algebraMap (V0 hX F y₂) (Sint hX F y₂ a)) =
        IsLocalRing.maximalIdeal (V0 hX F y₂) := by
      haveI : (Q.comap (algebraMap (V0 hX F y₂) (Sint hX F y₂ a))).IsPrime :=
        Ideal.comap_isPrime _ _
      have hne : Q.comap (algebraMap (V0 hX F y₂) (Sint hX F y₂ a)) ≠
          (⊥ : Ideal (V0 hX F y₂)) := fun h => hQ0 (Ideal.eq_bot_of_comap_eq_bot h)
      exact IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance hne)
    have hπQ : algebraMap (V0 hX F y₂) (Sint hX F y₂ a) π' ∈ Q := by
      rw [← Ideal.mem_comap, hQc]; exact hπ'm
    ext x
    rw [(prime_char hX F y₂ a hlift hF π hπ hπy hπV ha Q hQ0 hπQ).1 x, hchar x]
  have hπL : (π : X.functionField) ∈ Lk F a := (Lfld F a).algebraMap_mem π
  have hnle : ¬ (IsLocalRing.maximalIdeal (V0 hX F y₂)).map
      (algebraMap (V0 hX F y₂) (Sint hX F y₂ a)) ≤ P ^ 2 := by
    intro h
    have hmem : algebraMap (V0 hX F y₂) (Sint hX F y₂ a) π' ∈ P ^ 2 :=
      h (Ideal.mem_map_of_mem _ hπ'm)
    have hmul : ∀ (r s : Sint hX F y₂ a) (m n : ℤ), 0 ≤ m → 0 ≤ n →
        (((r.1 : ↥(Lfld F a)) : X.functionField) = 0 ∨
          m ≤ X.ord ((r.1 : ↥(Lfld F a)) : X.functionField) y₂.1) →
        (((s.1 : ↥(Lfld F a)) : X.functionField) = 0 ∨
          n ≤ X.ord ((s.1 : ↥(Lfld F a)) : X.functionField) y₂.1) →
        ((((r * s).1 : ↥(Lfld F a)) : X.functionField) = 0 ∨
          m + n ≤ X.ord (((r * s).1 : ↥(Lfld F a)) : X.functionField) y₂.1) := by
      intro r s m n hm hn hr hs
      have e : (((r * s).1 : ↥(Lfld F a)) : X.functionField) =
          ((r.1 : ↥(Lfld F a)) : X.functionField) * ((s.1 : ↥(Lfld F a)) : X.functionField) := rfl
      rw [e]
      rcases hr with hr | hr
      · left; rw [hr, zero_mul]
      rcases hs with hs | hs
      · left; rw [hs, mul_zero]
      by_cases hr0 : ((r.1 : ↥(Lfld F a)) : X.functionField) = 0
      · left; rw [hr0, zero_mul]
      by_cases hs0 : ((s.1 : ↥(Lfld F a)) : X.functionField) = 0
      · left; rw [hs0, mul_zero]
      right
      rw [Scheme.ord_mul hr0 hs0]
      omega
    let I2 : Ideal (Sint hX F y₂ a) :=
      { carrier := {x | ((x.1 : ↥(Lfld F a)) : X.functionField) = 0 ∨
          (2 : ℤ) ≤ X.ord ((x.1 : ↥(Lfld F a)) : X.functionField) y₂.1}
        add_mem' := fun {x y} hx hy => by
          have := ord_add_ge hX (Lk F a) y₂ π hπL hπ 2 _ _ x.1.2 y.1.2 hx hy
          exact this
        zero_mem' := Or.inl rfl
        smul_mem' := fun c x hx => by
          rw [smul_eq_mul]
          have := hmul c x 0 2 le_rfl (by norm_num) (hnn c) hx
          simpa using this }
    have hP2 : P ^ 2 ≤ I2 := by
      rw [pow_two]
      refine Ideal.mul_le.2 fun r hr s hs => ?_
      have h1 : ((r.1 : ↥(Lfld F a)) : X.functionField) = 0 ∨
          (1 : ℤ) ≤ X.ord ((r.1 : ↥(Lfld F a)) : X.functionField) y₂.1 := by
        rcases (hchar r).1 hr with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      have h2 : ((s.1 : ↥(Lfld F a)) : X.functionField) = 0 ∨
          (1 : ℤ) ≤ X.ord ((s.1 : ↥(Lfld F a)) : X.functionField) y₂.1 := by
        rcases (hchar s).1 hs with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      rcases hmul r s 1 1 (by norm_num) (by norm_num) h1 h2 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have h3 := hP2 hmem
    have e : (((algebraMap (V0 hX F y₂) (Sint hX F y₂ a) π').1 : ↥(Lfld F a)) :
        X.functionField) = (π : X.functionField) := rfl
    change (((algebraMap (V0 hX F y₂) (Sint hX F y₂ a) π').1 : ↥(Lfld F a)) :
        X.functionField) = 0 ∨ _ at h3
    rw [e] at h3
    rcases h3 with h | h
    · exact hπ0 h
    · omega
  have hres : ∀ s : Sint hX F y₂ a, ∃ c : V0 hX F y₂,
      algebraMap (V0 hX F y₂) (Sint hX F y₂ a) c - s ∈ P := by
    intro s
    by_cases hs : ((s.1 : ↥(Lfld F a)) : X.functionField) = 0
    · refine ⟨0, ?_⟩
      have : s = 0 := Subtype.ext (Subtype.ext hs)
      rw [this]; simp
    · have hs' : 0 ≤ X.ord ((s.1 : ↥(Lfld F a)) : X.functionField) y₂.1 := (hnn s).resolve_left hs
      obtain ⟨c0, hc0⟩ := exists_const_sub hX y₂ hgeom (Lk F a) (Lfld_isPencil F a hF ha)
        (π : X.functionField) hπL (by omega) ((s.1 : ↥(Lfld F a)) : X.functionField) s.1.2 hs hs'
      refine ⟨⟨algebraMap k ↥F c0, algebraMap_mem_V0 hX F y₂ c0⟩, ?_⟩
      rw [hchar]
      have e : ((((algebraMap (V0 hX F y₂) (Sint hX F y₂ a)
          ⟨algebraMap k ↥F c0, algebraMap_mem_V0 hX F y₂ c0⟩ - s).1 : ↥(Lfld F a))) :
          X.functionField) = algebraMap k X.functionField c0 - ((s.1 : ↥(Lfld F a)) : X.functionField) :=
        rfl
      rw [e]
      exact hc0
  haveI : (IsLocalRing.maximalIdeal (V0 hX F y₂)).IsMaximal := inferInstance
  have hfin := finrank_eq_one_of_unique_prime (R := V0 hX F y₂) (S := Sint hX F y₂ a)
    (K := ↥F) (L := ↥(Lfld F a)) hp0 P hP0 huniq hle hnle hres
  have hbot := IntermediateField.finrank_eq_one_iff.1 hfin
  have haL : a ∈ Lfld F a := IntermediateField.mem_adjoin_simple_self ↥F a
  rw [hbot] at haL
  obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 haL
  rw [← hx]
  exact x.2

end Setup

end KLOS.HP647.Leaf

end
