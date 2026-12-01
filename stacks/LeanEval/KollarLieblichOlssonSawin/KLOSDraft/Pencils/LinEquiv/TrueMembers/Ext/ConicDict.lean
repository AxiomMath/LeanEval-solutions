module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Ext.ConicDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresA.Trdeg
public import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental

set_option maxSynthPendingDepth 3

/-!
# The dictionary between places of a conic function field and primes of a Dedekind domain

For `g` transcendental over `k` in a conic function field `F` (trdeg `1`, `k` algebraically closed in
`F`, char `0`), the normalized places `w` of `F/k` with `w g > 0` correspond to the primes of the
integral closure `C` of `k[g]` in `F` over `(g)`, with `w g = e` and `resDeg w = f`, so that
`∑ w g * resDeg w = [F : k(g)]` (`zero_degree`); every place has positive residue degree
(`resDeg_pos`).
-/

@[expose] public noncomputable section

open KLOS.TrueMembers IsDedekindDomain

namespace KLOS.ConicExt

universe u v w


variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

theorem ordZpow {w : F → ℤ} (hw : IsOrd k w) {a : F} (ha : a ≠ 0) (n : ℤ) :
    w (a ^ n) = n * w a := by
  cases n with
  | ofNat m => simpa using hw.pow ha m
  | negSucc m =>
    rw [zpow_negSucc, hw.inv (pow_ne_zero _ ha), hw.pow ha]
    push_cast; rw [Int.negSucc_eq]; ring

/-- Two normalized places with the same valuation ring coincide. -/
theorem NPlace.eq_of_rset_eq {w w' : F → ℤ} (hw : NPlace k w) (hw' : NPlace k w')
    (h : rset w = rset w') : w = w' := by
  obtain ⟨o, o0, π, hπ0, hπ⟩ := hw
  obtain ⟨o', o0', π', hπ0', hπ'⟩ := hw'
  -- units
  have unit : ∀ x : F, x ≠ 0 → w x = 0 → w' x = 0 := by
    intro x hx hwx
    have h1 : x ∈ rset w := Or.inr hwx.ge
    have h2 : x⁻¹ ∈ rset w := Or.inr (by rw [o.inv hx, hwx]; simp)
    rw [h] at h1 h2
    have a1 := h1.resolve_left hx
    have a2 := h2.resolve_left (inv_ne_zero hx)
    rw [o'.inv hx] at a2
    omega
  have key : ∀ (a b : F), a ≠ 0 → b ≠ 0 → ∀ n : ℤ, w b = n * w a → w' b = n * w' a := by
    intro a b ha hb n hn
    have hq : b / a ^ n ≠ 0 := div_ne_zero hb (zpow_ne_zero _ ha)
    have : w (b / a ^ n) = 0 := by
      rw [o.div hb (zpow_ne_zero _ ha), ordZpow o ha, hn]; ring
    have := unit _ hq this
    rw [o'.div hb (zpow_ne_zero _ ha), ordZpow o' ha] at this
    linarith
  have hπn : 0 ≤ w' π := by
    have : π ∈ rset w := Or.inr (by omega)
    rw [h] at this
    exact this.resolve_left hπ0
  have hm := key π π' hπ0 hπ0' (w π') (by rw [hπ]; ring)
  have hone : w' π = 1 := by
    rw [hπ'] at hm
    exact Int.eq_one_of_mul_eq_one_left hπn hm.symm
  funext x
  by_cases hx : x = 0
  · rw [hx, o0, o0']
  · have := key π x hπ0 hx (w x) (by rw [hπ]; ring)
    rw [this, hone]; ring



section Place

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  {C : Type w} [CommRing C] [IsDomain C] [IsDedekindDomain C] [Algebra C F] [IsFractionRing C F]
  [Algebra k C] [IsScalarTower k C F]

/-- The normalized order function at a height one prime `q` of a Dedekind domain `C` with
fraction field `F`. -/
def placeOf (C : Type w) [CommRing C] [IsDomain C] [IsDedekindDomain C] [Algebra C F]
    [IsFractionRing C F] (q : HeightOneSpectrum C) (x : F) : ℤ :=
  -WithZero.log (q.valuation F x)

theorem placeOf_zero (q : HeightOneSpectrum C) : placeOf C q (0 : F) = 0 := by
  simp [placeOf]

theorem placeOf_mul (q : HeightOneSpectrum C) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    placeOf C q (a * b) = placeOf C q a + placeOf C q b := by
  have h1 : q.valuation F a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have h2 : q.valuation F b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  simp only [placeOf, map_mul, WithZero.log_mul h1 h2]; ring

theorem placeOf_add (q : HeightOneSpectrum C) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b ≠ 0) : min (placeOf C q a) (placeOf C q b) ≤ placeOf C q (a + b) := by
  have h1 : q.valuation F a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have h2 : q.valuation F b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  have h3 : q.valuation F (a + b) ≠ 0 := (Valuation.ne_zero_iff _).2 hab
  have := (q.valuation F).map_add a b
  simp only [placeOf]
  rcases le_total (q.valuation F a) (q.valuation F b) with h | h
  · rw [max_eq_right h] at this
    have := (WithZero.log_le_log h3 h2).2 this
    have := (WithZero.log_le_log h1 h2).2 h
    omega
  · rw [max_eq_left h] at this
    have := (WithZero.log_le_log h3 h1).2 this
    have := (WithZero.log_le_log h2 h1).2 h
    omega

theorem placeOf_const (q : HeightOneSpectrum C) (c : k) (hc : c ≠ 0) :
    placeOf C q (algebraMap k F c) = 0 := by
  have hn : algebraMap k C c ∉ q.asIdeal := by
    intro hm
    apply q.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    have : (1 : C) = algebraMap k C c⁻¹ * algebraMap k C c := by
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    rw [this]
    exact q.asIdeal.mul_mem_left _ hm
  have := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := F) (v := q) (r := algebraMap k C c)).2 hn
  rw [← IsScalarTower.algebraMap_apply] at this
  simp [placeOf, this]

theorem placeOf_unif (q : HeightOneSpectrum C) : ∃ π : F, π ≠ 0 ∧ placeOf C q π = 1 := by
  obtain ⟨π, hπ⟩ := q.valuation_exists_uniformizer F
  refine ⟨π, ?_, ?_⟩
  · intro h; rw [h, map_zero] at hπ; exact absurd hπ.symm WithZero.exp_ne_zero
  · simp [placeOf, hπ]

theorem placeOf_nplace (q : HeightOneSpectrum C) : NPlace k (placeOf C q : F → ℤ) :=
  ⟨⟨fun ha hb => placeOf_mul q ha hb, fun ha hb hab => placeOf_add q ha hb hab,
    fun c hc => placeOf_const q c hc⟩, placeOf_zero q, by
    obtain ⟨π, h0, h1⟩ := placeOf_unif (C := C) (F := F) q
    exact ⟨π, h0, h1⟩⟩

theorem mem_rset_placeOf (q : HeightOneSpectrum C) (x : F) :
    x ∈ rset (placeOf C q) ↔ q.valuation F x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx, rset]
  have h1 : q.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  simp only [rset, Set.mem_setOf_eq, hx, false_or, placeOf]
  rw [neg_nonneg, ← WithZero.log_le_log h1 one_ne_zero, WithZero.log_one]

/-- The prime `{c ∈ C | w c > 0}` attached to a place `w` for which `C` is integral. -/
def centerIdeal (C : Type w) [CommRing C] [Algebra C F] (w : F → ℤ) (hw : IsOrd k w)
    (hC : ∀ c : C, Nn w (algebraMap C F c)) : Ideal C where
  carrier := {c | algebraMap C F c = 0 ∨ 0 < w (algebraMap C F c)}
  add_mem' := by
    intro x y hx hy
    show algebraMap C F (x + y) = 0 ∨ 0 < w (algebraMap C F (x + y))
    rw [map_add]
    by_cases hxy : algebraMap C F x + algebraMap C F y = 0
    · exact Or.inl hxy
    right
    by_cases hx0 : algebraMap C F x = 0
    · rw [hx0, zero_add]; rw [hx0, zero_add] at hxy; exact hy.resolve_left hxy
    by_cases hy0 : algebraMap C F y = 0
    · rw [hy0, add_zero]; exact hx.resolve_left hx0
    exact lt_of_lt_of_le (lt_min (hx.resolve_left hx0) (hy.resolve_left hy0))
      (hw.add hx0 hy0 hxy)
  zero_mem' := Or.inl (map_zero _)
  smul_mem' := by
    intro c x hx
    show algebraMap C F (c • x) = 0 ∨ 0 < w (algebraMap C F (c • x))
    rw [smul_eq_mul, map_mul]
    by_cases h0 : algebraMap C F c * algebraMap C F x = 0
    · exact Or.inl h0
    right
    have hc0 : algebraMap C F c ≠ 0 := left_ne_zero_of_mul h0
    have hx0 : algebraMap C F x ≠ 0 := right_ne_zero_of_mul h0
    have hcn : 0 ≤ w (algebraMap C F c) := (hC c).resolve_left hc0
    have hxp : 0 < w (algebraMap C F x) := hx.resolve_left hx0
    rw [hw.mul hc0 hx0]; omega

theorem mem_centerIdeal {w : F → ℤ} (hw : IsOrd k w) (hC : ∀ c : C, Nn w (algebraMap C F c))
    (c : C) : c ∈ centerIdeal C w hw hC ↔ algebraMap C F c = 0 ∨ 0 < w (algebraMap C F c) :=
  Iff.rfl

theorem centerIdeal_isPrime {w : F → ℤ} (hw : IsOrd k w) (hC : ∀ c : C, Nn w (algebraMap C F c))
    (h1 : w 1 = 0) : (centerIdeal C w hw hC).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one, mem_centerIdeal, map_one, h1]
    simp
  · intro a b hab
    rw [mem_centerIdeal, map_mul] at hab
    simp only [mem_centerIdeal]
    by_cases ha : algebraMap C F a = 0
    · exact Or.inl (Or.inl ha)
    by_cases hb : algebraMap C F b = 0
    · exact Or.inr (Or.inl hb)
    have h := hab.resolve_left (mul_ne_zero ha hb)
    rw [hw.mul ha hb] at h
    have := (hC a).resolve_left ha
    have := (hC b).resolve_left hb
    by_cases hpa : 0 < w (algebraMap C F a)
    · exact Or.inl (Or.inr hpa)
    · exact Or.inr (Or.inr (by omega))

/-- The height one prime attached to a place. -/
def centerPrime {w : F → ℤ} (hw : NPlace k w) (hC : ∀ c : C, Nn w (algebraMap C F c))
    (hne : ∃ c : C, c ≠ 0 ∧ 0 < w (algebraMap C F c)) : HeightOneSpectrum C where
  asIdeal := centerIdeal C w hw.1 hC
  isPrime := centerIdeal_isPrime hw.1 hC hw.1.one
  ne_bot := by
    obtain ⟨c, hc, hcp⟩ := hne
    intro h
    have : c ∈ centerIdeal C w hw.1 hC := Or.inr hcp
    rw [h] at this
    exact hc (by simpa using this)

theorem mem_rset_iff_frac {w : F → ℤ} (hw : NPlace k w) (hC : ∀ c : C, Nn w (algebraMap C F c))
    (hne : ∃ c : C, c ≠ 0 ∧ 0 < w (algebraMap C F c)) (x : F) :
    x ∈ rset w ↔ ∃ n d : C, d ∉ (centerPrime hw hC hne).asIdeal ∧
      x * algebraMap C F d = algebraMap C F n := by
  have hinj : Function.Injective (algebraMap C F) := IsFractionRing.injective C F
  have wd : ∀ d : C, d ∉ (centerPrime hw hC hne).asIdeal → w (algebraMap C F d) = 0 ∧
      algebraMap C F d ≠ 0 := by
    intro d hd
    have hd' : ¬ (algebraMap C F d = 0 ∨ 0 < w (algebraMap C F d)) := hd
    push Not at hd'
    have := (hC d).resolve_left hd'.1
    exact ⟨by omega, hd'.1⟩
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · refine ⟨0, 1, ?_, by simp [hx0]⟩
      intro h
      have := (mem_centerIdeal hw.1 hC 1).1 h
      rw [map_one, hw.1.one] at this
      simp at this
    have hxn : 0 ≤ w x := hx.resolve_left hx0
    obtain ⟨n, d, h | h⟩ := (centerPrime hw hC hne).exists_primeCompl_mul_eq_or_mul_eq x
    · exact ⟨n, d, d.2, h⟩
    · obtain ⟨hwd, hd0⟩ := wd d d.2
      have hn0 : algebraMap C F n ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h; exact hd0 h.symm
      have hnn := (hC n).resolve_left hn0
      have : w (algebraMap C F d) = w x + w (algebraMap C F n) := by
        rw [← h, hw.1.mul hx0 hn0]
      refine ⟨d, n, ?_, h⟩
      intro hn
      rcases (mem_centerIdeal hw.1 hC n).1 hn with h0 | h0
      · exact hn0 h0
      · omega
  · rintro ⟨n, d, hd, h⟩
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    right
    obtain ⟨hwd, hd0⟩ := wd d hd
    have hn0 : algebraMap C F n ≠ 0 := by
      intro h0; rw [h0] at h
      exact (mul_ne_zero hx0 hd0) h
    have hnn := (hC n).resolve_left hn0
    have : w (algebraMap C F n) = w x + w (algebraMap C F d) := by
      rw [← h, hw.1.mul hx0 hd0]
    omega

theorem placeOf_centerPrime {w : F → ℤ} (hw : NPlace k w) (hC : ∀ c : C, Nn w (algebraMap C F c))
    (hne : ∃ c : C, c ≠ 0 ∧ 0 < w (algebraMap C F c)) :
    placeOf C (centerPrime hw hC hne) = w := by
  apply NPlace.eq_of_rset_eq (placeOf_nplace _) hw
  ext x
  rw [mem_rset_placeOf, mem_rset_iff_frac hw hC hne]
  constructor
  · intro hx
    obtain ⟨n, d, h⟩ := (centerPrime hw hC hne).exists_primeCompl_mul_eq_of_integer x hx
    exact ⟨n, d.1, d.2, h⟩
  · rintro ⟨n, d, hd, h⟩
    have h1 : (centerPrime hw hC hne).valuation F (algebraMap C F d) = 1 :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 hd
    have h2 := HeightOneSpectrum.valuation_le_one (K := F) (centerPrime hw hC hne) n
    have h3 := congrArg ((centerPrime hw hC hne).valuation F) h
    rw [map_mul, h1, mul_one] at h3
    rw [h3]; exact h2

theorem zero_or_pos_placeOf (q : HeightOneSpectrum C) (x : F) :
    (x = 0 ∨ 0 < placeOf C q x) ↔ q.valuation F x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have h1 : q.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  simp only [hx, false_or, placeOf]
  rw [Left.neg_pos_iff, ← WithZero.exp_lt_one_iff, WithZero.exp_log h1]

theorem mem_iff_placeOf (q : HeightOneSpectrum C) (c : C) :
    c ∈ q.asIdeal ↔ (algebraMap C F c = 0 ∨ 0 < placeOf C q (algebraMap C F c)) := by
  rw [zero_or_pos_placeOf, HeightOneSpectrum.valuation_lt_one_iff_mem]


theorem placeOf_algebraMap (q : HeightOneSpectrum C) {c : C} (hc : c ≠ 0) :
    placeOf C q (algebraMap C F c) = (multiplicity q.asIdeal (Ideal.span {c}) : ℤ) := by
  simp only [placeOf, HeightOneSpectrum.valuation_of_algebraMap,
    q.intValuation_eq_exp_neg_multiplicity hc, WithZero.log_exp, neg_neg]

theorem resDeg_placeOf (q : HeightOneSpectrum C) :
    resDeg k (placeOf C q : F → ℤ) = Module.finrank k (C ⧸ q.asIdeal) := by
  have hord : IsOrd k (placeOf C q : F → ℤ) := (placeOf_nplace (k := k) q).1
  rw [resDeg, dif_pos hord]
  have hmem : ∀ c : C, IsScalarTower.toAlgHom k C F c ∈ rsub hord := by
    intro c
    show algebraMap C F c ∈ rset (placeOf C q)
    rw [mem_rset_placeOf]
    exact HeightOneSpectrum.valuation_le_one q c
  let φ : C →ₐ[k] rsub hord := (IsScalarTower.toAlgHom k C F).codRestrict (rsub hord) hmem
  let ψ : C →ₐ[k] (rsub hord ⧸ msub hord) := (Ideal.Quotient.mkₐ k (msub hord)).comp φ
  have hker : RingHom.ker ψ = q.asIdeal := by
    ext c
    rw [RingHom.mem_ker]
    show Ideal.Quotient.mk (msub hord) (φ c) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_iff_placeOf (F := F)]
    exact Iff.rfl
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx' : q.valuation F x ≤ 1 := (mem_rset_placeOf q x).1 hx
    obtain ⟨n, d, hd⟩ := q.exists_primeCompl_mul_eq_of_integer x hx'
    haveI : q.asIdeal.IsMaximal := q.isMaximal
    have hdq : d.1 ∉ q.asIdeal := d.2
    obtain ⟨b, m, hm, hbm⟩ := Ideal.IsMaximal.exists_inv ‹q.asIdeal.IsMaximal› hdq
    refine ⟨n * b, ?_⟩
    show Ideal.Quotient.mk (msub hord) (φ (n * b)) = Ideal.Quotient.mk (msub hord) ⟨x, hx⟩
    rw [Ideal.Quotient.eq]
    have e1 := congrArg (algebraMap C F) hbm
    simp only [map_add, map_mul, map_one] at e1
    have e : ((φ (n * b) - ⟨x, hx⟩ : rsub hord) : F) = -(x * algebraMap C F m) := by
      show algebraMap C F (n * b) - x = _
      rw [map_mul, ← hd]
      linear_combination x * e1
    show ((φ (n * b) - ⟨x, hx⟩ : rsub hord) : F) = 0 ∨
      0 < placeOf C q ((φ (n * b) - ⟨x, hx⟩ : rsub hord) : F)
    rw [e]
    by_cases hx0 : x = 0
    · left; simp [hx0]
    by_cases hm0 : algebraMap C F m = 0
    · left; simp [hm0]
    right
    have hmp : 0 < placeOf C q (algebraMap C F m) :=
      ((mem_iff_placeOf q m).1 hm).resolve_left hm0
    rw [hord.neg (mul_ne_zero hx0 hm0), placeOf_mul q hx0 hm0]
    have := hx.resolve_left hx0
    have h2 : 0 ≤ placeOf C q x := this
    omega
  have e := (Ideal.quotientKerAlgEquivOfSurjective hsurj).toLinearEquiv
  have e2 := (Ideal.quotientEquivAlgOfEq k hker).toLinearEquiv
  exact (LinearEquiv.finrank_eq (e2.symm.trans e)).symm

end Place



section Dict

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  {A : Type*} {C : Type*} [CommRing A] [IsDomain A] [IsDedekindDomain A]
  [CommRing C] [IsDomain C] [IsDedekindDomain C] [Algebra A C]
  [Algebra k A] [Algebra k C] [IsScalarTower k A C]
  [Algebra C F] [IsFractionRing C F] [IsScalarTower k C F]

theorem liesOver_ne_bot (a : A) (q : Ideal C) [q.IsPrime] [q.LiesOver (Ideal.span {a})]
    (hinj : Function.Injective (algebraMap A C)) (ha : a ≠ 0) : q ≠ ⊥ := by
  intro h
  have := (q.over_def (Ideal.span {a}))
  have h2 : a ∈ Ideal.span {a} := Ideal.mem_span_singleton_self a
  rw [this, h] at h2
  apply ha
  apply hinj
  simpa using h2

/-- The place attached to a prime over `(a)`. -/
def primeToH (a : A) (hinj : Function.Injective (algebraMap A C)) (ha : a ≠ 0)
    (q : (Ideal.span {a}).primesOver C) : HeightOneSpectrum C :=
  haveI := q.2.1
  haveI := q.2.2
  ⟨q.1, q.2.1, liesOver_ne_bot a q.1 hinj ha⟩

theorem placeOf_primeToH_gen (a : A) (hinj : Function.Injective (algebraMap A C)) (ha : a ≠ 0)
    (q : (Ideal.span {a}).primesOver C) :
    placeOf C (primeToH a hinj ha q) (algebraMap C F (algebraMap A C a)) =
      (q.1.ramificationIdx A : ℤ) := by
  haveI := q.2.1
  haveI := q.2.2
  have hc : algebraMap A C a ≠ 0 := fun h => ha (hinj (by simpa using h))
  rw [placeOf_algebraMap _ hc]
  congr 1
  have hp : (Ideal.span {a}).map (algebraMap A C) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, Ne, Ideal.span_singleton_eq_bot]
    exact hc
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {a}) q.1 hp,
    Ideal.map_span, Set.image_singleton]
  rfl

theorem resDeg_primeToH (a : A) (hinj : Function.Injective (algebraMap A C)) (ha : a ≠ 0)
    [(Ideal.span {a}).IsMaximal]
    (hbij : Function.Bijective (algebraMap k (A ⧸ Ideal.span {a})))
    (q : (Ideal.span {a}).primesOver C) :
    resDeg k (placeOf C (primeToH a hinj ha q) : F → ℤ) = q.1.inertiaDeg A := by
  haveI := q.2.1
  haveI := q.2.2
  haveI : q.1.IsMaximal := (primeToH a hinj ha q).isMaximal
  rw [resDeg_placeOf (k := k)]
  show Module.finrank k (C ⧸ q.1) = _
  rw [Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {a}) q.1]
  letI : Field (A ⧸ Ideal.span {a}) := Ideal.Quotient.field _
  letI : Field (C ⧸ q.1) := Ideal.Quotient.field _
  haveI : IsScalarTower k (A ⧸ Ideal.span {a}) (C ⧸ q.1) := inferInstance
  have h1 : Module.finrank k (A ⧸ Ideal.span {a}) = 1 := by
    rw [← (AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ Ideal.span {a})) hbij).toLinearEquiv.finrank_eq]
    exact Module.finrank_self k
  rw [← Module.finrank_mul_finrank k (A ⧸ Ideal.span {a}) (C ⧸ q.1), h1, one_mul]

theorem primeToH_inj (a : A) (hinj : Function.Injective (algebraMap A C)) (ha : a ≠ 0)
    (q q' : (Ideal.span {a}).primesOver C)
    (h : (placeOf C (primeToH a hinj ha q) : F → ℤ) = placeOf C (primeToH a hinj ha q')) :
    q = q' := by
  apply Subtype.ext
  ext c
  have h1 := mem_iff_placeOf (F := F) (primeToH a hinj ha q) c
  have h2 := mem_iff_placeOf (F := F) (primeToH a hinj ha q') c
  rw [h] at h1
  exact h1.trans h2.symm

theorem exists_prime_of_place (a : A) (hinj : Function.Injective (algebraMap A C)) (ha : a ≠ 0)
    [(Ideal.span {a}).IsMaximal] {w : F → ℤ} (hw : NPlace k w)
    (hpos : 0 < w (algebraMap C F (algebraMap A C a)))
    (hC : ∀ c : C, Nn w (algebraMap C F c)) :
    ∃ q : (Ideal.span {a}).primesOver C, placeOf C (primeToH a hinj ha q) = w := by
  have hc : algebraMap A C a ≠ 0 := fun h => ha (hinj (by simpa using h))
  have hne : ∃ c : C, c ≠ 0 ∧ 0 < w (algebraMap C F c) := ⟨_, hc, hpos⟩
  let v := centerPrime hw hC hne
  have hmem : algebraMap A C a ∈ v.asIdeal := Or.inr hpos
  have hlies : Ideal.span {a} = v.asIdeal.under A := by
    apply Ideal.IsMaximal.eq_of_le ‹(Ideal.span {a}).IsMaximal›
    · haveI := v.isPrime
      exact (Ideal.IsPrime.under A v.asIdeal).ne_top
    · rw [Ideal.span_singleton_le_iff_mem]
      exact hmem
  haveI : v.asIdeal.IsPrime := v.isPrime
  haveI : v.asIdeal.LiesOver (Ideal.span {a}) := ⟨hlies⟩
  refine ⟨⟨v.asIdeal, v.isPrime, ‹_›⟩, ?_⟩
  exact placeOf_centerPrime hw hC hne

theorem dict_sum [Module.Finite A C] [Module.Flat A C] (a : A)
    (hinj : Function.Injective (algebraMap A C)) (ha : a ≠ 0)
    [(Ideal.span {a}).IsMaximal]
    (hbij : Function.Bijective (algebraMap k (A ⧸ Ideal.span {a})))
    (hint : ∀ w : F → ℤ, NPlace k w → 0 < w (algebraMap C F (algebraMap A C a)) →
      ∀ c : C, Nn w (algebraMap C F c)) :
    {w : F → ℤ | NPlace k w ∧ 0 < w (algebraMap C F (algebraMap A C a))}.Finite ∧
      ∑ᶠ (w : F → ℤ) (_ : NPlace k w ∧ 0 < w (algebraMap C F (algebraMap A C a))),
        w (algebraMap C F (algebraMap A C a)) * (resDeg k w : ℤ) = Module.finrank A C := by
  haveI : Fintype ((Ideal.span {a}).primesOver C) :=
    (IsDedekindDomain.primesOver_finite (Ideal.span {a}) C).fintype
  let f : (Ideal.span {a}).primesOver C → (F → ℤ) := fun q => placeOf C (primeToH a hinj ha q)
  have hf : Function.Injective f := fun q q' h => primeToH_inj a hinj ha q q' h
  have hrange : {w : F → ℤ | NPlace k w ∧ 0 < w (algebraMap C F (algebraMap A C a))} =
      Set.range f := by
    ext w
    constructor
    · rintro ⟨hw, hpos⟩
      obtain ⟨q, hq⟩ := exists_prime_of_place a hinj ha hw hpos (hint w hw hpos)
      exact ⟨q, hq⟩
    · rintro ⟨q, rfl⟩
      refine ⟨placeOf_nplace _, ?_⟩
      show 0 < placeOf C (primeToH a hinj ha q) _
      rw [placeOf_primeToH_gen]
      haveI := q.2.1
      exact_mod_cast Ideal.ramificationIdx_pos A q.1
  refine ⟨hrange ▸ Set.finite_range f, ?_⟩
  show ∑ᶠ w ∈ {w : F → ℤ | NPlace k w ∧ 0 < w (algebraMap C F (algebraMap A C a))}, _ = _
  rw [hrange, finsum_mem_range hf, finsum_eq_sum_of_fintype]
  have := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {a}) C
  rw [← this]
  push_cast
  refine Finset.sum_congr rfl fun q _ => ?_
  show placeOf C (primeToH a hinj ha q) _ * _ = _
  rw [placeOf_primeToH_gen, resDeg_primeToH a hinj ha hbij]

theorem dict_resDeg_pos [Module.Finite A C] (a : A)
    (hinj : Function.Injective (algebraMap A C)) (ha : a ≠ 0)
    [(Ideal.span {a}).IsMaximal]
    (hbij : Function.Bijective (algebraMap k (A ⧸ Ideal.span {a})))
    (hint : ∀ w : F → ℤ, NPlace k w → 0 < w (algebraMap C F (algebraMap A C a)) →
      ∀ c : C, Nn w (algebraMap C F c))
    {w : F → ℤ} (hw : NPlace k w) (hpos : 0 < w (algebraMap C F (algebraMap A C a))) :
    0 < resDeg k w := by
  obtain ⟨q, rfl⟩ := exists_prime_of_place a hinj ha hw hpos (hint w hw hpos)
  rw [resDeg_primeToH a hinj ha hbij]
  haveI := q.2.1
  exact Ideal.inertiaDeg_pos q.1 A

end Dict



section Conc

open Polynomial

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

open scoped IntermediateField.algebraAdjoinAdjoin

theorem finiteDimensional_adjoin_of_conic (hconic : IsConicField k F)
    (h1 : Algebra.trdeg k F = 1) {g : F} (hg : Transcendental k g) :
    FiniteDimensional (IntermediateField.adjoin k {g}) F := by
  obtain ⟨a, b, x, y, -, -, -, -, hadj⟩ := hconic
  have hz : ∀ z : F, IsAlgebraic (IntermediateField.adjoin k {g}) z := fun z =>
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin k {g}) (IntermediateField.adjoin k {g}) F).1
      (KLOS.Pencils.isAlgebraic_adjoin_of_trdeg_eq_one h1 hg z)
  set L := IntermediateField.adjoin k {g}
  have hint : ∀ s ∈ ({x, y} : Set F), IsIntegral L s := fun s _ => (hz s).isIntegral
  haveI : FiniteDimensional L (IntermediateField.adjoin L ({x, y} : Set F)) :=
    IntermediateField.finiteDimensional_adjoin hint
  have hle : IntermediateField.adjoin k ({x, y} : Set F) ≤
      (IntermediateField.adjoin L ({x, y} : Set F)).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    intro s hs
    exact IntermediateField.subset_adjoin L _ hs
  have htop : IntermediateField.adjoin L ({x, y} : Set F) = ⊤ :=
    eq_top_iff.2 fun z _ => hle (by rw [hadj]; exact IntermediateField.mem_top)
  rw [htop] at this
  exact LinearEquiv.finiteDimensional IntermediateField.topEquiv.toLinearEquiv

theorem pz_add {w : F → ℤ} (hw : IsOrd k w) {x y : F} (hx : x = 0 ∨ 0 < w x)
    (hy : y = 0 ∨ 0 < w y) : x + y = 0 ∨ 0 < w (x + y) := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  right
  by_cases hx0 : x = 0
  · rw [hx0, zero_add]; rw [hx0, zero_add] at hxy; exact hy.resolve_left hxy
  by_cases hy0 : y = 0
  · rw [hy0, add_zero]; exact hx.resolve_left hx0
  exact lt_of_lt_of_le (lt_min (hx.resolve_left hx0) (hy.resolve_left hy0)) (hw.add hx0 hy0 hxy)

/-- Elements integral over a ring all of whose elements have non-negative order have
non-negative order. -/
theorem nn_of_integral {w : F → ℤ} (hw : IsOrd k w) {R : Type*} [CommRing R] [Algebra R F]
    (hR : ∀ r : R, Nn w (algebraMap R F r)) {c : F} (hc : IsIntegral R c) : Nn w c := by
  by_contra hcon
  have hc0 : c ≠ 0 := fun h => hcon (Or.inl h)
  have hneg : w c < 0 := by
    by_contra h; exact hcon (Or.inr (not_lt.1 h))
  obtain ⟨P, hmon, hP⟩ := hc
  have hsum := hmon.as_sum
  set n := P.natDegree with hn
  have h0 : c ^ n + ∑ i ∈ Finset.range n, algebraMap R F (P.coeff i) * c ^ i = 0 := by
    have := congrArg (Polynomial.eval₂ (algebraMap R F) c) hsum
    rw [hP] at this
    simpa [Polynomial.eval₂_finset_sum] using this.symm
  have hci : ∀ i ∈ Finset.range n, algebraMap R F (P.coeff i) * c ^ i * (c⁻¹) ^ n =
      algebraMap R F (P.coeff i) * (c⁻¹) ^ (n - i) := by
    intro i hi
    have hin : i ≤ n := (Finset.mem_range.1 hi).le
    have e : (c⁻¹) ^ n = (c⁻¹) ^ i * (c⁻¹) ^ (n - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hin]
    have e2 : c ^ i * (c⁻¹) ^ i = 1 := by rw [← mul_pow, mul_inv_cancel₀ hc0, one_pow]
    rw [e]
    linear_combination (algebraMap R F (P.coeff i) * (c⁻¹) ^ (n - i)) * e2
  have h1 : 1 + ∑ i ∈ Finset.range n, algebraMap R F (P.coeff i) * (c⁻¹) ^ (n - i) = 0 := by
    have := congrArg (fun z => z * (c⁻¹) ^ n) h0
    simp only [zero_mul, add_mul, Finset.sum_mul] at this
    rw [Finset.sum_congr rfl hci, ← mul_pow, mul_inv_cancel₀ hc0, one_pow] at this
    exact this
  have hpz : (∑ i ∈ Finset.range n, algebraMap R F (P.coeff i) * (c⁻¹) ^ (n - i)) = 0 ∨
      0 < w (∑ i ∈ Finset.range n, algebraMap R F (P.coeff i) * (c⁻¹) ^ (n - i)) := by
    apply Finset.sum_induction _ (fun x => x = 0 ∨ 0 < w x) (fun a b ha hb => pz_add hw ha hb)
      (Or.inl rfl)
    intro i hi
    by_cases hz : algebraMap R F (P.coeff i) = 0
    · left; simp [hz]
    right
    have hin : i < n := Finset.mem_range.1 hi
    have hi0 : (c⁻¹) ^ (n - i) ≠ 0 := pow_ne_zero _ (inv_ne_zero hc0)
    rw [hw.mul hz hi0, hw.pow (inv_ne_zero hc0), hw.inv hc0]
    have := (hR (P.coeff i)).resolve_left hz
    have h3 : (1 : ℤ) ≤ ((n - i : ℕ) : ℤ) := by omega
    nlinarith
  have hS : (∑ i ∈ Finset.range n, algebraMap R F (P.coeff i) * (c⁻¹) ^ (n - i)) = -1 := by
    linear_combination h1
  rw [hS] at hpz
  rcases hpz with h | h
  · exact one_ne_zero (neg_eq_zero.1 h)
  · rw [hw.neg one_ne_zero, hw.one] at h
    exact lt_irrefl _ h

theorem zero_degree_core [CharZero k] (hconic : IsConicField k F)
    (h1 : Algebra.trdeg k F = 1) {g : F} (hg : Transcendental k g) :
    (∀ w : F → ℤ, NPlace k w → 0 < w g → 0 < resDeg k w) ∧
    {w : F → ℤ | NPlace k w ∧ 0 < w g}.Finite ∧
      ∑ᶠ (w : F → ℤ) (_ : NPlace k w ∧ 0 < w g), w g * (resDeg k w : ℤ) =
        Module.finrank (IntermediateField.adjoin k {g}) F := by
  haveI := finiteDimensional_adjoin_of_conic hconic h1 hg
  set A := Algebra.adjoin k {g} with hA
  haveI : IsPrincipalIdealRing A :=
    IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k g hg : k[X] →+* A)
      (AlgEquiv.surjective _)
  haveI : IsDedekindDomain A := inferInstance
  set L := IntermediateField.adjoin k {g} with hL
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  haveI : Algebra.IsSeparable L F := inferInstance
  haveI : IsFractionRing A L := inferInstance
  haveI : IsScalarTower A L F := inferInstance
  let C := integralClosure A F
  haveI : IsDedekindDomain C := integralClosure.isDedekindDomain A L F
  haveI : IsFractionRing C F := integralClosure.isFractionRing_of_finite_extension L F
  haveI : Module.Finite A C := IsIntegralClosure.finite A L F C
  haveI : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq fun x => Subtype.ext rfl
  haveI : IsScalarTower k C F := IsScalarTower.of_algebraMap_eq fun x => rfl
  haveI : Module.Flat A C := inferInstance
  let a : A := ⟨g, Algebra.self_mem_adjoin_singleton k g⟩
  have hinj : Function.Injective (algebraMap A C) := fun x y h => Subtype.ext (by
    simpa using congrArg (fun z : C => (z : F)) h)
  have hg0 : g ≠ 0 := fun h => hg (h ▸ isAlgebraic_zero)
  have ha : a ≠ 0 := fun h => hg0 (congrArg Subtype.val h)
  have hgeq : algebraMap C F (algebraMap A C a) = g := rfl
  have hrange : ∀ x : A, ∃ q : k[X], Polynomial.aeval g q = (x : F) := by
    intro x
    have hx : (x : F) ∈ Algebra.adjoin k {g} := x.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    exact hx
  have hnu : ¬ IsUnit a := by
    rintro ⟨u, hu⟩
    obtain ⟨q, hq⟩ := hrange (↑u⁻¹ : A)
    have h1 : (↑u⁻¹ : A) * a = 1 := by rw [← hu]; exact u.inv_mul
    have h2 : Polynomial.aeval g (q * X - 1) = 0 := by
      have := congrArg Subtype.val h1
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at this
      simp [hq, ← this, a]
    have h3 : q * X - 1 = 0 := (transcendental_iff_injective.1 hg) (by rw [h2, map_zero])
    have h4 : q * X = 1 := sub_eq_zero.1 h3
    exact Polynomial.not_isUnit_X ⟨⟨X, q, by rw [mul_comm]; exact h4, h4⟩, rfl⟩
  have hbij : Function.Bijective (algebraMap k (A ⧸ Ideal.span {a})) := by
    haveI : Nontrivial (A ⧸ Ideal.span {a}) :=
      Ideal.Quotient.nontrivial_iff.2 (fun h => hnu (Ideal.span_singleton_eq_top.1 h))
    refine ⟨(algebraMap k _).injective, ?_⟩
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨q, hq⟩ := hrange x
    refine ⟨q.coeff 0, ?_⟩
    show Ideal.Quotient.mk (Ideal.span {a}) (algebraMap k A (q.coeff 0)) = Ideal.Quotient.mk _ x
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
    obtain ⟨r, hr⟩ := Polynomial.X_dvd_sub_C (p := q)
    have hmem : Polynomial.aeval g r ∈ A := by
      show Polynomial.aeval g r ∈ Algebra.adjoin k {g}
      rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨r, rfl⟩
    refine ⟨-⟨Polynomial.aeval g r, hmem⟩, ?_⟩
    · apply Subtype.ext
      have := congrArg (Polynomial.aeval g) hr
      simp only [map_sub, Polynomial.aeval_C, map_mul, Polynomial.aeval_X, hq] at this
      simp [a]
      linear_combination this
  haveI hmax : (Ideal.span {a}).IsMaximal := by
    apply Ideal.Quotient.maximal_of_isField
    exact (AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ Ideal.span {a})) hbij).toRingEquiv.symm.toMulEquiv.isField
      (Field.toIsField k)
  have hint : ∀ w : F → ℤ, NPlace k w → 0 < w (algebraMap C F (algebraMap A C a)) →
      ∀ c : C, Nn w (algebraMap C F c) := by
    intro w hw hpos c
    rw [hgeq] at hpos
    have hAw : ∀ x : A, Nn w (algebraMap A F x) := by
      intro x
      have hx : (x : F) ∈ Algebra.adjoin k {g} := x.2
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
      obtain ⟨p, hp⟩ := hx
      have := Nn.aeval hw.1 (Or.inr hpos.le : Nn w g) p
      rw [show (algebraMap A F x) = (x : F) from rfl, ← hp]
      exact this
    exact nn_of_integral hw.1 hAw c.2
  obtain ⟨hfin, hsum⟩ := dict_sum (k := k) (F := F) (A := A) (C := C) a hinj ha hbij hint
  rw [hgeq] at hfin hsum
  refine ⟨fun w hw hpos => dict_resDeg_pos (k := k) (F := F) (A := A) (C := C) a hinj ha hbij hint hw
    (by rw [hgeq]; exact hpos), hfin, ?_⟩
  rw [hsum]
  exact_mod_cast (IsFractionRing.finrank_eq A L C F).symm

theorem resDeg_pos [CharZero k] (hconic : IsConicField k F) (h1 : Algebra.trdeg k F = 1)
    (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F)) {w : F → ℤ}
    (hw : NPlace k w) : 0 < resDeg k w := by
  obtain ⟨hord, o0, π, hπ0, hπ⟩ := hw
  have hπt : Transcendental k π := by
    intro hal
    obtain ⟨c, hc⟩ := hk π hal
    have hc0 : c ≠ 0 := fun h => hπ0 (by rw [← hc, h, map_zero])
    have := hord.const c hc0
    rw [hc] at this
    omega
  exact (zero_degree_core hconic h1 hπt).1 w ⟨hord, o0, π, hπ0, hπ⟩ (by omega)

theorem zero_degree [CharZero k] (hconic : IsConicField k F) (h1 : Algebra.trdeg k F = 1)
    (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F)) {g : F}
    (hg : Transcendental k g) :
    FiniteDimensional (IntermediateField.adjoin k {g}) F ∧
      {w : F → ℤ | NPlace k w ∧ 0 < w g}.Finite ∧
      ∑ᶠ (w : F → ℤ) (_ : NPlace k w ∧ 0 < w g), w g * (resDeg k w : ℤ) =
        Module.finrank (IntermediateField.adjoin k {g}) F :=
  ⟨finiteDimensional_adjoin_of_conic hconic h1 hg, (zero_degree_core hconic h1 hg).2⟩

end Conc


end KLOS.ConicExt

end
