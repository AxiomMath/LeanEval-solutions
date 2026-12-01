module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.ZariskiGerm
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.ZariskiLoc
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

set_option maxSynthPendingDepth 3

/-!
# Node B: one step of the quadratic transform along `W`
-/

@[expose] public noncomputable section

universe u v

namespace KLOS.Abh

open IsLocalRing

namespace Step

/-- Dichotomy for the kernel of `θ : R → F` factoring through `ψ : R ↠ κ[X]` with kernel `(x)`. -/
theorem dichotomy {R κ F : Type*} [CommRing R] [Field κ] [Field F]
    (ψ : R →+* Polynomial κ) (hψ : Function.Surjective ψ) (x : R)
    (hker : RingHom.ker ψ = Ideal.span {x}) (θ : R →+* F) (θb : Polynomial κ →+* F)
    (hθ : θb.comp ψ = θ) :
    (Function.Injective θb ∧ RingHom.ker θ = Ideal.span {x}) ∨
      ∃ p : R, θ p = 0 ∧ ψ p ≠ 0 ∧ RingHom.ker θ = Ideal.span {x, p} := by
  have hθψ : ∀ r, θ r = θb (ψ r) := fun r => by rw [← hθ]; rfl
  by_cases hinj : Function.Injective θb
  · left
    refine ⟨hinj, ?_⟩
    ext r
    rw [RingHom.mem_ker, ← hker, RingHom.mem_ker, hθψ, ← map_zero θb, hinj.eq_iff]
  · right
    rw [RingHom.injective_iff_ker_eq_bot] at hinj
    obtain ⟨q0, hq0⟩ := (IsPrincipalIdealRing.principal (RingHom.ker θb))
    have hq0ne : q0 ≠ 0 := by
      rintro rfl
      apply hinj
      simpa using hq0
    obtain ⟨p, hp⟩ := hψ q0
    have hmemQ : ∀ q, q ∈ RingHom.ker θb ↔ ∃ c, q = c * q0 := by
      intro q
      rw [hq0, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨c, rfl⟩; exact ⟨c, by simp [mul_comm]⟩
      · rintro ⟨c, rfl⟩; exact ⟨c, by simp [mul_comm]⟩
    have hq0mem : q0 ∈ RingHom.ker θb := (hmemQ q0).2 ⟨1, by simp⟩
    have hxker : θ x = 0 := by
      have : x ∈ RingHom.ker ψ := by rw [hker]; exact Ideal.subset_span rfl
      rw [hθψ, (RingHom.mem_ker).1 this, map_zero]
    have hpker : θ p = 0 := by rw [hθψ, hp]; exact hq0mem
    refine ⟨p, hpker, by rw [hp]; exact hq0ne, ?_⟩
    apply le_antisymm
    · intro r hr
      have hr' : ψ r ∈ RingHom.ker θb := by
        rw [RingHom.mem_ker, ← hθψ]; exact hr
      obtain ⟨c, hc⟩ := (hmemQ _).1 hr'
      obtain ⟨c', hc'⟩ := hψ c
      have : r - c' * p ∈ RingHom.ker ψ := by
        rw [RingHom.mem_ker, map_sub, map_mul, hc', hp, ← hc, sub_self]
      rw [hker] at this
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 this
      rw [Ideal.mem_span_pair]
      exact ⟨a, c', by linear_combination ha + 0⟩
    · rw [Ideal.span_le]
      intro z hz
      rcases hz with rfl | rfl
      · exact hxker
      · exact hpker
variable {K : Type v} [Field K]

/-- Terminal case: if `R ∩ 𝔪_W = xR` for a prime element `x` of the Noetherian ring `R`, then every
element of `W` is a fraction `a / b` with `a, b ∈ R`, `b ∉ xR`. -/
theorem terminal_loc {W : ValuationSubring K} (R : Subring K) [IsNoetherianRing R]
    (hRW : R ≤ W.toSubring) (x : R) (hx0 : x ≠ 0) (hprime : (Ideal.span {x}).IsPrime)
    (hP : ∀ r : R, (r : K) ∈ W.nonunits ↔ r ∈ Ideal.span {x})
    (hfrac : ∀ w ∈ W, ∃ a b : R, b ≠ 0 ∧ w * (b : K) = a) :
    ∀ w ∈ W, ∃ a b : R, b ∉ Ideal.span {x} ∧ w * (b : K) = a := by
  intro w hw
  have hxp : Prime x := (Ideal.span_singleton_prime hx0).1 hprime
  have hxirr : Irreducible x := hxp.irreducible
  have h1 : (1 : R) ∉ Ideal.span {x} := fun h => hprime.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have hxK : (x : K) ≠ 0 := fun h => hx0 (Subtype.ext h)
  obtain ⟨a0, b0, hb0, hab⟩ := hfrac w hw
  by_cases hw0 : w = 0
  · exact ⟨0, 1, h1, by simp [hw0]⟩
  have ha0 : a0 ≠ 0 := by
    intro h
    rw [h] at hab
    have : w * (b0 : K) = 0 := by simpa using hab
    rcases mul_eq_zero.1 this with h | h
    · exact hw0 h
    · exact hb0 (Subtype.ext h)
  obtain ⟨n, a', ha', rfl⟩ := WfDvdMonoid.max_power_factor ha0 hxirr
  obtain ⟨m, b', hb', rfl⟩ := WfDvdMonoid.max_power_factor hb0 hxirr
  have ha'P : a' ∉ Ideal.span {x} := fun h => ha' (Ideal.mem_span_singleton.1 h)
  have hb'P : b' ∉ Ideal.span {x} := fun h => hb' (Ideal.mem_span_singleton.1 h)
  have hab' : w * ((x : K) ^ m * b') = (x : K) ^ n * a' := by
    have := hab; push_cast at this; exact this
  rcases le_or_gt m n with hmn | hmn
  · refine ⟨x ^ (n - m) * a', b', hb'P, ?_⟩
    have : (x : K) ^ n = (x : K) ^ m * (x : K) ^ (n - m) := by rw [← pow_add]; congr 1; omega
    rw [this] at hab'
    push_cast
    apply mul_left_cancel₀ (pow_ne_zero m hxK)
    linear_combination hab'
  · exfalso
    obtain ⟨k, rfl⟩ : ∃ k, m = n + k + 1 := ⟨m - n - 1, by omega⟩
    have hxnu : (x : K) ∈ W.nonunits := (hP x).2 (Ideal.subset_span rfl)
    have hxW : (x : K) ∈ W := hRW x.2
    have hxk : ((x : K) ^ (k + 1)) ∈ W.nonunits := by
      rw [pow_succ]
      exact nonunits_mul_mem (pow_mem hxW k) hxnu
    have hb'W : (b' : K) ∈ W := hRW b'.2
    have hA : (a' : K) = w * (b' : K) * (x : K) ^ (k + 1) := by
      apply mul_left_cancel₀ (pow_ne_zero n hxK)
      push_cast at hab'
      linear_combination -hab'
    have : (a' : K) ∈ W.nonunits := by
      rw [hA]
      exact nonunits_mul_mem (mul_mem hw hb'W) hxk
    exact ha'P ((hP a').1 this)
section Residue

variable {κ F : Type*} [Field κ] [Field F] (θb : Polynomial κ →+* F)

/-- The image of the constants. -/
abbrev constField : Subfield F := (θb.comp Polynomial.C).fieldRange

theorem aeval_eq_eval₂ (q : Polynomial κ) :
    θb q = Polynomial.aeval (θb Polynomial.X) (q.map (θb.comp Polynomial.C).rangeRestrictField) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap (constField θb) F).comp (θb.comp Polynomial.C).rangeRestrictField =
      θb.comp Polynomial.C := by
    ext r
    rfl
  rw [this, ← Polynomial.hom_eval₂, Polynomial.eval₂_C_X]

theorem isAlgebraic_of_not_injective (h : ¬ Function.Injective θb) :
    IsAlgebraic (constField θb) (θb Polynomial.X) := by
  rw [injective_iff_map_eq_zero] at h
  push Not at h
  obtain ⟨q, hq, hq0⟩ := h
  refine ⟨q.map (θb.comp Polynomial.C).rangeRestrictField, ?_, ?_⟩
  · intro h0
    apply hq0
    have := Polynomial.map_injective _ (θb.comp Polynomial.C).rangeRestrictField_bijective.1
      (h0.trans (Polynomial.map_zero _).symm)
    exact this
  · rw [← aeval_eq_eval₂]; exact hq

theorem transcendental_of_injective (h : Function.Injective θb) :
    Transcendental (constField θb) (θb Polynomial.X) := by
  intro halg
  obtain ⟨q, hq, hq0⟩ := halg
  obtain ⟨q', rfl⟩ := Polynomial.map_surjective _
    (θb.comp Polynomial.C).rangeRestrictField_bijective.2 q
  rw [← aeval_eq_eval₂] at hq0
  have := h (hq0.trans (map_zero θb).symm)
  apply hq
  rw [this, Polynomial.map_zero]

theorem apply_mem_adjoin (q : Polynomial κ) :
    θb q ∈ IntermediateField.adjoin (constField θb) {θb Polynomial.X} := by
  have h := aeval_eq_eval₂ θb q
  rw [h]
  exact IntermediateField.algebra_adjoin_le_adjoin _ _ (Polynomial.aeval_mem_adjoin_singleton _ _)

theorem isAlgebraic_of_mem_adjoin (hτ : IsAlgebraic (constField θb) (θb Polynomial.X)) {z : F}
    (hz : z ∈ IntermediateField.adjoin (constField θb) {θb Polynomial.X}) :
    IsAlgebraic (constField θb) z := by
  haveI := IntermediateField.adjoin.finiteDimensional (K := constField θb) hτ.isIntegral
  have : IsAlgebraic (constField θb)
      (⟨z, hz⟩ : IntermediateField.adjoin (constField θb) {θb Polynomial.X}) :=
    Algebra.IsAlgebraic.isAlgebraic _
  exact (IntermediateField.isAlgebraic_iff).1 this

end Residue

section Main

variable {W : ValuationSubring K}

/-- The subring `S[t]` is Noetherian when `S` is. -/
theorem isNoetherianRing_closure (S : Subring K) [IsNoetherianRing S] (t : K) :
    IsNoetherianRing (Subring.closure ((S : Set K) ∪ {t})) := by
  have hSle : S ≤ Subring.closure ((S : Set K) ∪ {t}) := fun z hz =>
    Subring.subset_closure (Or.inl hz)
  have htm : t ∈ Subring.closure ((S : Set K) ∪ {t}) :=
    Subring.subset_closure (Or.inr rfl)
  let φ : Polynomial S →+* Subring.closure ((S : Set K) ∪ {t}) :=
    Polynomial.eval₂RingHom (Subring.inclusion hSle) ⟨t, htm⟩
  refine isNoetherianRing_of_surjective (Polynomial S) _ φ ?_
  rintro ⟨z, hz⟩
  induction hz using Subring.closure_induction with
  | mem z hz =>
    rcases hz with hz | hz
    · exact ⟨Polynomial.C ⟨z, hz⟩, by simp [φ]; rfl⟩
    · obtain rfl : z = t := hz
      exact ⟨Polynomial.X, by simp [φ]⟩
  | zero => exact ⟨0, by rw [map_zero]; rfl⟩
  | one => exact ⟨1, by rw [map_one]; rfl⟩
  | add a b ha hb iha ihb =>
    obtain ⟨p, hp⟩ := iha
    obtain ⟨q, hq⟩ := ihb
    exact ⟨p + q, by rw [map_add, hp, hq]; rfl⟩
  | neg a ha iha =>
    obtain ⟨p, hp⟩ := iha
    exact ⟨-p, by rw [map_neg, hp]; rfl⟩
  | mul a b ha hb iha ihb =>
    obtain ⟨p, hp⟩ := iha
    obtain ⟨q, hq⟩ := ihb
    exact ⟨p * q, by rw [map_mul, hp, hq]; rfl⟩

theorem resMap_residue {S : Subring K} [IsLocalRing S] (h : Dominated S W) (z : S) :
    h.resMap (residue S z) = residue W ⟨(z : K), h.le z.2⟩ := by
  unfold Dominated.resMap
  haveI := h.isLocalHom
  exact ResidueField.map_residue _ z

/-- The residue map of a subring `R ⊆ W`. -/
def theta (R : Subring K) (hRW : R ≤ W.toSubring) : R →+* ResidueField W :=
  (residue W).comp (Subring.inclusion hRW)

theorem theta_apply (R : Subring K) (hRW : R ≤ W.toSubring) (r : R) :
    theta R hRW r = residue W ⟨(r : K), hRW r.2⟩ := rfl

theorem theta_eq_zero_iff (R : Subring K) (hRW : R ≤ W.toSubring) (r : R) :
    theta R hRW r = 0 ↔ (r : K) ∈ W.nonunits := by
  rw [theta_apply, residue_eq_zero_iff, ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
  exact ⟨fun h => ⟨hRW r.2, h⟩, fun ⟨_, h⟩ => h⟩

/-- The ring `S₁ = S[y/x]` with the data of node A1, abstracted. -/
structure PencilData (S : Subring K) [IsLocalRing S] (x y : S) where
  R : Subring K
  noeth : IsNoetherianRing R
  hSR : ∀ z : S, (z : K) ∈ R
  ht : (y : K) / x ∈ R
  hmin : ∀ T : Subring K, (∀ z : S, (z : K) ∈ T) → (y : K) / x ∈ T → R ≤ T
  x1 : R
  hx1 : (x1 : K) = x
  ψ : R →+* Polynomial (ResidueField S)
  hψs : Function.Surjective ψ
  hψker : RingHom.ker ψ = Ideal.span {x1}
  hψC : ∀ z : S, ψ ⟨z, hSR z⟩ = Polynomial.C (residue S z)
  hψX : ψ ⟨(y : K) / x, ht⟩ = Polynomial.X

theorem A1Concl.toData {S : Subring K} [IsLocalRing S] [IsNoetherianRing S] {x y : S}
    {hx : (x : K) ≠ 0} (h : A1Concl S x y hx) : Nonempty (PencilData S x y) := by
  obtain ⟨hx1, hy1, hS1, hprime, e, he1, he2⟩ := h
  refine ⟨{
    R := Subring.closure ((S : Set K) ∪ {(y : K) / x})
    noeth := isNoetherianRing_closure S _
    hSR := hS1
    ht := hy1
    hmin := fun T hT hy => by
      rw [Subring.closure_le]
      rintro z (hz | hz)
      · exact hT ⟨z, hz⟩
      · rw [Set.mem_singleton_iff.1 hz]; exact hy
    x1 := ⟨x, hx1⟩
    hx1 := rfl
    ψ := (e : _ ≃+* _).toRingHom.comp (Ideal.Quotient.mk _)
    hψs := e.surjective.comp Ideal.Quotient.mk_surjective
    hψker := by
      rw [RingHom.ker_comp_of_injective _ e.injective]
      exact Ideal.mk_ker
    hψC := he1
    hψX := he2 }⟩

theorem step_main (g : QGerm W) (D : PencilData g.S g.x g.y) :
    RuledOver g.dom.resImage ∨ ∃ g' : QGerm W, g.Next g' := by
  haveI := D.noeth
  have hRW : D.R ≤ W.toSubring := D.hmin _ (fun z => g.dom.le z.2) g.yx
  have hx1ne : D.x1 ≠ 0 := fun h => g.x_ne (by rw [← D.hx1, h]; rfl)
  let θ := theta D.R hRW
  have hθx : θ D.x1 = 0 := by
    rw [theta_eq_zero_iff, D.hx1]
    apply g.dom.nonunit g.x
    intro hu
    have : g.x ∈ maximalIdeal g.S := by
      rw [g.span]; exact Ideal.subset_span (by simp)
    exact (IsLocalRing.mem_maximalIdeal _).1 this hu
  have hker_le : RingHom.ker D.ψ ≤ RingHom.ker θ := by
    rw [D.hψker, Ideal.span_le]
    intro z hz
    rw [Set.mem_singleton_iff.1 hz]
    exact hθx
  obtain ⟨θb, hθb⟩ : ∃ θb : Polynomial (ResidueField g.S) →+* ResidueField W,
      θb.comp D.ψ = θ :=
    ⟨RingHom.liftOfRightInverse D.ψ _ (Function.rightInverse_surjInv D.hψs) ⟨θ, hker_le⟩,
      RingHom.liftOfRightInverse_comp _ _ _ _⟩
  have hθb' : ∀ r, θb (D.ψ r) = θ r := fun r => by rw [← hθb]; rfl
  have hresC : ∀ r : ResidueField g.S, θb (Polynomial.C r) = g.dom.resMap r := by
    intro r
    obtain ⟨z, rfl⟩ := residue_surjective r
    rw [← D.hψC z, hθb', theta_apply]
    exact (resMap_residue g.dom z).symm
  have hresMap : g.dom.resMap = θb.comp Polynomial.C := RingHom.ext fun r => (hresC r).symm
  have hresImage : g.dom.resImage = constField θb := by
    unfold Dominated.resImage
    rw [hresMap]
  have hτ : θb Polynomial.X = θ ⟨(g.y : K) / g.x, D.ht⟩ := by rw [← hθb', D.hψX]
  have hmem_ker : ∀ r : D.R, θ r = 0 ↔ r ∈ RingHom.ker θ := fun r => (RingHom.mem_ker).symm
  rcases dichotomy D.ψ D.hψs D.x1 D.hψker θ θb hθb with ⟨hinj, hker⟩ | ⟨p, hp0, hψp, hker⟩
  · left
    have hP : ∀ r : D.R, (r : K) ∈ W.nonunits ↔ r ∈ Ideal.span {D.x1} := fun r => by
      rw [← theta_eq_zero_iff D.R hRW r, hmem_ker, hker]
    have hprime : (Ideal.span {D.x1}).IsPrime := hker ▸ RingHom.ker_isPrime θ
    have hfrac : ∀ w ∈ W, ∃ a b : D.R, b ≠ 0 ∧ w * (b : K) = a := by
      intro w _
      obtain ⟨a, b, hb, hab⟩ := g.frac w
      exact ⟨⟨a, D.hSR a⟩, ⟨b, D.hSR b⟩, fun h => hb (Subtype.ext (by simpa using congrArg Subtype.val h)), hab⟩
    have hloc := terminal_loc D.R hRW D.x1 hx1ne hprime hP hfrac
    have hadj : IntermediateField.adjoin (constField θb) {θb Polynomial.X} = ⊤ := by
      rw [eq_top_iff]
      intro w _
      obtain ⟨w0, rfl⟩ := residue_surjective w
      obtain ⟨a, b, hb, hab⟩ := hloc w0 w0.2
      have hbθ : θ b ≠ 0 := fun h => hb (by rw [← hker]; exact h)
      have hmul : residue W w0 * θ b = θ a := by
        rw [theta_apply, theta_apply, ← map_mul]
        congr 1
        exact Subtype.ext hab
      have hθa : θ a ∈ IntermediateField.adjoin (constField θb) {θb Polynomial.X} := by
        rw [← hθb']; exact apply_mem_adjoin θb _
      have hθb2 : θ b ∈ IntermediateField.adjoin (constField θb) {θb Polynomial.X} := by
        rw [← hθb']; exact apply_mem_adjoin θb _
      have : residue W w0 = θ a * (θ b)⁻¹ := by
        field_simp
        exact hmul
      rw [this]
      exact mul_mem hθa (inv_mem hθb2)
    refine ⟨g.dom.resImage, θb Polynomial.X, le_rfl, ?_, ?_, ?_⟩
    · intro z hz
      exact isAlgebraic_algebraMap (⟨z, hz⟩ : g.dom.resImage)
    · rw [hresImage]; exact transcendental_of_injective θb hinj
    · rw [hresImage]; exact hadj
  · right
    haveI hPprime : (RingHom.ker θ).IsPrime := RingHom.ker_isPrime θ
    have hprime : (Ideal.span {D.x1}).IsPrime := D.hψker ▸ RingHom.ker_isPrime D.ψ
    have hpK : p ∉ Ideal.span {D.x1} := fun h => hψp (by
      rw [← D.hψker] at h; exact h)
    have hlt : Ideal.span {D.x1} < RingHom.ker θ := by
      refine lt_of_le_of_ne ?_ ?_
      · rw [Ideal.span_le]
        intro z hz
        rw [Set.mem_singleton_iff.1 hz]; exact hθx
      · intro h
        apply hpK
        rw [h]; exact hp0
    have hreg := locSub_regular D.R (RingHom.ker θ) D.x1 p hker hx1ne hprime hlt
    have hP : ∀ r : D.R, r ∈ RingHom.ker θ ↔ (r : K) ∈ W.nonunits := fun r => by
      rw [RingHom.mem_ker]; exact theta_eq_zero_iff D.R hRW r
    have hdomS := locSub_dominated D.R (RingHom.ker θ) hRW hP
    have hnoninj : ¬ Function.Injective θb := by
      intro hinj
      apply hψp
      apply hinj
      rw [hθb', hp0, map_zero]
    have hτalg := isAlgebraic_of_not_injective θb hnoninj
    have hp0K : (p : K) ≠ 0 := fun h => hψp (by
      have : p = 0 := Subtype.ext h
      rw [this, map_zero])
    have mk : ∀ a b : D.R, ((D.x1 = a ∧ p = b) ∨ (D.x1 = b ∧ p = a)) → (a : K) ≠ 0 →
        (b : K) / (a : K) ∈ W → ∃ g' : QGerm W, g.Next g' := by
      intro a b hab ha0 hbW
      have hPab : RingHom.ker θ = Ideal.span {a, b} := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hker
        · rw [hker, Ideal.span_pair_comm]
      have hmem : ∀ r : D.R, (r : K) ∈ locSub D.R (RingHom.ker θ) := fun r =>
        le_locSub D.R (RingHom.ker θ) r.2
      refine ⟨{ S := locSub D.R (RingHom.ker θ)
                isLocal := locSub_isLocalRing D.R (RingHom.ker θ)
                isReg := hreg.1
                dim_two := hreg.2
                frac := ?_
                dom := hdomS
                x := ⟨(a : K), hmem a⟩
                y := ⟨(b : K), hmem b⟩
                x_ne := ha0
                span := maximalIdeal_locSub D.R (RingHom.ker θ) a b hPab
                yx := hbW }, ?_⟩
      · intro z
        obtain ⟨a0, b0, hb0, hab0⟩ := g.frac z
        exact ⟨⟨(a0 : K), hmem ⟨a0, D.hSR a0⟩⟩, ⟨(b0 : K), hmem ⟨b0, D.hSR b0⟩⟩,
          fun h => hb0 (Subtype.ext (by simpa using congrArg Subtype.val h)), hab0⟩
      · refine ⟨fun z hz => hmem ⟨z, D.hSR ⟨z, hz⟩⟩, hmem ⟨_, D.ht⟩, ?_, ?_⟩
        · intro w hw
          obtain ⟨r, rfl⟩ := RingHom.mem_fieldRange.1 hw
          obtain ⟨z, rfl⟩ := residue_surjective r
          refine RingHom.mem_fieldRange.2 ⟨residue _ ⟨(z : K), hmem ⟨z, D.hSR z⟩⟩, ?_⟩
          rw [resMap_residue, resMap_residue]
        · intro w hw
          obtain ⟨r, rfl⟩ := RingHom.mem_fieldRange.1 hw
          obtain ⟨z, rfl⟩ := residue_surjective r
          rw [resMap_residue]
          obtain ⟨a0, b0, hb0, hz⟩ := z.2
          have hbθ : θ b0 ≠ 0 := fun h => hb0 ((RingHom.mem_ker).2 h)
          have hmul : residue W ⟨(z : K), hdomS.le z.2⟩ * θ b0 = θ a0 := by
            rw [theta_apply, theta_apply, ← map_mul]
            congr 1
            exact Subtype.ext hz
          have hθa : θ a0 ∈ IntermediateField.adjoin (constField θb) {θb Polynomial.X} := by
            rw [← hθb']; exact apply_mem_adjoin θb _
          have hθb2 : θ b0 ∈ IntermediateField.adjoin (constField θb) {θb Polynomial.X} := by
            rw [← hθb']; exact apply_mem_adjoin θb _
          have : residue W ⟨(z : K), hdomS.le z.2⟩ = θ a0 * (θ b0)⁻¹ := by
            field_simp
            exact hmul
          rw [hresImage, this]
          exact isAlgebraic_of_mem_adjoin θb hτalg (mul_mem hθa (inv_mem hθb2))
    by_cases hW : (p : K) / (D.x1 : K) ∈ W
    · exact mk D.x1 p (Or.inl ⟨rfl, rfl⟩) (by rw [D.hx1]; exact g.x_ne) hW
    · have h2 : ((p : K) / (D.x1 : K))⁻¹ ∈ W := (W.mem_or_inv_mem _).resolve_left hW
      rw [inv_div] at h2
      exact mk p D.x1 (Or.inr ⟨rfl, rfl⟩) hp0K h2

end Main

end Step

end KLOS.Abh

end
