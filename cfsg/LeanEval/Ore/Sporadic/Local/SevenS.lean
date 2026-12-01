module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Tactic.Group

/-!
# 7S-1, 7S-2: involutions acting on `p`-groups of odd order

Fixed points of involutions: an involution of an odd-order set has a fixed point
(`involutive_odd_has_fixed`); an involutive automorphism preserving a coset of an odd-order
subgroup has a fixed point in it (`fixed_coset_lift`, 7S-1); if its fixed points lie in a small
odd-order subgroup `Z`, it inverts `R / Z` and `R / Z` is abelian (`inv_on_quot_of_small_fix`, 7S-2).
Also `trivOnQuot`, the subgroup acting trivially on `R / Z`, and `conj_comm_mod_pgroup` (7S-3):
for `R` a maximal normal `p`-subgroup with `C_C(R) ≤ R`, an involution inverting `R / Z` has
`[c, w] ∈ R` for all `c`.
-/

public section

namespace CFSG.LeanEval.Ore

/-- An involution of a finite type of odd cardinality has a fixed point. -/
theorem involutive_odd_has_fixed {α : Type*} [Finite α] (f : α → α)
    (hf : Function.Involutive f) (hodd : Odd (Nat.card α)) : ∃ x, f x = x := by
  classical
  haveI := Fintype.ofFinite α
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F : Function.End α := f
  have h2 : F ^ 2 ^ 1 = 1 := by
    rw [pow_one, pow_two]; exact funext hf
  have hmod := Equiv.Perm.card_fixedPoints_modEq (f := F) h2
  by_contra hne
  push Not at hne
  have hempty : Fintype.card (Function.fixedPoints f) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨x, hx⟩ => hne x hx⟩
  rw [hempty, ← Nat.card_eq_fintype_card] at hmod
  have : 2 ∣ Nat.card α := (Nat.modEq_zero_iff_dvd).1 hmod
  exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 this)

/-- **7S-1.** If an involutive automorphism `σ` of `R` preserves the coset `r N` (equivalently
`r⁻¹ σ r ∈ N`) and `N` has odd order, then `r N` contains a `σ`-fixed point. -/
theorem fixed_coset_lift {R : Type*} [Group R] [Finite R] (N : Subgroup R)
    (hN : Odd (Nat.card N)) (σ : R ≃* R) (hσ : ∀ r, σ (σ r) = r)
    (hσN : ∀ n ∈ N, σ n ∈ N) (r : R) (hr : r⁻¹ * σ r ∈ N) :
    ∃ n ∈ N, σ (r * n) = r * n := by
  set a : R := r⁻¹ * σ r with ha
  have haσ : σ a = a⁻¹ := by
    rw [ha, map_mul, map_inv, hσ]; group
  let τ : N → N := fun n => ⟨a * σ n, N.mul_mem hr (hσN _ n.2)⟩
  have hτ : Function.Involutive τ := by
    intro n
    apply Subtype.ext
    show a * σ (a * σ n) = n
    rw [map_mul, hσ, haσ]; group
  obtain ⟨n, hn⟩ := involutive_odd_has_fixed τ hτ hN
  refine ⟨n, n.2, ?_⟩
  have := congrArg Subtype.val hn
  simp only [τ] at this
  rw [map_mul]
  calc σ r * σ n = r * (r⁻¹ * σ r) * σ n := by group
    _ = r * (a * σ n) := by rw [mul_assoc, ← ha]
    _ = r * n := by rw [this]

/-- **7S-2.** Let `σ` be an involutive automorphism of a finite group `R`, `Z` a normal
subgroup of odd order stable under `σ`, with `C_R(σ) ≤ Z`.  Then `σ` inverts `R ⧸ Z`
(`σ r * r ∈ Z`) and `R ⧸ Z` is abelian (all commutators lie in `Z`). -/
theorem inv_on_quot_of_small_fix {R : Type*} [Group R] [Finite R] (Z : Subgroup R) [Z.Normal]
    (hZ : Odd (Nat.card Z)) (σ : R ≃* R) (hσ : ∀ r, σ (σ r) = r)
    (hσZ : ∀ n ∈ Z, σ n ∈ Z) (hfix : ∀ r, σ r = r → r ∈ Z) :
    (∀ r, σ r * r ∈ Z) ∧ (∀ a b : R, a * b * a⁻¹ * b⁻¹ ∈ Z) := by
  let φ : R ⧸ Z →* R ⧸ Z :=
    QuotientGroup.map Z Z (σ : R →* R) (fun n hn => hσZ n hn)
  have hφ : ∀ r : R, φ (r : R ⧸ Z) = ((σ r : R) : R ⧸ Z) := fun r => rfl
  have hinv : Function.Involutive φ := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H r => rw [hφ, hφ, hσ]
  have hfpf : MonoidHom.FixedPointFree φ := by
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H r =>
      rw [hφ] at hx
      have h1 : r⁻¹ * σ r ∈ Z := QuotientGroup.eq.1 hx.symm
      obtain ⟨n, hn, hn'⟩ := fixed_coset_lift Z hZ σ hσ hσZ r h1
      have := hfix _ hn'
      have hr' : r ∈ Z := by simpa using Z.mul_mem this (Z.inv_mem hn)
      exact (QuotientGroup.eq_one_iff r).2 hr'
  have hcoe := hfpf.coe_eq_inv_of_involutive hinv
  constructor
  · intro r
    have := congrFun hcoe (r : R ⧸ Z)
    rw [hφ] at this
    have h3 : (((σ r * r : R)) : R ⧸ Z) = 1 := by
      rw [QuotientGroup.mk_mul, this]; exact inv_mul_cancel _
    exact (QuotientGroup.eq_one_iff _).1 h3
  · intro a b
    have := hfpf.commute_all_of_involutive hinv (a : R ⧸ Z) (b : R ⧸ Z)
    have h3 : (((a * b * a⁻¹ * b⁻¹ : R)) : R ⧸ Z) = 1 := by
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [this.eq]; group
    exact (QuotientGroup.eq_one_iff _).1 h3

/-- The subgroup of `C` acting trivially on `R ⧸ Z`, for `Z` central. -/
def trivOnQuot {C : Type*} [Group C] (R Z : Subgroup C) [R.Normal]
    (hZc : ∀ u ∈ Z, ∀ c : C, c * u = u * c) : Subgroup C where
  carrier := {c | ∀ r ∈ R, c * r * c⁻¹ * r⁻¹ ∈ Z}
  one_mem' := fun r _ => by simpa using Z.one_mem
  mul_mem' := by
    intro a b ha hb r hr
    have h1 := ha r hr
    have h2 := hb r hr
    have : a * b * r * (a * b)⁻¹ * r⁻¹ = (a * (b * r * b⁻¹ * r⁻¹) * a⁻¹) * (a * r * a⁻¹ * r⁻¹) := by
      group
    rw [this]
    refine Z.mul_mem ?_ h1
    have e : a * (b * r * b⁻¹ * r⁻¹) * a⁻¹ = b * r * b⁻¹ * r⁻¹ := by
      rw [hZc _ h2 a, mul_inv_cancel_right]
    rw [e]; exact h2
  inv_mem' := by
    intro a ha r hr
    have h1 := ha (a⁻¹ * r * a) (by
      have := (inferInstance : R.Normal).conj_mem r hr a⁻¹
      simpa using this)
    have h3 := Z.inv_mem h1
    have h4 : (a * (a⁻¹ * r * a) * a⁻¹ * (a⁻¹ * r * a)⁻¹)⁻¹ = a⁻¹ * r * a⁻¹⁻¹ * r⁻¹ := by
      group
    rw [h4] at h3
    exact h3

/-- **7S-3 (generic form).** Let `R ⊴ C` be a normal `p`-subgroup containing every normal
`p`-subgroup, with `C_C(R) ≤ R`; let `Z` be a central subgroup of exponent `p`; let `w` be an
involution that inverts `R ⧸ Z` (on a commutative quotient).  Then `[c, w] ∈ R` for all `c`. -/
theorem conj_comm_mod_pgroup {C : Type*} [Group C] {p : ℕ} (R : Subgroup C) [R.Normal]
    (hRp : IsPGroup p R) (hCR : ∀ x : C, (∀ r ∈ R, x * r = r * x) → x ∈ R)
    (hmax : ∀ N : Subgroup C, N.Normal → IsPGroup p N → N ≤ R)
    (Z : Subgroup C) (hZc : ∀ u ∈ Z, ∀ c : C, c * u = u * c) (hZp : ∀ u ∈ Z, u ^ p = 1)
    (w : C) (hw2 : w * w = 1) (hwinv : ∀ r ∈ R, w * r * w⁻¹ * r ∈ Z) (c : C) :
    c * w * c⁻¹ * w⁻¹ ∈ R := by
  haveI hZn : Z.Normal := ⟨fun u hu g => by
    rw [hZc u hu g, mul_inv_cancel_right]; exact hu⟩
  have hwi : w⁻¹ = w := inv_eq_of_mul_eq_one_right hw2
  -- d acts trivially on R ⧸ Z
  have hd : ∀ r ∈ R, (c * w * c⁻¹ * w⁻¹) * r * (c * w * c⁻¹ * w⁻¹)⁻¹ * r⁻¹ ∈ Z := by
    intro r hr
    let mk : C →* C ⧸ Z := QuotientGroup.mk' Z
    have hW : ∀ s ∈ R, mk w * mk s * (mk w)⁻¹ = (mk s)⁻¹ := by
      intro s hs
      have := hwinv s hs
      have h1 : mk (w * s * w⁻¹ * s) = 1 := (QuotientGroup.eq_one_iff _).2 this
      simp only [map_mul, map_inv] at h1
      exact eq_inv_of_mul_eq_one_left h1
    have hρ : (mk w)⁻¹ * mk r * mk w = (mk r)⁻¹ := by
      have hwi' : (mk w)⁻¹ = mk w := by rw [← map_inv, hwi]
      have := hW r hr
      rw [hwi'] at this ⊢; exact this
    have hS : mk w * (mk c)⁻¹ * (mk r)⁻¹ * mk c * (mk w)⁻¹
        = ((mk c)⁻¹ * (mk r)⁻¹ * mk c)⁻¹ := by
      have hm : c⁻¹ * r⁻¹ * c ∈ R := by
        have := (inferInstance : R.Normal).conj_mem r⁻¹ (R.inv_mem hr) c⁻¹
        simpa using this
      have := hW _ hm
      simpa [map_mul, map_inv, mul_assoc] using this
    have key : mk (c * w * c⁻¹ * w⁻¹) * mk r * (mk (c * w * c⁻¹ * w⁻¹))⁻¹ = mk r := by
      simp only [map_mul, map_inv]
      calc mk c * mk w * (mk c)⁻¹ * (mk w)⁻¹ * mk r *
            (mk c * mk w * (mk c)⁻¹ * (mk w)⁻¹)⁻¹
          = mk c * mk w * (mk c)⁻¹ * ((mk w)⁻¹ * mk r * mk w) * (mk c) * (mk w)⁻¹ * (mk c)⁻¹ := by
            group
        _ = mk c * mk w * (mk c)⁻¹ * (mk r)⁻¹ * (mk c) * (mk w)⁻¹ * (mk c)⁻¹ := by rw [hρ]
        _ = mk c * (mk w * (mk c)⁻¹ * (mk r)⁻¹ * mk c * (mk w)⁻¹) * (mk c)⁻¹ := by group
        _ = mk r := by rw [hS]; group
    apply (QuotientGroup.eq_one_iff _).1
    show mk (_ * r * (_)⁻¹ * r⁻¹) = 1
    simp only [map_mul, map_inv] at key ⊢
    rw [key]; exact mul_inv_cancel _
  -- K = elements acting trivially on R ⧸ Z is a normal p-subgroup
  let K := trivOnQuot R Z hZc
  have hKn : K.Normal := ⟨fun k hk g r hr => by
    have hm : g⁻¹ * r * g ∈ R := by
      have := (inferInstance : R.Normal).conj_mem r hr g⁻¹
      simpa using this
    have h1 := hk _ hm
    have h2 : g * (k * (g⁻¹ * r * g) * k⁻¹ * (g⁻¹ * r * g)⁻¹) * g⁻¹
        = g * k * g⁻¹ * r * (g * k * g⁻¹)⁻¹ * r⁻¹ := by group
    rw [← h2]
    exact hZn.conj_mem _ h1 g⟩
  have hKp : IsPGroup p K := by
    intro x
    have hx := x.2
    have hpow : ∀ r ∈ R, (x : C) ^ p * r = r * (x : C) ^ p := by
      intro r hr
      have hv := hx r hr
      set v := (x : C) * r * (x : C)⁻¹ * r⁻¹ with hvdef
      have hind : ∀ n : ℕ, (x : C) ^ n * r * ((x : C) ^ n)⁻¹ = v ^ n * r := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hvn : (x : C) * v ^ n * (x : C)⁻¹ = v ^ n := by
            rw [hZc _ (Z.pow_mem hv n) (x : C), mul_inv_cancel_right]
          have e : (x : C) ^ (n + 1) * r * ((x : C) ^ (n + 1))⁻¹
              = (x : C) * ((x : C) ^ n * r * ((x : C) ^ n)⁻¹) * (x : C)⁻¹ := by
            rw [pow_succ']; group
          rw [e, ih]
          have e2 : (x : C) * (v ^ n * r) * (x : C)⁻¹
              = ((x : C) * v ^ n * (x : C)⁻¹) * ((x : C) * r * (x : C)⁻¹) := by group
          rw [e2, hvn]
          have e3 : (x : C) * r * (x : C)⁻¹ = v * r := by rw [hvdef]; group
          rw [e3, pow_succ]; exact (mul_assoc _ _ _).symm
      have := hind p
      rw [hZp v hv, one_mul] at this
      exact (mul_inv_eq_iff_eq_mul.1 this)
    have hxp : (x : C) ^ p ∈ R := hCR _ (fun r hr => hpow r hr)
    obtain ⟨m, hm⟩ := hRp ⟨(x : C) ^ p, hxp⟩
    refine ⟨m + 1, ?_⟩
    apply Subtype.ext
    have := congrArg Subtype.val hm
    simp only [Subgroup.coe_pow, Subgroup.coe_one] at this ⊢
    rw [pow_succ', pow_mul]; exact this
  have hKR : K ≤ R := hmax K hKn hKp
  exact hKR (hd)

end CFSG.LeanEval.Ore
