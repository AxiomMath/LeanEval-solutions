module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.End
public import Mathlib.Tactic.Group
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Products of `q`-th powers: basic API (node `pw-basic`)

`IsPowProd q h g`: `g` is a product of `h` `q`-th powers. The two sources of `q`-th powers used
everywhere are
* elements of order prime to `q` (`isPowProd_one_of_coprime`), e.g. `p`-elements for `p ∤ q`;
* `a t a⁻¹ t⁻¹` with `t` of order prime to `q` (`isPowProd_two_conj_mul_inv`), combined with the
  fixed-point-free lemma `fpf_surj` (if `t` normalises a finite subgroup `V` and centralises no
  non-trivial element of `V`, then every `v ∈ V` is `a t a⁻¹ t⁻¹` with `a ∈ V`).
-/

public section

namespace NikolovSegal.PowerWidth

universe u

variable {G : Type*} [Group G]

/-- `g` is a product of `h` `q`-th powers. -/
@[expose] def IsPowProd (q h : ℕ) (g : G) : Prop :=
  ∃ x : Fin h → G, g = prodFin fun k => x k ^ q

/-- Every element of `G` is a product of `h` `q`-th powers. -/
@[expose] def PowWidthLE (G : Type*) [Group G] (q h : ℕ) : Prop :=
  ∀ g : G, IsPowProd q h g

/-- `g` is a product of `N` elements of `X`. -/
@[expose] def IsProdOf (X : Set G) (N : ℕ) (g : G) : Prop :=
  ∃ x : Fin N → G, (∀ i, x i ∈ X) ∧ g = prodFin x

variable {q h h₁ h₂ : ℕ}

theorem IsPowProd.one (q : ℕ) : IsPowProd q 0 (1 : G) := by
  exact ⟨Fin.elim0, by simp [prodFin]⟩

theorem IsPowProd.mul {a b : G} (ha : IsPowProd q h₁ a) (hb : IsPowProd q h₂ b) :
    IsPowProd q (h₁ + h₂) (a * b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  refine ⟨Fin.append x y, ?_⟩
  simp only [prodFin, List.ofFn_add]
  simp [Fin.append_left, Fin.append_right]

theorem IsPowProd.mono {g : G} (hh : h₁ ≤ h₂) (hg : IsPowProd q h₁ g) : IsPowProd q h₂ g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  have h1 : IsPowProd q k (1 : G) := ⟨fun _ => 1, by simp [prodFin]⟩
  simpa using hg.mul h1

theorem IsPowProd.inv {g : G} (hg : IsPowProd q h g) : IsPowProd q h g⁻¹ := by
  induction h generalizing g with
  | zero =>
    obtain ⟨x, rfl⟩ := hg
    exact ⟨Fin.elim0, by simp [prodFin]⟩
  | succ n ih =>
    obtain ⟨x, rfl⟩ := hg
    have h1 : IsPowProd q n (prodFin fun k : Fin n => x k.succ ^ q) := ⟨fun k => x k.succ, rfl⟩
    have h2 : IsPowProd q 1 ((x 0)⁻¹ ^ q) := ⟨fun _ => (x 0)⁻¹, by simp [prodFin]⟩
    have := (ih h1).mul h2
    convert this using 1
    simp [prodFin, List.ofFn_succ, mul_inv_rev, inv_pow]

theorem IsPowProd.map {H : Type*} [Group H] (f : G →* H) {g : G} (hg : IsPowProd q h g) :
    IsPowProd q h (f g) := by
  obtain ⟨x, rfl⟩ := hg
  refine ⟨fun k => f (x k), ?_⟩
  simp only [prodFin]
  rw [map_list_prod, List.map_ofFn]
  simp [Function.comp_def, map_pow]

theorem IsPowProd.conj {g : G} (hg : IsPowProd q h g) (a : G) : IsPowProd q h (a * g * a⁻¹) := by
  have := hg.map (MulAut.conj a).toMonoidHom
  simpa using this

theorem IsPowProd.of_mulEquiv {H : Type*} [Group H] (e : G ≃* H) {g : G}
    (hg : IsPowProd q h g) : IsPowProd q h (e g) :=
  hg.map e.toMonoidHom

theorem PowWidthLE.of_mulEquiv {H : Type*} [Group H] (e : G ≃* H) (hG : PowWidthLE G q h) :
    PowWidthLE H q h := by
  intro g
  simpa using (hG (e.symm g)).of_mulEquiv e

theorem PowWidthLE.of_surjective {H : Type*} [Group H] (f : G →* H) (hf : Function.Surjective f)
    (hG : PowWidthLE G q h) : PowWidthLE H q h := by
  intro g
  obtain ⟨a, rfl⟩ := hf g
  exact (hG a).map f

theorem PowWidthLE.mono (hh : h₁ ≤ h₂) (hG : PowWidthLE G q h₁) : PowWidthLE G q h₂ :=
  fun g => (hG g).mono hh

/-- An element of order prime to `q` is a `q`-th power. -/
theorem isPowProd_one_of_coprime {g : G} (hg : Nat.Coprime (orderOf g) q) : IsPowProd q 1 g := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hg.symm
  refine ⟨fun _ => g ^ u, ?_⟩
  have h1 : g ^ (orderOf g : ℤ) = 1 := by simpa using pow_orderOf_eq_one g
  have : (g ^ u) ^ q = g := by
    calc (g ^ u) ^ q = g ^ (u * q) := by rw [← zpow_natCast, ← zpow_mul]
      _ = g ^ (u * q + v * orderOf g) * (g ^ (orderOf g : ℤ)) ^ (-v) := by
          rw [← zpow_mul, ← zpow_add]; congr 1; ring
      _ = g := by rw [huv, h1]; simp
  simp [prodFin, this]

/-- A `p`-element is a `q`-th power when `p ∤ q`. -/
theorem isPowProd_one_of_pow_prime_pow {p a : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) {g : G}
    (hg : g ^ p ^ a = 1) : IsPowProd q 1 g := by
  refine isPowProd_one_of_coprime ?_
  exact Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hg)
    (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 hpq))

/-- `a t a⁻¹ t⁻¹` is a product of two `q`-th powers when `t` has order prime to `q`. -/
theorem isPowProd_two_conj_mul_inv {t : G} (ht : Nat.Coprime (orderOf t) q) (a : G) :
    IsPowProd q 2 (a * t * a⁻¹ * t⁻¹) := by
  have h1 : IsPowProd q 1 t := isPowProd_one_of_coprime ht
  have h2 : IsPowProd q 1 t⁻¹ := isPowProd_one_of_coprime (by simpa using ht)
  exact (h1.conj a).mul h2

/-- Fixed-point-free action: if `t` normalises the finite subgroup `V` and commutes with no
non-trivial element of `V`, every element of `V` is `a t a⁻¹ t⁻¹` with `a ∈ V`. -/
theorem fpf_surj (V : Subgroup G) [Finite V] (t : G) (hV : ∀ v ∈ V, t * v * t⁻¹ ∈ V)
    (hfix : ∀ v ∈ V, t * v = v * t → v = 1) : ∀ v ∈ V, ∃ a ∈ V, v = a * t * a⁻¹ * t⁻¹ := by
  intro v hv
  let f : V → V := fun a => ⟨(a : G) * t * (a : G)⁻¹ * t⁻¹, by
    have : (a : G) * t * (a : G)⁻¹ * t⁻¹ = a * (t * (a : G)⁻¹ * t⁻¹) := by group
    rw [this]; exact V.mul_mem a.2 (hV _ (V.inv_mem a.2))⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h : (a : G) * t * (a : G)⁻¹ * t⁻¹ = b * t * (b : G)⁻¹ * t⁻¹ := congrArg Subtype.val hab
    have hc : t * ((b : G)⁻¹ * a) = ((b : G)⁻¹ * a) * t := by
      have h' : (a : G) * t * (a : G)⁻¹ = b * t * (b : G)⁻¹ := mul_right_cancel h
      calc t * ((b : G)⁻¹ * a) = (b : G)⁻¹ * (b * t * (b : G)⁻¹) * a := by group
        _ = (b : G)⁻¹ * (a * t * (a : G)⁻¹) * a := by rw [h']
        _ = ((b : G)⁻¹ * a) * t := by group
    have := hfix _ (V.mul_mem (V.inv_mem b.2) a.2) hc
    exact Subtype.ext (inv_mul_eq_one.mp this).symm
  obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp hinj ⟨v, hv⟩
  exact ⟨a, a.2, (congrArg Subtype.val ha).symm⟩

/-- The combination used for root/radical subgroups. -/
theorem isPowProd_two_of_fpf (V : Subgroup G) [Finite V] (t : G) (ht : Nat.Coprime (orderOf t) q)
    (hV : ∀ v ∈ V, t * v * t⁻¹ ∈ V) (hfix : ∀ v ∈ V, t * v = v * t → v = 1) {v : G} (hv : v ∈ V) :
    IsPowProd q 2 v := by
  obtain ⟨a, -, rfl⟩ := fpf_surj V t hV hfix v hv
  exact isPowProd_two_conj_mul_inv ht a

/-- Products of elements which are each products of `h` `q`-th powers. -/
theorem IsProdOf.isPowProd {X : Set G} {N : ℕ} (hX : ∀ x ∈ X, IsPowProd q h x) {g : G}
    (hg : IsProdOf X N g) : IsPowProd q (N * h) g := by
  induction N generalizing g with
  | zero =>
    obtain ⟨x, -, rfl⟩ := hg
    simpa [prodFin] using IsPowProd.one (G := G) q
  | succ n ih =>
    obtain ⟨x, hx, rfl⟩ := hg
    have h1 : IsPowProd q h (x 0) := hX _ (hx 0)
    have h2 : IsPowProd q (n * h) (prodFin fun k : Fin n => x k.succ) :=
      ih ⟨fun k => x k.succ, fun k => hx _, rfl⟩
    have := h1.mul h2
    rw [show (n + 1) * h = h + n * h by ring]
    convert this using 1
    simp [prodFin, List.ofFn_succ]

end NikolovSegal.PowerWidth
