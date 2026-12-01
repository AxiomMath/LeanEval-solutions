module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Group
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# B-3B transport: the generic group theory

`K ↠ B` with kernel `⟨u⟩`, `u` a central involution of `K` (here `K = C_M(u)`, `B = K/⟨u⟩`).
* `exists_lift_cent`: for `t ∈ K` of order 3, `C_B(π t) = π (C_K(t))`.
* `commutator_of_local`: the descent of the local statement `HL` to `B`.
* `hodd3B_of_body`: `HOdd`-shape statement for all order-3 elements outside a class predicate `A`,
  from the statement at one representative `tB`.
-/

public section

open scoped commutatorElement

namespace CFSG.LeanEval.Ore.BD.B3B

variable {K B : Type*} [Group K] [Group B]

/-- an element of `⟨u⟩` with `u² = 1` is `1` or `u` -/
theorem mem_zpowers_of_sq {u x : K} (hu : u ^ 2 = 1) (hx : x ∈ Subgroup.zpowers u) :
    x = 1 ∨ x = u := by
  obtain ⟨n, hn⟩ := hx
  have e : x = u ^ n := hn.symm
  subst e
  have h2 : u ^ (2 : ℤ) = 1 := by exact_mod_cast hu
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' n
  · left; rw [hm, zpow_mul, h2, one_zpow]
  · right; rw [hm, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]

/-- **(T)** centralisers of odd-order (order dividing 3) elements lift through the central quotient. -/
theorem exists_lift_cent (π : K →* B) (hπ : Function.Surjective π) {u : K}
    (hker : π.ker = Subgroup.zpowers u) (hu2 : u ^ 2 = 1) (huc : ∀ k : K, k * u = u * k)
    {t : K} (ht3 : t ^ 3 = 1) {b : B} (hb : b ∈ Subgroup.centralizer ({π t} : Set B)) :
    ∃ g ∈ Subgroup.centralizer ({t} : Set K), π g = b := by
  obtain ⟨g, rfl⟩ := hπ b
  refine ⟨g, ?_, rfl⟩
  rw [Subgroup.mem_centralizer_singleton_iff]
  have hb' : π g * π t = π t * π g := Subgroup.mem_centralizer_singleton_iff.1 hb
  have hx : g * t * g⁻¹ * t⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker]
    have h : π (g * t * g⁻¹ * t⁻¹) = π g * π t * (π g)⁻¹ * (π t)⁻¹ := by
      simp only [map_mul, map_inv]
    rw [h, hb']; group
  rw [hker] at hx
  have key : g * t * g⁻¹ = t := by
    rcases mem_zpowers_of_sq hu2 hx with h1 | h1
    · exact mul_inv_eq_one.1 h1
    · have hgt : g * t * g⁻¹ = u * t := by
        have : g * t * g⁻¹ = (g * t * g⁻¹ * t⁻¹) * t := by group
        rw [this, h1]
      have h3 : (g * t * g⁻¹) ^ 3 = 1 := by
        rw [conj_pow, ht3]; simp
      rw [hgt] at h3
      have hcomm : Commute u t := (huc t).symm
      rw [hcomm.mul_pow, ht3, mul_one] at h3
      have hu3 : u ^ 3 = u := by rw [pow_succ, hu2, one_mul]
      rw [hu3] at h3
      rw [hgt, h3, one_mul]
  calc g * t = (g * t * g⁻¹) * g := by group
    _ = t * g := by rw [key]

/-- **(R) descent.**  If every admissible `g ∈ C_K(t)` is `⁅x,y⁆` or `⁅x,y⁆ · u` with `x,y ∈ K`, then every
admissible element of `C_B(π t)` is a commutator of `B`. -/
theorem commutator_of_local (π : K →* B) (hπ : Function.Surjective π) {u : K}
    (hker : π.ker = Subgroup.zpowers u) (hu2 : u ^ 2 = 1) (huc : ∀ k : K, k * u = u * k)
    {t : K} (ht3 : t ^ 3 = 1) (P : B → Prop)
    (HL : ∀ g ∈ Subgroup.centralizer ({t} : Set K), P (π g) →
      ∃ x y : K, g = ⁅x, y⁆ ∨ g = ⁅x, y⁆ * u)
    {b : B} (hb : b ∈ Subgroup.centralizer ({π t} : Set B)) (hP : P b) : b ∈ commutatorSet B := by
  obtain ⟨g, hg, rfl⟩ := exists_lift_cent π hπ hker hu2 huc ht3 hb
  obtain ⟨x, y, h⟩ := HL g hg hP
  refine ⟨π x, π y, ?_⟩
  rcases h with h | h
  · rw [h, map_commutatorElement]
  · have hu : π u = 1 := by
      rw [← MonoidHom.mem_ker, hker]; exact Subgroup.mem_zpowers u
    rw [h, map_mul, map_commutatorElement, hu, mul_one]

/-- conjugation invariance of the covering statement. -/
theorem body_conj (R : B → Prop) (hR : ∀ c g : B, R (c * g * c⁻¹) ↔ R g) (t c : B)
    (h : ∀ g ∈ Subgroup.centralizer ({t} : Set B), t ∈ Subgroup.zpowers g → R g →
      g ∈ commutatorSet B) :
    ∀ g ∈ Subgroup.centralizer ({c * t * c⁻¹} : Set B), c * t * c⁻¹ ∈ Subgroup.zpowers g →
      R g → g ∈ commutatorSet B := by
  intro g hg hz hRg
  have hg' : c⁻¹ * g * c ∈ Subgroup.centralizer ({t} : Set B) := by
    rw [Subgroup.mem_centralizer_singleton_iff] at hg ⊢
    calc c⁻¹ * g * c * t = c⁻¹ * (g * (c * t * c⁻¹)) * c := by group
      _ = c⁻¹ * ((c * t * c⁻¹) * g) * c := by rw [hg]
      _ = t * (c⁻¹ * g * c) := by group
  have hz' : t ∈ Subgroup.zpowers (c⁻¹ * g * c) := by
    obtain ⟨n, hn⟩ := hz
    refine ⟨n, ?_⟩
    have hn' : g ^ n = c * t * c⁻¹ := hn
    have e : (c⁻¹ * g * c) ^ n = c⁻¹ * g ^ n * c := by
      have := conj_zpow (a := c⁻¹) (b := g) (i := n)
      simpa [mul_assoc] using this
    show (c⁻¹ * g * c) ^ n = t
    rw [e, hn']; group
  have hR' : R (c⁻¹ * g * c) := by
    have := (hR c⁻¹ g).2 hRg
    simpa using this
  obtain ⟨x, y, hxy⟩ := h _ hg' hz' hR'
  refine ⟨c * x * c⁻¹, c * y * c⁻¹, ?_⟩
  have : g = c * (c⁻¹ * g * c) * c⁻¹ := by group
  rw [this, ← hxy]
  simp [commutatorElement_def]; group

/-- The admissibility condition of `hodd3B` (L0‴: not a pure 3-power, and the involution power is not `zB`-conjugate). -/
@[expose] def Adm (zB : B) (g : B) : Prop :=
  (¬ ∃ k, orderOf g = 3 ^ k) ∧ (orderOf g % 2 = 0 → ¬ IsConj (g ^ (orderOf g / 2)) zB)

/-- The admissibility predicate `Adm zB` is invariant under conjugation. -/
theorem adm_conj (zB c g : B) : Adm zB (c * g * c⁻¹) ↔ Adm zB g := by
  have ho : orderOf (c * g * c⁻¹) = orderOf g := by
    have := orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective g
    simpa [MulAut.conj_apply] using this
  unfold Adm
  rw [ho, conj_pow]
  have : IsConj ((c * g ^ (orderOf g / 2) * c⁻¹)) zB ↔ IsConj (g ^ (orderOf g / 2)) zB := by
    constructor
    · intro h
      exact (isConj_iff.2 ⟨c, by group⟩ : IsConj (g ^ (orderOf g / 2)) (c * g ^ (orderOf g / 2) * c⁻¹)).trans h
    · intro h
      exact (isConj_iff.2 ⟨c⁻¹, by group⟩ : IsConj (c * g ^ (orderOf g / 2) * c⁻¹) (g ^ (orderOf g / 2))).trans h
  simp only [this]

/-- **Final shape.** If every order-3 element not satisfying `A` is conjugate to `tB`, and the covering
statement holds at `tB`, then `hodd3B` holds for all such elements. -/
theorem hodd3B_of_body (zB tB : B) (A : B → Prop)
    (hlink : ∀ t : B, orderOf t = 3 → ¬ A t → IsConj tB t)
    (hbody : ∀ g ∈ Subgroup.centralizer ({tB} : Set B), tB ∈ Subgroup.zpowers g → Adm zB g →
      g ∈ commutatorSet B) :
    ∀ t : B, orderOf t = 3 → ¬ A t →
      ∀ g ∈ Subgroup.centralizer ({t} : Set B), t ∈ Subgroup.zpowers g →
        (¬ ∃ k, orderOf g = 3 ^ k) →
        (orderOf g % 2 = 0 → ¬ IsConj (g ^ (orderOf g / 2)) zB) → g ∈ commutatorSet B := by
  intro t ht hA g hg hz h1 h2
  obtain ⟨c, hc⟩ := isConj_iff.1 (hlink t ht hA)
  have hconj := body_conj (Adm zB) (adm_conj zB) tB c hbody
  rw [hc] at hconj
  exact hconj g hg hz ⟨h1, h2⟩

/-- conjugate elements have centralisers of the same cardinality -/
theorem card_centralizer_of_isConj {a b : B} (h : IsConj a b) :
    Nat.card (Subgroup.centralizer ({a} : Set B)) = Nat.card (Subgroup.centralizer ({b} : Set B)) := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  refine Nat.card_congr (Equiv.ofBijective
    (fun x => ⟨c * x.1 * c⁻¹, ?_⟩) ⟨?_, ?_⟩)
  · have hx := Subgroup.mem_centralizer_singleton_iff.1 x.2
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc c * x.1 * c⁻¹ * (c * a * c⁻¹) = c * (x.1 * a) * c⁻¹ := by group
      _ = c * (a * x.1) * c⁻¹ := by rw [hx]
      _ = c * a * c⁻¹ * (c * x.1 * c⁻¹) := by group
  · intro x y hxy
    have := congrArg Subtype.val hxy
    apply Subtype.ext
    simpa using this
  · intro y
    refine ⟨⟨c⁻¹ * y.1 * c, ?_⟩, ?_⟩
    · have hy := Subgroup.mem_centralizer_singleton_iff.1 y.2
      rw [Subgroup.mem_centralizer_singleton_iff]
      calc c⁻¹ * y.1 * c * a = c⁻¹ * (y.1 * (c * a * c⁻¹)) * c := by group
        _ = c⁻¹ * ((c * a * c⁻¹) * y.1) * c := by rw [hy]
        _ = a * (c⁻¹ * y.1 * c) := by group
    · apply Subtype.ext; show c * (c⁻¹ * y.1 * c) * c⁻¹ = y.1; group

/-- **`hlink` from the two-class statement.** Every order-3 element is conjugate to `r0` (class 3A, which
satisfies `A`, a conjugation-invariant predicate) or to `r1` (3B).  If `tB` has order 3 and its centraliser
is not as large as that of `r0`, then `¬ A t` forces `t ~ tB`. -/
theorem hlink_of_two_classes (A : B → Prop) (hA : ∀ a b : B, IsConj a b → A a → A b) (r0 r1 tB : B)
    (hcl : ∀ t : B, orderOf t = 3 → IsConj r0 t ∨ IsConj r1 t) (hr0 : A r0) (htB : orderOf tB = 3)
    (hcard : Nat.card (Subgroup.centralizer ({tB} : Set B)) ≠
      Nat.card (Subgroup.centralizer ({r0} : Set B))) :
    ∀ t : B, orderOf t = 3 → ¬ A t → IsConj tB t := by
  intro t ht hnA
  have h1 : IsConj r1 t := (hcl t ht).resolve_left (fun h => hnA (hA _ _ h hr0))
  have h2 : IsConj r1 tB := (hcl tB htB).resolve_left (fun h => hcard (card_centralizer_of_isConj h.symm))
  exact h2.symm.trans h1

/-- **Order of the lifted centraliser.**  `|C_K(t)| = 2 · |C_B(π t)|`. -/
theorem card_cent_quot (π : K →* B) (hπ : Function.Surjective π) {u : K}
    (hker : π.ker = Subgroup.zpowers u) (hu2 : u ^ 2 = 1) (hu1 : u ≠ 1)
    (huc : ∀ k : K, k * u = u * k) {t : K} (ht3 : t ^ 3 = 1) :
    Nat.card (Subgroup.centralizer ({t} : Set K)) =
      2 * Nat.card (Subgroup.centralizer ({π t} : Set B)) := by
  set D := Subgroup.centralizer ({t} : Set K)
  set φ : D →* B := π.comp D.subtype
  have hrange : φ.range = Subgroup.centralizer ({π t} : Set B) := by
    ext b
    constructor
    · rintro ⟨g, rfl⟩
      rw [Subgroup.mem_centralizer_singleton_iff]
      have := Subgroup.mem_centralizer_singleton_iff.1 g.2
      show π g.1 * π t = π t * π g.1
      rw [← map_mul, ← map_mul, this]
    · intro hb
      obtain ⟨g, hg, rfl⟩ := exists_lift_cent π hπ hker hu2 huc ht3 hb
      exact ⟨⟨g, hg⟩, rfl⟩
  have hkerφ : Nat.card φ.ker = 2 := by
    have hu : u ∈ D := by
      rw [Subgroup.mem_centralizer_singleton_iff]; exact (huc t).symm
    have : φ.ker = (Subgroup.zpowers (⟨u, hu⟩ : D)) := by
      ext x
      rw [MonoidHom.mem_ker]
      constructor
      · intro hx
        have hx' : x.1 ∈ π.ker := hx
        rw [hker] at hx'
        rcases mem_zpowers_of_sq hu2 hx' with h1 | h1
        · have : x = 1 := Subtype.ext h1
          rw [this]; exact Subgroup.one_mem _
        · have : x = ⟨u, hu⟩ := Subtype.ext h1
          rw [this]; exact Subgroup.mem_zpowers _
      · intro hx
        obtain ⟨n, rfl⟩ := hx
        show π (((⟨u, hu⟩ : D) ^ n : D) : K) = 1
        have : π u = 1 := by rw [← MonoidHom.mem_ker, hker]; exact Subgroup.mem_zpowers u
        simp only [Subgroup.coe_zpow, map_zpow]
        change (π u) ^ n = 1
        rw [this, one_zpow]
    rw [this, Nat.card_zpowers]
    have h2 : orderOf (⟨u, hu⟩ : D) = 2 := by
      apply orderOf_eq_prime
      · apply Subtype.ext; simpa [pow_two] using hu2
      · intro h; exact hu1 (congrArg Subtype.val h)
    exact h2
  have := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [hkerφ] at this
  have hq : Nat.card (D ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  rw [hq, hrange] at this
  rw [this]; ring

end CFSG.LeanEval.Ore.BD.B3B
