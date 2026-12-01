module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Group

/-!
# HN, the block `C(2A) = 2.HS.2`: abstract group theory

`Kp ≤ G` is a subgroup, `z ∈ Kp` a nontrivial element central in `Kp`, `φ : Kp →* Q` a homomorphism killing `z`
with `|C_G(z)| ≤ N ≤ 2 |φ(Kp)|`.  Then `C_G(z) = Kp`, `ker φ = {1, z}`, and the centralisers in `Kp` of
elements are bounded by those in `Q`.
-/

public section

namespace CFSG.LeanEval.Ore.HNC2A

open Subgroup

variable {G : Type*} [Group G] [Finite G] {Q : Type*} [Group Q] [Finite Q]

/-- the hypotheses of the central-extension argument -/
structure CExt (Kp : Subgroup G) (z : G) (φ : Kp →* Q) (N : ℕ) : Prop where
  hz : z ∈ Kp
  hcomm : ∀ k ∈ Kp, k * z = z * k
  hz1 : z ≠ 1
  hkill : φ ⟨z, hz⟩ = 1
  hC : Nat.card (centralizer ({z} : Set G)) ≤ N
  hQ : N ≤ 2 * Nat.card φ.range

variable {Kp : Subgroup G} {z : G} {φ : Kp →* Q} {N : ℕ}

theorem CExt.le_cent (h : CExt Kp z φ N) : Kp ≤ centralizer ({z} : Set G) := by
  intro k hk
  rw [mem_centralizer_iff]
  intro a ha
  rw [Set.mem_singleton_iff] at ha
  subst ha
  exact (h.hcomm k hk).symm

theorem CExt.card_eq (h : CExt Kp z φ N) :
    Nat.card Kp = Nat.card φ.ker * Nat.card φ.range := by
  have := Subgroup.card_mul_index φ.ker
  rw [Subgroup.index_ker] at this
  exact this.symm

theorem CExt.ker_ge (h : CExt Kp z φ N) : 2 ≤ Nat.card φ.ker := by
  have hne : (⟨z, h.hz⟩ : Kp) ≠ 1 := fun e => h.hz1 (congrArg Subtype.val e)
  have hmem : (⟨z, h.hz⟩ : Kp) ∈ φ.ker := h.hkill
  have hpos : 0 < Nat.card φ.ker := Nat.card_pos
  by_contra hlt
  have h1 : Nat.card φ.ker = 1 := by omega
  rw [Subgroup.card_eq_one] at h1
  rw [h1, Subgroup.mem_bot] at hmem
  exact hne hmem

theorem CExt.Kp_ge (h : CExt Kp z φ N) : N ≤ Nat.card Kp := by
  have := h.card_eq
  have h2 := h.ker_ge
  have h3 := h.hQ
  nlinarith

theorem CExt.cent_eq (h : CExt Kp z φ N) : centralizer ({z} : Set G) = Kp := by
  symm
  refine Subgroup.eq_of_le_of_card_ge h.le_cent ?_
  exact le_trans h.hC h.Kp_ge

theorem CExt.card_Kp (h : CExt Kp z φ N) : Nat.card Kp ≤ N := by
  have := h.cent_eq
  calc Nat.card Kp = Nat.card (centralizer ({z} : Set G)) := by rw [h.cent_eq]
    _ ≤ N := h.hC

theorem CExt.ker_card (h : CExt Kp z φ N) : Nat.card φ.ker = 2 := by
  have h1 := h.card_eq
  have h2 := h.card_Kp
  have h3 := h.hQ
  have hr : 0 < Nat.card φ.range := Nat.card_pos
  have : Nat.card φ.ker ≤ 2 := by
    by_contra hlt
    push Not at hlt
    nlinarith
  have := h.ker_ge
  omega

/-- the preimage of the centraliser of `φ g` -/
def pre (φ : Kp →* Q) (g : Kp) : Subgroup Kp := (centralizer ({φ g} : Set Q)).comap φ

theorem cent_le_pre (φ : Kp →* Q) (g : Kp) : centralizer ({g} : Set Kp) ≤ pre φ g := by
  intro c hc
  rw [mem_centralizer_iff] at hc
  show φ c ∈ centralizer ({φ g} : Set Q)
  rw [mem_centralizer_iff]
  intro a ha
  rw [Set.mem_singleton_iff] at ha
  subst ha
  have := hc g (Set.mem_singleton _)
  rw [← map_mul, ← map_mul, this]

theorem CExt.card_pre (h : CExt Kp z φ N) (g : Kp) :
    Nat.card (pre φ g) ≤ 2 * Nat.card (centralizer ({φ g} : Set Q)) := by
  let ψ : pre φ g →* Q := φ.comp (pre φ g).subtype
  have h1 : Nat.card (pre φ g) = Nat.card ψ.ker * Nat.card ψ.range := by
    have := Subgroup.card_mul_index ψ.ker
    rw [Subgroup.index_ker] at this
    exact this.symm
  have hrange : Nat.card ψ.range ≤ Nat.card (centralizer ({φ g} : Set Q)) := by
    refine Nat.card_le_card_of_injective (fun x => (⟨x.1, ?_⟩ : centralizer ({φ g} : Set Q))) ?_
    · obtain ⟨c, hc⟩ := x.2
      rw [← hc]; exact c.2
    · intro a b hab
      have h1 := congrArg Subtype.val hab
      exact Subtype.ext h1
  have hker : Nat.card ψ.ker ≤ 2 := by
    rw [← h.ker_card]
    refine Nat.card_le_card_of_injective (fun x => (⟨x.1.1, x.2⟩ : φ.ker)) ?_
    intro a b hab
    have h1 := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext h1)
  rw [h1]
  exact Nat.mul_le_mul hker hrange |>.trans (by omega)

theorem CExt.card_cent_le (h : CExt Kp z φ N) (g : Kp) :
    Nat.card (centralizer ({g} : Set Kp)) ≤ 2 * Nat.card (centralizer ({φ g} : Set Q)) :=
  le_trans (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective (cent_le_pre φ g)))
    (h.card_pre g)

theorem CExt.mem_pre (h : CExt Kp z φ N) (g y : Kp) (hy : y * g * y⁻¹ = g * ⟨z, h.hz⟩) :
    y ∈ pre φ g := by
  show φ y ∈ centralizer ({φ g} : Set Q)
  rw [mem_centralizer_iff]
  intro a ha
  rw [Set.mem_singleton_iff] at ha
  subst ha
  have : φ (y * g * y⁻¹) = φ (g * ⟨z, h.hz⟩) := by rw [hy]
  rw [map_mul, map_mul, map_mul, map_inv, h.hkill, mul_one] at this
  have e2 : φ y * φ g = φ g * φ y := by
    have := congrArg (· * φ y) this
    simpa [mul_assoc] using this
  exact e2.symm

/-- an element `y` with `y g y⁻¹ = g z` removes the factor `2` -/
theorem CExt.card_cent_le' (h : CExt Kp z φ N) (g y : Kp) (hy : y * g * y⁻¹ = g * ⟨z, h.hz⟩) :
    Nat.card (centralizer ({g} : Set Kp)) ≤ Nat.card (centralizer ({φ g} : Set Q)) := by
  have hyP : y ∈ pre φ g := by
    show φ y ∈ centralizer ({φ g} : Set Q)
    rw [mem_centralizer_iff]
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst ha
    have : φ (y * g * y⁻¹) = φ (g * ⟨z, h.hz⟩) := by rw [hy]
    rw [map_mul, map_mul, map_mul, map_inv, h.hkill, mul_one] at this
    have e2 : φ y * φ g = φ g * φ y := by
      have := congrArg (· * φ y) this
      simpa [mul_assoc] using this
    exact e2.symm
  have hyC : y ∉ centralizer ({g} : Set Kp) := by
    intro hc
    rw [mem_centralizer_iff] at hc
    have := hc g (Set.mem_singleton _)
    have e : y * g * y⁻¹ = g := by
      have : g * y = y * g := this
      calc y * g * y⁻¹ = (g * y) * y⁻¹ := by rw [this]
        _ = g := by group
    rw [e] at hy
    have : (⟨z, h.hz⟩ : Kp) = 1 := by
      have := mul_left_cancel (a := g) (b := 1) (c := ⟨z, h.hz⟩) (by simpa using hy)
      exact this.symm
    exact h.hz1 (congrArg Subtype.val this)
  have hle := cent_le_pre φ g
  have hlt : centralizer ({g} : Set Kp) ≠ pre φ g := fun e => hyC (e ▸ hyP)
  have hdvd := Subgroup.card_dvd_of_le hle
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by
    by_contra hlt2
    push Not at hlt2
    have hpos : 0 < Nat.card (centralizer ({g} : Set Kp)) := Nat.card_pos
    have hpp : 0 < Nat.card (pre φ g) := Nat.card_pos
    interval_cases k
    · omega
    · exact hlt (Subgroup.eq_of_le_of_card_ge hle (by omega))
  have hpre := h.card_pre g
  nlinarith

/-- twin classes: if `pre φ ga = C(ga)`, `ga^k = gb^k = z` and `ga^(k+1) w = w gb` with `w ∈ Kp`,
then `ga` and `gb` are not conjugate in `G`. -/
theorem CExt.not_conj_twin (h : CExt Kp z φ N) (ga gb : Kp) (k : ℕ)
    (hka : (ga : G) ^ k = z) (hkb : (gb : G) ^ k = z)
    (hP : Nat.card (pre φ ga) ≤ Nat.card (centralizer ({ga} : Set Kp))) (w : Kp)
    (hw : (ga : G) ^ (k + 1) * w = w * gb) : ¬ IsConj (ga : G) (gb : G) := by
  intro hc
  obtain ⟨x, hx⟩ := isConj_iff.1 hc
  have hxz : x * z * x⁻¹ = z := by
    calc x * z * x⁻¹ = x * (ga : G) ^ k * x⁻¹ := by rw [hka]
      _ = (x * (ga : G) * x⁻¹) ^ k := (conj_pow).symm
      _ = (gb : G) ^ k := by rw [hx]
      _ = z := hkb
  have hxC : x ∈ centralizer ({z} : Set G) := by
    rw [mem_centralizer_iff]
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst ha
    have : x * a = a * x := by
      calc x * a = (x * a * x⁻¹) * x := by group
        _ = a * x := by rw [hxz]
    exact this.symm
  have hxK : x ∈ Kp := h.cent_eq ▸ hxC
  set t : Kp := w * ⟨x, hxK⟩ with ht
  have hteq : t * ga * t⁻¹ = ga * ⟨z, h.hz⟩ := by
    apply Subtype.ext
    simp only [ht, Subgroup.coe_mul, Subgroup.coe_inv]
    have h1 : (w : G) * gb * (w : G)⁻¹ = (ga : G) ^ (k + 1) := by
      rw [← hw]; group
    calc (w : G) * x * ga * ((w : G) * x)⁻¹ = (w : G) * (x * ga * x⁻¹) * (w : G)⁻¹ := by group
      _ = (w : G) * gb * (w : G)⁻¹ := by rw [hx]
      _ = (ga : G) ^ (k + 1) := h1
      _ = ga * z := by rw [pow_succ', hka]
  have htP : t ∈ pre φ ga := h.mem_pre ga t hteq
  have hPeq : pre φ ga = centralizer ({ga} : Set Kp) :=
    (Subgroup.eq_of_le_of_card_ge (cent_le_pre φ ga) hP).symm
  rw [hPeq, mem_centralizer_iff] at htP
  have hcomm := htP ga (Set.mem_singleton _)
  have : t * ga * t⁻¹ = ga := by
    calc t * ga * t⁻¹ = (ga * t) * t⁻¹ := by rw [hcomm]
      _ = ga := by group
  rw [this] at hteq
  have hz1 : (⟨z, h.hz⟩ : Kp) = 1 := by
    have := mul_left_cancel (a := ga) (b := 1) (c := ⟨z, h.hz⟩) (by simpa using hteq.symm)
    exact this.symm
  exact h.hz1 (congrArg Subtype.val hz1)

/-- the upper bound `2 |φ Kp| ≤ N`, from `hC` alone -/
theorem range_le (hz : z ∈ Kp) (hcomm : ∀ k ∈ Kp, k * z = z * k) (hz1 : z ≠ 1)
    (hkill : φ ⟨z, hz⟩ = 1) (hC : Nat.card (centralizer ({z} : Set G)) ≤ N) :
    2 * Nat.card φ.range ≤ N := by
  have hle : Kp ≤ centralizer ({z} : Set G) := by
    intro k hk
    rw [mem_centralizer_iff]
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact (hcomm k hk).symm
  have h1 : Nat.card Kp ≤ N := le_trans (Subgroup.card_le_of_le hle) hC
  have h2 : Nat.card Kp = Nat.card φ.ker * Nat.card φ.range := by
    have := Subgroup.card_mul_index φ.ker
    rw [Subgroup.index_ker] at this
    exact this.symm
  have hne : (⟨z, hz⟩ : Kp) ≠ 1 := fun e => hz1 (congrArg Subtype.val e)
  have hmem : (⟨z, hz⟩ : Kp) ∈ φ.ker := hkill
  have hk2 : 2 ≤ Nat.card φ.ker := by
    have hpos : 0 < Nat.card φ.ker := Nat.card_pos
    by_contra hlt
    have h1' : Nat.card φ.ker = 1 := by omega
    rw [Subgroup.card_eq_one] at h1'
    rw [h1', Subgroup.mem_bot] at hmem
    exact hne hmem
  nlinarith

/-- shrinking the target group -/
theorem CExt.restrict (h : CExt Kp z φ N) (S : Subgroup Q) (hS : φ.range ≤ S) :
    CExt Kp z (φ.codRestrict S fun x => hS ⟨x, rfl⟩) N := by
  refine ⟨h.hz, h.hcomm, h.hz1, Subtype.ext h.hkill, h.hC, ?_⟩
  have hr : (φ.codRestrict S fun x => hS ⟨x, rfl⟩).range.map S.subtype = φ.range := by
    ext y
    simp only [Subgroup.mem_map, MonoidHom.mem_range, MonoidHom.codRestrict_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩
  have : Nat.card (φ.codRestrict S fun x => hS ⟨x, rfl⟩).range = Nat.card φ.range := by
    rw [← hr]; exact (Subgroup.card_map_of_injective S.subtype_injective).symm
  rw [this]; exact h.hQ

/-- a centraliser contained in a subgroup -/
theorem card_cent_sub (K : Subgroup G) (g : K) (h : centralizer ({(g : G)} : Set G) ≤ K) :
    Nat.card (centralizer ({(g : G)} : Set G)) ≤ Nat.card (centralizer ({g} : Set K)) := by
  refine Nat.card_le_card_of_injective
    (fun c => ⟨⟨c.1, h c.2⟩, ?_⟩) ?_
  · rw [mem_centralizer_iff]
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    rw [ha]
    have := (mem_centralizer_iff.1 c.2) (g : G) (Set.mem_singleton _)
    exact Subtype.ext this
  · intro c d hcd
    exact Subtype.ext (congrArg (fun x : K => (x : G)) (congrArg Subtype.val hcd))

theorem cent_le_of_pow (z g : G) (m : ℕ) (hgm : g ^ m = z) :
    centralizer ({g} : Set G) ≤ centralizer ({z} : Set G) := by
  intro x hx
  rw [mem_centralizer_iff] at hx ⊢
  intro a ha
  rw [Set.mem_singleton_iff] at ha
  have h : Commute g x := hx g (Set.mem_singleton _)
  rw [ha, ← hgm]
  exact (h.pow_left m).eq

/-- the centraliser bound in `G` for an element of `Kp` having `z` as a power -/
theorem CExt.class_bound (h : CExt Kp z φ N) (g : Kp) (m : ℕ) (hgm : (g : G) ^ m = z) (c : ℕ)
    (hc : Nat.card (centralizer ({φ g} : Set Q)) ≤ c) :
    Nat.card (centralizer ({(g : G)} : Set G)) ≤ 2 * c := by
  have hle : centralizer ({(g : G)} : Set G) ≤ Kp := by
    exact le_of_le_of_eq (cent_le_of_pow z g m hgm) h.cent_eq
  exact le_trans (card_cent_sub Kp g hle) (le_trans (h.card_cent_le g) (by omega))

/-- the same with the sharper bound, when `g` is conjugate to `g z` inside `Kp` -/
theorem CExt.class_bound' (h : CExt Kp z φ N) (g y : Kp) (m : ℕ) (hgm : (g : G) ^ m = z)
    (hy : y * g * y⁻¹ = g * ⟨z, h.hz⟩) (c : ℕ)
    (hc : Nat.card (centralizer ({φ g} : Set Q)) ≤ c) :
    Nat.card (centralizer ({(g : G)} : Set G)) ≤ c := by
  have hle : centralizer ({(g : G)} : Set G) ≤ Kp := by
    exact le_of_le_of_eq (cent_le_of_pow z g m hgm) h.cent_eq
  exact le_trans (card_cent_sub Kp g hle) (le_trans (h.card_cent_le' g y hy) hc)

end CFSG.LeanEval.Ore.HNC2A
