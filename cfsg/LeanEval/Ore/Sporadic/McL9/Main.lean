module

public import LeanEval.Ore.Sporadic.McL9.Fuse
public import CFSG.Sporadic.Recognition.LyonsAS4NormQuot

/-!
# McL: every outer automorphism maps an element of order 9 to a conjugate of its square

`mcl_outer_fuses9`: for `K ≅ McL`, `φ ∈ Aut K ∖ Inn K` and `x ∈ K` of order 9, `φ x` is conjugate to `x ^ 2`
(the two classes `9A, 9B` of `McL` are fused in `McL:2`, and `9A ^ 2 = 9B`).
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.McL9

open Equiv CFSG.LeanEval.Ore.McLS CFSG.LeanEval.Ore.CertKit CFSG.LeanEval.Ore.CertKit.McL CFSG.Sporadic.McL
  CFSG.Sporadic.McL.Native CFSG.Sporadic.Th CFSG.LeanEval.Ore.Sporadic
  CFSG.ComponentClassification.OuterAutomorphisms

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- in a group of order `2`, two non-trivial elements coincide -/
theorem eq_of_card_two {H : Type*} [Group H] (h : Nat.card H = 2) {a b : H} (ha : a ≠ 1) (hb : b ≠ 1) :
    a = b := by
  obtain ⟨x, y, hxy, hu⟩ := Nat.card_eq_two_iff.1 h
  have mem : ∀ z : H, z = x ∨ z = y := fun z => by
    have : z ∈ ({x, y} : Set H) := by rw [hu]; trivial
    simpa using this
  rcases mem 1 with h1 | h1 <;> rcases mem a with h2 | h2 <;> rcases mem b with h3 | h3 <;>
    first | exact h2.trans h3.symm | exact absurd (h2.trans h1.symm) ha | exact absurd (h3.trans h1.symm) hb


section

variable (hN : ∀ x ∈ Gp, Oel * x * Oel⁻¹ ∈ Gp) (h4 : Oel ^ 4 = 1)
include hN h4

theorem hNpow (n : ℕ) : ∀ y ∈ Gp, Oel ^ n * y * (Oel ^ n)⁻¹ ∈ Gp := by
  induction n with
  | zero => intro y hy; simpa using hy
  | succ n ih =>
    intro y hy
    have := hN _ (ih y hy)
    have e : Oel * (Oel ^ n * y * (Oel ^ n)⁻¹) * Oel⁻¹ = Oel ^ (n + 1) * y * (Oel ^ (n + 1))⁻¹ := by
      rw [pow_succ', mul_inv_rev]; group
    rwa [e] at this

theorem hNinv : ∀ y ∈ Gp, Oel⁻¹ * y * Oel ∈ Gp := by
  intro y hy
  have h := hNpow hN h4 3 y hy
  have e1 : Oel ^ 3 = Oel⁻¹ := by
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [show Oel * Oel ^ 3 = Oel ^ 4 by group, h4]
  rw [e1, inv_inv] at h
  exact h

/-- the automorphism `conj o` of `Gp` -/
@[expose] noncomputable def phi0 : MulAut Gp where
  toFun x := ⟨Oel * x * Oel⁻¹, hN x x.2⟩
  invFun y := ⟨Oel⁻¹ * y * Oel, hNinv hN h4 y y.2⟩
  left_inv x := by
    apply Subtype.ext
    show Oel⁻¹ * (Oel * (x : Perm (Fin 275)) * Oel⁻¹) * Oel = x
    group
  right_inv y := by
    apply Subtype.ext
    show Oel * (Oel⁻¹ * (y : Perm (Fin 275)) * Oel) * Oel⁻¹ = y
    group
  map_mul' x y := by
    apply Subtype.ext
    show Oel * ((x : Perm (Fin 275)) * y) * Oel⁻¹ = Oel * x * Oel⁻¹ * (Oel * y * Oel⁻¹)
    group

theorem phi0_coe (x : Gp) : ((phi0 hN h4 x : Gp) : Perm (Fin 275)) = Oel * x * Oel⁻¹ := rfl

end


theorem isConj_perm_iff {c x y : Gp} : c * x * c⁻¹ = y → IsConj x y := by
  intro h
  exact isConj_iff.2 ⟨c, h⟩

theorem conjGp {c : Perm (Fin 275)} (hc : c ∈ Gp) (x y : Gp)
    (h : c * (x : Perm (Fin 275)) * c⁻¹ = (y : Perm (Fin 275))) : IsConj x y :=
  isConj_iff.2 ⟨⟨c, hc⟩, Subtype.ext (by simpa using h)⟩

theorem orderOf_isConj {G : Type*} [Group G] {a b : G} (h : IsConj a b) : orderOf a = orderOf b := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  rw [← hc]
  exact ((MulAut.conj c).orderOf_eq a).symm

theorem isConj_aut {G : Type*} [Group G] (ψ : MulAut G) {a b : G} (h : IsConj a b) :
    IsConj (ψ a) (ψ b) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  refine isConj_iff.2 ⟨ψ c, ?_⟩
  rw [← hc]
  simp

theorem ord9 : ∀ k : Fin 23, mclOrd k = 9 → k = 21 ∨ k = 22 := by decide

/-- `Gp` level: for `φ` outer, `φ x ~ x ^ 2` on elements of order 9 -/
theorem Gp_fuse9 (hOut : Nat.card (Outer Gp) = 2) (φ : MulAut Gp) (hφ : φ ∉ CFSG.ComponentClassification.OuterAutomorphisms.inner Gp) (x : Gp)
    (hx : orderOf x = 9) : IsConj (φ x) (x ^ 2) := by
  obtain ⟨rep, g1, gord, gcent, gnc, gcov, gcomm, gpin⟩ := Gp_classExportP
  set T1 : Perm (Fin 275) := ((rep 21 : Gp) : Perm (Fin 275)) with hT1
  set T2 : Perm (Fin 275) := ((rep 22 : Gp) : Perm (Fin 275)) with hT2
  have H : TabSpec T1 T2 := tabSpec_of ((data.PWlit.getD 21 []).getD 1 0) ((data.PWlit.getD 22 []).getD 1 0)
    (gpin 21).symm (gpin 22).symm (by decide +kernel) (by decide +kernel)
  obtain ⟨hN, ⟨cA, hcA, eA⟩, ⟨cB, hcB, eB⟩, ⟨cC, hcC, eC⟩, ⟨cD, hcD, eD⟩, h4⟩ := fuse_facts H
  set φ0 := phi0 hN h4 with hφ0
  have c0 : ∀ y : Gp, ((φ0 y : Gp) : Perm (Fin 275)) = Oel * y * Oel⁻¹ := fun y => rfl
  have fA : IsConj ((rep 21) ^ 2) (rep 22) := conjGp hcA _ _ (by simpa [pow_two] using eA)
  have fB : IsConj ((rep 22) ^ 2) (rep 21) := conjGp hcB _ _ (by simpa [pow_two] using eB)
  have fC : IsConj (φ0 (rep 21)) (rep 22) := conjGp hcC _ _ (by rw [c0]; exact eC)
  have fD : IsConj (φ0 (rep 22)) (rep 21) := conjGp hcD _ _ (by rw [c0]; exact eD)
  -- fusion for `φ0`
  have key : ∀ r s : Gp, IsConj (φ0 r) s → IsConj (r ^ 2) s → ∀ y, IsConj r y →
      IsConj (φ0 y) (y ^ 2) := by
    intro r s h1 h2 y hy
    have a1 : IsConj (φ0 y) (φ0 r) := (isConj_aut φ0 hy).symm
    have a2 : IsConj (r ^ 2) (y ^ 2) := by
      obtain ⟨d, hd⟩ := isConj_iff.1 hy
      exact isConj_iff.2 ⟨d, by rw [← hd, conj_pow]⟩
    exact a1.trans (h1.trans (h2.symm.trans a2))
  have fuse0 : ∀ y : Gp, orderOf y = 9 → IsConj (φ0 y) (y ^ 2) := by
    intro y hy
    have hy1 : y ≠ 1 := by
      intro h; rw [h, orderOf_one] at hy; omega
    rcases gcov y with h | ⟨k, hk⟩
    · exact absurd h hy1
    · have hk9 : mclOrd k = 9 := by rw [← gord k, orderOf_isConj hk, hy]
      have hk' : k = 21 ∨ k = 22 := ord9 k hk9
      rcases hk' with rfl | rfl
      · exact key (rep 21) (rep 22) fC fA y hk
      · exact key (rep 22) (rep 21) fD fB y hk
  -- `φ0` is outer
  have hφ0o : φ0 ∉ CFSG.ComponentClassification.OuterAutomorphisms.inner Gp := by
    rintro ⟨d, hd⟩
    have : IsConj (rep 21) (φ0 (rep 21)) := by
      refine isConj_iff.2 ⟨d, ?_⟩
      rw [← hd]
      simp
    exact gnc 21 22 (by decide) (this.trans fC)
  -- `φ ≡ φ0` modulo inner automorphisms
  have hφq : (QuotientGroup.mk φ : Outer Gp) ≠ 1 := fun h => hφ ((QuotientGroup.eq_one_iff φ).1 h)
  have hφ0q : (QuotientGroup.mk φ0 : Outer Gp) ≠ 1 := fun h => hφ0o ((QuotientGroup.eq_one_iff φ0).1 h)
  have heq := eq_of_card_two hOut hφq hφ0q
  obtain ⟨d, hd⟩ := (QuotientGroup.eq.1 heq)
  -- `hd : conj d = φ⁻¹ * φ0`, so `φ0 = φ * conj d`
  have hφ0e : φ0 = φ * MulAut.conj d := by rw [hd]; group
  set y : Gp := d⁻¹ * x * d with hy
  have hyx : d * y * d⁻¹ = x := by rw [hy]; group
  have hyo : orderOf y = 9 := by
    rw [← hx]
    exact (orderOf_isConj (isConj_iff.2 ⟨d⁻¹, by rw [hy]; group⟩)).symm
  have h1 := fuse0 y hyo
  have h2 : φ0 y = φ x := by
    rw [hφ0e, MulAut.mul_apply, MulAut.conj_apply, hyx]
  rw [h2] at h1
  refine h1.trans (isConj_iff.2 ⟨d, ?_⟩)
  rw [← hyx, conj_pow]


open CFSG.Blueprint.NativeSporadic in
/-- **Fusion of the two classes of order 9 of `McL` under outer automorphisms.**  For `K ≅ McL`,
`φ ∈ Aut K ∖ Inn K` and `x ∈ K` of order `9`, `φ x` is conjugate to `x ^ 2`. -/
theorem mcl_outer_fuses9 {K : Type} [Group K] (e : K ≃* Carrier .McL) (φ : MulAut K)
    (hφ : φ ∉ CFSG.ComponentClassification.OuterAutomorphisms.inner K) (x : K) (hx : orderOf x = 9) :
    IsConj (φ x) (x ^ 2) := by
  have eG : Carrier .McL ≃* Gp := CFSG.Sporadic.McL.mclEquivJ.trans JequivGp
  let e0 : K ≃* Gp := e.trans eG
  have hOut : Nat.card (Outer Gp) = 2 :=
    CFSG.Sporadic.Recognition.LyonsSims.outer_card_of_equiv_mcl (K := Gp) eG.symm
  have hφ' : MulAut.congr e0 φ ∉ CFSG.ComponentClassification.OuterAutomorphisms.inner Gp := by
    intro h
    rw [← CFSG.ComponentClassification.OuterAutomorphisms.inner_map_congr e0] at h
    obtain ⟨ψ, hψ, hψe⟩ := h
    have : ψ = φ := (MulAut.congr e0).injective hψe
    exact hφ (this ▸ hψ)
  have h := Gp_fuse9 hOut (MulAut.congr e0 φ) hφ' (e0 x) (by rw [MulEquiv.orderOf_eq]; exact hx)
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  refine isConj_iff.2 ⟨e0.symm c, e0.injective ?_⟩
  have : e0 (e0.symm c * φ x * (e0.symm c)⁻¹) = c * e0 (φ x) * c⁻¹ := by simp
  rw [this]
  have h2 : (MulAut.congr e0 φ) (e0 x) = e0 (φ x) := by simp [MulAut.congr_apply]
  rw [h2] at hc
  rw [hc]
  simp

end CFSG.LeanEval.Ore.McL9
