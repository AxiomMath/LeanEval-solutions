module

public import LeanEval.Ore.Sporadic.BMBridge
public import LeanEval.Ore.Sporadic.MLoc.CgenSplit

/-!
# Centralisers in `C(tGmat)` via `πB`

`|C_{C(t)}(y)| ≤ 2 · |C_B(πB y)|` (the kernel of `πB` is `⟨tGmat⟩`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint

theorem card_cent_cgen_le [Finite NativeSporadic.B] (y : ↥(cent tGmat)) :
    Nat.card ↥(Subgroup.centralizer ({y} : Set ↥(cent tGmat))) ≤
      2 * Nat.card ↥(Subgroup.centralizer ({BM.πB y} : Set NativeSporadic.B)) := by
  set Zc := Subgroup.centralizer ({y} : Set ↥(cent tGmat)) with hZc
  let ψ : Zc →* NativeSporadic.B := BM.πB.comp Zc.subtype
  have hrange : ψ.range ≤ Subgroup.centralizer ({BM.πB y} : Set NativeSporadic.B) := by
    rintro _ ⟨z, rfl⟩
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hz := Subgroup.mem_centralizer_singleton_iff.1 z.2
    -- hz : y * z = z * y
    have := congrArg BM.πB hz
    simp only [map_mul] at this
    exact this
  have hker : Nat.card ψ.ker ≤ 2 := by
    let tC : ↥(cent tGmat) := ⟨tGmat, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩
    have h2 : Nat.card (Subgroup.zpowers tC) = 2 := by
      rw [Nat.card_zpowers]
      have : orderOf tC = orderOf tGmat := Subgroup.orderOf_mk _ _
      rw [this]; exact orderOf_tGmat
    have hmem : ∀ k : ψ.ker, ((k : Zc) : ↥(cent tGmat)) ∈ Subgroup.zpowers tC := by
      intro k
      have hk : BM.πB ((k : Zc) : ↥(cent tGmat)) = 1 := k.2
      have : ((k : Zc) : ↥(cent tGmat)) ∈ BM.πB.ker := hk
      rwa [BM.πB_ker] at this
    let f : ψ.ker → Subgroup.zpowers tC := fun k => ⟨_, hmem k⟩
    have hf : Function.Injective f := by
      intro a b hab
      have := congrArg (fun x : Subgroup.zpowers tC => ((x : ↥(cent tGmat)))) hab
      exact Subtype.ext (Subtype.ext this)
    haveI : Finite (Subgroup.zpowers tC) := Nat.finite_of_card_ne_zero (by rw [h2]; norm_num)
    calc Nat.card ψ.ker ≤ Nat.card (Subgroup.zpowers tC) := Nat.card_le_card_of_injective f hf
      _ = 2 := h2
  have hcard := Subgroup.card_ker_mul_card_range ψ
  have hr : Nat.card ψ.range ≤ Nat.card ↥(Subgroup.centralizer ({BM.πB y} : Set NativeSporadic.B)) :=
    Subgroup.card_le_of_le hrange
  rw [← hcard]
  exact Nat.mul_le_mul hker hr |>.trans (by rw [mul_comm])

theorem orderOf_πB_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (yC : ↥(cent tGmat))
    (hyCo : orderOf yC = p) : orderOf (BM.πB yC) = p := by
  have hpow : BM.πB yC ^ p = 1 := by rw [← map_pow, ← hyCo, pow_orderOf_eq_one, map_one]
  have hd : orderOf (BM.πB yC) ∣ p := orderOf_dvd_of_pow_eq_one hpow
  rcases (Nat.dvd_prime hp).1 hd with h | h
  · exfalso
    rw [orderOf_eq_one_iff] at h
    have hk : yC ∈ BM.πB.ker := h
    rw [BM.πB_ker] at hk
    have h2 : orderOf yC ∣ orderOf (⟨tGmat, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ :
        ↥(cent tGmat)) := orderOf_dvd_of_mem_zpowers hk
    rw [hyCo, Subgroup.orderOf_mk, orderOf_tGmat] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    have := hp.two_le
    exact hp2 (by omega)
  · exact h

theorem hZ_of_B [Finite NativeSporadic.B] {p N : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hB : ∀ s : NativeSporadic.B, orderOf s = p →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ N) :
    ∀ y : ↥(cent tGmat), orderOf y = p →
      Nat.card ↥(Subgroup.centralizer ({y} : Set ↥(cent tGmat))) ≤ 2 * N := by
  intro y hy
  exact (card_cent_cgen_le y).trans (by have := hB _ (orderOf_πB_eq hp hp2 y hy); omega)

/-- If every order-`p` element of `B` has centraliser of order `≤ N`, a candidate with `p ∣ o` has
order `≤ 2N`. -/
theorem cgLp_le [Finite NativeSporadic.B] {p N : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hB : ∀ s : NativeSporadic.B, orderOf s = p →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ N) :
    ∀ g, CgCand g → p ∣ orderOf g → orderOf g ≤ 2 * N := by
  intro g hC hpd
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨hg, -⟩ := hC
  obtain ⟨hm, ho, h1⟩ := root_spec hp hpd
  set y := g ^ (orderOf g / p) with hy
  have hyC : y ∈ cent tGmat := Subgroup.pow_mem _ hg _
  let gC : ↥(cent tGmat) := ⟨g, hg⟩
  let yC : ↥(cent tGmat) := ⟨y, hyC⟩
  have hyCo : orderOf yC = p := by rw [Subgroup.orderOf_mk]; exact ho
  have hgCo : orderOf gC = orderOf g := Subgroup.orderOf_mk _ _
  have hgmem : gC ∈ Subgroup.centralizer ({yC} : Set ↥(cent tGmat)) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    apply Subtype.ext
    exact (Commute.self_pow g _).eq
  have hπo : orderOf (BM.πB yC) = p := by
    have hpow : BM.πB yC ^ p = 1 := by rw [← map_pow, ← hyCo, pow_orderOf_eq_one, map_one]
    have hd : orderOf (BM.πB yC) ∣ p := orderOf_dvd_of_pow_eq_one hpow
    rcases (Nat.dvd_prime hp).1 hd with h | h
    · exfalso
      rw [orderOf_eq_one_iff] at h
      have hk : yC ∈ BM.πB.ker := h
      rw [BM.πB_ker] at hk
      have h2 : orderOf yC ∣ orderOf (⟨tGmat, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ :
          ↥(cent tGmat)) := orderOf_dvd_of_mem_zpowers hk
      rw [hyCo, Subgroup.orderOf_mk, orderOf_tGmat] at h2
      have := Nat.le_of_dvd (by norm_num) h2
      have := hp.two_le
      exact hp2 (by omega)
    · exact h
  have hcard := card_cent_cgen_le yC
  have hbd := hB _ hπo
  have hdvd : orderOf gC ∣ Nat.card ↥(Subgroup.centralizer ({yC} : Set ↥(cent tGmat))) :=
    Subgroup.orderOf_dvd_natCard _ hgmem
  have hpos : 0 < Nat.card ↥(Subgroup.centralizer ({yC} : Set ↥(cent tGmat))) := Nat.card_pos
  rw [hgCo] at hdvd
  exact (Nat.le_of_dvd hpos hdvd).trans (hcard.trans (by omega))

theorem cgLp47 [Finite NativeSporadic.B]
    (hB : ∀ s : NativeSporadic.B, orderOf s = 47 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 47) : CgLp 47 {47, 94} := by
  intro g hC hd
  have hle := cgLp_le (by norm_num) (by norm_num) hB g hC hd
  obtain ⟨k, hk⟩ := hd
  have hpos : 0 < orderOf g := orderOf_pos g
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have : k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl <;> omega

theorem cgLp31 [Finite NativeSporadic.B]
    (hB : ∀ s : NativeSporadic.B, orderOf s = 31 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 31) : CgLp 31 {31, 62} := by
  intro g hC hd
  have hle := cgLp_le (by norm_num) (by norm_num) hB g hC hd
  obtain ⟨k, hk⟩ := hd
  have hpos : 0 < orderOf g := orderOf_pos g
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have : k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl <;> omega

end CFSG.LeanEval.Ore.M
