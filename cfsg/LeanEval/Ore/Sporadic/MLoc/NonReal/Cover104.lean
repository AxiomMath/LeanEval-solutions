module

public import LeanEval.Ore.Sporadic.Local.Sylow
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Sylow2
public import LeanEval.Ore.Sporadic.MLoc.NonReal.SD16
public import Mathlib.Tactic.NormNum.Prime

/-!
# Cover for elements of order 104 with `g ^ 52 = g0 ^ 52`

`s = g0^52` (involution), `y0 = g0^40` (order 13), `x0 = g0^65` (order 8).  Every `g` of order 104 with
`g^52 = s` is conjugate to `g0 ^ k` with `k` prime to 104.  Hypotheses: `¬ 13² ∣ |C(s)|`,
`|C(s) ∩ C(y0)| ≤ 936`, an involution `W` inverting-by-cubing `x0` and commuting with `y0`, and an element
`E3` of order 3 in `C(s) ∩ C(y0)`.  Then `D = C(s) ∩ C(y0)` has order 624 and `⟨x0, W⟩ ≅ SD16` is a Sylow
2-subgroup of `D`.
-/

public section

namespace CFSG.LeanEval.Ore.M.NonReal

variable {G : Type*} [Group G]

theorem exists_conj_pow_in_subgroup [Finite G] (C : Subgroup G) {p : ℕ} (hp : p.Prime)
    (hnd : ¬ p ^ 2 ∣ Nat.card C) {y1 y2 : G} (h1 : y1 ∈ C) (h2 : y2 ∈ C) (o1 : orderOf y1 = p)
    (o2 : orderOf y2 = p) : ∃ d ∈ C, ∃ j : ℕ, d * y1 * d⁻¹ = y2 ^ j := by
  have hdvd : p ∣ Nat.card C := by rw [← o2]; exact Subgroup.orderOf_dvd_natCard C h2
  have hy1 : orderOf (⟨y1, h1⟩ : C) = p := by rw [Subgroup.orderOf_mk]; exact o1
  have hy2 : orderOf (⟨y2, h2⟩ : C) = p := by rw [Subgroup.orderOf_mk]; exact o2
  obtain ⟨d, k, -, -, hd⟩ := exists_conj_eq_pow hp hdvd hnd hy2 hy1
  exact ⟨d, d.2, k, by simpa using congrArg Subtype.val hd⟩

theorem orderOf_conj_eq (d g : G) : orderOf (d * g * d⁻¹) = orderOf g := by
  have := orderOf_injective (MulAut.conj d).toMonoidHom (MulAut.conj d).injective g
  simpa [MulAut.conj_apply] using this

theorem cover_104 [Finite G] {g0 W E3 : G} (hg0 : orderOf g0 = 104)
    (h13 : ¬ 13 ^ 2 ∣ Nat.card (Subgroup.centralizer ({g0 ^ 52} : Set G)))
    (hD : Nat.card (↥(Subgroup.centralizer ({g0 ^ 52} : Set G) ⊓
      Subgroup.centralizer ({g0 ^ 40} : Set G))) ≤ 936)
    (hW2 : W ^ 2 = 1) (hWx : W * g0 ^ 65 * W⁻¹ = (g0 ^ 65) ^ 3) (hWy : W * g0 ^ 40 = g0 ^ 40 * W)
    (hE3 : orderOf E3 = 3) (hEs : E3 * g0 ^ 52 = g0 ^ 52 * E3) (hEy : E3 * g0 ^ 40 = g0 ^ 40 * E3) :
    ∀ g : G, orderOf g = 104 → g ^ 52 = g0 ^ 52 → ∃ k : ℕ, k.Coprime 104 ∧ IsConj (g0 ^ k) g := by
  intro g hg hgs
  have hg0_104 : g0 ^ 104 = 1 := hg0 ▸ pow_orderOf_eq_one g0
  have hg_104 : g ^ 104 = 1 := hg ▸ pow_orderOf_eq_one g
  have hcomm : ∀ a b : ℕ, g0 ^ a * g0 ^ b = g0 ^ b * g0 ^ a := fun a b =>
    ((Commute.refl g0).pow_pow a b).eq
  set s := g0 ^ 52 with hs
  set y0 := g0 ^ 40 with hy0
  set x0 := g0 ^ 65 with hx0
  have ox0 : orderOf x0 = 8 := by
    rw [hx0, orderOf_pow' _ (by norm_num), hg0]; norm_num
  have oy0 : orderOf y0 = 13 := by
    rw [hy0, orderOf_pow' _ (by norm_num), hg0]; norm_num
  have hx08 : x0 ^ 8 = 1 := ox0 ▸ pow_orderOf_eq_one x0
  have hs4 : s = x0 ^ 4 := by
    rw [hx0, ← pow_mul, show 65 * 4 = 52 + 104 * 2 by norm_num, pow_add, pow_mul, hg0_104, one_pow,
      mul_one]
  have hWs : W * s = s * W := by
    have h : W * x0 ^ 4 * W⁻¹ = x0 ^ 4 := by
      rw [← conj_pow, hWx, ← pow_mul, show 3 * 4 = 4 + 8 by norm_num, pow_add, hx08, mul_one]
    rw [← hs4] at h
    exact (mul_inv_eq_iff_eq_mul.1 h)
  -- the centraliser C and the Sylow-13 conjugation
  set C := Subgroup.centralizer ({s} : Set G) with hC
  have hgC : g ∈ C := by
    rw [hC, Subgroup.mem_centralizer_singleton_iff, ← hgs]
    exact ((Commute.refl g).pow_right 52).eq
  have hy'o : orderOf (g ^ 40) = 13 := by
    rw [orderOf_pow' _ (by norm_num), hg]; norm_num
  have hy0C : y0 ∈ C := by
    rw [hC, Subgroup.mem_centralizer_singleton_iff, hs, hy0]; exact hcomm _ _
  obtain ⟨d, hdC, j, hdj⟩ := exists_conj_pow_in_subgroup C (p := 13) (by norm_num) h13
    (Subgroup.pow_mem C hgC 40) hy0C hy'o oy0
  have hds : d * s * d⁻¹ = s := by
    have := Subgroup.mem_centralizer_singleton_iff.1 hdC
    exact mul_inv_eq_iff_eq_mul.2 this
  set g1 := d * g * d⁻¹ with hg1
  have hg1_52 : g1 ^ 52 = s := by rw [hg1, conj_pow, hgs, hds]
  have hg1_40 : g1 ^ 40 = y0 ^ j := by rw [hg1, conj_pow]; exact hdj
  have hg1o : orderOf g1 = 104 := by rw [hg1, orderOf_conj_eq]; exact hg
  have hg1_104 : g1 ^ 104 = 1 := hg1o ▸ pow_orderOf_eq_one g1
  -- g1 commutes with y0
  have hj : ¬ 13 ∣ j := by
    intro h
    have h1 : y0 ^ j = 1 := orderOf_dvd_iff_pow_eq_one.1 (oy0 ▸ h)
    have : orderOf (g1 ^ 40) = 13 := by
      rw [orderOf_pow' _ (by norm_num), hg1o]; norm_num
    rw [hg1_40, h1, orderOf_one] at this
    omega
  have hg1y : g1 * y0 = y0 * g1 := by
    have hcop : Nat.Coprime j 13 := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hj |>.symm
    obtain ⟨u, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by norm_num)
    have hyu : (y0 ^ j) ^ u = y0 := by
      rw [← pow_mul, ← pow_mod_orderOf, oy0, hu.2, pow_one]
    have hc : Commute g1 (y0 ^ j) := by
      rw [← hg1_40]; exact (Commute.refl g1).pow_right 40
    have := hc.pow_right u
    rw [hyu] at this
    exact this.eq
  set D := C ⊓ Subgroup.centralizer ({y0} : Set G) with hDdef
  have hgC1 : g1 ∈ C := Subgroup.mul_mem _ (Subgroup.mul_mem _ hdC hgC) (Subgroup.inv_mem _ hdC)
  have hg1D : g1 ∈ D := Subgroup.mem_inf.2 ⟨hgC1, Subgroup.mem_centralizer_singleton_iff.2 hg1y⟩
  have hcD : ∀ z : G, z * s = s * z → z * y0 = y0 * z → z ∈ D := fun z h1 h2 =>
    Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 h1,
      Subgroup.mem_centralizer_singleton_iff.2 h2⟩
  have hx0D : x0 ∈ D := hcD _ (hcomm 65 52) (hcomm 65 40)
  have hyD : y0 ∈ D := hcD _ (hcomm 40 52) rfl
  have hWD : W ∈ D := hcD _ hWs hWy
  have hE3D : E3 ∈ D := hcD _ hEs hEy
  have hWx' : W * x0 * W⁻¹ = x0 ^ 3 := hWx
  set H := sd16 ox0 hW2 hWx' with hH
  have hHD : H ≤ D := by
    intro z hz
    obtain ⟨i, rfl | rfl⟩ := (mem_sd16 ox0 hW2 hWx' z).1 hz
    · exact Subgroup.pow_mem D hx0D i
    · exact Subgroup.mul_mem D (Subgroup.pow_mem D hx0D i) hWD
  have hH16 : Nat.card H = 16 := sd16_card ox0 hW2 hWx'
  have c13 : 13 ∣ Nat.card D := by
    have := Subgroup.orderOf_dvd_natCard D hyD; rwa [oy0] at this
  have c3 : 3 ∣ Nat.card D := by
    have := Subgroup.orderOf_dvd_natCard D hE3D; rwa [hE3] at this
  have c16 : 16 ∣ Nat.card D := hH16 ▸ Subgroup.card_dvd_of_le hHD
  have c624 : 624 ∣ Nat.card D := by
    have h1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 13 3) c13 c3
    have h2 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (13 * 3) 16) h1 c16
    simpa using h2
  have hD624 : Nat.card D = 624 := by
    obtain ⟨c, hc⟩ := c624
    have h936 : Nat.card D ≤ 936 := hD
    have hpos : 0 < Nat.card D := Nat.card_pos
    rcases c with _ | _ | c <;> omega
  -- Sylow-2 step
  have hxD : g1 ^ 65 ∈ D := Subgroup.pow_mem D hg1D 65
  have ox : orderOf (g1 ^ 65) = 8 := by
    rw [orderOf_pow' _ (by norm_num), hg1o]; norm_num
  have hRcard : Nat.card (Subgroup.zpowers (g1 ^ 65)) = 2 ^ 3 := by
    rw [Nat.card_zpowers, ox]; norm_num
  obtain ⟨e, heD, he⟩ := exists_conj_into_two_subgroup (T := H) (L := D)
    (R := Subgroup.zpowers (g1 ^ 65)) (k := 4) hHD (by rw [hH16]; norm_num)
    (by rw [hD624]; norm_num) (by rw [Subgroup.zpowers_le]; exact hxD) (IsPGroup.of_card hRcard)
  have hmem := he (g1 ^ 65) (Subgroup.mem_zpowers _)
  have oe : orderOf (e * g1 ^ 65 * e⁻¹) = 8 := by rw [orderOf_conj_eq, ox]
  obtain ⟨i, -, hi⟩ := sd16_order8 ox0 hW2 hWx' hmem oe
  set g2 := e * g1 * e⁻¹ with hg2
  have hg2_65 : g2 ^ 65 = x0 ^ i := by rw [hg2, conj_pow]; exact hi
  have hey : e * y0 = y0 * e := (Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 heD).2)
  have hg2_40 : g2 ^ 40 = y0 ^ j := by
    rw [hg2, conj_pow, hg1_40]
    exact mul_inv_eq_iff_eq_mul.2 (((Commute.pow_right (show Commute e y0 from hey) j)).eq)
  have hg2o : orderOf g2 = 104 := by rw [hg2, orderOf_conj_eq]; exact hg1o
  have hg2_104 : g2 ^ 104 = 1 := hg2o ▸ pow_orderOf_eq_one g2
  have hg2eq : g2 = g0 ^ (65 * i + 40 * j) := by
    have h1 : g2 = g2 ^ 65 * g2 ^ 40 := by
      rw [← pow_add, show 65 + 40 = 104 + 1 by norm_num, pow_add, hg2_104, one_mul, pow_one]
    rw [h1, hg2_65, hg2_40, hx0, hy0, ← pow_mul, ← pow_mul, ← pow_add]
  refine ⟨65 * i + 40 * j, ?_, isConj_iff.2 ⟨d⁻¹ * e⁻¹, ?_⟩⟩
  · have h0 : 65 * i + 40 * j ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hg2eq
      rw [hg2eq, orderOf_one] at hg2o
      omega
    have ho : orderOf (g0 ^ (65 * i + 40 * j)) = 104 := hg2eq ▸ hg2o
    rw [orderOf_pow' _ h0, hg0] at ho
    have hgcd : Nat.gcd 104 (65 * i + 40 * j) = 1 := by
      have hdvd := Nat.gcd_dvd_left 104 (65 * i + 40 * j)
      have := Nat.div_mul_cancel hdvd
      rw [ho] at this
      have hpos : 0 < Nat.gcd 104 (65 * i + 40 * j) := Nat.gcd_pos_of_pos_left _ (by norm_num)
      nlinarith
    rw [Nat.Coprime, Nat.gcd_comm]; exact hgcd
  · rw [← hg2eq, hg2, hg1]; group

end CFSG.LeanEval.Ore.M.NonReal
