module

public import LeanEval.Ore.Sporadic.LyR3.Five.RhoGen
public import CFSG.RankThree.PartOne.KS.LyFiveY
public import CFSG.RankThree.PartOne.KS.LyFiveCore
public import CFSG.RankThree.PartOne.KS.LyFiveXCore

/-!
# Ly 5A: orders of elements of `C(x)`: no `125 ∣ ord`, no `75 ∣ ord`

`ρ : M → GL₄(F₅)` has kernel `Q` (exponent 5) and maps `C(x)` into the list of 720 matrices of `RhoData`.
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.LyR3

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.RankThree.PartOne.LyFive CFSG.RankThree.Native
  Subgroup CFSG.LeanEval.Ore.LyR3.Rho

theorem unit_inv_val {R : Type*} [Monoid R] (u : Rˣ) (m : R) (h : (u : R) * m = 1) :
    ((u⁻¹ : Rˣ) : R) = m := by
  calc ((u⁻¹ : Rˣ) : R) = ((u⁻¹ : Rˣ) : R) * ((u : R) * m) := by rw [h, mul_one]
    _ = (((u⁻¹ : Rˣ) : R) * (u : R)) * m := by rw [mul_assoc]
    _ = m := by rw [Units.inv_mul, one_mul]

theorem rTab_lt : (List.range 10).all (fun i => (List.range 720).all fun k => decide (rTab i k < 720)) = true := by
  decide +kernel

theorem rTab_mul {i k : ℕ} (hi : i < 10) (hk : k < 720) :
    lmul (rGen i) (rEl k) = rEl (rTab i k) ∧ rTab i k < 720 := by
  have h1 := rTab_ok
  have h2 := rTab_lt
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at h1 h2
  exact ⟨h1 i hi k hk, h2 i hi k hk⟩

theorem rho_inv_gen {M : Type*} [Group M] (ρ : M →* GL (Fin 4) (ZMod 5)) (m : M) (i : ℕ) (hi : i < 5)
    (hm : ((ρ m : GL (Fin 4) (ZMod 5)) : Matrix (Fin 4) (Fin 4) (ZMod 5)) = mxl (rGen i)) :
    ((ρ m⁻¹ : GL (Fin 4) (ZMod 5)) : Matrix (Fin 4) (Fin 4) (ZMod 5)) = mxl (rGen (i + 5)) := by
  have h := rho_inv_ok
  rw [map_inv]
  apply unit_inv_val
  rw [hm]
  interval_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

/-- `ρ` maps `C(x)` into the 720 matrices, and its kernel on `M` lies in `Q`. -/
theorem rho_C :
    ∃ ρ : (Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J)) →* GL (Fin 4) (ZMod 5),
      (∀ c : J, c ∈ centralizer ({lyFiveXJ} : Set J) →
        ∃ hm : c ∈ Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J), ∃ k < 720,
          ((ρ ⟨c, hm⟩ : GL (Fin 4) (ZMod 5)) : Matrix (Fin 4) (Fin 4) (ZMod 5)) = mxl (rEl k)) ∧
      (∀ c : J, ∀ hm : c ∈ Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J), ρ ⟨c, hm⟩ = 1 →
        c ∈ fiveQ lyFiveXJ lyFiveVJ) := by
  obtain ⟨-, -, -, -, h5, h6, -, -, -, h10, -, -, h13, -, -, -, -, -, -⟩ :=
    lyFiveMRelJ.local_structure lyFiveCertJ
  obtain ⟨φ, -, -, -, -, ρ, -, hρA, hρB, hρker, -⟩ := h10
  refine ⟨ρ, ?_, ?_⟩
  · intro c hc
    have hC : centralizer ({lyFiveXJ} : Set J) = fiveU lyFiveAJ lyFiveBJ :=
      centralizer_xJ_eq (by rw [lyFive_card_x]; norm_num)
    rw [hC] at hc
    have hAM : lyFiveAJ ∈ Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J) :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have hBM : lyFiveBJ ∈ Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J) :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    let a' : Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J) := ⟨lyFiveAJ, hAM⟩
    let b' : Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J) := ⟨lyFiveBJ, hBM⟩
    have ha : ((ρ a' : GL (Fin 4) (ZMod 5)) : Matrix (Fin 4) (Fin 4) (ZMod 5)) = lyFiveAbar := hρA a' rfl
    have hb : ((ρ b' : GL (Fin 4) (ZMod 5)) : Matrix (Fin 4) (Fin 4) (ZMod 5)) = lyFiveBbar := hρB b' rfl
    have hbi : ((ρ b'⁻¹ : GL (Fin 4) (ZMod 5)) : Matrix (Fin 4) (Fin 4) (ZMod 5)) = lyFiveBbar ^ 7 := by
      rw [map_inv]; apply unit_inv_val; rw [hb]; exact rho_B7
    have hbk : ∀ k : ℕ, ((ρ (b' ^ k) : GL (Fin 4) (ZMod 5)) : Matrix (Fin 4) (Fin 4) (ZMod 5)) =
        lyFiveBbar ^ k := by
      intro k; rw [map_pow, Units.val_pow_eq_pow_val, hb]
    have hbik : ∀ k : ℕ, ((ρ (b' ^ k)⁻¹ : GL (Fin 4) (ZMod 5)) : Matrix (Fin 4) (Fin 4) (ZMod 5)) =
        (lyFiveBbar ^ 7) ^ k := by
      intro k; rw [← inv_pow, map_pow, Units.val_pow_eq_pow_val, hbi]
    obtain ⟨g0, g1, g2, g3, g4⟩ := rho_gens_ok
    have hgen : ∀ x ∈ ({lyFiveAJ, lyFiveBJ * lyFiveAJ * lyFiveBJ⁻¹,
        lyFiveBJ ^ 2 * lyFiveAJ * (lyFiveBJ ^ 2)⁻¹, lyFiveBJ ^ 3 * lyFiveAJ * (lyFiveBJ ^ 3)⁻¹,
        lyFiveBJ ^ 4} : Set J), ∃ (m : Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J)) (i : ℕ), i < 5 ∧
        (m : J) = x ∧ ((ρ m : GL (Fin 4) (ZMod 5)) : Matrix (Fin 4) (Fin 4) (ZMod 5)) = mxl (rGen i) := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨a', 0, by norm_num, rfl, by rw [ha, g0]⟩
      · refine ⟨b' * a' * b'⁻¹, 1, by norm_num, by simp [a', b'], ?_⟩
        rw [map_mul, map_mul, Units.val_mul, Units.val_mul, ha, hb, hbi, g1]
      · refine ⟨b' ^ 2 * a' * (b' ^ 2)⁻¹, 2, by norm_num, by simp [a', b'], ?_⟩
        rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hbk, ha, hbik, g2]
      · refine ⟨b' ^ 3 * a' * (b' ^ 3)⁻¹, 3, by norm_num, by simp [a', b'], ?_⟩
        rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hbk, ha, hbik, g3]
      · refine ⟨b' ^ 4, 4, by norm_num, by simp [b'], ?_⟩
        rw [hbk, g4]
    unfold fiveU at hc
    induction hc using Subgroup.closure_induction_left with
    | one =>
      refine ⟨one_mem _, 0, by norm_num, ?_⟩
      have : (⟨1, one_mem _⟩ : Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J)) = 1 := rfl
      rw [this, map_one, Units.val_one, rEl_zero]
      exact mxl_rId.symm
    | mul_left x hx y hy ih =>
      obtain ⟨m, i, hi, hmx, hmρ⟩ := hgen x hx
      obtain ⟨hmy, k, hk, hρy⟩ := ih
      have hxy : x * y ∈ Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J) :=
        mul_mem (hmx ▸ m.2) hmy
      obtain ⟨e1, e2⟩ := rTab_mul (i := i) (k := k) (by omega) hk
      refine ⟨hxy, rTab i k, e2, ?_⟩
      have : (⟨x * y, hxy⟩ : Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J)) = m * ⟨y, hmy⟩ :=
        Subtype.ext (by simp [hmx])
      rw [this, map_mul, Units.val_mul, hmρ, hρy, ← mxl_lmul, e1]
    | inv_mul_cancel x hx y hy ih =>
      obtain ⟨m, i, hi, hmx, hmρ⟩ := hgen x hx
      obtain ⟨hmy, k, hk, hρy⟩ := ih
      have hxy : x⁻¹ * y ∈ Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J) :=
        mul_mem (inv_mem (hmx ▸ m.2)) hmy
      obtain ⟨e1, e2⟩ := rTab_mul (i := i + 5) (k := k) (by omega) hk
      refine ⟨hxy, rTab (i + 5) k, e2, ?_⟩
      have : (⟨x⁻¹ * y, hxy⟩ : Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J)) = m⁻¹ * ⟨y, hmy⟩ :=
        Subtype.ext (by simp [hmx])
      rw [this, map_mul, Units.val_mul, rho_inv_gen ρ m i hi hmρ, hρy, ← mxl_lmul, e1]
  · intro c hm h1
    have : (⟨c, hm⟩ : Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J)) ∈ ρ.ker := h1
    rw [hρker, mem_subgroupOf] at this
    exact this

theorem mxl_inj' {a b : List ℕ} (ha : canon a) (hb : canon b) : mxl a = mxl b ↔ a = b :=
  ⟨mxl_inj ha hb, fun h => h ▸ rfl⟩

theorem canon_rEl' (k : ℕ) (hk : k < 720) : canon (rEl k) := by
  have h := canon_rEl
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h k hk
  exact ⟨h1, h2⟩

theorem R125 (k : ℕ) (hk : k < 720) (h : mxl (rEl k) ^ 125 = 1) : mxl (rEl k) ^ 5 = 1 := by
  have h1 : mxl (l5 (l5 (l5 (rEl k)))) = mxl rId := by
    rw [mxl_l5, mxl_l5, mxl_l5, mxl_rId, ← pow_mul, ← pow_mul]; exact h
  have h2 := (mxl_inj' (canon_l5 _) canon_rId).1 h1
  have h3 := expChk
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    beq_eq_false_iff_ne, ne_eq] at h3
  have h4 := h3 k hk
  rcases h4 with h4 | h4
  · exact absurd h2 h4
  · rw [← mxl_l5, h4, mxl_rId]

theorem R75 (k : ℕ) (hk : k < 720) (h : mxl (rEl k) ^ 75 = 1) (h25 : mxl (rEl k) ^ 25 ≠ 1) :
    mxl (rEl k) ^ 3 = 1 := by
  have h1 : mxl (l3 (l5 (l5 (rEl k)))) = mxl rId := by
    rw [mxl_l3, mxl_l5, mxl_l5, mxl_rId, ← pow_mul, ← pow_mul]; exact h
  have h2 := (mxl_inj' (canon_l3 _) canon_rId).1 h1
  have h3 := ordChk
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    beq_eq_false_iff_ne, ne_eq] at h3
  have h4 := h3 k hk
  rcases h4 with (h4 | h4) | h4
  · exact absurd h2 h4
  · exfalso; apply h25
    rw [← mxl_rId, ← h4, mxl_l5, mxl_l5, ← pow_mul]
  · rw [← mxl_l3, h4, mxl_rId]

theorem order_pow_div' {J : Type*} [Group J] (g : J) {d : ℕ} (hd : d ∣ orderOf g) (hpos : 0 < orderOf g) :
    orderOf (g ^ (orderOf g / d)) = d := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hpos
  have hk : orderOf g / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hpos hd) hd0).ne'
  rw [orderOf_pow_of_dvd hk (Nat.div_dvd_of_dvd hd)]
  exact Nat.div_div_self hd hpos.ne'

theorem x_orders :
    (∀ g ∈ centralizer ({lyFiveXJ} : Set J), ¬ 125 ∣ orderOf g) ∧
    (∀ g ∈ centralizer ({lyFiveXJ} : Set J), 3 ∣ orderOf g → 25 ∣ orderOf g → False) := by
  obtain ⟨ρ, hC, hker⟩ := rho_C
  have hpowQ : ∀ h ∈ centralizer ({lyFiveXJ} : Set J), ∀ m : ℕ,
      (∀ hm : h ∈ Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J),
        ((ρ ⟨h, hm⟩ : GL (Fin 4) (ZMod 5)) : Matrix (Fin 4) (Fin 4) (ZMod 5)) ^ m = 1) →
      h ^ m ∈ fiveQ lyFiveXJ lyFiveVJ := by
    intro h hh m hm1
    obtain ⟨hm, -⟩ := hC h hh
    apply hker (h ^ m) (pow_mem hm m)
    have : (⟨h ^ m, pow_mem hm m⟩ : Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J)) = ⟨h, hm⟩ ^ m :=
      Subtype.ext rfl
    rw [this, map_pow]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact hm1 hm
  constructor
  · intro g hg h125
    have hpos := orderOf_pos g
    have hord := order_pow_div' g h125 hpos
    have hh : g ^ (orderOf g / 125) ∈ centralizer ({lyFiveXJ} : Set J) := pow_mem hg _
    set h := g ^ (orderOf g / 125) with hdef
    have hq : h ^ 5 ∈ fiveQ lyFiveXJ lyFiveVJ := by
      apply hpowQ h hh 5
      intro hm
      obtain ⟨hm', k, hk, hρ⟩ := hC h hh
      rw [hρ]
      apply R125 k hk
      rw [← hρ]
      have : (⟨h, hm'⟩ : Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J)) ^ 125 = 1 := by
        apply Subtype.ext
        show h ^ 125 = 1
        rw [← hord]; exact pow_orderOf_eq_one h
      rw [← Units.val_pow_eq_pow_val, ← map_pow, this, map_one, Units.val_one]
    have h5 := lyFiveQRelJ.pow_five_of_mem hq
    rw [← pow_mul] at h5
    have := orderOf_dvd_of_pow_eq_one h5
    rw [hord] at this
    omega
  · intro g hg h3 h25
    have h75 : 75 ∣ orderOf g := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h25
    have hpos := orderOf_pos g
    have hord := order_pow_div' g h75 hpos
    have hh : g ^ (orderOf g / 75) ∈ centralizer ({lyFiveXJ} : Set J) := pow_mem hg _
    set h := g ^ (orderOf g / 75) with hdef
    obtain ⟨hm', k, hk, hρ⟩ := hC h hh
    have hρpow : ∀ n : ℕ, ((ρ ⟨h ^ n, pow_mem hm' n⟩ : GL (Fin 4) (ZMod 5)) : Matrix (Fin 4) (Fin 4) (ZMod 5)) =
        mxl (rEl k) ^ n := by
      intro n
      have : (⟨h ^ n, pow_mem hm' n⟩ : Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J)) = ⟨h, hm'⟩ ^ n :=
        Subtype.ext rfl
      rw [this, map_pow, Units.val_pow_eq_pow_val, hρ]
    have h75' : mxl (rEl k) ^ 75 = 1 := by
      rw [← hρpow]
      have : h ^ 75 = 1 := by rw [← hord]; exact pow_orderOf_eq_one h
      have e : (⟨h ^ 75, pow_mem hm' 75⟩ : Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J)) = 1 :=
        Subtype.ext this
      rw [e, map_one, Units.val_one]
    have h25' : mxl (rEl k) ^ 25 ≠ 1 := by
      intro h1
      have hq : h ^ 25 ∈ fiveQ lyFiveXJ lyFiveVJ := by
        apply hker (h ^ 25) (pow_mem hm' 25)
        apply Units.ext
        rw [hρpow, h1, Units.val_one]
      have h5 := lyFiveQRelJ.pow_five_of_mem hq
      have hord3 : orderOf (h ^ 25) = 3 := by
        rw [orderOf_pow' _ (by norm_num), hord]; norm_num
      have := orderOf_dvd_of_pow_eq_one h5
      rw [hord3] at this
      omega
    have h3'' := R75 k hk h75' h25'
    have hq : h ^ 3 ∈ fiveQ lyFiveXJ lyFiveVJ := by
      apply hker (h ^ 3) (pow_mem hm' 3)
      apply Units.ext
      rw [hρpow, h3'', Units.val_one]
    have h5 := lyFiveQRelJ.pow_five_of_mem hq
    rw [← pow_mul] at h5
    have := orderOf_dvd_of_pow_eq_one h5
    rw [hord] at this
    omega

end CFSG.LeanEval.Ore.LyR3
