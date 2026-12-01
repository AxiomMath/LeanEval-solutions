module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Asm4
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gen2

/-!
# C(5B), assembly V: abstract upper bound `|G| ≤ 5^6·|C_G(w)|`
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

/-- Assembled upper bound for the order of a finite group `G` from an involution `w`, the isolation hypothesis `hiso`, the odd-order-normal-subgroup hypothesis `hO` and the further structural hypotheses. -/
theorem card_le_of_data {G : Type} [Group G] [Finite G] (w a b : G) (hw : w * w = 1) (hw1 : w ≠ 1)
    (hiso : ∀ g : G, (g * w * g⁻¹) * w = w * (g * w * g⁻¹) → g * w * g⁻¹ = w)
    (hO : ∀ K : Subgroup G, K ≤ Subgroup.centralizer ({w} : Set G) →
      (∀ c ∈ Subgroup.centralizer ({w} : Set G), ∀ k ∈ K, c * k * c⁻¹ ∈ K) →
      Odd (Nat.card K) → ∀ k ∈ K, ∀ g : G, k * g = g * k)
    (ha : a * a = 1) (hb : b * b = 1) (hab : a * b = b * a)
    (hAa : Nat.card (Subgroup.centralizer ({a} : Set G)) ≤
      25 * Nat.card ↥(Subgroup.centralizer ({w} : Set G) ⊓ Subgroup.centralizer ({a} : Set G)))
    (hAb : Nat.card (Subgroup.centralizer ({b} : Set G)) ≤
      25 * Nat.card ↥(Subgroup.centralizer ({w} : Set G) ⊓ Subgroup.centralizer ({b} : Set G)))
    (hAab : Nat.card (Subgroup.centralizer ({a * b} : Set G)) ≤
      25 * Nat.card ↥(Subgroup.centralizer ({w} : Set G) ⊓
        Subgroup.centralizer ({a * b} : Set G))) :
    Nat.card G ≤ 5 ^ 6 * Nat.card (Subgroup.centralizer ({w} : Set G)) := by
  letI : Fintype G := Fintype.ofFinite G
  obtain ⟨N, hNn, hNodd, hNc⟩ := CFSG.ZStar.glauberman_zStar G w hw1 hw hiso
  have hwinv : w⁻¹ = w := inv_eq_of_mul_eq_one_right hw
  have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have hodd : ∀ n ∈ N, Odd (orderOf n) := fun n hn => by
    have := orderOf_dvd_natCard (⟨n, hn⟩ : N)
    rw [Subgroup.orderOf_mk] at this
    exact Odd.of_dvd_nat hNodd this
  set C := Subgroup.centralizer ({w} : Set G) with hC
  set Zs : Subgroup G := N ⊓ C with hZs
  have hwc : ∀ g : G, g ∈ C ↔ g * w = w * g := fun g => Subgroup.mem_centralizer_singleton_iff
  -- Zs is central
  have hZc : ∀ z ∈ Zs, ∀ g : G, z * g = g * z := by
    refine hO Zs inf_le_right ?_ ?_
    · intro c hc k hk
      refine ⟨hNn.conj_mem k hk.1 c, (hwc _).2 ?_⟩
      have hcw : Commute c w := (hwc c).1 hc
      have hkw : Commute k w := (hwc k).1 hk.2
      exact ((hcw.mul_left hkw).mul_left hcw.inv_left)
    · exact Odd.of_dvd_nat hNodd (Subgroup.card_dvd_of_le inf_le_left)
  haveI := hNn
  have hF : ∀ g : G, ∃ n ∈ N, ∃ c ∈ C, g = n * c := by
    intro g
    obtain ⟨n, hn, c, hc, rfl⟩ := frattini_of_zStar hwinv hodd hNc g
    exact ⟨n, hn, c, (hwc c).2 hc, rfl⟩
  have hNcard := card_mul_card_of_frattini N C hF
  have hZsN : ∀ n ∈ N, w * n = n * w → n ∈ Zs := fun n hn h => ⟨hn, (hwc n).2 h.symm⟩
  have hcommG : ∀ n ∈ N, ∀ m ∈ N, n * m * n⁻¹ * m⁻¹ ∈ Zs := fun n hn m hm =>
    comm_mem_of_inverted hwinv hodd (fun n hn => hNn.conj_mem n hn w)
      (fun z hz n _ => hZc z hz n) hZsN hn hm
  let K : Subgroup ↥N := Zs.subgroupOf N
  haveI hKn : K.Normal := ⟨fun k hk g => by
    rw [Subgroup.mem_subgroupOf] at hk ⊢
    have : (((g * k * g⁻¹ : ↥N)) : G) = (k : G) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      have := hZc (k : G) hk (g : G)
      calc (g : G) * k * (g : G)⁻¹ = (k : G) * g * (g : G)⁻¹ := by rw [← this]
        _ = k := by group
    rw [this]; exact hk⟩
  have hcommM : ∀ x y : ↥N, x * y * x⁻¹ * y⁻¹ ∈ K := fun x y => by
    rw [Subgroup.mem_subgroupOf]
    simpa using hcommG x x.2 y y.2
  have hoddM : ∀ x : ↥N, Odd (orderOf x) := fun x => by
    rw [← Subgroup.orderOf_coe]; exact hodd _ x.2
  have haN : ∀ n ∈ N, a * n * a⁻¹ ∈ N := fun n hn => hNn.conj_mem n hn a
  have hbN : ∀ n ∈ N, b * n * b⁻¹ ∈ N := fun n hn => hNn.conj_mem n hn b
  let α := conjAut a hainv haN
  let β := conjAut b hbinv hbN
  have hα : ∀ x, α (α x) = x := conjAut_conjAut hainv haN
  have hβ : ∀ x, β (β x) = x := conjAut_conjAut hbinv hbN
  have hαβ : ∀ x, α (β x) = β (α x) := conjAut_comm hainv hbinv hab haN hbN
  have hKfix : ∀ (t : G) (ht : t⁻¹ = t) (htN : ∀ n ∈ N, t * n * t⁻¹ ∈ N), ∀ k ∈ K,
      conjAut t ht htN k = k := fun t ht htN k hk => by
    apply Subtype.ext
    rw [Subgroup.mem_subgroupOf] at hk
    show t * (k : G) * t⁻¹ = k
    exact mul_inv_eq_iff_eq_mul.2 (hZc _ hk t).symm
  have key := card_quot_le K hcommM hoddM α β hα hβ hαβ (hKfix a hainv haN) (hKfix b hbinv hbN)
  have hfa : Nat.card ↥(fixAut α) ≤ 25 * Nat.card Zs :=
    (card_fixAut_le_NC N α a (fun y hy => by
      have := congrArg Subtype.val hy
      exact mul_inv_eq_iff_eq_mul.1 this)).trans (card_NC_le N Zs w a hZsN hAa)
  have hfb : Nat.card ↥(fixAut β) ≤ 25 * Nat.card Zs :=
    (card_fixAut_le_NC N β b (fun y hy => by
      have := congrArg Subtype.val hy
      exact mul_inv_eq_iff_eq_mul.1 this)).trans (card_NC_le N Zs w b hZsN hAb)
  have hfab : Nat.card ↥(fixAut (β.trans α)) ≤ 25 * Nat.card Zs :=
    (card_fixAut_le_NC N (β.trans α) (a * b) (fun y hy => by
      have h1 := congrArg Subtype.val hy
      have h2 : (a * b) * (y : G) * (a * b)⁻¹ = y := by
        calc (a * b) * (y : G) * (a * b)⁻¹ = a * (b * y * b⁻¹) * a⁻¹ := by group
          _ = y := h1
      exact mul_inv_eq_iff_eq_mul.1 h2)).trans (card_NC_le N Zs w (a * b) hZsN hAab)
  have hKcard : Nat.card K = Nat.card Zs :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : Zs ≤ N)).toEquiv
  have hidx := Subgroup.card_mul_index K
  have hqz : Nat.card (↥N ⧸ K) * Nat.card Zs = Nat.card N := by
    rw [← hKcard, mul_comm]; exact hidx
  have hzpos : 0 < Nat.card Zs := Nat.card_pos
  have hq : Nat.card (↥N ⧸ K) ≤ 5 ^ 6 := by
    have h3 : Nat.card (↥N ⧸ K) * Nat.card Zs ^ 3 ≤ 5 ^ 6 * Nat.card Zs ^ 3 := by
      rw [hKcard] at key
      calc Nat.card (↥N ⧸ K) * Nat.card Zs ^ 3
          ≤ Nat.card ↥(fixAut α) * Nat.card ↥(fixAut β) * Nat.card ↥(fixAut (β.trans α)) := key
        _ ≤ (25 * Nat.card Zs) * (25 * Nat.card Zs) * (25 * Nat.card Zs) :=
            Nat.mul_le_mul (Nat.mul_le_mul hfa hfb) hfab
        _ = 5 ^ 6 * Nat.card Zs ^ 3 := by ring
    exact Nat.le_of_mul_le_mul_right h3 (pow_pos hzpos 3)
  have hNC : Nat.card ↥(N ⊓ C) = Nat.card Zs := rfl
  rw [hNC, ← hqz] at hNcard
  have : Nat.card G = Nat.card (↥N ⧸ K) * Nat.card C := by
    apply Nat.eq_of_mul_eq_mul_right hzpos
    calc Nat.card G * Nat.card Zs = Nat.card (↥N ⧸ K) * Nat.card Zs * Nat.card C := hNcard
      _ = _ := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ hq

end CFSG.LeanEval.Ore.M.C5B
