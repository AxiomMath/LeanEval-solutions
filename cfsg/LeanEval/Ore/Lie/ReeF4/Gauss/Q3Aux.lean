module

public import LeanEval.Ore.Lie.ReeF4.Gauss.RoutePAbs
public import LeanEval.Ore.Lie.ReeF4.Gauss.RankOneSL2
public import LeanEval.Ore.Lie.ReeF4.Gauss.TorusAct
public import LeanEval.Ore.Lie.ReeF4.Assembly
public import CFSG.LieType.Simplicity.ReeLarge

/-!
# ²F₄(8) Route P, piece Q3: the central torus element `z` (auxiliary lemmas)

`z = torusPair 1 (g³, g⁶)` with `g ∈ F₈^×` of order 7.  By `etab 1` (the weight table) its power
`z^j` acts on `ucElt x` coordinatewise by `g^{j (3 a_k + 6 b_k)}`, trivially on coordinate 0 and by a
nontrivial character on coordinates 1..11 when `7 ∤ j`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Ree4A

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LieType.Ree.LargeReeCover CFSG.LieType.Ree.ReeTag CFSG.LeanEval.Ore.Ree4 CFSG.LeanEval.Ore

variable {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- Elements of the torus part have odd order (from the old `Borel.lean`). -/
theorem q3_orderOf_odd {m : ℕ} (t : reeFixed ReeTag.F4 K m) (ht : t ∈ reeTorusPart ReeTag.F4 K m) :
    Odd (orderOf t) := by
  have hcop := (nativeRootSubgroups ReeTag.F4.tag K).coprime_card_H ReeTag.F4.prime
  let t' : (nativeData ReeTag.F4.tag K).H := ⟨t.1, ht⟩
  have h1 : t' ^ Nat.card (nativeData ReeTag.F4.tag K).H = 1 := pow_card_eq_one'
  have h2 : t ^ Nat.card (nativeData ReeTag.F4.tag K).H = 1 := by
    apply Subtype.ext
    have := congrArg Subtype.val h1
    exact this
  have h3 := orderOf_dvd_of_pow_eq_one h2
  have h4 : Odd (Nat.card (nativeData ReeTag.F4.tag K).H) := by
    by_contra hne
    have hev : Even (Nat.card (nativeData ReeTag.F4.tag K).H) := Nat.not_odd_iff_even.1 hne
    have h2d := Nat.gcd_eq_right hev.two_dvd
    have : Nat.gcd (Nat.card (nativeData ReeTag.F4.tag K).H) 2 = 1 := hcop
    omega
  exact Odd.of_dvd_nat h4 h3

/-- `w₀` inverts the torus part (from the old `Borel.lean`). -/
theorem q3_w0_conj_torus {m : ℕ} (x : reeFixed ReeTag.F4 K m)
    (hx : x ∈ reeTorusPart ReeTag.F4 K m) :
    reeLongRep ReeTag.F4 K m * x * (reeLongRep ReeTag.F4 K m)⁻¹ = x⁻¹ := by
  have hw0 : ∀ α : Root ReeTag.F4.tag,
      ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord • α).1 = -α.1 := fun α =>
    congrArg Subtype.val (wordProd_longWord_smul ReeTag.F4 α)
  exact Subtype.ext (nrep_conj_of_mem_H hw0 hx)

/-- exponent of the character of `z^j` on coordinate `k` -/
@[expose] def zexp (j : ℤ) (k : Fin 12) : ℤ := j * (3 * ((etab 1 k).1 : ℤ) + 6 * ((etab 1 k).2 : ℤ))

theorem zexp_table :
    (7 : ℤ) ∣ 3 * ((etab 1 0).1 : ℤ) + 6 * ((etab 1 0).2 : ℤ) ∧
    ∀ k : Fin 12, k ≠ 0 → ¬ ((7 : ℤ) ∣ 3 * ((etab 1 k).1 : ℤ) + 6 * ((etab 1 k).2 : ℤ)) := by
  decide +kernel

theorem exists_g7 (hK : Nat.card K = 2 ^ (2 * 1 + 1)) : ∃ g : Kˣ, orderOf g = 7 := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨g, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hK]
  norm_num

/-- the matrix of an element of `reeFixed` -/
@[expose] def zmat (z : reeFixed ReeTag.F4 K 1) : ModGL ReeTag.F4.tag K :=
  ((z : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)

theorem zmat_zpow (z : reeFixed ReeTag.F4 K 1) (j : ℤ) : zmat (z ^ j) = zmat z ^ j := by
  simp [zmat]

theorem zmat_mul (z w : reeFixed ReeTag.F4 K 1) : zmat (z * w) = zmat z * zmat w := by
  simp [zmat]

theorem zmat_injective : Function.Injective (zmat (K := K)) := fun z w h =>
  Subtype.ext (Subtype.ext h)

theorem conj_zpow (hK : Nat.card K = 2 ^ (2 * 1 + 1)) {g : Kˣ} {z : reeFixed ReeTag.F4 K 1}
    (hz : zmat z = torusPair 1 (g ^ 3, g ^ 6)) (j : ℤ) (x : Fin 12 → K) :
    z ^ j * ucElt hK x * (z ^ j)⁻¹ = ucElt hK (fun k => ((g ^ zexp j k : Kˣ) : K) * x k) := by
  have hm : ((z ^ j : reeFixed ReeTag.F4 K 1) : adjointGroup ReeTag.F4.tag K) =
      ((z : adjointGroup ReeTag.F4.tag K)) ^ j := by simp
  have hmat : (((z ^ j : reeFixed ReeTag.F4 K 1) : adjointGroup ReeTag.F4.tag K) :
      ModGL ReeTag.F4.tag K) = torusPair 1 ((g ^ 3) ^ j, (g ^ 6) ^ j) := by
    have := zmat_zpow z j
    unfold zmat at this hz
    rw [this, hz, ← map_zpow]
    rfl
  rw [conj_ucElt hK ((g ^ 3) ^ j) ((g ^ 6) ^ j) (z ^ j) hmat x]
  congr 1
  funext k
  rw [wt_etab hK]
  congr 1
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 1
  simp only [zexp, ← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 1
  push_cast
  ring

theorem g_zexp_zero {g : Kˣ} (hg : orderOf g = 7) (j : ℤ) : g ^ zexp j 0 = 1 := by
  rw [← orderOf_dvd_iff_zpow_eq_one, hg]
  have := Dvd.dvd.mul_left zexp_table.1 j
  unfold zexp
  exact_mod_cast this

theorem g_zexp_ne_one {g : Kˣ} (hg : orderOf g = 7) {j : ℤ} (hj : ¬ (7 : ℤ) ∣ j) {k : Fin 12}
    (hk : k ≠ 0) : g ^ zexp j k ≠ 1 := by
  intro h
  rw [← orderOf_dvd_iff_zpow_eq_one, hg] at h
  have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
  rcases hp.dvd_or_dvd (by exact_mod_cast h : (7 : ℤ) ∣ j * (3 * ((etab 1 k).1 : ℤ) +
      6 * ((etab 1 k).2 : ℤ))) with h1 | h1
  · exact hj h1
  · exact zexp_table.2 k hk h1

theorem zpow_seven {g : Kˣ} (hg : orderOf g = 7) {z : reeFixed ReeTag.F4 K 1}
    (hz : zmat z = torusPair 1 (g ^ 3, g ^ 6)) : z ^ 7 = 1 := by
  apply zmat_injective
  have h7 : g ^ 7 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have e1 : zmat (z ^ 7) = zmat z ^ 7 := by simpa using zmat_zpow z 7
  have e2 : zmat (1 : reeFixed ReeTag.F4 K 1) = 1 := by simp [zmat]
  rw [e1, e2, hz, ← map_pow]
  have : ((g ^ 3, g ^ 6) : Kˣ × Kˣ) ^ 7 = 1 := by
    show ((g ^ 3) ^ 7, (g ^ 6) ^ 7) = (1, 1)
    have a1 : (g ^ 3) ^ 7 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h7, one_pow]
    have a2 : (g ^ 6) ^ 7 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h7, one_pow]
    rw [a1, a2]
  rw [this, map_one]

theorem zpow_eq_one_of_dvd {g : Kˣ} (hg : orderOf g = 7) {z : reeFixed ReeTag.F4 K 1}
    (hz : zmat z = torusPair 1 (g ^ 3, g ^ 6)) {j : ℤ} (hj : (7 : ℤ) ∣ j) : z ^ j = 1 := by
  obtain ⟨i, rfl⟩ := hj
  have h := zpow_seven hg hz
  have h' : z ^ (7 : ℤ) = 1 := by simpa using h
  rw [zpow_mul, h', one_zpow]

/-- generators of the radical `Q` -/
@[expose] def QS (hK : Nat.card K = 2 ^ (2 * 1 + 1)) : Set (reeFixed ReeTag.F4 K 1) :=
  {g | ∃ x : Fin 12 → K, x 0 = 0 ∧ g = ucElt hK x}

theorem conj_QS (hK : Nat.card K = 2 ^ (2 * 1 + 1)) {g : Kˣ} {z : reeFixed ReeTag.F4 K 1}
    (hz : zmat z = torusPair 1 (g ^ 3, g ^ 6)) (j : ℤ) {y : reeFixed ReeTag.F4 K 1}
    (hy : y ∈ QS hK) : z ^ j * y * (z ^ j)⁻¹ ∈ QS hK := by
  obtain ⟨x, hx0, rfl⟩ := hy
  refine ⟨_, ?_, conj_zpow hK hz j x⟩
  simp [hx0]

theorem conj_closure_QS (hK : Nat.card K = 2 ^ (2 * 1 + 1)) {g : Kˣ}
    {z : reeFixed ReeTag.F4 K 1} (hz : zmat z = torusPair 1 (g ^ 3, g ^ 6)) (j : ℤ)
    {y : reeFixed ReeTag.F4 K 1} (hy : y ∈ Subgroup.closure (QS hK)) :
    z ^ j * y * (z ^ j)⁻¹ ∈ Subgroup.closure (QS hK) := by
  have hle : (Subgroup.closure (QS hK)).map (MulAut.conj (z ^ j)).toMonoidHom ≤
      Subgroup.closure (QS hK) := by
    rw [MonoidHom.map_closure]
    exact Subgroup.closure_mono (by
      rintro _ ⟨y, hy, rfl⟩
      exact conj_QS hK hz j hy)
  exact hle ⟨y, hy, rfl⟩

theorem normalizer_closure_QS (hK : Nat.card K = 2 ^ (2 * 1 + 1)) {g : Kˣ}
    {z : reeFixed ReeTag.F4 K 1} (hz : zmat z = torusPair 1 (g ^ 3, g ^ 6)) (j : ℤ) :
    z ^ j ∈ Subgroup.normalizer (Subgroup.closure (QS hK) : Set (reeFixed ReeTag.F4 K 1)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh => conj_closure_QS hK hz j hh, fun hh => ?_⟩
  have := conj_closure_QS hK hz (-j) hh
  simpa [zpow_neg, mul_assoc] using this

theorem fpf_QS (hK : Nat.card K = 2 ^ (2 * 1 + 1)) {g : Kˣ} (hg : orderOf g = 7)
    {z : reeFixed ReeTag.F4 K 1} (hz : zmat z = torusPair 1 (g ^ 3, g ^ 6)) {j : ℤ}
    (hj : ¬ (7 : ℤ) ∣ j) {y : reeFixed ReeTag.F4 K 1} (hy : y ∈ QS hK)
    (hc : z ^ j * y = y * z ^ j) : y = 1 := by
  obtain ⟨x, hx0, rfl⟩ := hy
  have h1 : z ^ j * ucElt hK x * (z ^ j)⁻¹ = ucElt hK x := by
    rw [hc]; group
  rw [conj_zpow hK hz j x] at h1
  have h2 := ucElt_injective hK h1
  have hx : x = 0 := by
    funext k
    by_cases hk : k = 0
    · rw [hk, hx0]; rfl
    · have := congrFun h2 k
      have hw := g_zexp_ne_one hg hj hk
      have : (((g ^ zexp j k : Kˣ) : K) - 1) * x k = 0 := by
        rw [sub_mul, one_mul, sub_eq_zero]; exact this
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (Units.ext (sub_eq_zero.1 h)) hw
      · exact h
  rw [hx, ucElt_zero]

theorem comm_X (hK : Nat.card K = 2 ^ (2 * 1 + 1)) {g : Kˣ} (hg : orderOf g = 7)
    {z : reeFixed ReeTag.F4 K 1} (hz : zmat z = torusPair 1 (g ^ 3, g ^ 6)) (j : ℤ) (b : K) :
    z ^ j * ucElt hK (Pi.single 0 b) = ucElt hK (Pi.single 0 b) * z ^ j := by
  have h := conj_zpow hK hz j (Pi.single 0 b)
  have h' : (fun k => ((g ^ zexp j k : Kˣ) : K) * (Pi.single 0 b : Fin 12 → K) k) =
      Pi.single 0 b := by
    funext k
    by_cases hk : k = 0
    · subst hk; simp [g_zexp_zero hg]
    · simp [Pi.single_apply, hk]
  rw [h'] at h
  calc z ^ j * ucElt hK (Pi.single 0 b) = (z ^ j * ucElt hK (Pi.single 0 b) * (z ^ j)⁻¹) * z ^ j := by
        group
    _ = _ := by rw [h]

theorem units_eq_zpow (hK : Nat.card K = 2 ^ (2 * 1 + 1)) {g : Kˣ} (hg : orderOf g = 7) (v : Kˣ) :
    ∃ s : ℤ, v = g ^ s := by
  have : Fintype K := Fintype.ofFinite K
  have htop : Subgroup.zpowers g = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hg, Nat.card_units, hK]
    norm_num
  have : v ∈ Subgroup.zpowers g := by rw [htop]; trivial
  obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.1 this
  exact ⟨s, hs.symm⟩

theorem sigmaUnit_surjective : Function.Surjective (sigmaUnit (K := K) 1) := by
  apply Finite.surjective_of_injective
  intro a b h
  exact Units.map_injective (sigmaHom 1 K).injective h

theorem A1Hom_HSL_pair (w : Kˣ) :
    largeReeA1Hom K 1 (HSL w) = torusPair 1 (w, 1) := by
  rw [largeReeA1Hom_HSL, torusPair_apply]
  have e : Units.map (largeReeRhoHom K 1).toMonoidHom w = w ^ 2 ^ 1 :=
    Units.ext (by simp [largeReeRhoHom_apply])
  rw [e, torusElt_one, one_pow, torusElt_one, one_mul, mul_one]
  rfl

theorem decomp_torus (hK : Nat.card K = 2 ^ (2 * 1 + 1)) {g : Kˣ} (hg : orderOf g = 7)
    {z : reeFixed ReeTag.F4 K 1} (hz : zmat z = torusPair 1 (g ^ 3, g ^ 6))
    (H : Kˣ → reeFixed ReeTag.F4 K 1)
    (hH : ∀ u, zmat (H u) = torusPair 1 (sigmaUnit 1 u, 1))
    {t : reeFixed ReeTag.F4 K 1} (ht : t ∈ reeTorusPart ReeTag.F4 K 1) :
    ∃ a : ℕ, ∃ ν : Kˣ, t = z ^ a * H ν := by
  obtain ⟨u, v, htm⟩ := torus_is_pair hK ht
  obtain ⟨s, hs⟩ := units_eq_zpow hK hg v
  have h7 : g ^ 7 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  set a : ℕ := ((6 * s) % 7).toNat with ha
  have ha' : (a : ℤ) = (6 * s) % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have h7z : g ^ (7 : ℤ) = 1 := by simpa using h7
  have hv : (g ^ 6) ^ a = v := by
    rw [hs, ← zpow_natCast, ← zpow_natCast, ← zpow_mul]
    have e : ((6 : ℕ) : ℤ) * a = s + 7 * (5 * s - 6 * ((6 * s) / 7)) := by
      rw [ha']
      push_cast
      have := Int.emod_def (6 * s) 7
      linarith
    rw [e, zpow_add, zpow_mul, h7z, one_zpow, mul_one]
  obtain ⟨ν, hν⟩ := sigmaUnit_surjective (K := K) (u * ((g ^ 3) ^ a)⁻¹)
  refine ⟨a, ν, zmat_injective ?_⟩
  have e1 : zmat (z ^ a * H ν) = zmat z ^ a * zmat (H ν) := by
    rw [zmat_mul]
    congr 1
  rw [e1, hz, hH, hν]
  have : zmat t = torusPair 1 (u, v) := htm
  rw [this, ← map_pow, ← map_mul]
  congr 1
  ext
  · simp [mul_comm]
  · simp [hv]

end CFSG.LeanEval.Ore.Ree4A

namespace CFSG.LeanEval.Ore

theorem mem_map_conj_iff {G : Type*} [Group G] (w : G) (Q : Subgroup G) (h : G) :
    h ∈ Q.map (MulAut.conj w).toMonoidHom ↔ w⁻¹ * h * w ∈ Q := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    have : w⁻¹ * (w * q * w⁻¹) * w = q := by group
    simpa [this] using hq
  · intro hh
    exact ⟨w⁻¹ * h * w, hh, by simp [mul_assoc]⟩

theorem normalizer_map_conj {G : Type*} [Group G] (w e : G) (Q : Subgroup G)
    (hwe : w⁻¹ * e * w = e⁻¹) (hQ : e⁻¹ ∈ Subgroup.normalizer (Q : Set G)) :
    e ∈ Subgroup.normalizer ((Q.map (MulAut.conj w).toMonoidHom : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff] at hQ ⊢
  intro h
  rw [mem_map_conj_iff, mem_map_conj_iff]
  have hwe' : w⁻¹ * e⁻¹ * w = e := by
    have := congrArg (fun a => a⁻¹) hwe
    simpa [mul_assoc] using this
  have : w⁻¹ * (e * h * e⁻¹) * w = e⁻¹ * (w⁻¹ * h * w) * e⁻¹⁻¹ := by
    calc w⁻¹ * (e * h * e⁻¹) * w = (w⁻¹ * e * w) * (w⁻¹ * h * w) * (w⁻¹ * e⁻¹ * w) := by group
      _ = _ := by rw [hwe, hwe', inv_inv]
  rw [this]
  exact (hQ (w⁻¹ * h * w))

end CFSG.LeanEval.Ore
