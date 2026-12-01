module

public import LeanEval.Ore.Sporadic.B3B.Cs5c
public import LeanEval.Ore.Sporadic.B3B.Vconj
public import LeanEval.Ore.Sporadic.B3B.P2
public import LeanEval.Ore.Sporadic.B3B.P2cls
public import Mathlib.GroupTheory.Sylow

/-!
# B3B model: the 3'-layer (`threePrime_layer`)

Every non-trivial `X ∈ Mod` of order prime to 3 is covered by a conjugate of `j0` or conjugate to `h12t`, `h24n` or `h60c`.
`X` is `V`-conjugate to `(0, A)`; if `A` has 2-power order it is conjugate into the Sylow-2 table `P2` (classified by a
kernel check), and if `5 ∣ |A|` a power of `A` is conjugate into `⟨f⟩` so that `A` is conjugate into `C_S(f)`
(`L40`, classified).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

public section

namespace CFSG.LeanEval.Ore.B3B.H3a

open scoped Matrix Pointwise

/-- the target set of representatives -/
@[expose] def Tset : Set Mod := {⟨0, h12t⟩, ⟨0, h24n⟩, ⟨0, h60c⟩}

@[expose] def LGoal (Y : Mod) : Prop := Covered Y ∨ ∃ m : Mod, m * Y * m⁻¹ ∈ Tset

@[expose] def Mod.ofS : S →* Mod where
  toFun A := ⟨0, A⟩
  map_one' := rfl
  map_mul' A B := by rw [Mod.mul_def, act_zero, add_zero]

theorem Mod.ofS_inj : Function.Injective Mod.ofS := fun a b h => congrArg Mod.A h

theorem Covered_of_conj {Y : Mod} (c : Mod) (h : Covered (c * Y * c⁻¹)) : Covered Y := by
  obtain ⟨m, hm⟩ := h
  refine ⟨c⁻¹ * m, ?_⟩
  have h2 := hm.map (MulAut.conj c⁻¹)
  simp only [MulAut.conj_apply] at h2
  convert h2 using 1 <;> group

theorem LGoal_of_conj {Y : Mod} (c : Mod) (h : LGoal (c * Y * c⁻¹)) : LGoal Y := by
  rcases h with h | ⟨m, hm⟩
  · exact Or.inl (Covered_of_conj c h)
  · refine Or.inr ⟨m * c, ?_⟩
    have : (m * c) * Y * (m * c)⁻¹ = m * (c * Y * c⁻¹) * m⁻¹ := by group
    rw [this]; exact hm

theorem sylow_conj {p : ℕ} [Fact p.Prime] (P : Subgroup S) (hP : IsPGroup p P) (hidx : ¬ p ∣ P.index) (B : S)
    (hB : ∃ n : ℕ, orderOf B = p ^ n) : ∃ g : S, g * B * g⁻¹ ∈ P := by
  haveI : Finite S := inferInstance
  let P' : Sylow p S := hP.toSylow hidx
  have hz : IsPGroup p (Subgroup.zpowers B) := by
    obtain ⟨n, hn⟩ := hB
    exact IsPGroup.of_card (n := n) (by rw [Nat.card_zpowers, hn])
  obtain ⟨Q, hQ⟩ := hz.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq S Q P'
  refine ⟨g, ?_⟩
  have hAQ : B ∈ (Q : Subgroup S) := hQ (Subgroup.mem_zpowers B)
  have h2 := congrArg (fun R : Sylow _ S => (R : Subgroup S)) hg
  change Subgroup.map (MulAut.conj g).toMonoidHom (Q : Subgroup S) = (P' : Subgroup S) at h2
  have h3 : (MulAut.conj g).toMonoidHom B ∈ Subgroup.map (MulAut.conj g).toMonoidHom (Q : Subgroup S) :=
    Subgroup.mem_map_of_mem _ hAQ
  rw [h2] at h3
  exact h3

theorem repS_mem {r : ℕ} (hr : r < 3) : (⟨0, repS r⟩ : Mod) ∈ Tset := by
  interval_cases r <;> simp [repS, Tset]

theorem P2_goal {p : S} (hp : p ∈ P2) : LGoal ⟨0, p⟩ := by
  obtain ⟨k, hk, e⟩ := Pset_of_mem hp
  have h := ncls_of_check (p := p) e (nclsCheck_all hk)
  by_cases hj : pjt k < 54
  · exact Or.inl (h.1 hj)
  · obtain ⟨r, hr, m, hm⟩ := h.2 hj
    exact Or.inr ⟨m, by rw [hm]; exact repS_mem hr⟩

/-- the order-5 element `f` as an element of `S` -/
@[expose] def fS : S := ⟨fG, fG_mem⟩

theorem fS_mat : (((fS : S) : G8) : Mat8) = fM := fM_eq.symm

theorem fM_pow : fM ^ 5 = 1 := by decide +kernel
theorem fM_ne : fM ≠ 1 := by decide +kernel

theorem fS_order : orderOf fS = 5 := by
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  apply orderOf_eq_prime
  · apply S_ext
    show (((fS ^ 5 : S) : G8) : Mat8) = ((((1 : S)) : G8) : Mat8)
    rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, fS_mat, fM_pow]; rfl
  · intro h
    apply fM_ne
    rw [← fS_mat, h]; rfl

theorem five_conj (hS : Nat.card S = 3317760) (B : S) (hB : orderOf B = 5) :
    ∃ g : S, g * B * g⁻¹ ∈ Subgroup.zpowers fS := by
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  haveI : Finite S := inferInstance
  have hcard : Nat.card (Subgroup.zpowers fS) = 5 := by rw [Nat.card_zpowers, fS_order]
  have hidx : ¬ 5 ∣ (Subgroup.zpowers fS).index := by
    have h := (Subgroup.zpowers fS).card_mul_index
    rw [hS, hcard] at h
    intro hd
    obtain ⟨c, hc⟩ := hd
    omega
  exact sylow_conj (Subgroup.zpowers fS) (IsPGroup.of_card (n := 1) (by rw [hcard]; norm_num)) hidx B ⟨1, by simp [hB]⟩

/-- an element commuting with an order-5 element conjugated into `⟨f⟩` is conjugate into `C_S(f)` -/
theorem five_cent (hS : Nat.card S = 3317760) (A : S) (h5 : 5 ∣ orderOf A) :
    ∃ g : S, Commute (g * A * g⁻¹) fS := by
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  haveI : Finite S := inferInstance
  have hpos : orderOf A ≠ 0 := (orderOf_pos A).ne'
  set B := A ^ (orderOf A / 5) with hBdef
  have hB : orderOf B = 5 := orderOf_pow_orderOf_div hpos h5
  obtain ⟨g, hg⟩ := five_conj hS B hB
  refine ⟨g, ?_⟩
  set b := g * B * g⁻¹ with hb
  have hbo : orderOf b = 5 := by
    rw [hb]
    have := orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective B
    simpa [MulAut.conj_apply, hB] using this
  have hle : Subgroup.zpowers b ≤ Subgroup.zpowers fS := by
    rw [Subgroup.zpowers_le]; exact hg
  have heq : Subgroup.zpowers b = Subgroup.zpowers fS := by
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [Nat.card_zpowers, Nat.card_zpowers, hbo, fS_order]
  have hf : fS ∈ Subgroup.zpowers b := by rw [heq]; exact Subgroup.mem_zpowers fS
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hf
  have hcomm : Commute (g * A * g⁻¹) b := by
    have : b = (g * A * g⁻¹) ^ (orderOf A / 5) := by
      rw [hb, hBdef]; exact conj_pow.symm
    rw [this]
    exact Commute.pow_right (Commute.refl _) _
  rw [← hj]
  exact hcomm.zpow_right j

theorem layer_S (hS : Nat.card S = 3317760) (A : S) (hA3 : Nat.Coprime (orderOf A) 3) (hA1 : A ≠ 1) :
    LGoal (Mod.ofS A) := by
  haveI : Finite S := inferInstance
  have hdvd : orderOf A ∣ 2 ^ 13 * 5 := by
    have h := orderOf_dvd_natCard A
    rw [hS] at h
    have h' : orderOf A ∣ (2 ^ 13 * 5) * 3 ^ 4 := by
      have : (2 ^ 13 * 5) * 3 ^ 4 = 3317760 := by norm_num
      rw [this]; exact h
    exact (Nat.Coprime.pow_right 4 hA3).dvd_of_dvd_mul_right h'
  by_cases h5 : 5 ∣ orderOf A
  · obtain ⟨g, hg⟩ := five_cent hS A h5
    have hc : (((g * A * g⁻¹ : S) : G8) : Mat8) * fM = fM * (((g * A * g⁻¹ : S) : G8) : Mat8) := by
      have := congrArg (fun x : S => ((x : G8) : Mat8)) hg.eq
      simpa only [Subgroup.coe_mul, Units.val_mul, fS_mat] using this
    have hmem := cent_f_mem ((g * A * g⁻¹ : S) : G8) (g * A * g⁻¹ : S).2 hc
    refine LGoal_of_conj (Mod.ofS g) ?_
    have e : Mod.ofS g * Mod.ofS A * (Mod.ofS g)⁻¹ = ⟨0, g * A * g⁻¹⟩ := by
      rw [← map_inv, ← map_mul, ← map_mul]; rfl
    rw [e]
    rcases L40_cls hmem with h | ⟨m, hm⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, by rw [hm]; simp [Tset]⟩
  · have h5' : Nat.Coprime (orderOf A) 5 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 h5).symm
    have h2 : orderOf A ∣ 2 ^ 13 := h5'.dvd_of_dvd_mul_right hdvd
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h2
    obtain ⟨g, hg⟩ := two_conj hS ⟨i, hi⟩
    refine LGoal_of_conj (Mod.ofS g) ?_
    have e : Mod.ofS g * Mod.ofS A * (Mod.ofS g)⁻¹ = ⟨0, g * A * g⁻¹⟩ := by
      rw [← map_inv, ← map_mul, ← map_mul]; rfl
    rw [e]
    exact P2_goal hg

theorem threePrime_layer (hS : Nat.card S = 3317760) (X : Mod) (hX : Nat.Coprime (orderOf X) 3)
    (h1 : X ≠ 1) :
    Covered X ∨ ∃ m : Mod, m * X * m⁻¹ ∈ ({⟨0, h12t⟩, ⟨0, h24n⟩, ⟨0, h60c⟩} : Set Mod) := by
  haveI : Finite Mod := inferInstance
  obtain ⟨m, hm⟩ := V_conj X hX
  have hord : orderOf (Mod.ofS X.A) = orderOf X := by
    have := orderOf_injective (MulAut.conj m).toMonoidHom (MulAut.conj m).injective X
    have e : (Mod.ofS X.A) = m * X * m⁻¹ := by rw [hm]; rfl
    rw [e]
    simpa [MulAut.conj_apply] using this
  have hA3 : Nat.Coprime (orderOf X.A) 3 := by
    rw [← orderOf_injective Mod.ofS Mod.ofS_inj X.A, hord]; exact hX
  have hA1 : X.A ≠ 1 := by
    intro h
    apply h1
    have : orderOf X = 1 := by rw [← hord, h, map_one, orderOf_one]
    exact orderOf_eq_one_iff.1 this
  have := LGoal_of_conj m (Y := X) (by
    have e : m * X * m⁻¹ = Mod.ofS X.A := by rw [hm]; rfl
    rw [e]; exact layer_S hS X.A hA3 hA1)
  exact this

end CFSG.LeanEval.Ore.B3B.H3a
