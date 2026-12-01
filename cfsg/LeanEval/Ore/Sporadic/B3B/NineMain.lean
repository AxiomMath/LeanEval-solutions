module

public import LeanEval.Ore.Sporadic.B3B.NineRed
public import LeanEval.Ore.Sporadic.B3B.NineSyl

/-!
# 9-layer: the reduction of `nine_layer` to three finite statements (`NineData`)
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

/-- the three finite facts (Sylow-3 representatives, Sylow-2 of the centralizers, normal forms) -/
structure NineData (W : Set Mod) where
  s : Fin 4 → S
  Q : Fin 4 → Set S
  syl3 : ∀ a : S, a ≠ 1 → a * a * a = 1 → ∃ i, ∃ c : S, c * a * c⁻¹ = s i
  syl2 : ∀ (i : Fin 4) (B : S), B ≠ 1 → B * s i = s i * B → Nat.Coprime (orderOf B) 3 →
    ∃ c : S, c * s i = s i * c ∧ c * B * c⁻¹ ∈ Q i
  nf : ∀ (i : Fin 4), ∀ B ∈ Q i, B ≠ 1 → B * s i = s i * B → ∀ u : V, act B u = u →
    u + act (s i) u + act (s i) (act (s i) u) = 0 →
    ∃ x : V, act B x = x ∧
      GoodP W ⟨u + x - act (s i) x, s i⟩ ⟨u + x - act (s i) x, s i * B⟩

/-- hypotheses on the pair `(T, Y)` -/
@[expose] def Hyp (k : ℕ) (T Y : Mod) : Prop := T ^ 3 = 1 ∧ T * Y = Y * T ∧ Y ^ k = 1 ∧ Y ≠ 1

theorem Hyp.conj {k : ℕ} {T Y : Mod} (h : Hyp k T Y) (m : Mod) :
    Hyp k (m * T * m⁻¹) (m * Y * m⁻¹) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [conj_pow, h1]; group
  · calc m * T * m⁻¹ * (m * Y * m⁻¹) = m * (T * Y) * m⁻¹ := by group
      _ = m * (Y * T) * m⁻¹ := by rw [h2]
      _ = m * Y * m⁻¹ * (m * T * m⁻¹) := by group
  · rw [conj_pow, h3]; group
  · intro h
    apply h4
    have : m⁻¹ * (m * Y * m⁻¹) * m = m⁻¹ * 1 * m := by rw [h]
    simpa [mul_assoc] using this

theorem good_conj {W : Set Mod} {k : ℕ} {T Y : Mod} (h : Hyp k T Y) (m : Mod)
    (hg : GoodP W (m * T * m⁻¹) (m * T * m⁻¹ * (m * Y * m⁻¹))) : GoodP W T (T * Y) := by
  refine GoodP.of_conj m h.1 ?_
  have : m * T * m⁻¹ * (m * Y * m⁻¹) = m * (T * Y) * m⁻¹ := by group
  rwa [this] at hg

section Core

variable {W : Set Mod} (D : NineData W) {k : ℕ} (hk3 : k.Coprime 3)

include D hk3

theorem core4 (i : Fin 4) (u : V) (B : S) (hB : B ∈ D.Q i)
    (h : Hyp k ⟨u, D.s i⟩ ⟨0, B⟩) : GoodP W ⟨u, D.s i⟩ (⟨u, D.s i⟩ * ⟨0, B⟩) := by
  obtain ⟨hT3, hcomm, hYk, hY1⟩ := h
  have hB1 : B ≠ 1 := by
    intro h1; apply hY1; rw [h1]; rfl
  have h1 := congrArg Mod.A hcomm
  have h2 := congrArg Mod.u hcomm
  simp only [Mod.mul_def, act_zero, add_zero, zero_add] at h1 h2
  obtain ⟨hq, -⟩ := cube_cond hT3
  obtain ⟨x, hx, hg⟩ := D.nf i B hB hB1 h1.symm u h2.symm hq
  refine good_conj ⟨hT3, hcomm, hYk, hY1⟩ (Mod.tr x) ?_
  rw [Mod.conj_tr, Mod.conj_tr, hx]
  have : (⟨u + x - act (D.s i) x, D.s i⟩ : Mod) * ⟨0 + x - x, B⟩ =
      ⟨u + x - act (D.s i) x, D.s i * B⟩ := by
    simp [Mod.mul_def, act_zero]
  rw [this]
  exact hg

theorem core3 (i : Fin 4) (T Y : Mod) (hT : T.A = D.s i) (hB : Y.A ∈ D.Q i) (h : Hyp k T Y) :
    GoodP W T (T * Y) := by
  obtain ⟨x0, hx0⟩ := exists_untwist k hk3 Y h.2.2.1
  have h' := h.conj (Mod.tr x0)
  obtain ⟨u, A⟩ := T
  simp only at hT; subst hT
  rw [hx0, Mod.conj_tr] at h'
  refine good_conj h (Mod.tr x0) ?_
  rw [hx0, Mod.conj_tr]
  exact core4 D hk3 i _ Y.A hB h'

theorem Mod.pow_A (Y : Mod) (n : ℕ) : (Y ^ n).A = Y.A ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, Mod.mul_def, ih]

theorem core2 (i : Fin 4) (T Y : Mod) (hT : T.A = D.s i) (h : Hyp k T Y) : GoodP W T (T * Y) := by
  obtain ⟨x0, hx0⟩ := exists_untwist k hk3 Y h.2.2.1
  have hB1 : Y.A ≠ 1 := by
    intro h1
    apply h.2.2.2
    have : Mod.tr x0 * Y * (Mod.tr x0)⁻¹ = 1 := by
      rw [hx0, h1]; rfl
    have h5 : (Mod.tr x0)⁻¹ * (Mod.tr x0 * Y * (Mod.tr x0)⁻¹) * Mod.tr x0 = (Mod.tr x0)⁻¹ * 1 * Mod.tr x0 := by
      rw [this]
    simpa [mul_assoc] using h5
  have hcomm : D.s i * Y.A = Y.A * D.s i := by
    have := congrArg Mod.A h.2.1
    simp only [Mod.mul_def] at this
    rwa [hT] at this
  have hord : Nat.Coprime (orderOf Y.A) 3 := by
    refine Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one ?_) hk3
    have := congrArg Mod.A h.2.2.1
    rwa [Mod.pow_A] at this
  obtain ⟨c, hc1, hc2⟩ := D.syl2 i Y.A hB1 hcomm.symm hord
  have h' := h.conj (Mod.emb c)
  refine good_conj h (Mod.emb c) (core3 D hk3 i _ _ ?_ ?_ h')
  · obtain ⟨u, A⟩ := T
    simp only at hT; subst hT
    rw [Mod.conj_emb]
    show c * D.s i * c⁻¹ = D.s i
    rw [hc1]; group
  · obtain ⟨w, B⟩ := Y
    rw [Mod.conj_emb]
    exact hc2

theorem core1 (T Y : Mod) (h : Hyp k T Y) : GoodP W T (T * Y) := by
  by_cases hA : T.A = 1
  · right; left
    obtain ⟨u, A⟩ := T
    simp only at hA; subst hA
    exact kappa_one u
  · obtain ⟨u, A⟩ := T
    obtain ⟨hq, hA3⟩ := cube_cond h.1
    obtain ⟨i, c, hc⟩ := D.syl3 A hA hA3
    have h' := h.conj (Mod.emb c)
    refine good_conj h (Mod.emb c) (core2 D hk3 i _ _ ?_ h')
    rw [Mod.conj_emb]
    exact hc

end Core

/-- the abstract `nine_layer`: `T = X ^ e` is the `3`-part of `X` -/
theorem nine_layer_abs {W : Set Mod} (D : NineData W) (X : Mod) (k e : ℕ) (hk : orderOf X = 3 * k)
    (hk3 : k.Coprime 3) (hk1 : 1 < k) (he3 : e % 3 = 1) (hek : k ∣ e) : GoodP W (X ^ e) X := by
  obtain ⟨f, hf3, hfk⟩ := Nat.chineseRemainder hk3.symm 0 1
  have hf3' : f % 3 = 0 := hf3
  have hX1 : X ^ (3 * k) = 1 := by rw [← hk]; exact pow_orderOf_eq_one X
  have hef : e + f ≡ 1 [MOD 3 * k] := by
    refine (Nat.modEq_and_modEq_iff_modEq_mul hk3.symm).mp ⟨?_, ?_⟩
    · show (e + f) % 3 = 1 % 3
      omega
    · show (e + f) % k = 1 % k
      have : e % k = 0 := Nat.mod_eq_zero_of_dvd hek
      have h2 : f % k = 1 % k := hfk
      rw [Nat.add_mod, this, h2]
      simp
  have hXeq : X ^ e * X ^ f = X := by
    rw [← pow_add, ← pow_mod_orderOf, hk]
    have : (e + f) % (3 * k) = 1 := by
      have := hef
      unfold Nat.ModEq at this
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    rw [this, pow_one]
  obtain ⟨c, hc⟩ := hek
  obtain ⟨d, hd⟩ : 3 ∣ f := Nat.dvd_of_mod_eq_zero hf3'
  have hT3 : (X ^ e) ^ 3 = 1 := by
    rw [← pow_mul, hc, show k * c * 3 = 3 * k * c by ring, pow_mul, hX1, one_pow]
  have hYk : (X ^ f) ^ k = 1 := by
    rw [← pow_mul, hd, show 3 * d * k = 3 * k * d by ring, pow_mul, hX1, one_pow]
  have hcomm : X ^ e * X ^ f = X ^ f * X ^ e := (Commute.pow_pow_self X e f).eq
  have hY1 : X ^ f ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hXeq
    rw [hXeq] at hT3
    have : orderOf X ∣ 3 := orderOf_dvd_of_pow_eq_one hT3
    rw [hk] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have := core1 D hk3 (X ^ e) (X ^ f) ⟨hT3, hcomm, hYk, hY1⟩
  rwa [hXeq] at this

end CFSG.LeanEval.Ore.B3B
