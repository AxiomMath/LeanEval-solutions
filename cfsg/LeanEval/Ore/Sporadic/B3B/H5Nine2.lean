module

public import LeanEval.Ore.Sporadic.B3B.H5Nine

/-!
# H5a: the exponent-9 claim for the `3`-part (model order `≥ 9`) of a mixed element
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

variable {G : Type*} [Group G] [Finite G]

namespace Setup

variable {D : ConjData G} (hD : Setup D)

include hD

theorem big_h3 (SF : SFacts) (S9 : S9Data D) {g : G} (hg : g ∈ D.Act) {a k : ℕ} (ha : 2 ≤ a)
    (hk : ¬ 3 ∣ k) (hk1 : 1 < k) (hm : orderOf (D.psi g) = 3 ^ a * k) : (g ^ (k * k)) ^ 9 = 1 := by
  set X := D.psi g with hX
  have hh3A : g ^ (k * k) ∈ D.Act := D.Act.pow_mem hg _
  set h3 := g ^ (k * k) with hh3
  have hpT : D.psi h3 = X ^ (k * k) := D.psi_pow hg _
  set T := D.psi h3 with hTdef
  have hTord : T ^ (3 ^ a) = 1 := by
    rw [hpT, ← pow_mul, show k * k * 3 ^ a = (3 ^ a * k) * k by ring, pow_mul, ← hm, pow_orderOf_eq_one, one_pow]
  have hA9 : T.A ^ 9 = 1 := by
    refine SF.s3 T.A ⟨a, ?_⟩
    have := congrArg Mod.A hTord
    rwa [Mod_pow_A] at this
  by_cases hA3 : T.A ^ 3 = 1
  · -- `A³ = 1`: `ψ(h3³) ∈ V`
    refine hD.pow9_of_tr hh3A (T.u + act T.A T.u + act (T.A * T.A) T.u) ?_
    rw [D.psi_pow hh3A, ← hTdef]
    have := Mod.pow_three' T
    rw [this]
    have h1 : T.A * T.A * T.A = 1 := by simpa [pow_succ] using hA3
    rw [h1]
  · have hk3 : Nat.Coprime 3 k := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hk
    have hcopa : Nat.Coprime (3 ^ a) k := Nat.Coprime.pow_left a hk3
    obtain ⟨f, hf0, hf1⟩ := Nat.chineseRemainder hcopa 0 1
    have h3f : 3 ^ a ∣ f := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hf0)
    have hf1' : f % k = 1 := by
      have : f % k = 1 % k := hf1
      rwa [Nat.mod_eq_of_lt hk1] at this
    set X2 := X ^ f with hX2
    have hcomm : T * X2 = X2 * T := by
      rw [hpT]; exact (Commute.pow_pow_self X _ _).eq
    have hX2k : X2 ^ k = 1 := by
      rw [hX2, ← pow_mul]
      apply orderOf_dvd_iff_pow_eq_one.1
      rw [hm]; obtain ⟨c, hc⟩ := h3f; exact ⟨c, by rw [hc]; ring⟩
    have hX2ne : X2 ≠ 1 := by
      intro h
      have h1 : orderOf X ∣ f := orderOf_dvd_of_pow_eq_one h
      rw [hm] at h1
      have h2 : k ∣ f := dvd_trans (Dvd.intro_left _ rfl) h1
      have := Nat.mod_eq_zero_of_dvd h2
      omega
    have hkz : (k : ZMod 3) ≠ 0 := by
      intro h; rw [ZMod.natCast_eq_zero_iff] at h; exact hk h
    have hB1 : X2.A ≠ 1 := by
      intro hB1
      have hX2eq : X2 = ⟨X2.u, 1⟩ := by apply Mod.ext' <;> simp [hB1]
      rw [hX2eq, pow_tr_one] at hX2k
      apply hX2ne
      rw [hX2eq]
      have hu0 : X2.u = 0 := by
        funext i
        have := congrFun (congrArg Mod.u hX2k) i
        simp only [Pi.smul_apply, smul_eq_mul, Mod.one_def, Pi.zero_apply] at this
        exact (mul_eq_zero.1 this).resolve_left hkz
      rw [hu0]; rfl
    have hBpow : X2.A ^ k = 1 := by
      have := congrArg Mod.A hX2k; rwa [Mod_pow_A] at this
    have hBcop : Nat.Coprime (orderOf X2.A) 3 :=
      Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hBpow) hk3.symm
    have hcommA : X2.A * T.A = T.A * X2.A := by
      have := congrArg Mod.A hcomm
      simp only [Mod.mul_def] at this
      exact this.symm
    have hBneg : X2.A = negOne := SF.s2 T.A X2.A hA9 hA3 hcommA hBcop hB1
    have hu : T.u + act T.A X2.u = X2.u + act X2.A T.u := by
      have := congrArg Mod.u hcomm
      simp only [Mod.mul_def] at this
      exact this
    rw [hBneg, act_negOne] at hu
    have hzero : T.u + X2.u - act T.A X2.u = 0 := by
      funext i
      have e := congrFun hu i
      simp only [Pi.add_apply, Pi.neg_apply] at e
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
      linear_combination (-1 : ZMod 3) * e + (T.u i) * three_eq
    obtain ⟨d, hd⟩ := SF.s1 T.A hA9 hA3
    obtain ⟨f1, hf1A, hpf1⟩ := hD.psi_surj (Mod.emb d * Mod.tr X2.u)
    have hFT : Mod.emb d * Mod.tr X2.u * T * (Mod.emb d * Mod.tr X2.u)⁻¹ = ⟨0, d * T.A * d⁻¹⟩ := by
      have e1 : Mod.emb d * Mod.tr X2.u * T * (Mod.emb d * Mod.tr X2.u)⁻¹ =
          Mod.emb d * (Mod.tr X2.u * T * (Mod.tr X2.u)⁻¹) * (Mod.emb d)⁻¹ := by simp only [mul_inv_rev, mul_assoc]
      rw [e1, show T = ⟨T.u, T.A⟩ from rfl, Mod.conj_tr, hzero, Mod.conj_emb, act_zero]
    have hp3' : D.psi (f1 * h3 * f1⁻¹) = ⟨0, d * T.A * d⁻¹⟩ := by
      rw [D.psi_conj hh3A hf1A, hpf1]; exact hFT
    have hh3'A : f1 * h3 * f1⁻¹ ∈ D.Act :=
      D.Act.mul_mem (D.Act.mul_mem hf1A hh3A) (D.Act.inv_mem hf1A)
    have h9' : (f1 * h3 * f1⁻¹) ^ 9 = 1 := by
      rcases hd with h | h
      · exact hD.pow9_of_acts S9.acts S9.pow9 hh3'A (by rw [hp3', h])
      · have hinv : D.psi (f1 * h3 * f1⁻¹)⁻¹ = ⟨0, A9⟩ := by
          rw [D.psi_inv hh3'A, hp3', h]
          apply Mod.ext' <;> simp [Mod.inv_def, act_zero]
        have := hD.pow9_of_acts S9.acts S9.pow9 (D.Act.inv_mem hh3'A) hinv
        rw [inv_pow, inv_eq_one] at this
        exact this
    have e2 : (f1 * h3 * f1⁻¹) ^ 9 = f1 * h3 ^ 9 * f1⁻¹ := conj_pow
    rw [e2, mul_inv_eq_one] at h9'
    have : h3 ^ 9 = f1⁻¹ * f1 := by
      calc h3 ^ 9 = f1⁻¹ * (f1 * h3 ^ 9) := by group
        _ = f1⁻¹ * f1 := by rw [h9']
    simpa using this

end Setup

end CFSG.LeanEval.Ore.B3B
