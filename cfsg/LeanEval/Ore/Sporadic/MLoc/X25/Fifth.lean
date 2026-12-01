module

public import LeanEval.Ore.Sporadic.MLoc.X25.Section

/-!
# X25, Step F: the fifth-power formula

For `Ω` commuting with `w`, acting on `Q/Z` by `A`, with `Ω ^ 5 = 1` and `Σ_{k<5} v A^k = 0` (e.g. `(A-1)^4 = 0`),
`(Ω * sec v) ^ 5 = z ^ qA ω A v`, where `qA ω A v = ½ Σ_{0≤i<j≤4} ω(v A^i, v A^j) (mod 5)`.

Derivation: `(sΩ)^5 = s(v) s(vA) s(vA²) s(vA³) s(vA⁴) Ω^5` (as `Ω s Ω⁻¹ = s(vA)`), then `sec_mul` and `Σ vA^k = 0`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B

namespace X25

variable {G : Type*} [Group G]

/-- `v ↦ v A^n` -/
@[expose] def mvp (A : List (List ℕ)) : ℕ → List ℕ → List ℕ
  | 0, v => v
  | n + 1, v => mv A (mvp A n v)

/-- `½ Σ_{0≤i<j≤4} ω(v Aⁱ, v Aʲ)` mod 5 (`½ = 3`) -/
@[expose] def qA (ω : Fin 6 → Fin 6 → ℕ) (A : List (List ℕ)) (v : List ℕ) : ℕ :=
  (3 * ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
    if i < j then form ω (mvp A i v) (mvp A j v) else 0) % 5

/-- `Σ_{k<5} v A^k ≡ 0 (mod 5)` -/
@[expose] def SumPowZero (A : List (List ℕ)) (v : List ℕ) : Prop :=
  ∀ k : ℕ, k < 6 → (∑ n ∈ Finset.range 5, (mvp A n v).getD k 0) % 5 = 0

variable {D : HeisData G} {w : G}

theorem length_vadd_six {a b : List ℕ} (ha : a.length = 6) (hb : b.length = 6) :
    (vadd a b).length = 6 := by
  simp [vadd, ha, hb]

theorem getD_vadd {a b : List ℕ} (ha : a.length = 6) (hb : b.length = 6) {i : ℕ} (hi : i < 6) :
    (vadd a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  have h1 : i < a.length := by omega
  have h2 : i < b.length := by omega
  simp [vadd, List.getD_eq_getElem?_getD, List.getElem?_zipWith, h1, h2]

theorem form_vadd_left (ω : Fin 6 → Fin 6 → ℕ) {a b : List ℕ} (ha : a.length = 6)
    (hb : b.length = 6) (c : List ℕ) :
    form ω (vadd a b) c = form ω a c + form ω b c := by
  unfold form
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [getD_vadd ha hb i.2]
  ring

theorem sec_step (h : SymHyp D w) {a b : List ℕ} (ha : a.length = 6) (hb : b.length = 6) (c : ℕ) :
    sec D w a * D.z ^ c * sec D w b = sec D w (vadd a b) * D.z ^ (c + (3 * form D.ω a b) % 5) := by
  have hc : sec D w b * D.z ^ c = D.z ^ c * sec D w b := (Commute.pow_right (D.hzc (sec D w b) : Commute _ _) c).eq
  rw [mul_assoc, ← hc, ← mul_assoc, sec_mul h a b ha.ge hb.ge, mul_assoc, ← pow_add, add_comm]

theorem sec_zero_of_mod (h : SymHyp D w) {S : List ℕ} (hS : S.length = 6)
    (hz : ∀ k, k < 6 → S.getD k 0 % 5 = 0) : sec D w S = 1 := by
  have hv : ∀ k : Fin 6, vec (S.map (· % 5)) k = 0 := by
    intro k
    have := hz k k.2
    have hk : (k : ℕ) < S.length := by omega
    simp [vec, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk] at this ⊢
    exact this
  have hP : Pp D.q (vec (S.map (· % 5))) = 1 := by
    have : vec (S.map (· % 5)) = fun _ => 0 := funext hv
    rw [this]; simp [Pp]
  have := sec_unique h (v := S.map (· % 5)) (x := 1) ⟨0, by rw [hP]; simp⟩
    (by simp [IsSym])
  rw [← sec_mod h S, ← this]

theorem prod5 (h : SymHyp D w) {u0 u1 u2 u3 u4 : List ℕ} (l0 : u0.length = 6) (l1 : u1.length = 6)
    (l2 : u2.length = 6) (l3 : u3.length = 6) (l4 : u4.length = 6)
    (hs : ∀ k, k < 6 → (u0.getD k 0 + u1.getD k 0 + u2.getD k 0 + u3.getD k 0 + u4.getD k 0) % 5 = 0) :
    sec D w u0 * sec D w u1 * sec D w u2 * sec D w u3 * sec D w u4 =
      D.z ^ ((3 * (form D.ω u0 u1 + form D.ω u0 u2 + form D.ω u0 u3 + form D.ω u0 u4 +
        form D.ω u1 u2 + form D.ω u1 u3 + form D.ω u1 u4 + form D.ω u2 u3 + form D.ω u2 u4 +
        form D.ω u3 u4)) % 5) := by
  have l01 := length_vadd_six l0 l1
  have l012 := length_vadd_six l01 l2
  have l0123 := length_vadd_six l012 l3
  have l01234 := length_vadd_six l0123 l4
  have e1 := sec_step h l0 l1 0
  rw [pow_zero, mul_one, zero_add] at e1
  have e2 := sec_step h l01 l2 ((3 * form D.ω u0 u1) % 5)
  have e3 := sec_step h l012 l3
    (((3 * form D.ω u0 u1) % 5) + (3 * form D.ω (vadd u0 u1) u2) % 5)
  have e4 := sec_step h l0123 l4
    ((((3 * form D.ω u0 u1) % 5) + (3 * form D.ω (vadd u0 u1) u2) % 5) +
      (3 * form D.ω (vadd (vadd u0 u1) u2) u3) % 5)
  have hS : sec D w (vadd (vadd (vadd (vadd u0 u1) u2) u3) u4) = 1 := by
    refine sec_zero_of_mod h l01234 fun k hk => ?_
    rw [getD_vadd l0123 l4 hk, getD_vadd l012 l3 hk, getD_vadd l01 l2 hk, getD_vadd l0 l1 hk]
    exact hs k hk
  rw [e1, e2, e3, e4, hS, one_mul]
  have fa := form_vadd_left D.ω l0 l1 u2
  have fb := form_vadd_left D.ω l0 l1 u3
  have fc := form_vadd_left D.ω l01 l2 u3
  have fd := form_vadd_left D.ω l0 l1 u4
  have fe := form_vadd_left D.ω l01 l2 u4
  have ff := form_vadd_left D.ω l012 l3 u4
  have key : ∀ a b : ℕ, a % 5 = b % 5 → D.z ^ a = D.z ^ b := by
    intro a b hab
    rw [← Nat.mod_add_div a 5, ← Nat.mod_add_div b 5, pow_add, pow_add, pow_mul, pow_mul, D.hz5,
      hab]
    simp
  apply key
  rw [fa, fc, fb, ff, fe, fd]
  omega

/-- **fifth-power formula** -/
theorem fifth_power (h : SymHyp D w) {Ω : G} {A : List (List ℕ)} (hΩ : Ω * w = w * Ω)
    (hA : Act D Ω A) (h5 : Ω ^ 5 = 1) (v : List ℕ) (hv : Norm v) (hs : SumPowZero A v) :
    (Ω * sec D w v) ^ 5 = D.z ^ qA D.ω A v := by
  have len : ∀ k, (mvp A k v).length = 6 := by
    intro k
    cases k with
    | zero => exact hv.1
    | succ k => exact (norm_mv A _).1
  have e : ∀ k, Ω * sec D w (mvp A k v) = sec D w (mvp A (k + 1) v) * Ω := by
    intro k
    have := conj_sec h hΩ hA (mvp A k v)
    have e2 : mvp A (k + 1) v = mv A (mvp A k v) := rfl
    rw [e2, ← this]; group
  have ep : ∀ m k, Ω ^ m * sec D w (mvp A k v) = sec D w (mvp A (k + m) v) * Ω ^ m := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      rw [pow_succ, mul_assoc, e k, ← mul_assoc, ih (k + 1), mul_assoc,
        show k + 1 + m = k + (m + 1) by omega]
  have step : ∀ (P : G) (n : ℕ), (Ω * sec D w v) ^ n = P * Ω ^ n →
      (Ω * sec D w v) ^ (n + 1) = (P * sec D w (mvp A (n + 1) v)) * Ω ^ (n + 1) := by
    intro P n hn
    have this : Ω ^ (n + 1) * sec D w v = sec D w (mvp A (n + 1) v) * Ω ^ (n + 1) := by
      have := ep (n + 1) 0
      rw [zero_add] at this
      exact this
    rw [pow_succ, hn]
    calc P * Ω ^ n * (Ω * sec D w v) = P * (Ω ^ (n + 1) * sec D w v) := by
          rw [pow_succ]; simp only [mul_assoc]
      _ = _ := by rw [this]; simp only [mul_assoc]
  have x1 : (Ω * sec D w v) ^ 1 = sec D w (mvp A 1 v) * Ω ^ 1 := by rw [pow_one, pow_one]; exact e 0
  have x2 := step _ 1 x1
  have x3 := step _ 2 x2
  have x4 := step _ 3 x3
  have x5 := step _ 4 x4
  have key : ∀ a0 a1 a2 a3 a4 a5 : G, a1 = Ω * a0 * Ω⁻¹ → a2 = Ω * a1 * Ω⁻¹ →
      a3 = Ω * a2 * Ω⁻¹ → a4 = Ω * a3 * Ω⁻¹ → a5 = Ω * a4 * Ω⁻¹ →
      a1 * a2 * a3 * a4 * a5 = Ω * (a0 * a1 * a2 * a3 * a4) * Ω⁻¹ := by
    intro a0 a1 a2 a3 a4 a5 h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5; group
  have hm : ∀ k, sec D w (mvp A (k + 1) v) = Ω * sec D w (mvp A k v) * Ω⁻¹ := by
    intro k; rw [e k]; group
  have hp := prod5 h (u0 := mvp A 0 v) (u1 := mvp A 1 v) (u2 := mvp A 2 v) (u3 := mvp A 3 v)
    (u4 := mvp A 4 v) (len 0) (len 1) (len 2) (len 3) (len 4) (by
      intro k hk
      have := hs k hk
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
      exact this)
  have hk := key (sec D w (mvp A 0 v)) (sec D w (mvp A 1 v)) (sec D w (mvp A 2 v))
    (sec D w (mvp A 3 v)) (sec D w (mvp A 4 v)) (sec D w (mvp A 5 v)) (hm 0) (hm 1) (hm 2)
    (hm 3) (hm 4)
  have x5' : (Ω * sec D w v) ^ 5 = sec D w (mvp A 1 v) * sec D w (mvp A 2 v) *
      sec D w (mvp A 3 v) * sec D w (mvp A 4 v) * sec D w (mvp A 5 v) := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, x5]
    simp [h5]
  have hz : ∀ k : ℕ, Ω * D.z ^ k * Ω⁻¹ = D.z ^ k := by
    intro k
    rw [(Commute.pow_right (D.hzc Ω : Commute _ _) k).eq]; group
  have hq : D.z ^ ((3 * (form D.ω (mvp A 0 v) (mvp A 1 v) + form D.ω (mvp A 0 v) (mvp A 2 v) +
        form D.ω (mvp A 0 v) (mvp A 3 v) + form D.ω (mvp A 0 v) (mvp A 4 v) +
        form D.ω (mvp A 1 v) (mvp A 2 v) + form D.ω (mvp A 1 v) (mvp A 3 v) +
        form D.ω (mvp A 1 v) (mvp A 4 v) + form D.ω (mvp A 2 v) (mvp A 3 v) +
        form D.ω (mvp A 2 v) (mvp A 4 v) + form D.ω (mvp A 3 v) (mvp A 4 v))) % 5) =
      D.z ^ qA D.ω A v := by
    have key2 : ∀ a b : ℕ, a % 5 = b % 5 → D.z ^ a = D.z ^ b := by
      intro a b hab
      rw [← Nat.mod_add_div a 5, ← Nat.mod_add_div b 5, pow_add, pow_add, pow_mul, pow_mul,
        D.hz5, hab]
      simp
    apply key2
    simp only [qA, Finset.sum_range_succ, Finset.sum_range_zero]
    simp
    omega
  rw [x5', hk, hp, hz, hq]

end X25

end CFSG.LeanEval.Ore.M.C5B
