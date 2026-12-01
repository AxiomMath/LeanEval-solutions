module

public import LeanEval.Ore.Sporadic.MLoc.C5B.J.T2
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.Core5

/-!
# `Γ = C(w)/⟨z⟩ ≅ C(z)/Q`

For a `JSetup S` on `G = C(z)` with `|G| ≤ 5^7 · 1209600` and `|C(w)| ≤ 6048000`, the natural map
`Γ = C_G(w)/⟨z⟩ → G/Q` is an isomorphism (`Q = Qfull D`).
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData

variable {G : Type*} [Group G] [Finite G] {D : HeisData G} {S : JSetup D}

namespace JSetup

theorem Cs_inf_Qfull_le (hCs : Nat.card S.Cs ≤ 6048000) {g : G} (hg : g ∈ S.Cs) (hq : g ∈ Qfull D) :
    g ∈ Subgroup.zpowers D.z := by
  have hK : g ∈ S.K := by
    refine ⟨hg, fun v => ?_⟩
    rw [smul_def]
    have h := Qb_comm (D := D) _ _ (show piQ D g ∈ Qb (pq D) from hq) (pt_mem_Qb (D := D) v)
    rw [h]; group
  rwa [S.K_eq hCs] at hK

/-- `Γ ≅ G/Q` -/
theorem exists_gam_equiv (hCs : Nat.card S.Cs ≤ 6048000) (hG : Nat.card G ≤ 5 ^ 7 * 1209600) :
    haveI := S.normal_Qfull hG
    ∃ f : S.Gam →* G ⧸ Qfull D, Function.Bijective f ∧
      ∀ g : S.Cs, f (QuotientGroup.mk g) = QuotientGroup.mk (g : G) := by
  haveI := S.normal_Qfull hG
  let ψ : S.Cs →* G ⧸ Qfull D := (QuotientGroup.mk' (Qfull D)).comp S.Cs.subtype
  have hψ : S.zsub ≤ ψ.ker := by
    intro g hg
    rw [MonoidHom.mem_ker]
    show (QuotientGroup.mk (g : G) : G ⧸ Qfull D) = 1
    rw [QuotientGroup.eq_one_iff]
    exact zpowers_le_Qfull (S.mem_zsub.1 hg)
  refine ⟨QuotientGroup.lift S.zsub ψ hψ, ⟨?_, ?_⟩, fun g => rfl⟩
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro γ hγ
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
    rw [MonoidHom.mem_ker] at hγ
    have h1 : (QuotientGroup.mk (g : G) : G ⧸ Qfull D) = 1 := hγ
    rw [QuotientGroup.eq_one_iff] at h1
    rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
    exact (S.mem_zsub).2 (S.Cs_inf_Qfull_le hCs g.2 h1)
  · intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hg : g ∈ Subgroup.closure ({S.a, S.b} : Set G) ⊔ Qfull D := by
      rw [S.top_eq_ab_Qfull hG]; trivial
    rw [← SetLike.mem_coe, Subgroup.mul_normal] at hg
    obtain ⟨c, hc, q, hq, rfl⟩ := hg
    refine ⟨QuotientGroup.mk ⟨c, S.closure_ab_le_Cs hc⟩, ?_⟩
    show (QuotientGroup.mk c : G ⧸ Qfull D) = QuotientGroup.mk (c * q)
    rw [QuotientGroup.eq]
    simpa using (Qfull D).inv_mem hq

/-- the class of `w` in `Γ` -/
@[expose] def wbar (S : JSetup D) : S.Gam :=
  QuotientGroup.mk ⟨S.w, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩

/-- The `Γ`-fact transferred to `G/Q`, in the form of `gamma_no_V4_avoiding_neg`. -/
theorem no_V4_avoiding_neg_G (hCs : Nat.card S.Cs ≤ 6048000)
    (hgam : ∀ (ω x y : S.Gam), ω ^ 5 = 1 → ω ≠ 1 → x * ω = ω * x → y * ω = ω * y → x * y = y * x →
      x ^ 2 = 1 → (y ^ 2 = 1 ∨ y ^ 2 = x) → x ≠ 1 → y ≠ 1 → y ≠ x →
      x = S.wbar ∨ y = S.wbar ∨ x * y = S.wbar)
    (hG : Nat.card G ≤ 5 ^ 7 * 1209600) (ω x y : G) (hω5 : ω ^ 5 ∈ Qfull D) (hω : ω ∉ Qfull D)
    (hxω : x * ω = ω * x) (hyω : y * ω = ω * y) (hxy : x * y = y * x)
    (hx2 : x ^ 2 = 1) (hy2 : y ^ 2 = 1 ∨ y ^ 2 = x) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hyx : y ≠ x) :
    x * S.w⁻¹ ∈ Qfull D ∨ y * S.w⁻¹ ∈ Qfull D ∨ x * y * S.w⁻¹ ∈ Qfull D := by
  haveI := S.normal_Qfull hG
  obtain ⟨f, hf, hfk⟩ := S.exists_gam_equiv hCs hG
  have hQ2 : ∀ g : G, g ∈ Qfull D ↔ (QuotientGroup.mk g : G ⧸ Qfull D) = 1 := fun g =>
    (QuotientGroup.eq_one_iff g).symm
  have hQ2' : ∀ g : G, g ∈ Qfull D → g ^ 4 = 1 → g = 1 := by
    intro g hg h4
    obtain ⟨k, hk⟩ := isPGroup_Qfull D ⟨g, hg⟩
    have hk' : g ^ (5 ^ k) = 1 := by simpa using congrArg Subtype.val hk
    have h1 : orderOf g ∣ Nat.gcd (5 ^ k) 4 :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hk') (orderOf_dvd_of_pow_eq_one h4)
    rw [Nat.Coprime.pow_left k (by norm_num : Nat.Coprime 5 4)] at h1
    exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 h1)
  have hxc : Commute x y := hxy
  -- elements of `Γ`
  obtain ⟨ω', hω'⟩ := hf.2 (QuotientGroup.mk ω)
  obtain ⟨x', hx'⟩ := hf.2 (QuotientGroup.mk x)
  obtain ⟨y', hy'⟩ := hf.2 (QuotientGroup.mk y)
  have hw : f S.wbar = QuotientGroup.mk S.w := hfk _
  have key : x' = S.wbar ∨ y' = S.wbar ∨ x' * y' = S.wbar := by
    refine hgam ω' x' y' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply hf.1; rw [map_pow, hω', map_one, ← QuotientGroup.mk_pow]; exact (hQ2 _).1 hω5
    · intro h; apply hω; rw [hQ2, ← hω', h, map_one]
    · apply hf.1; rw [map_mul, map_mul, hx', hω', ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hxω]
    · apply hf.1; rw [map_mul, map_mul, hy', hω', ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hyω]
    · apply hf.1; rw [map_mul, map_mul, hx', hy', ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hxy]
    · apply hf.1; rw [map_pow, hx', map_one, ← QuotientGroup.mk_pow, hx2]; rfl
    · rcases hy2 with h | h
      · left; apply hf.1; rw [map_pow, hy', map_one, ← QuotientGroup.mk_pow, h]; rfl
      · right; apply hf.1; rw [map_pow, hy', hx', ← QuotientGroup.mk_pow, h]
    · intro h; apply hx1
      have h1 := congrArg f h
      rw [hx', map_one] at h1
      exact hQ2' x ((hQ2 x).2 h1) (by rw [show 4 = 2 * 2 from rfl, pow_mul, hx2, one_pow])
    · intro h; apply hy1
      have h1 := congrArg f h
      rw [hy', map_one] at h1
      refine hQ2' y ((hQ2 y).2 h1) ?_
      rw [show 4 = 2 * 2 from rfl, pow_mul]
      rcases hy2 with h2 | h2
      · rw [h2, one_pow]
      · rw [h2, hx2]
    · intro h; apply hyx
      have h1 := congrArg f h
      rw [hy', hx'] at h1
      have h2 : y * x⁻¹ ∈ Qfull D := by
        rw [← div_eq_mul_inv]; exact QuotientGroup.eq_iff_div_mem.1 h1
      have h3 : (y * x⁻¹) ^ 4 = 1 := by
        rw [(hxc.symm.inv_right).mul_pow, inv_pow, show 4 = 2 * 2 from rfl, pow_mul x, hx2]
        rcases hy2 with h4 | h4
        · rw [pow_mul, h4]; simp
        · rw [pow_mul, h4, hx2]; simp
      have := hQ2' _ h2 h3
      rw [mul_inv_eq_one] at this
      exact this
  rcases key with h | h | h
  · left
    have := congrArg f h
    rw [hx', hw] at this
    simpa [div_eq_mul_inv] using QuotientGroup.eq_iff_div_mem.1 this
  · right; left
    have := congrArg f h
    rw [hy', hw] at this
    simpa [div_eq_mul_inv] using QuotientGroup.eq_iff_div_mem.1 this
  · right; right
    have := congrArg f h
    rw [map_mul, hx', hy', hw, ← QuotientGroup.mk_mul] at this
    simpa [div_eq_mul_inv] using QuotientGroup.eq_iff_div_mem.1 this

end JSetup

end CFSG.LeanEval.Ore.M.C5B
