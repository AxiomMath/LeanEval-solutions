module

public import LeanEval.Ore.Sporadic.BD.P5B.No25Input

/-!
# X25: element orders of `Γ = C(w)/⟨z⟩ ≅ 2.J₂`

The only element orders of `2.J₂` prime to `6` are `1, 5, 7` (no `25`, no `35`).
Proof sketch: `|Γ| = 2^8 · 3^3 · 5^2 · 7`; a `5`-element lies in a Sylow `5`-subgroup, conjugate to
`T5` (`JSetup.exists_T5`, `T5.Lat5`), elementary abelian (`Lat5 i ^ 5 = 1` by `decide`), so no order `25`;
an element of order `7` has centraliser of order `14` in `Γ` (computation / `J₂` has `|C(7A)| = 7`), so no `35`;
other primes `≥ 11` do not divide `|Γ|`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster.Generated

/-- an endomorphism of `𝔽₅⁶` with `g ^ 7 = 1` commuting with a nonzero nilpotent (`n ^ 5 = 0`) is `1` -/
theorem end_eq_one_of_seven (g n : Module.End (ZMod 5) (Fin 6 → ZMod 5)) (hg : g ^ 7 = 1)
    (hn : n ^ 5 = 0) (hn0 : n ≠ 0) (hc : g * n = n * g) : g = 1 := by
  have hfin : Module.finrank (ZMod 5) (Fin 6 → ZMod 5) = 6 := by simp
  have hit : ∀ (k : ℕ) (v : Fin 6 → ZMod 5), (g ^ k : Module.End (ZMod 5) (Fin 6 → ZMod 5)) v = g^[k] v :=
    fun k v => by rw [Module.End.pow_apply]
  have hg7 : ∀ v, g^[7] v = v := fun v => by rw [← hit, hg]; rfl
  -- `ker n` is nonzero, proper, `g`-stable
  have hker : ∃ w, w ≠ 0 ∧ n w = 0 := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective n := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv; by_contra hv0; exact hcon v hv0 hv
    have hi5 : Function.Injective ⇑(n ^ 5 : Module.End (ZMod 5) (Fin 6 → ZMod 5)) := by
      have := hinj.iterate 5
      simpa [Module.End.coe_pow] using this
    rw [hn] at hi5
    have h1 : (0 : Module.End (ZMod 5) (Fin 6 → ZMod 5)) (Pi.single 0 1) =
        (0 : Module.End (ZMod 5) (Fin 6 → ZMod 5)) 0 := by simp
    have h2 := hi5 h1
    have := congrFun h2 0
    simp at this
  obtain ⟨w0, hw0, hnw0⟩ := hker
  have hstab : ∀ w ∈ LinearMap.ker n, g w ∈ LinearMap.ker n := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    have := congrArg (fun f => f w) hc
    simp only [Module.End.mul_apply] at this
    rw [← this, hw, map_zero]
  have hlt : Module.finrank (ZMod 5) (LinearMap.ker n) < 6 := by
    refine lt_of_lt_of_eq (Submodule.finrank_lt ?_) hfin
    intro h
    apply hn0
    refine LinearMap.ext fun v => ?_
    have : v ∈ LinearMap.ker n := by rw [h]; trivial
    simpa using this
  have hfix := fix_of_iterate_seven g hg7 _ hstab hlt
  have hfixw : g w0 = w0 := hfix w0 (by simpa using hnw0)
  -- the norm
  set Nn : Module.End (ZMod 5) (Fin 6 → ZMod 5) := ∑ i ∈ Finset.range 7, g ^ i with hNn
  have hNg : g * Nn = Nn * g := by
    exact (Commute.sum_right _ _ _ (fun i _ => (Commute.self_pow g i))).eq
  have hNfix : ∀ v, g v = v → Nn v = (7 : ZMod 5) • v := by
    intro v hv
    have hp : ∀ i : ℕ, (g ^ i) v = v := by
      intro i; induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, Module.End.mul_apply, hv, ih]
    simp only [hNn, LinearMap.sum_apply, hp, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul (ZMod 5)]; norm_num
  have h7ne : (7 : ZMod 5) ≠ 0 := by decide
  have hN0 : Nn ≠ 0 := by
    intro h
    have := hNfix w0 hfixw
    rw [h] at this
    have := (smul_eq_zero.1 this.symm).resolve_left h7ne
    exact hw0 this
  have hstab2 : ∀ w ∈ LinearMap.ker Nn, g w ∈ LinearMap.ker Nn := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    have := congrArg (fun f => f w) hNg
    simp only [Module.End.mul_apply] at this
    rw [← this, hw, map_zero]
  have hlt2 : Module.finrank (ZMod 5) (LinearMap.ker Nn) < 6 := by
    refine lt_of_lt_of_eq (Submodule.finrank_lt ?_) hfin
    intro h
    apply hN0
    refine LinearMap.ext fun v => ?_
    have : v ∈ LinearMap.ker Nn := by rw [h]; trivial
    simpa using this
  have hfix2 := fix_of_iterate_seven g hg7 _ hstab2 hlt2
  have hinjN : Function.Injective Nn := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 := hfix2 v (by simpa using hv)
    have := hNfix v h1
    rw [hv] at this
    exact (smul_eq_zero.1 this.symm).resolve_left h7ne
  have hsurj : Function.Surjective Nn := Finite.surjective_of_injective hinjN
  have hgN : (g - 1) * Nn = 0 := by
    rw [hNn, mul_geom_sum, hg, sub_self]
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := hsurj v
  have := congrArg (fun f => f u) hgN
  simp only [Module.End.mul_apply, LinearMap.zero_apply] at this
  simpa [sub_eq_zero] using this

/-- matrix version -/
theorem mat_eq_one_of_seven (X Y : Matrix (Fin 6) (Fin 6) (ZMod 5)) (hX : X ^ 7 = 1)
    (hY : (Y - 1) ^ 5 = 0) (hY1 : Y - 1 ≠ 0) (hc : X * Y = Y * X) : X = 1 := by
  have e := (Matrix.toLinAlgEquiv' (R := ZMod 5) (n := Fin 6))
  refine e.injective ?_
  rw [map_one]
  refine end_eq_one_of_seven (e X) (e (Y - 1)) ?_ ?_ ?_ ?_
  · rw [← map_pow, hX, map_one]
  · rw [← map_pow, hY, map_zero]
  · intro h; exact hY1 (e.injective (by rw [h, map_zero]))
  · rw [← map_mul, ← map_mul, mul_sub, sub_mul, mul_one, one_mul, hc]

end CFSG.LeanEval.Ore.M.C5B.Gmat

namespace CFSG.LeanEval.Ore.M.C5B.JSetup

open HeisData Pointwise

theorem mpow_Lat5_five : ∀ i, i < 25 → mpow (T5.Lat5 i) 5 = idM := by decide +kernel

variable {G : Type*} [Group G] [Finite G] {D : HeisData G} {S : JSetup D}

/-- a `5`-element of `Γ` has order dividing `5` (Sylow `5`-subgroup = the table `T5`, `Lat5 i ^ 5 = 1`) -/
theorem gam_pow_five_of_orderOf (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000) {γ : S.Gam} {n : ℕ}
    (h : orderOf γ = 5 ^ n) : γ ^ 5 = 1 := by
  obtain ⟨T, hTc, hTup, -⟩ := S.exists_T5 hT hCs
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let P : Sylow 5 S.Gam := Sylow.ofCard T (by rw [hTc, S.card_Gam hCs, fact5]; norm_num)
  have hP : (P : Subgroup S.Gam) = T := rfl
  have hpg : IsPGroup 5 (Subgroup.zpowers γ) :=
    IsPGroup.of_card (n := n) (by rw [Nat.card_zpowers, h])
  obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq S.Gam Q P
  have hmem : c * γ * c⁻¹ ∈ T := by
    have h1 := Subgroup.smul_mem_pointwise_smul γ (MulAut.conj c) (Q : Subgroup S.Gam)
      (hQ (Subgroup.mem_zpowers γ))
    have h2 : (MulAut.conj c) • (Q : Subgroup S.Gam) = T := by
      rw [← hP, ← hc, Sylow.smul_def]; rfl
    rw [h2] at h1
    simpa [MulAut.smul_def] using h1
  obtain ⟨i, hi, hR⟩ := hTup _ hmem
  have h5 := S.Reach_pow hR 5
  rw [mpow_Lat5_five i hi] at h5
  have := S.Reach_unique_el hCs h5 Reach_one
  rw [conj_pow] at this
  exact (conj_eq_one_iff).1 this

/-- an element of order dividing `7` commuting with a nontrivial element of order dividing `5` is trivial -/
theorem gam_seven_five_comm (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000) {x y : S.Gam}
    (hx : x ^ 7 = 1) (hy : y ^ 5 = 1) (hy1 : y ≠ 1) (hxy : x * y = y * x) : x = 1 := by
  obtain ⟨MX, wX, hX⟩ := S.Reach_exists hT hCs x
  obtain ⟨MY, wY, hY⟩ := S.Reach_exists hT hCs y
  have hc := S.toMat_comm hCs wX wY hX hY hxy
  have hX7 : toMat MX ^ 7 = 1 := by
    have := Reach_pow hX 7
    rw [hx] at this
    have := S.Reach_unique_mat hCs this Reach_one (WFM_mpow _ _) WFM_idM
    rw [← toMat_mpow, this, toMat_idM]
  have hY5 : toMat MY ^ 5 = 1 := by
    have := Reach_pow hY 5
    rw [hy] at this
    have := S.Reach_unique_mat hCs this Reach_one (WFM_mpow _ _) WFM_idM
    rw [← toMat_mpow, this, toMat_idM]
  have hN5 : (toMat MY - 1) ^ 5 = 0 := by
    have := sub_pow_char_of_commute (R := Matrix (Fin 6) (Fin 6) (ZMod 5)) (p := 5) (x := toMat MY)
      (y := 1) (Commute.one_right _)
    rw [this, hY5, one_pow, sub_self]
  have hN0 : toMat MY - 1 ≠ 0 := by
    intro h
    have h4 := S.rank_ge_four hT hCs hy hy1 wY hY
    rw [h] at h4
    simp at h4
  have h1 := Gmat.mat_eq_one_of_seven _ _ hX7 hN5 hN0 hc
  have h2 : MX = idM := No25.toMat_inj wX WFM_idM (h1.trans toMat_idM.symm)
  rw [h2] at hX
  exact S.Reach_unique_el hCs hX Reach_one

end CFSG.LeanEval.Ore.M.C5B.JSetup

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster.Generated

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 2000000 in
theorem gam_order_cop6 (γ : JS.Gam) (h : Nat.Coprime (orderOf γ) 6) :
    orderOf γ = 1 ∨ orderOf γ = 5 ∨ orderOf γ = 7 := by
  haveI : Finite Gmat := finite_Gmat'
  have hCs := JS_hCs (le_of_eq card_inf_gz_gw)
  have hT := JS_T2
  have hcard := JS.card_Gam hCs
  have hdvd : orderOf γ ∣ 1209600 := by rw [← hcard]; exact orderOf_dvd_natCard γ
  have h216 : Nat.Coprime (orderOf γ) 216 := by
    have := h.pow_right 3
    simpa using this
  have h32 : Nat.Coprime (orderOf γ) 32 := by
    have := (h.coprime_dvd_right (by norm_num : 2 ∣ 6)).pow_right 5
    simpa using this
  have h1 : orderOf γ ∣ 5600 := h216.dvd_of_dvd_mul_left (by simpa using hdvd)
  have h175 : orderOf γ ∣ 175 := h32.dvd_of_dvd_mul_left (by simpa using h1)
  have hmem : orderOf γ ∈ Nat.divisors 175 := Nat.mem_divisors.2 ⟨h175, by norm_num⟩
  have hdiv : Nat.divisors 175 = {1, 5, 7, 25, 35, 175} := by decide +kernel
  rw [hdiv] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h1 | h5 | h7 | h25 | h35 | h175'
  · exact Or.inl h1
  · exact Or.inr (Or.inl h5)
  · exact Or.inr (Or.inr h7)
  · exfalso
    have := JSetup.gam_pow_five_of_orderOf hT hCs (n := 2) (by rw [h25]; norm_num)
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one this)
    omega
  · exfalso
    have hg : γ ^ 35 = 1 := by rw [← h35]; exact pow_orderOf_eq_one γ
    have hx : (γ ^ 5) ^ 7 = 1 := by rw [← pow_mul, show 5 * 7 = 35 from rfl]; exact hg
    have hy : (γ ^ 7) ^ 5 = 1 := by rw [← pow_mul, show 7 * 5 = 35 from rfl]; exact hg
    have hy1 : γ ^ 7 ≠ 1 := by
      intro e; have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one e); omega
    have := JSetup.gam_seven_five_comm hT hCs hx hy hy1 (Commute.pow_pow_self _ _ _).eq
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one this)
    omega
  · exfalso
    have hg : γ ^ 175 = 1 := by rw [← h175']; exact pow_orderOf_eq_one γ
    have hx : (γ ^ 25) ^ 7 = 1 := by rw [← pow_mul, show 25 * 7 = 175 from rfl]; exact hg
    have hy : (γ ^ 35) ^ 5 = 1 := by rw [← pow_mul, show 35 * 5 = 175 from rfl]; exact hg
    have hy1 : γ ^ 35 ≠ 1 := by
      intro e; have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one e); omega
    have := JSetup.gam_seven_five_comm hT hCs hx hy hy1 (Commute.pow_pow_self _ _ _).eq
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one this)
    omega

end CFSG.LeanEval.Ore.M.C5B.Gmat
