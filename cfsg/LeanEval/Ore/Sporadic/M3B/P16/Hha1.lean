module

public import LeanEval.Ore.Sporadic.M3B.L3B.CentQ
public import LeanEval.Ore.Sporadic.M3B.ConjMfix
public import LeanEval.Ore.Sporadic.M3B.P16.Rat

/-!
# P16 (3a): `|C_Q(y)| = 3 · 3^{mfix ρ(y)}` for `y ∈ H0` of order dividing 5

`coord : Q → F_3^12` (additive, kernel `⟨tbw⟩`, surjective) maps `C_Q(y)` onto the row-fixed space of `ρ(y)`:
a vector fixed by `ρ(y)` lifts to a coset `q ⟨tbw⟩` that `y` maps into itself, and `y^5 = 1` forces
the shift `tbw^t` to satisfy `tbw^(5t) = 1`, i.e. `t ≡ 0 (3)`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.B.Pinned CFSG.Monster.Generated
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF Module Matrix UPure

/-- left and right fixed spaces of a square matrix over a field have the same dimension -/
theorem finrank_ker_transpose (B : Matrix (Fin 12) (Fin 12) K) :
    finrank K (LinearMap.ker (Matrix.toLin' Bᵀ)) = finrank K (LinearMap.ker (Matrix.toLin' B)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' B)
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' Bᵀ)
  have hr : finrank K (LinearMap.range (Matrix.toLin' Bᵀ)) = finrank K (LinearMap.range (Matrix.toLin' B)) := by
    have := Matrix.rank_transpose B
    simp only [Matrix.rank] at this
    exact this
  simp only [Module.finrank_fin_fun] at h1 h2
  omega

section CQ

variable (y : H0)

/-- row-fixed vectors of `A` -/
noncomputable def rowFix (A : Matrix (Fin 12) (Fin 12) K) : Submodule K (Fin 12 → K) :=
  LinearMap.ker (Matrix.toLin' (Aᵀ - 1))

theorem mem_rowFix {A : Matrix (Fin 12) (Fin 12) K} {v : Fin 12 → K} :
    v ∈ rowFix A ↔ v ᵥ* A = v := by
  unfold rowFix
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_transpose, sub_eq_zero]

theorem finrank_rowFix (A : Matrix (Fin 12) (Fin 12) K) :
    finrank K (rowFix A) = finrank K (LinearMap.ker (Matrix.toLin' (A - 1))) := by
  unfold rowFix
  have := finrank_ker_transpose (A - 1)
  rwa [Matrix.transpose_sub, Matrix.transpose_one] at this

theorem coord_cent_fixed {y : H0} {q : Gmat} (hq : q ∈ QQ) (hc : q * (y : Gmat) = y * q) :
    coord 3 tbq tbw tbM q ᵥ* CommData.actMat 3 tbq tbw tbM (y : Gmat) =
      coord 3 tbq tbw tbM q := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hD := tbCommData
  have e : (y : Gmat)⁻¹ * q * y = q := by
    calc (y : Gmat)⁻¹ * q * y = (y : Gmat)⁻¹ * (q * y) := by group
      _ = q := by rw [hc]; group
  have hb : ∀ i, (y : Gmat)⁻¹ * tbq i * y ∈ Subgroup.closure (Set.range tbq) :=
    fun i => tbL_conj _ y.2.1 _ (tbq_mem i)
  have h1 := hD.coord_conj hb hq
  rw [e] at h1
  exact h1.symm

theorem y_comm_tbw_zpow (y : H0) (n : ℤ) : (y : Gmat)⁻¹ * tbw ^ n * y = tbw ^ n := by
  have h : Commute (y : Gmat) tbw := (Subgroup.mem_centralizer_singleton_iff.mp y.2.2)
  have h2 : (y : Gmat) * tbw ^ n = tbw ^ n * y := (h.zpow_right n).eq
  calc (y : Gmat)⁻¹ * tbw ^ n * y = (y : Gmat)⁻¹ * (y * tbw ^ n) := by rw [h2]; group
    _ = tbw ^ n := by group

/-- a row-fixed vector lifts to `C_Q(y)` (orders `m` prime to 3) -/
theorem exists_lift (y : H0) {m : ℕ} (hm : ¬ 3 ∣ m) (hy : (y : Gmat) ^ m = 1)
    (v : Fin 12 → K) (hv : v ᵥ* CommData.actMat 3 tbq tbw tbM (y : Gmat) = v) :
    ∃ q ∈ (QQ ⊓ Subgroup.centralizer ({(y : Gmat)} : Set Gmat) : Subgroup Gmat),
      coord 3 tbq tbw tbM q = v := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hD := tbCommData
  set q0 : Gmat := (List.ofFn fun i => tbq i ^ (v i).val).prod * tbw ^ 0 with hq0
  have hq0Q : q0 ∈ QQ := by
    refine Subgroup.mul_mem _ (Subgroup.list_prod_mem _ ?_) (Subgroup.pow_mem _ tbw_mem _)
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact Subgroup.pow_mem _ (tbq_mem i) _
  have hc0 : coord 3 tbq tbw tbM q0 = v := hD.coord_prod v 0
  have hb : ∀ i, (y : Gmat)⁻¹ * tbq i * y ∈ Subgroup.closure (Set.range tbq) :=
    fun i => tbL_conj _ y.2.1 _ (tbq_mem i)
  have hq1Q : (y : Gmat)⁻¹ * q0 * y ∈ QQ := CommData.conj_mem hb hq0Q
  have hc1 : coord 3 tbq tbw tbM ((y : Gmat)⁻¹ * q0 * y) = v := by
    rw [hD.coord_conj hb hq0Q, hc0, hv]
  have hd : q0⁻¹ * ((y : Gmat)⁻¹ * q0 * y) ∈ Subgroup.zpowers tbw := by
    refine coord_zero_mem (Subgroup.mul_mem _ (Subgroup.inv_mem _ hq0Q) hq1Q) ?_
    rw [hD.coord_mul (Subgroup.inv_mem _ hq0Q) hq1Q, hD.coord_inv hq0Q, hc0, hc1]; simp
  obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hd
  have hq1 : (y : Gmat)⁻¹ * q0 * y = q0 * tbw ^ t := by
    have : q0 * (q0⁻¹ * ((y : Gmat)⁻¹ * q0 * y)) = q0 * tbw ^ t := by rw [ht]
    simpa using this
  have hz : ∀ k : ℕ, ((y : Gmat)⁻¹) ^ k * q0 * (y : Gmat) ^ k = q0 * tbw ^ ((k : ℤ) * t) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e1 : ((y : Gmat)⁻¹) ^ (k + 1) * q0 * (y : Gmat) ^ (k + 1) =
          (y : Gmat)⁻¹ * (((y : Gmat)⁻¹) ^ k * q0 * (y : Gmat) ^ k) * y := by
        rw [pow_succ' (y : Gmat)⁻¹ k, pow_succ (y : Gmat) k]; group
      rw [e1, ih]
      have e2 : (y : Gmat)⁻¹ * (q0 * tbw ^ ((k : ℤ) * t)) * y =
          ((y : Gmat)⁻¹ * q0 * y) * ((y : Gmat)⁻¹ * tbw ^ ((k : ℤ) * t) * y) := by group
      rw [e2, hq1, y_comm_tbw_zpow, mul_assoc, ← _root_.zpow_add]
      congr 2
      push_cast; ring
  have hm5 := hz m
  rw [hy, inv_pow, hy, inv_one, one_mul, mul_one] at hm5
  have h1 : tbw ^ ((m : ℤ) * t) = 1 := by
    have := congrArg (fun x => q0⁻¹ * x) hm5
    simpa using this.symm
  have hdvd : (3 : ℤ) ∣ (m : ℤ) * t := by
    have h3 := (orderOf_dvd_iff_zpow_eq_one).mpr h1
    rw [hD.orderOf_z] at h3
    exact_mod_cast h3
  have hm3 : IsCoprime (3 : ℤ) (m : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm
    exact_mod_cast this
  have ht3 : (3 : ℤ) ∣ t := hm3.dvd_of_dvd_mul_left hdvd
  have htw : tbw ^ t = 1 := by
    rw [← orderOf_dvd_iff_zpow_eq_one, hD.orderOf_z]; exact_mod_cast ht3
  refine ⟨q0, Subgroup.mem_inf.2 ⟨hq0Q, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩, hc0⟩
  rw [htw, mul_one] at hq1
  calc q0 * (y : Gmat) = (y : Gmat) * ((y : Gmat)⁻¹ * q0 * y) := by group
    _ = (y : Gmat) * q0 := by rw [hq1]

theorem coe_rhoH0_eq_actMat (y : H0) :
    (rhoH0 y : Matrix (Fin 12) (Fin 12) K) = CommData.actMat 3 tbq tbw tbM (y : Gmat) := by
  rw [rhoH0_apply y y.2.1, coe_rhoL]

/-- **`|C_Q(y)| = 3 · 3^{mfix ρ(y)}`** for `y ∈ H0` of order prime to 3 -/
theorem card_CQ (y : H0) {m : ℕ} (hm : ¬ 3 ∣ m) (hy : (y : Gmat) ^ m = 1) :
    Nat.card ↥(QQ ⊓ Subgroup.centralizer ({(y : Gmat)} : Set Gmat)) = 3 * 3 ^ mfix (rhoH0 y) := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hD := tbCommData
  set A := CommData.actMat 3 tbq tbw tbM (y : Gmat) with hA
  set C : Subgroup Gmat := QQ ⊓ Subgroup.centralizer ({(y : Gmat)} : Set Gmat) with hC
  let φ : ↥C →* Multiplicative (Fin 12 → K) :=
    { toFun := fun q => Multiplicative.ofAdd (coord 3 tbq tbw tbM q.1)
      map_one' := by
        show Multiplicative.ofAdd (coord 3 tbq tbw tbM 1) = 1
        rw [hD.coord_one]; rfl
      map_mul' := fun a b => by
        show Multiplicative.ofAdd (coord 3 tbq tbw tbM (a.1 * b.1)) = _
        rw [hD.coord_mul (Subgroup.mem_inf.1 a.2).1 (Subgroup.mem_inf.1 b.2).1]; rfl }
  have hφ : ∀ q : ↥C, φ q = Multiplicative.ofAdd (coord 3 tbq tbw tbM q.1) := fun q => rfl
  have htbwC : ∀ k : ℤ, tbw ^ k ∈ C := by
    intro k
    refine Subgroup.mem_inf.2 ⟨Subgroup.zpow_mem _ tbw_mem k, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
    have h : Commute (y : Gmat) tbw := Subgroup.mem_centralizer_singleton_iff.mp y.2.2
    exact (h.zpow_right k).eq.symm
  -- kernel
  have hker : Nat.card φ.ker = 3 := by
    have hmap : φ.ker.map C.subtype = Subgroup.zpowers tbw := by
      ext g
      constructor
      · rintro ⟨q, hq, rfl⟩
        have h0 : coord 3 tbq tbw tbM q.1 = 0 := by
          have := (MonoidHom.mem_ker).1 hq
          rw [hφ] at this
          exact (Multiplicative.ofAdd.injective (this.trans ofAdd_zero.symm))
        exact coord_zero_mem (Subgroup.mem_inf.1 q.2).1 h0
      · intro hg
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
        refine ⟨⟨_, htbwC k⟩, (MonoidHom.mem_ker).2 ?_, rfl⟩
        rw [hφ]
        show Multiplicative.ofAdd (coord 3 tbq tbw tbM (tbw ^ k)) = 1
        rw [hD.coord_of_mem_zpowers (Subgroup.zpow_mem_zpowers tbw k)]; rfl
    rw [← Subgroup.card_map_of_injective C.subtype_injective, hmap, Nat.card_zpowers, hD.orderOf_z]
  -- range
  have hrange : Nat.card φ.range = Nat.card (rowFix A) := by
    have hfwd : ∀ r : φ.range, Multiplicative.toAdd r.1 ∈ rowFix A := by
      intro r
      obtain ⟨q, hq⟩ := r.2
      have hqQ : q.1 ∈ QQ := (Subgroup.mem_inf.1 q.2).1
      have hqc : q.1 * (y : Gmat) = y * q.1 :=
        (Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_inf.1 q.2).2)
      rw [mem_rowFix, ← hq, hφ]
      exact coord_cent_fixed hqQ hqc
    have hbwd : ∀ v : rowFix A, Multiplicative.ofAdd v.1 ∈ φ.range := by
      intro v
      obtain ⟨q, hqC, hq⟩ := exists_lift y hm hy v.1 (mem_rowFix.1 v.2)
      exact ⟨⟨q, hqC⟩, by rw [hφ]; show Multiplicative.ofAdd (coord 3 tbq tbw tbM q) = _; rw [hq]⟩
    refine Nat.card_congr
      { toFun := fun r => ⟨Multiplicative.toAdd r.1, hfwd r⟩
        invFun := fun v => ⟨Multiplicative.ofAdd v.1, hbwd v⟩
        left_inv := fun r => by simp
        right_inv := fun v => by simp }
  have hV : Nat.card (rowFix A) = 3 ^ mfix (rhoH0 y) := by
    rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_zmod, finrank_rowFix, mfix_eq_finrank_ker,
      coe_rhoH0_eq_actMat]
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hrange, hV, hker, mul_comm]

end CQ

/-- `|C_Q(aH0)| = 3^5` -/
theorem card_CQ_aH0 (hB : Bridge) :
    Nat.card ↥(QQ ⊓ Subgroup.centralizer ({aH0} : Set Gmat)) = 3 ^ 5 := by
  have h := card_CQ (AH0 hB) (m := 5) (by norm_num) (aH0_pow_five hB)
  have e : (AH0 hB : Gmat) = aH0 := rfl
  rw [e] at h
  rw [h]
  have h4 : mfix (rhoH0 (AH0 hB)) = 4 := mfix_aH0 hB
  rw [h4]; norm_num

end CFSG.LeanEval.Ore.M3B
