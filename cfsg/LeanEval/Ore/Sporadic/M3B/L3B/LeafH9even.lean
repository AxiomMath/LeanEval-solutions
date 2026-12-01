module

public import LeanEval.Ore.Sporadic.M3B.L3B.LeafDefs
public import LeanEval.Ore.Sporadic.M3B.Rho
public import LeanEval.Ore.Sporadic.M3B.BridgeHolds
public import LeanEval.Ore.Sporadic.M3B.KerQ.Inst2
public import LeanEval.Ore.Sporadic.M3B.Leaf.Hlift
public import LeanEval.Ore.Sporadic.M3B.Leaf.HP13
public import LeanEval.Ore.Sporadic.M3B.L3B.X9Inst

/-!
# M-3B leaf `leaf_H9even`

`H9even` (`L3B/X9Inst.lean`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open

open CFSG.LeanEval.Ore.M3B CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open scoped Matrix

/-- Jordan type of `ρ(g)`: with `A = ρ(g)` (`A³ = 1`), `rank (A - 1)² = 4`, i.e. all four Jordan
blocks of `A` on `𝔽₃¹²` have size `3` (`ρ(g)` is in the class `3A` of `2.Suz`, Jordan type `3⁴`;
the other two classes of order-3 elements have types `3² 2² 1²` and `2⁶`). -/
def FreeJordan (g : H0) : Prop :=
  Matrix.rank ((((rhoH0 g : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) ^ 2) = 4

/-! ### Linear algebra: free Jordan type gives `ker N² = im N` -/

section LinAlg

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- If `N³ = 0` and `dim V = 3 · rank N²` then `ker N² ≤ im N`. -/
theorem ker_sq_le_range_of_cube (N : V →ₗ[K] V) (h3 : N ^ 3 = 0)
    (hn : finrank K V = 3 * finrank K (range (N ^ 2))) : ker (N ^ 2) ≤ range N := by
  have e1 : N ^ 3 = N ^ 2 * N := pow_succ N 2
  have e2 : N ^ 3 = N * N ^ 2 := pow_succ' N 2
  have hle1 : range N ≤ ker (N ^ 2) := by
    rintro _ ⟨x, rfl⟩
    rw [mem_ker]
    have := LinearMap.congr_fun h3 x
    rw [e1] at this
    simpa using this
  have hr2 : range (N ^ 2) ≤ ker N := by
    rintro _ ⟨x, rfl⟩
    rw [mem_ker]
    have := LinearMap.congr_fun h3 x
    rw [e2] at this
    simpa using this
  have hsq : N ^ 2 = N ∘ₗ N := by rw [pow_two]; rfl
  have hr2le : range (N ^ 2) ≤ range N := by
    rw [hsq]; exact LinearMap.range_comp_le_range N N
  set f : range N →ₗ[K] V := N.domRestrict (range N) with hf
  have hrf : range f = range (N ^ 2) := by
    rw [hf, LinearMap.range_domRestrict, hsq, LinearMap.range_comp]
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  have hkf : finrank K (range (N ^ 2)) ≤ finrank K (ker f) := by
    have : ker f = (ker N).comap (range N).subtype := by
      rw [hf, LinearMap.ker_domRestrict]
    rw [this]
    calc finrank K (range (N ^ 2))
        = finrank K ((range (N ^ 2)).comap (range N).subtype) :=
          (Submodule.comapSubtypeEquivOfLe hr2le).finrank_eq.symm
      _ ≤ _ := Submodule.finrank_mono (Submodule.comap_mono hr2)
  have hr1 : 2 * finrank K (range (N ^ 2)) ≤ finrank K (range N) := by
    rw [hrf] at hnull; omega
  have hk2 := LinearMap.finrank_range_add_finrank_ker (N ^ 2)
  have : finrank K (ker (N ^ 2)) ≤ finrank K (range N) := by omega
  exact (Submodule.eq_of_le_of_finrank_le hle1 this).ge

end LinAlg

/-- Matrix form: `A³ = 1` over `𝔽₃` with `rank (A-1)² = r` and `12 = 3 r` gives that every row vector
killed by `(A-1)²` is of the form `v (A-1)`. -/
theorem exists_vecMul_of_free (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) (hA : A ^ 3 = 1)
    (hr : Matrix.rank ((A - 1) ^ 2) = 4) (u : Fin 12 → ZMod 3) (hu : u ᵥ* (A - 1) ^ 2 = 0) :
    ∃ v : Fin 12 → ZMod 3, v ᵥ* (A - 1) = u := by
  have h3n : ∀ X : Matrix (Fin 12) (Fin 12) (ZMod 3), (3 : ℕ) • X = 0 := fun X => by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 3), show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_smul]
  have hc : (A - 1) ^ 3 = 0 := by
    have : (A - 1) ^ 3 = A ^ 3 - 1 - (3 : ℕ) • A ^ 2 + (3 : ℕ) • A := by noncomm_ring
    rw [this, hA, h3n, h3n]; simp
  set N : Matrix (Fin 12) (Fin 12) (ZMod 3) := (A - 1)ᵀ with hN
  have hpow : ∀ k : ℕ, Matrix.toLin' (N ^ k) = (Matrix.toLin' N) ^ k := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one]; rfl
    | succ k ih => rw [pow_succ, pow_succ, Matrix.toLin'_mul, ih]; rfl
  have hNk : ∀ k : ℕ, N ^ k = ((A - 1) ^ k)ᵀ := fun k => by rw [hN, Matrix.transpose_pow]
  have hL3 : (Matrix.toLin' N) ^ 3 = 0 := by
    rw [← hpow, hNk, hc]; simp
  have hrank : Module.finrank (ZMod 3) (LinearMap.range ((Matrix.toLin' N) ^ 2)) = 4 := by
    rw [← hpow, Matrix.toLin'_apply', hNk]
    have := Matrix.rank_transpose ((A - 1) ^ 2)
    rw [← hr, ← this]; rfl
  have hdim : Module.finrank (ZMod 3) (Fin 12 → ZMod 3) =
      3 * Module.finrank (ZMod 3) (LinearMap.range ((Matrix.toLin' N) ^ 2)) := by
    rw [hrank]; simp
  have hle := ker_sq_le_range_of_cube (Matrix.toLin' N) hL3 hdim
  have hmem : u ∈ LinearMap.ker ((Matrix.toLin' N) ^ 2) := by
    rw [LinearMap.mem_ker, ← hpow, Matrix.toLin'_apply', Matrix.mulVecLin_apply, hNk,
      Matrix.mulVec_transpose]
    exact hu
  obtain ⟨v, hv⟩ := hle hmem
  refine ⟨v, ?_⟩
  rw [← hv, Matrix.toLin'_apply', Matrix.mulVecLin_apply, hN, Matrix.mulVec_transpose]

/-- `ker ρ = Q` (P11), available once `hlift`, `hP13` are proved (`KerQ.ker_rhoH0`). -/
theorem h9_hker : rhoH0.ker = QQ.subgroupOf H0 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  exact KerQ.ker_rhoH0 bridge_holds card_rhoH0_range leaf_hlift leaf_hP13

/-! ### The group-theoretic core -/

section Core

open CFSG.Monster.B.Pinned

/-- Elements of `H0 = C(tbw)` commute with every element of `⟨tbw⟩`. -/
theorem h9_comm_zp {g : Gmat} (hg : g ∈ H0) {t : Gmat} (ht : t ∈ Subgroup.zpowers tbw) :
    g * t = t * g := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 ht
  have h : Commute g tbw := ((Subgroup.mem_centralizer_iff.1 hg.2) tbw rfl).symm
  exact (h.zpow_right k).eq

/-- An element of `Q` with vanishing coordinate lies in `⟨tbw⟩`. -/
theorem h9_coord_zero {q : Gmat} (hq : q ∈ QQ) (h : CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM q = 0) :
    q ∈ Subgroup.zpowers tbw := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hk := tbCommData.ker_coordHom
  have : (⟨q, hq⟩ : Subgroup.closure (Set.range tbq)) ∈ tbCommData.coordHom.ker := by
    rw [MonoidHom.mem_ker, CommData.coordHom_apply]
    show Multiplicative.ofAdd (CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM q) = 1
    rw [h]; rfl
  rw [hk] at this
  exact Subgroup.mem_subgroupOf.1 this

/-- Coordinates of `Q`-elements transform under conjugation by `b ∈ tbL` by the action matrix:
`coord(b⁻¹ q b) = coord q · A_b`. -/
theorem h9_coord_conj {b q : Gmat} (hb : b ∈ tbL) (hq : q ∈ QQ) :
    CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM (b⁻¹ * q * b) =
      CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM q ᵥ* CommData.actMat 3 tbq tbw tbM b :=
  tbCommData.coord_conj (fun i => tbL_conj b hb _ (tbq_mem i)) hq

/-- Elements of `⟨tbw⟩` have cube one. -/
theorem h9_cube_one {t : Gmat} (ht : t ∈ Subgroup.zpowers tbw) : t ^ 3 = 1 := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 ht
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, M3B.tbw_pow_three, one_zpow]

/-- the core: an involution commuting with `g`, given `z` -/
theorem h9_core (hker : rhoH0.ker = QQ.subgroupOf H0) (z g : Gmat) (hzH : z ∈ H0) (hgH : g ∈ H0)
    (hz2 : z * z = 1) (hzρ : rhoH0 ⟨z, hzH⟩ = -1) (hFJ : FreeJordan ⟨g, hgH⟩)
    (hg3 : g ^ 3 ∈ Subgroup.zpowers tbw) : ∃ x : Gmat, orderOf x = 2 ∧ x * g = g * x := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hD := tbCommData
  have hzL : z ∈ tbL := hzH.1
  have hgL : g ∈ tbL := hgH.1
  have hzp_le : Subgroup.zpowers tbw ≤ QQ := Subgroup.zpowers_le.2 tbw_mem
  -- the cocycle `c`
  obtain ⟨c, hc⟩ : ∃ c : Gmat, c = z⁻¹ * (g⁻¹ * z * g) := ⟨_, rfl⟩
  have hcQ : c ∈ QQ := by
    have h1 : rhoH0 ((⟨z, hzH⟩ : H0)⁻¹ * ((⟨g, hgH⟩ : H0)⁻¹ * ⟨z, hzH⟩ * ⟨g, hgH⟩)) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hzρ]
      have h : (-1 : GL (Fin 12) (ZMod 3))⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
      rw [h]; simp [mul_neg, neg_mul]
    have h2 : ((⟨z, hzH⟩ : H0)⁻¹ * ((⟨g, hgH⟩ : H0)⁻¹ * ⟨z, hzH⟩ * ⟨g, hgH⟩)) ∈
        QQ.subgroupOf H0 := by
      rw [← hker]; exact MonoidHom.mem_ker.2 h1
    rw [hc]; exact Subgroup.mem_subgroupOf.1 h2
  have e1 : g⁻¹ * z * g = z * c := by rw [hc]; group
  obtain ⟨c1, hc1⟩ : ∃ c1 : Gmat, c1 = g⁻¹ * c * g := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2 : Gmat, c2 = g⁻¹ * c1 * g := ⟨_, rfl⟩
  have hc1Q : c1 ∈ QQ := by rw [hc1]; exact tbL_conj g hgL c hcQ
  have hc2Q : c2 ∈ QQ := by rw [hc2]; exact tbL_conj g hgL c1 hc1Q
  have e2 : g⁻¹ * (g⁻¹ * z * g) * g = z * c * c1 := by
    calc g⁻¹ * (g⁻¹ * z * g) * g = g⁻¹ * (z * c) * g := by rw [e1]
      _ = (g⁻¹ * z * g) * (g⁻¹ * c * g) := by group
      _ = z * c * c1 := by rw [e1, ← hc1]
  have e3 : g⁻¹ * (g⁻¹ * (g⁻¹ * z * g) * g) * g = z * (c * c1 * c2) := by
    calc _ = g⁻¹ * (z * c * c1) * g := by rw [e2]
      _ = (g⁻¹ * z * g) * (g⁻¹ * c * g) * (g⁻¹ * c1 * g) := by group
      _ = z * (c * c1 * c2) := by rw [e1, ← hc1, ← hc2]; group
  have e4 : g⁻¹ * (g⁻¹ * (g⁻¹ * z * g) * g) * g = z := by
    have hT : g ^ 3 = g * g * g := by rw [pow_succ, pow_succ, pow_one]
    have hcm : z * (g * g * g) = (g * g * g) * z := by rw [← hT]; exact h9_comm_zp hzH hg3
    calc g⁻¹ * (g⁻¹ * (g⁻¹ * z * g) * g) * g = (g * g * g)⁻¹ * (z * (g * g * g)) := by group
      _ = z := by rw [hcm, inv_mul_cancel_left]
  have hprod : c * c1 * c2 = 1 :=
    mul_left_cancel (a := z) ((e3.symm.trans e4).trans (mul_one z).symm)
  -- linear algebra
  set A := CommData.actMat 3 tbq tbw tbM g with hAdef
  have hAq : ∀ q ∈ QQ, CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM (g⁻¹ * q * g) =
      CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM q ᵥ* A := fun q hq => h9_coord_conj hgL hq
  have hcc1 : CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM c1 =
      CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM c ᵥ* A := by rw [hc1]; exact hAq c hcQ
  have hcc2 : CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM c2 =
      CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM c1 ᵥ* A := by rw [hc2]; exact hAq c1 hc1Q
  obtain ⟨u, hu0⟩ : ∃ u, u = CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM c := ⟨_, rfl⟩
  have hs : u + u ᵥ* A + (u ᵥ* A) ᵥ* A = 0 := by
    have h := congrArg (CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM) hprod
    rw [hD.coord_mul (QQ.mul_mem hcQ hc1Q) hc2Q, hD.coord_mul hcQ hc1Q, hD.coord_one,
      hcc2, hcc1, ← hu0] at h
    exact h
  have hu : u ᵥ* (A - 1) ^ 2 = 0 := by
    have h3n : ∀ X : Matrix (Fin 12) (Fin 12) (ZMod 3), (3 : ℕ) • X = 0 := fun X => by
      rw [← Nat.cast_smul_eq_nsmul (ZMod 3), show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_smul]
    have : (A - 1) ^ 2 = 1 + A + A ^ 2 - (3 : ℕ) • A := by noncomm_ring
    rw [this, h3n, sub_zero, Matrix.vecMul_add, Matrix.vecMul_add, Matrix.vecMul_one, pow_two,
      ← Matrix.vecMul_vecMul]
    exact hs
  have hA3 : A ^ 3 = 1 := by
    rw [hAdef, ← actMat_pow' hgL 3]
    exact hD.actMat_of_mem (hzp_le hg3)
  have hr : Matrix.rank ((A - 1) ^ 2) = 4 := by
    have hA : (((rhoH0 ⟨g, hgH⟩ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))) =
        A := coe_rhoL ⟨g, hgL⟩
    have := hFJ
    unfold FreeJordan at this
    rwa [hA] at this
  obtain ⟨v, hv⟩ := exists_vecMul_of_free A hA3 hr u hu
  have hu' : u = v ᵥ* A - v := by
    rw [← hv, Matrix.vecMul_sub, Matrix.vecMul_one]
  obtain ⟨q0, hq0Q, hq0c⟩ : ∃ q0 : Gmat, q0 ∈ QQ ∧
      CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM q0 = -v := by
    obtain ⟨q0', hq0'⟩ := hD.coordHom_surjective (Multiplicative.ofAdd (-v))
    exact ⟨q0', q0'.2, Multiplicative.ofAdd.injective (by rw [← CommData.coordHom_apply]; exact hq0')⟩
  have hqgQ : g⁻¹ * q0 * g ∈ QQ := tbL_conj g hgL q0 hq0Q
  have hqgc : CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM (g⁻¹ * q0 * g) = (-v) ᵥ* A := by
    rw [hAq q0 hq0Q, hq0c]
  obtain ⟨w, hw⟩ : ∃ w : Gmat, w = q0⁻¹ * (c * (g⁻¹ * q0 * g)) := ⟨_, rfl⟩
  have hwQ : w ∈ QQ := by rw [hw]; exact QQ.mul_mem (QQ.inv_mem hq0Q) (QQ.mul_mem hcQ hqgQ)
  have hw0 : CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM w = 0 := by
    rw [hw, hD.coord_mul (QQ.inv_mem hq0Q) (QQ.mul_mem hcQ hqgQ), hD.coord_inv hq0Q,
      hD.coord_mul hcQ hqgQ, hqgc, hq0c, ← hu0, hu', Matrix.neg_vecMul]
    abel
  have hwz : w ∈ Subgroup.zpowers tbw := h9_coord_zero hwQ hw0
  obtain ⟨x0, hx0⟩ : ∃ x0 : Gmat, x0 = z * q0 := ⟨_, rfl⟩
  have e5 : g⁻¹ * x0 * g = x0 * w := by
    calc g⁻¹ * x0 * g = (g⁻¹ * z * g) * (g⁻¹ * q0 * g) := by rw [hx0]; group
      _ = z * c * (g⁻¹ * q0 * g) := by rw [e1]
      _ = z * (q0 * (q0⁻¹ * (c * (g⁻¹ * q0 * g)))) := by group
      _ = x0 * w := by rw [hx0, hw]; simp only [mul_assoc]
  -- `x0 * x0 ∈ ⟨tbw⟩`
  have hzinv : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz2
  have hAz : CommData.actMat 3 tbq tbw tbM z = -1 := by
    have h0 : CommData.actMat 3 tbq tbw tbM z =
        (((rhoH0 ⟨z, hzH⟩ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))) :=
      (coe_rhoL ⟨z, hzL⟩).symm
    rw [h0, hzρ, Units.val_neg, Units.val_one]
  have hpQ : z * q0 * z ∈ QQ := by
    have := tbL_conj z hzL q0 hq0Q; rwa [hzinv] at this
  have hpc : CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM (z * q0 * z) = -(-v) := by
    have := h9_coord_conj hzL hq0Q
    rw [hzinv] at this
    rw [this, hq0c, hAz, Matrix.vecMul_neg, Matrix.vecMul_one]
  have hm : x0 * x0 ∈ Subgroup.zpowers tbw := by
    have h0 : CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM (z * q0 * z * q0) = 0 := by
      rw [hD.coord_mul hpQ hq0Q, hpc, hq0c]; abel
    have := h9_coord_zero (QQ.mul_mem hpQ hq0Q) h0
    rw [hx0]
    simpa only [mul_assoc] using this
  have hgm : g⁻¹ * (x0 * x0) * g = x0 * x0 := by
    have h := h9_comm_zp hgH hm
    rw [mul_assoc, ← h, inv_mul_cancel_left]
  have hx0w : x0 * w = w * x0 := by
    have h1 : z * w = w * z := h9_comm_zp hzH hwz
    have h2 : q0 * w = w * q0 := hD.commute_of_mem hq0Q hwz
    rw [hx0, mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  have hww : w * w = 1 := by
    have h1 : g⁻¹ * (x0 * x0) * g = x0 * x0 * (w * w) := by
      calc g⁻¹ * (x0 * x0) * g = (g⁻¹ * x0 * g) * (g⁻¹ * x0 * g) := by group
        _ = x0 * w * (x0 * w) := by rw [e5]
        _ = x0 * (w * x0) * w := by group
        _ = x0 * (x0 * w) * w := by rw [hx0w]
        _ = x0 * x0 * (w * w) := by group
    rw [hgm] at h1
    exact mul_left_cancel (a := x0 * x0) (h1.symm.trans (mul_one _).symm)
  have hw1 : w = 1 := by
    have h3 := h9_cube_one hwz
    calc w = w * (w * w) := by rw [hww, mul_one]
      _ = w ^ 3 := by simp [pow_succ, mul_assoc]
      _ = 1 := h3
  have hgx0 : g⁻¹ * x0 * g = x0 := by rw [e5, hw1, mul_one]
  have hcomm0 : x0 * g = g * x0 := by
    have := congrArg (g * ·) hgx0
    simp only [mul_assoc, mul_inv_cancel_left] at this
    -- this : x0 * g = g * x0 or similar
    calc x0 * g = g * (g⁻¹ * x0 * g) := by group
      _ = g * x0 := by rw [hgx0]
  -- correction by `tbw ^ k`
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hm
  obtain ⟨t, ht⟩ : ∃ t : Gmat, t = tbw ^ k := ⟨_, rfl⟩
  have htz : t ∈ Subgroup.zpowers tbw := Subgroup.mem_zpowers_iff.2 ⟨k, ht.symm⟩
  have hxt : x0 * t = t * x0 := by
    have h1 : z * t = t * z := h9_comm_zp hzH htz
    have h2 : q0 * t = t * q0 := hD.commute_of_mem hq0Q htz
    rw [hx0, mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  have hxx : x0 * x0 = t := by rw [ht]; exact hk.symm
  refine ⟨x0 * t, ?_, ?_⟩
  · have hsq : (x0 * t) ^ 2 = 1 := by
      have h3 := h9_cube_one htz
      calc (x0 * t) ^ 2 = x0 * x0 * (t * t) := by
            rw [pow_two]
            calc x0 * t * (x0 * t) = x0 * (t * x0) * t := by group
              _ = x0 * (x0 * t) * t := by rw [hxt]
              _ = x0 * x0 * (t * t) := by group
        _ = t ^ 3 := by rw [hxx]; simp [pow_succ, mul_assoc]
        _ = 1 := h3
    refine orderOf_eq_prime hsq ?_
    intro h1
    have hx0t : x0 = t⁻¹ := eq_inv_of_mul_eq_one_left h1
    have hzQ : z ∈ QQ := by
      have : z = x0 * q0⁻¹ := by rw [hx0]; group
      rw [this, hx0t]
      exact QQ.mul_mem (QQ.inv_mem (hzp_le htz)) (QQ.inv_mem hq0Q)
    have hzk : (⟨z, hzH⟩ : H0) ∈ rhoH0.ker := by
      rw [hker]; exact Subgroup.mem_subgroupOf.2 hzQ
    rw [MonoidHom.mem_ker, hzρ] at hzk
    exact neg_one_ne_one_GL hzk
  · have hgt : g * t = t * g := h9_comm_zp hgH htz
    calc x0 * t * g = x0 * (t * g) := mul_assoc _ _ _
      _ = x0 * (g * t) := by rw [hgt]
      _ = x0 * g * t := (mul_assoc _ _ _).symm
      _ = g * x0 * t := by rw [hcomm0]
      _ = g * (x0 * t) := mul_assoc _ _ _

end Core

/-- (group-theory side, subtask) Let `z ∈ H0` with `ρ(z) = -1` be an involution, `ker ρ = Q`
extraspecial with centre `⟨tbw⟩`.  If `ρ(g)` has Jordan type `3⁴` (so `V = Q/Z` is a free
`𝔽₃[⟨ρ g⟩]`-module) and `g³ ∈ Z`, then the affine action of `g` on the `z`-conjugates in `zQ`
(an affine space over `V`) has a fixed point (`H¹` of a cyclic group with coefficients in a free
module vanishes: `ker (A-1)² = im (A-1)` by rank count), i.e. an involution commutes with `g`. -/
theorem h9_free (hker : rhoH0.ker = QQ.subgroupOf H0) (g : H0) (hg : orderOf g = 9)
    (h3 : (g : Gmat) ^ 3 ∈ Subgroup.zpowers tbw) (hFJ : FreeJordan g) :
    ∃ x : Gmat, orderOf x = 2 ∧ x * (g : Gmat) = (g : Gmat) * x :=
  h9_core hker zH0 g (zH0_mem bridge_holds) g.2 zH0_sq hzρ_bridge hFJ h3

end CFSG.LeanEval.Ore.M
