module

public import LeanEval.Ore.Sporadic.MLoc.C5B.J.HOX
public import LeanEval.Ore.Sporadic.MLoc.C5B.Final
public import LeanEval.Ore.Sporadic.MLoc.C5B.Pgrp
public import CFSG.Assembly.OddCoreElimination.CentralizerContainmentKernel

/-!
# C5B-K: `O₅(C(z)) = Q` (the preimage of `Q/Z`), `FiveBCore`, `FiveBInv` for the abstract `G = C(z)`
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData CFSG.LeanEval.Ore.M.C5B.Inst

variable {G : Type*} [Group G] [Finite G] {D : HeisData G}

/-- a conjugation-closed subset of a subgroup of a finite group normalises it -/
theorem mem_normalizer_of_conj_mem (H : Subgroup G) (u : G) (h : ∀ x ∈ H, u * x * u⁻¹ ∈ H) :
    u ∈ Subgroup.normalizer (H : Set G) := by
  have hle : H.map (MulAut.conj u).toMonoidHom ≤ H := by
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  have heq : H.map (MulAut.conj u).toMonoidHom = H := by
    refine Subgroup.eq_of_le_of_card_ge hle ?_
    rw [Subgroup.card_map_of_injective (MulAut.conj u).injective]
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨h x, fun hx => ?_⟩
  have : u * x * u⁻¹ ∈ H.map (MulAut.conj u).toMonoidHom := by rw [heq]; exact hx
  obtain ⟨y, hy, hyx⟩ := this
  have : y = x := by
    have h1 : u * y * u⁻¹ = u * x * u⁻¹ := hyx
    simpa using h1
  rw [← this]; exact hy

namespace JSetup

variable (S : JSetup D)

theorem top_eq_ab_Qfull (hG : Nat.card G ≤ 5 ^ 7 * 1209600) :
    Subgroup.closure ({S.a, S.b} : Set G) ⊔ Qfull D = ⊤ := by
  obtain ⟨ca, ha'⟩ := conj_of_Act D S.ha
  obtain ⟨cb, hb'⟩ := conj_of_Act D S.hb
  have h1 := lb_abQ D S.hω S.a S.b S.MA S.MB ca cb ha' hb' S.lvls S.hc
  rw [S.hprod] at h1
  have hle : Subgroup.closure ({S.a, S.b} : Set G) ⊔ Qsub D ≤
      Subgroup.closure ({S.a, S.b} : Set G) ⊔ Qfull D := sup_le_sup_left (Qsub_le_Qfull D) _
  have h3 := Subgroup.card_le_of_le hle
  have h4 : Nat.card ↥(Subgroup.closure ({S.a, S.b} : Set G) ⊔ Qfull D) = Nat.card G :=
    le_antisymm (Subgroup.card_le_card_group _) (by omega)
  exact Subgroup.eq_top_of_card_eq _ h4

include S in
theorem normal_Qfull (hG : Nat.card G ≤ 5 ^ 7 * 1209600) : (Qfull D).Normal := by
  obtain ⟨ca, ha'⟩ := conj_of_Act D S.ha
  obtain ⟨cb, hb'⟩ := conj_of_Act D S.hb
  have hab : Subgroup.closure ({S.a, S.b} : Set G) ≤ Subgroup.normalizer (Qfull D : Set G) := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact mem_normalizer_of_conj_mem _ _ (conj_Qfull D _ _ ca ha')
    · exact mem_normalizer_of_conj_mem _ _ (conj_Qfull D _ _ cb hb')
  have htop : Subgroup.normalizer (Qfull D : Set G) = ⊤ := by
    rw [eq_top_iff, ← S.top_eq_ab_Qfull hG]
    exact sup_le hab (Subgroup.le_normalizer)
  refine ⟨fun n hn g => ?_⟩
  have hg : g ∈ Subgroup.normalizer (Qfull D : Set G) := by rw [htop]; trivial
  exact (Subgroup.mem_normalizer_iff.1 hg n).1 hn

theorem zpowers_le_Qfull : Subgroup.zpowers D.z ≤ Qfull D := by
  rw [Subgroup.zpowers_le]
  exact Qsub_le_Qfull D (z_mem_Qsub D)

theorem closure_ab_le_Cs : Subgroup.closure ({S.a, S.b} : Set G) ≤ S.Cs :=
  le_sup_left.trans S.le_Cs

/-- **`O₅(C(z)) = Q`** (the preimage of `Q/Z`) -/
theorem pCore_eq_Qfull (hCs : Nat.card S.Cs ≤ 6048000) (hG : Nat.card G ≤ 5 ^ 7 * 1209600)
    (hMA : S.MA = Inst.MA) (hMAi : S.MAi = Inst.MAi) (hMB : S.MB = Inst.MB)
    (hMBi : S.MBi = Inst.MBi) : CFSG.pCore 5 G = Qfull D := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  haveI hQn : (Qfull D).Normal := S.normal_Qfull hG
  apply le_antisymm
  · intro r hr
    have hr' : r ∈ Subgroup.closure ({S.a, S.b} : Set G) ⊔ Qfull D := by
      rw [S.top_eq_ab_Qfull hG]; trivial
    rw [← SetLike.mem_coe, Subgroup.mul_normal] at hr'
    obtain ⟨c, hc, q, hq, rfl⟩ := hr'
    have hqp : q ∈ CFSG.pCore 5 G := CFSG.Assembly.Dichotomy.CentralizerContainment.le_pCore_assembly inferInstance
      (isPGroup_Qfull D) hq
    have hcp : c ∈ CFSG.pCore 5 G := by
      have := (CFSG.pCore 5 G).mul_mem hr (Subgroup.inv_mem _ hqp)
      simpa using this
    have hcCs : c ∈ S.Cs := S.closure_ab_le_Cs hc
    have hKp : IsPGroup 5 (CFSG.pCore 5 G ⊓ S.Cs : Subgroup G) :=
      (CFSG.pCore_isPGroup).to_le inf_le_left
    obtain ⟨n, hn⟩ := hKp.exists_card_eq
    have hodd : Odd (Nat.card (CFSG.pCore 5 G ⊓ S.Cs : Subgroup G)) := by
      rw [hn]; exact Odd.pow (by decide)
    have hz := hO_zpowers S hCs hMA hMAi hMB hMBi (CFSG.pCore 5 G ⊓ S.Cs) inf_le_right
      (fun c' hc' k hk => ⟨(CFSG.pCore_normal).conj_mem k hk.1 c', S.Cs.mul_mem
        (S.Cs.mul_mem hc' hk.2) (S.Cs.inv_mem hc')⟩) hodd c ⟨hcp, hcCs⟩
    exact (Qfull D).mul_mem (zpowers_le_Qfull hz) hq
  · exact CFSG.Assembly.Dichotomy.CentralizerContainment.le_pCore_assembly inferInstance (isPGroup_Qfull D)

end JSetup

section Comm

theorem Qb_comm (x y : Qt D) (hx : x ∈ Qb (pq D)) (hy : y ∈ Qb (pq D)) : x * y = y * x := by
  haveI : Fact (CommHyp (pq D)) := ⟨commHyp D⟩
  letI : CommGroup (Qb (pq D)) := qbCommGroup (pq D)
  exact congrArg Subtype.val (mul_comm (⟨x, hx⟩ : Qb (pq D)) ⟨y, hy⟩)

theorem pt_mem_Qb (v : List ℕ) : pt D v ∈ Qb (pq D) := by
  unfold pt Pp
  have hp : ∀ j, pq D j ∈ Qb (pq D) := fun j => Subgroup.subset_closure ⟨j, rfl⟩
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (Subgroup.pow_mem _ (hp 0) _)
    (Subgroup.pow_mem _ (hp 1) _)) (Subgroup.pow_mem _ (hp 2) _))
    (Subgroup.pow_mem _ (hp 3) _)) (Subgroup.pow_mem _ (hp 4) _))
    (Subgroup.pow_mem _ (hp 5) _)

theorem comm_pt_of_comm_gens (X : Qt D) (h : ∀ i, X * pq D i = pq D i * X) (v : List ℕ) :
    X * pt D v = pt D v * X := by
  unfold pt Pp
  have c : ∀ i, Commute X (pq D i) := h
  exact ((((((Commute.pow_right (c 0) _).mul_right (Commute.pow_right (c 1) _)).mul_right
    (Commute.pow_right (c 2) _)).mul_right (Commute.pow_right (c 3) _)).mul_right
    (Commute.pow_right (c 4) _)).mul_right (Commute.pow_right (c 5) _)).eq

end Comm

/-- the matrix `-I` over `𝔽₅` -/
@[expose] def negM : List (List ℕ) :=
  [[4, 0, 0, 0, 0, 0], [0, 4, 0, 0, 0, 0], [0, 0, 4, 0, 0, 0], [0, 0, 0, 4, 0, 0],
   [0, 0, 0, 0, 4, 0], [0, 0, 0, 0, 0, 4]]

theorem Pp_negM (i : Fin 6) : Pp (pq D) (Amat negM i) = (pq D i)⁻¹ := by
  have h5 := pq_pow5 D
  have hinv : ∀ j, pq D j ^ 4 = (pq D j)⁻¹ := fun j => by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]; exact h5 j
  fin_cases i <;> simp [Pp, Amat, negM, hinv]

/-- an element acting as `-I` on `Q/Z` inverts `Q/Z` -/
theorem inv_on_Qb (X : Qt D) (hX : ∀ i, X * pq D i * X⁻¹ = (pq D i)⁻¹) :
    ∀ y ∈ Qb (pq D), X * y * X⁻¹ = y⁻¹ := by
  intro y hy
  induction hy using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hX i
  | one => simp
  | mul x y hx hy ihx ihy =>
    have hxy := Qb_comm (D := D) x y hx hy
    calc X * (x * y) * X⁻¹ = (X * x * X⁻¹) * (X * y * X⁻¹) := by group
      _ = x⁻¹ * y⁻¹ := by rw [ihx, ihy]
      _ = (x * y)⁻¹ := by
          rw [mul_inv_rev]; exact (Commute.inv_inv (show Commute x y from hxy)).eq
  | inv x hx ihx =>
    calc X * x⁻¹ * X⁻¹ = (X * x * X⁻¹)⁻¹ := by group
      _ = (x⁻¹)⁻¹ := by rw [ihx]
      _ = (x⁻¹)⁻¹ := rfl

namespace JSetup

variable (S : JSetup D)

/-- **FiveBCore** for the abstract `G = C(z)`: `C_G(O₅(G)) ≤ O₅(G)` -/
theorem fiveBCore_G (hCs : Nat.card S.Cs ≤ 6048000) (hG : Nat.card G ≤ 5 ^ 7 * 1209600)
    (hMA : S.MA = Inst.MA) (hMAi : S.MAi = Inst.MAi) (hMB : S.MB = Inst.MB)
    (hMBi : S.MBi = Inst.MBi) (x : G)
    (hx : ∀ r ∈ CFSG.pCore 5 G, x * r = r * x) : x ∈ CFSG.pCore 5 G := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  haveI hQn : (Qfull D).Normal := S.normal_Qfull hG
  have hpc := S.pCore_eq_Qfull hCs hG hMA hMAi hMB hMBi
  rw [hpc] at hx ⊢
  have hx' : x ∈ Subgroup.closure ({S.a, S.b} : Set G) ⊔ Qfull D := by
    rw [S.top_eq_ab_Qfull hG]; trivial
  rw [← SetLike.mem_coe, Subgroup.mul_normal] at hx'
  obtain ⟨c, hc, q, hq, rfl⟩ := hx'
  have hcCs : c ∈ S.Cs := S.closure_ab_le_Cs hc
  -- `c` acts trivially on `Q/Z`
  have hcK : c ∈ S.K := by
    refine ⟨hcCs, fun v => ?_⟩
    have hxq : piQ D (c * q) * pt D v = pt D v * piQ D (c * q) := by
      refine comm_pt_of_comm_gens (D := D) _ (fun i => ?_) v
      have := hx (D.q i) (Qsub_le_Qfull D (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)))
      have h2 := congrArg (piQ D) this
      rw [map_mul (piQ D) (c * q) (D.q i), map_mul (piQ D) (D.q i) (c * q)] at h2
      exact h2
    have hqv : piQ D q * pt D v = pt D v * piQ D q := Qb_comm (D := D) _ _ hq (pt_mem_Qb (D := D) v)
    rw [smul_def]
    have hcq : piQ D c = piQ D (c * q) * (piQ D q)⁻¹ := by rw [map_mul]; group
    rw [hcq]
    calc piQ D (c * q) * (piQ D q)⁻¹ * pt D v * (piQ D (c * q) * (piQ D q)⁻¹)⁻¹
        = piQ D (c * q) * ((piQ D q)⁻¹ * pt D v * piQ D q) * (piQ D (c * q))⁻¹ := by group
      _ = piQ D (c * q) * pt D v * (piQ D (c * q))⁻¹ := by
          congr 2
          calc (piQ D q)⁻¹ * pt D v * piQ D q = (piQ D q)⁻¹ * (pt D v * piQ D q) := by group
            _ = (piQ D q)⁻¹ * (piQ D q * pt D v) := by rw [hqv]
            _ = pt D v := by group
      _ = pt D v := by
          calc piQ D (c * q) * pt D v * (piQ D (c * q))⁻¹ = (pt D v * piQ D (c * q)) * (piQ D (c * q))⁻¹ := by
                rw [hxq]
            _ = pt D v := by group
  rw [S.K_eq hCs] at hcK
  exact (Qfull D).mul_mem (zpowers_le_Qfull hcK) hq

/-- **FiveBInv** for the abstract `G = C(z)`: `w` inverts `O₅(G)` modulo `⟨z⟩` -/
theorem fiveBInv_G (hCs : Nat.card S.Cs ≤ 6048000) (hG : Nat.card G ≤ 5 ^ 7 * 1209600)
    (hMA : S.MA = Inst.MA) (hMAi : S.MAi = Inst.MAi) (hMB : S.MB = Inst.MB)
    (hMBi : S.MBi = Inst.MBi) (hwAct : Act D S.w negM) (hww : S.w * S.w = 1) (hw1 : S.w ≠ 1) :
    ∃ w : G, orderOf w = 2 ∧ w * D.z = D.z * w ∧
      ∀ r ∈ CFSG.pCore 5 G, w * r * w⁻¹ * r ∈ Subgroup.zpowers D.z := by
  refine ⟨S.w, ?_, D.hzc S.w, ?_⟩
  · refine orderOf_eq_prime ?_ hw1
    rw [pow_two]; exact hww
  · intro r hr
    rw [S.pCore_eq_Qfull hCs hG hMA hMAi hMB hMBi] at hr
    have hX : ∀ i, piQ D S.w * pq D i * (piQ D S.w)⁻¹ = (pq D i)⁻¹ := by
      intro i
      rw [← Pp_negM i, ← map_inv]
      exact hwAct i
    have h1 := inv_on_Qb (piQ D S.w) hX (piQ D r) hr
    have h2 : piQ D (S.w * r * S.w⁻¹ * r) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv]
      rw [h1]; group
    rw [← QuotientGroup.ker_mk' (Subgroup.zpowers D.z)]
    exact h2

end JSetup

end CFSG.LeanEval.Ore.M.C5B
