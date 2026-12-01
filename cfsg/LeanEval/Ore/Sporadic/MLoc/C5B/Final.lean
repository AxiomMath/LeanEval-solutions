module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Main
public import Mathlib.GroupTheory.Sylow

/-!
# The three lower bounds: `N = ⊥`, `N = ⟨z⟩`, `N = Q`
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData

variable {G : Type*} [Group G] (D : HeisData G)

/-- `Q = ⟨q₀, …, q₅, z⟩` -/
@[expose] def Qsub : Subgroup G := Subgroup.closure (Set.range D.q ∪ {D.z})

/-- Elements of `⟨z⟩` fix every point `pt D v`. -/
theorem zsub_triv (n : G) (hn : n ∈ Subgroup.zpowers D.z) (v : List ℕ) : n • pt D v = pt D v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
  rw [smul_def, map_zpow, piQ_z D, one_zpow, one_mul, inv_one, mul_one]

/-- Elements of `Qsub D` fix every point `pt D v`. -/
theorem Qsub_triv (n : G) (hn : n ∈ Qsub D) (v : List ℕ) : n • pt D v = pt D v := by
  haveI : Fact (CommHyp (pq D)) := ⟨commHyp D⟩
  -- the elements whose image commutes with `pt D v` form a subgroup containing the generators
  have key : ∀ n ∈ Qsub D, piQ D n * pt D v = pt D v * piQ D n := by
    intro n hn
    refine Subgroup.closure_induction (p := fun n _ => piQ D n * pt D v = pt D v * piQ D n)
      ?_ ?_ ?_ ?_ hn
    · rintro x (⟨i, rfl⟩ | rfl)
      · -- `piQ (q i) = pq D i` commutes with `Pp (pq D) _`
        show pq D i * Pp (pq D) (vec v) = Pp (pq D) (vec v) * pq D i
        have hcomm : ∀ x ∈ Qb (pq D), pq D i * x = x * pq D i := by
          intro x hx
          unfold Qb at hx
          refine Subgroup.closure_induction (p := fun x _ => pq D i * x = x * pq D i) ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨j, rfl⟩; exact commHyp D i j
          · simp
          · intro x y _ _ hx hy; rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
          · intro x _ hx
            calc pq D i * x⁻¹ = x⁻¹ * (x * pq D i) * x⁻¹ := by group
              _ = x⁻¹ * (pq D i * x) * x⁻¹ := by rw [hx]
              _ = x⁻¹ * pq D i := by group
        exact hcomm _ (by
          unfold Pp
          have hp : ∀ j, pq D j ∈ Qb (pq D) := fun j => Subgroup.subset_closure ⟨j, rfl⟩
          exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (Subgroup.pow_mem _ (hp 0) _)
            (Subgroup.pow_mem _ (hp 1) _)) (Subgroup.pow_mem _ (hp 2) _))
            (Subgroup.pow_mem _ (hp 3) _)) (Subgroup.pow_mem _ (hp 4) _))
            (Subgroup.pow_mem _ (hp 5) _))
      · rw [piQ_z D]; simp
    · simp
    · intro x y _ _ hx hy
      rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
    · intro x _ hx
      rw [map_inv]
      calc (piQ D x)⁻¹ * pt D v = (piQ D x)⁻¹ * (pt D v * piQ D x) * (piQ D x)⁻¹ := by group
        _ = (piQ D x)⁻¹ * (piQ D x * pt D v) * (piQ D x)⁻¹ := by rw [hx]
        _ = pt D v * (piQ D x)⁻¹ := by group
  rw [smul_def, key n hn]; group

/-- `vec` inverts `List.ofFn` on six-component vectors. -/
theorem vec_ofFn (f : Fin 6 → ℕ) : vec (List.ofFn f) = f := by
  funext k
  unfold vec
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [k.2]

/-- `5 ^ 7 ≤ |Qsub D|`, given the symplectic-independence hypothesis `hω`. -/
theorem Qsub_card_ge [Finite G]
    (hω : ∀ v w : List ℕ, Norm v → Norm w →
      (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w) :
    5 ^ 7 ≤ Nat.card (Qsub D) := by
  have hmemz : D.z ∈ Qsub D := Subgroup.subset_closure (Or.inr rfl)
  have hmemq : ∀ i, D.q i ∈ Qsub D := fun i => Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)
  have hPp : ∀ v : Fin 6 → ℕ, Pp D.q v ∈ Qsub D := by
    intro v
    unfold Pp
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (Subgroup.pow_mem _ (hmemq 0) _)
      (Subgroup.pow_mem _ (hmemq 1) _)) (Subgroup.pow_mem _ (hmemq 2) _))
      (Subgroup.pow_mem _ (hmemq 3) _)) (Subgroup.pow_mem _ (hmemq 4) _))
      (Subgroup.pow_mem _ (hmemq 5) _)
  let f : Fin 5 × (Fin 6 → Fin 5) → Qsub D := fun x =>
    ⟨D.z ^ (x.1 : ℕ) * Pp D.q (fun k => (x.2 k : ℕ)),
      mul_mem (Subgroup.pow_mem _ hmemz _) (hPp _)⟩
  have hinj : Function.Injective f := by
    rintro ⟨c, e⟩ ⟨c', e'⟩ h
    have h1 : D.z ^ (c : ℕ) * Pp D.q (fun k => (e k : ℕ)) =
        D.z ^ (c' : ℕ) * Pp D.q (fun k => (e' k : ℕ)) := congrArg Subtype.val h
    have hz : ∀ n : ℕ, D.z ^ n = D.z ^ (n : ℤ) := fun n => (zpow_natCast D.z n).symm
    have h2 : Pp D.q (fun k => (e k : ℕ)) =
        D.z ^ ((c' : ℤ) - c) * Pp D.q (fun k => (e' k : ℕ)) := by
      calc Pp D.q (fun k => (e k : ℕ))
          = D.z ^ (-(c : ℤ)) * (D.z ^ (c : ℤ) * Pp D.q (fun k => (e k : ℕ))) := by
            rw [← mul_assoc, ← zpow_add]; simp
        _ = D.z ^ (-(c : ℤ)) * (D.z ^ (c' : ℤ) * Pp D.q (fun k => (e' k : ℕ))) := by
            rw [← hz, ← hz, h1]
        _ = D.z ^ ((c' : ℤ) - c) * Pp D.q (fun k => (e' k : ℕ)) := by
            rw [← mul_assoc, ← zpow_add]; congr 2; ring
    have hph := D.indep _ _ _ h2
    have hvv : List.ofFn (fun k => (e k : ℕ)) = List.ofFn (fun k => (e' k : ℕ)) := by
      apply hω
      · refine ⟨by simp, ?_⟩
        intro x hx
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
        exact (e k).2
      · refine ⟨by simp, ?_⟩
        intro x hx
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
        exact (e' k).2
      · intro i
        rw [vec_ofFn, vec_ofFn]; exact hph i
    have hee : e = e' := by
      funext k
      have := congrFun (congrArg vec hvv) k
      rw [vec_ofFn, vec_ofFn] at this
      exact Fin.ext this
    subst hee
    have h3 : D.z ^ (c : ℕ) = D.z ^ (c' : ℕ) := mul_right_cancel h1
    have h4 := pow_eq_pow_iff_modEq.1 h3
    rw [D.orderOf_z] at h4
    have : (c : ℕ) = c' := by
      have := h4; unfold Nat.ModEq at this
      have hc := c.2; have hc' := c'.2
      omega
    exact Prod.ext (Fin.ext this) rfl
  have := Nat.card_le_card_of_injective f hinj
  simpa [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, pow_succ, mul_comm] using this

section Bounds

variable [Finite G]
    (hω : ∀ v w : List ℕ, Norm v → Norm w →
      (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w)
    (a b : G) (A B : List (List ℕ)) (ca cb : Fin 6 → ℕ)
    (ha : ∀ i, a * D.q i * a⁻¹ = D.z ^ ca i * Pp D.q (Amat A i))
    (hb : ∀ i, b * D.q i * b⁻¹ = D.z ^ cb i * Pp D.q (Amat B i))
    (lvls : List Level) (hc : chainCheck [mv A, mv B] lvls = true)

include hω ha hb hc in
/-- Lower bound on `|⟨a, b⟩|` as the product of the transversal lengths of the chain. -/
theorem lb_ab : (lvls.map (fun lv => lv.T.length)).prod ≤ Nat.card ↥(Subgroup.closure ({a, b} : Set G)) := by
  have := card_lower D hω a b A B ca cb ha hb ⊥ (fun n hn v => by
    rw [Subgroup.mem_bot.1 hn, one_smul]) lvls hc
  simpa [Subgroup.card_bot, sup_bot_eq] using this

include hω ha hb hc in
/-- Lower bound on `|⟨a, b, z⟩|`: the `lb_ab` bound times `5`. -/
theorem lb_abz : (lvls.map (fun lv => lv.T.length)).prod * 5 ≤
    Nat.card ↥(Subgroup.closure ({a, b} : Set G) ⊔ Subgroup.zpowers D.z) := by
  have := card_lower D hω a b A B ca cb ha hb (Subgroup.zpowers D.z) (zsub_triv D) lvls hc
  rwa [Nat.card_zpowers, D.orderOf_z] at this

include hω ha hb hc in
/-- Lower bound on `|⟨a, b⟩ · Q|`: the `lb_ab` bound times `5 ^ 7`. -/
theorem lb_abQ : (lvls.map (fun lv => lv.T.length)).prod * 5 ^ 7 ≤
    Nat.card ↥(Subgroup.closure ({a, b} : Set G) ⊔ Qsub D) := by
  have h1 := card_lower D hω a b A B ca cb ha hb (Qsub D) (Qsub_triv D) lvls hc
  exact (Nat.mul_le_mul_left _ (Qsub_card_ge D hω)).trans h1

end Bounds

end CFSG.LeanEval.Ore.M.C5B
