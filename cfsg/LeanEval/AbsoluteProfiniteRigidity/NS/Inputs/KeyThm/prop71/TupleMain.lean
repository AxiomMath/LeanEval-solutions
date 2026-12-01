module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.prop71.Tuple

/-! # The parabola of one main tuple -/

public section

namespace NikolovSegal.KeyThm.Prop71

universe u

variable {G : Type u} [Group G]

section CJ

variable (N : Subgroup G) [N.Normal]

/-- The conjugate `c^g` as an element of `N`. -/
@[expose] def cj (c : N) (g : G) : N := ⟨pconj (c : G) g, pconj_mem_normal N c.2 g⟩

theorem evalQ_mem (Q : List (ℤ × G × G)) (c : N) : evalQ Q (c : G) ∈ ⁅N, N⁆ := by
  unfold evalQ
  refine Subgroup.list_prod_mem _ ?_
  intro y hy
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hy
  exact zpow_mem (pcomm_mem_commutator N (cj N c t.2.1).2 (cj N c t.2.2).2) _

end CJ

section Eval

variable (N Z : Subgroup G) [SolCtx N Z]

theorem qMQ_cj (c : N) (g : G) : qMQ N Z (cj N c g) = g⁻¹ • qMQ N Z c := by
  rw [MQ.smul_q]
  congr 1
  apply Subtype.ext
  show pconj (c : G) g = ((conjN N g⁻¹ c : N) : G)
  rw [conjN_val]
  simp [pconj]

/-- The additive version of `evalQ`. -/
@[expose] noncomputable def evalQC (Q : List (ℤ × G × G)) (c : N) : NC N Z :=
  (Q.map fun t => t.1 • omegaMQ N Z (qMQ N Z (cj N c t.2.1)) (qMQ N Z (cj N c t.2.2))).sum

theorem tN_evalQ (Q : List (ℤ × G × G)) (c : N) : tN N Z (evalQ Q (c : G)) = evalQC N Z Q c := by
  induction Q with
  | nil => simp [evalQ, evalQC, tN_one]
  | cons t Q ih =>
    have h1 : evalQ (t :: Q) (c : G) =
        (pcomm (pconj (c : G) t.2.1) (pconj (c : G) t.2.2)) ^ t.1 * evalQ Q (c : G) := by
      simp [evalQ]
    have hmem : pcomm (pconj (c : G) t.2.1) (pconj (c : G) t.2.2) ∈ ⁅N, N⁆ :=
      pcomm_mem_commutator N (cj N c t.2.1).2 (cj N c t.2.2).2
    have e1 : tN N Z ((pcomm (pconj (c : G) t.2.1) (pconj (c : G) t.2.2)) ^ t.1) =
        t.1 • tN N Z (pcomm (pconj (c : G) t.2.1) (pconj (c : G) t.2.2)) :=
      tN_zpow N Z hmem t.1
    have e2 : tN N Z (pcomm (pconj (c : G) t.2.1) (pconj (c : G) t.2.2)) =
        omegaMQ N Z (qMQ N Z (cj N c t.2.1)) (qMQ N Z (cj N c t.2.2)) :=
      (tN_pcomm N Z (cj N c t.2.1) (cj N c t.2.2)).trans (omegaMQ_q N Z _ _).symm
    rw [h1, tN_mul N Z (zpow_mem hmem _) (evalQ_mem N Q c), ih, e1, e2]
    simp only [evalQC, List.map_cons, List.sum_cons]

end Eval

end NikolovSegal.KeyThm.Prop71

namespace NikolovSegal.KeyThm.Prop71

universe u

variable {G : Type u} [Group G]

section Main

variable (N Z : Subgroup G) [SolCtx N Z] {p : ℕ}
  (K : KLine' p G (MQ N Z) (NC N Z) (omegaMQ N Z))

include K in
theorem tuple_param [Finite G] {m : ℕ} (x : Fin m → G)
    (hx : Subgroup.closure (Set.range x) ⊔ ⁅N, N⁆ = ⊤) (c₀ n : N) :
    ∃ E : K.k, ∀ s : K.k, ∃ a : Fin m → N,
      prodFin (fun j => pcomm (a j : G) (x j)) ∈ ⁅N, N⁆ ∧
      tN N Z (prodFin fun j => pcomm (a j : G) (x j)) =
        K.γ (K.Θ (qMQ N Z c₀) (qMQ N Z n) * s + E * s ^ 2) := by
  classical
  have hnT : (n : G) ∈ Subgroup.closure (Set.range x) ⊔ ⁅N, N⁆ := by rw [hx]; trivial
  obtain ⟨y, hy, ν, hν, hyν⟩ := Subgroup.mem_sup_of_normal_right.mp hnT
  obtain ⟨w, hw⟩ := exists_list_of_mem_closure x hy
  obtain ⟨L, Q, hLQ⟩ := telescope N (SolCtx.comm_center N Z) x w
  have hνN : ν ∈ N := Subgroup.commutator_le_left N N hν
  have hyN : y ∈ N := by
    have : y = n * ν⁻¹ := by rw [← hyν]; group
    rw [this]; exact N.mul_mem n.2 (N.inv_mem hνN)
  have hqy : qMQ N Z ⟨y, hyN⟩ = qMQ N Z n := by
    rw [qMQ_eq_iff]
    show (y⁻¹ * (n : G)) ∈ Z
    have : y⁻¹ * (n : G) = ν := by rw [← hyν]; group
    rw [this]; exact SolCtx.comm_le (N := N) (Z := Z) hν
  set u := qMQ N Z c₀ with hu
  refine ⟨(Q.map fun t => t.1 • K.Θ (t.2.1⁻¹ • u) (t.2.2⁻¹ • u)).sum, ?_⟩
  intro s
  obtain ⟨cs, hcs⟩ := qMQ_surj N Z (K.act s u)
  refine ⟨fun j => ⟨evalL (L j) cs, evalL_mem N cs.2 (L j)⟩, ?_⟩
  have hP : prodFin (fun j => pcomm (evalL (L j) (cs : G)) (x j)) =
      pcomm (cs : G) y * evalQ Q (cs : G) := by
    rw [hLQ cs cs.2, hw]
  have hmem1 : pcomm (cs : G) y ∈ ⁅N, N⁆ := pcomm_mem_commutator N cs.2 hyN
  have hmem2 : evalQ Q (cs : G) ∈ ⁅N, N⁆ := evalQ_mem N Q cs
  show prodFin (fun j => pcomm (evalL (L j) (cs : G)) (x j)) ∈ ⁅N, N⁆ ∧
    tN N Z (prodFin fun j => pcomm (evalL (L j) (cs : G)) (x j)) = _
  rw [hP]
  refine ⟨Subgroup.mul_mem _ hmem1 hmem2, ?_⟩
  rw [tN_mul N Z hmem1 hmem2]
  -- linear part
  have hlin : tN N Z (pcomm (cs : G) y) = K.γ (s * K.Θ u (qMQ N Z n)) := by
    have := tN_pcomm N Z cs ⟨y, hyN⟩
    rw [← omegaMQ_q] at this
    rw [show pcomm (cs : G) y = pcomm (cs : G) ((⟨y, hyN⟩ : N) : G) from rfl, this, hcs, hqy,
      ← K.γ_Θ, K.Θ_left]
  -- quadratic part
  have hterm : ∀ a b : MQ N Z, omegaMQ N Z (K.act s a) (K.act s b) = K.γ (s ^ 2 * K.Θ a b) := by
    intro a b
    rw [← K.γ_Θ, K.Θ_left, K.Θ_right]; ring_nf
  have hsum : ∀ Q' : List (ℤ × G × G), evalQC N Z Q' cs =
      K.γ (s ^ 2 * (Q'.map fun t => t.1 • K.Θ (t.2.1⁻¹ • u) (t.2.2⁻¹ • u)).sum) := by
    intro Q'
    induction Q' with
    | nil => simp [evalQC]
    | cons t Q' ih =>
      have e : omegaMQ N Z (qMQ N Z (cj N cs t.2.1)) (qMQ N Z (cj N cs t.2.2)) =
          K.γ (s ^ 2 * K.Θ (t.2.1⁻¹ • u) (t.2.2⁻¹ • u)) := by
        rw [qMQ_cj, qMQ_cj, hcs, ← K.act_comm, ← K.act_comm, hterm]
      have ih' := ih
      simp only [evalQC, List.map_cons, List.sum_cons] at ih' ⊢
      rw [e, ih', mul_add, map_add, mul_smul_comm, map_zsmul]
  rw [tN_evalQ, hsum, hlin, ← map_add]
  congr 1
  ring
end Main

end NikolovSegal.KeyThm.Prop71
