module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Basic

/-! # The map `β ↦ ∏ⱼ [ξⱼ, βⱼ]` on `N^L` is quadratic modulo the centre — node `kt-zerochange` -/

public section

namespace NikolovSegal.KeyThm

universe u

variable {G : Type u} [Group G] (N : Subgroup G) [N.Normal]

/-- `[ξ, β]` as an element of the normal subgroup `N`. -/
@[expose] def theta (ξ : G) (β : N) : N :=
  ⟨pcomm ξ β, by
    have h := (inferInstance : N.Normal).conj_mem (β : G)⁻¹ (by simpa using β.2) ξ⁻¹
    simpa [pcomm, mul_assoc] using N.mul_mem h β.2⟩

/-- `∏ⱼ [ξⱼ, βⱼ]` (in `N`). -/
@[expose] def pmap {L : ℕ} (ξ : Fin L → G) (β : Fin L → N) : N :=
  prodFin fun j => theta N (ξ j) (β j)

variable {N}

section Aux

theorem pcomm_mul_left_gen {H : Type*} [Group H] (x x' y : H) :
    pcomm (x * x') y = x'⁻¹ * pcomm x y * x' * pcomm x' y := by
  simp [pcomm]; group

theorem pcomm_mul_right_gen {H : Type*} [Group H] (x y y' : H) :
    pcomm x (y * y') = pcomm x y' * (y'⁻¹ * pcomm x y * y') := by
  simp [pcomm]; group

theorem pcomm_of_comm_right {H : Type*} [Group H] (x m : H) (h : x * m = m * x) :
    pcomm x m = 1 := by
  rw [pcomm, mul_assoc (x⁻¹ * m⁻¹), h]; group

theorem pcomm_of_comm_left {H : Type*} [Group H] (x m : H) (h : x * m = m * x) :
    pcomm m x = 1 := by
  rw [pcomm, mul_assoc (m⁻¹ * x⁻¹), ← h]; group

theorem conj_cen {H : Type*} [Group H] (c x : H) (h : c * x = x * c) : x⁻¹ * c * x = c := by
  rw [mul_assoc, h, inv_mul_cancel_left]

theorem pcomm_mul_left_zc {H : Type*} [Group H] (hcl : ∀ x y z : H, pcomm x y * z = z * pcomm x y)
    (x x' y : H) : pcomm (x * x') y = pcomm x y * pcomm x' y := by
  rw [pcomm_mul_left_gen, conj_cen _ _ (hcl x y x')]

theorem pcomm_mul_right_zc {H : Type*} [Group H] (hcl : ∀ x y z : H, pcomm x y * z = z * pcomm x y)
    (x y y' : H) : pcomm x (y * y') = pcomm x y * pcomm x y' := by
  rw [pcomm_mul_right_gen, conj_cen _ _ (hcl x y y'), hcl x y' (pcomm x y)]

theorem coe_pcomm (x y : N) : ((pcomm x y : N) : G) = pcomm (x : G) (y : G) := by
  simp [pcomm]

theorem pcomm_mem (x y : N) : ((pcomm x y : N) : G) ∈ ⁅N, N⁆ := by
  rw [coe_pcomm]
  have := Subgroup.commutator_mem_commutator (inv_mem x.2) (inv_mem y.2)
  simpa [commutatorElement_def, pcomm] using this

theorem comm_of_commutator_le {Z : Subgroup G} (hZc : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥)
    {z : G} (hz : z ∈ Z) (g : G) : z * g = g * z := by
  have h := Subgroup.commutator_mem_commutator hz (Subgroup.mem_top g)
  rw [hZc] at h
  exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp h)

theorem hcl_N {Z : Subgroup G} (hZc : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥) (hN'Z : ⁅N, N⁆ ≤ Z)
    (x y z : N) : pcomm x y * z = z * pcomm x y := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, coe_pcomm]
  have hm : pcomm (x : G) y ∈ Z := hN'Z (by rw [← coe_pcomm]; exact pcomm_mem x y)
  exact comm_of_commutator_le hZc hm z

theorem theta_mul (ξ : G) (b b' : N) :
    theta N ξ (b * b') = theta N ξ b' * theta N ξ b * pcomm (theta N ξ b) b' := by
  apply Subtype.ext
  simp [theta, pcomm]; group

theorem theta_one (ξ : G) : theta N ξ 1 = 1 := by
  apply Subtype.ext
  simp [theta, pcomm]

theorem pmap_succ {L : ℕ} (ξ : Fin (L + 1) → G) (β : Fin (L + 1) → N) :
    pmap N ξ β = theta N (ξ 0) (β 0) * pmap N (fun i => ξ i.succ) (fun i => β i.succ) := by
  simp [pmap, prodFin, List.ofFn_succ]

theorem pmap_zero (ξ : Fin 0 → G) (β : Fin 0 → N) : pmap N ξ β = 1 := by
  simp [pmap, prodFin]

/-- the commutator pairing into the centre of `N`. -/
@[expose] def kap (hcl : ∀ x y z : N, pcomm x y * z = z * pcomm x y) (x y : N) : Subgroup.center N :=
  ⟨pcomm x y, Subgroup.mem_center_iff.2 fun z => (hcl x y z).symm⟩

theorem kap_mul_left (hcl : ∀ x y z : N, pcomm x y * z = z * pcomm x y) (x x' y : N) :
    kap hcl (x * x') y = kap hcl x y * kap hcl x' y :=
  Subtype.ext (pcomm_mul_left_zc hcl x x' y)

theorem kap_mul_right (hcl : ∀ x y z : N, pcomm x y * z = z * pcomm x y) (x y y' : N) :
    kap hcl x (y * y') = kap hcl x y * kap hcl x y' :=
  Subtype.ext (pcomm_mul_right_zc hcl x y y')

theorem kap_cen_right (hcl : ∀ x y z : N, pcomm x y * z = z * pcomm x y) (x : N)
    (m : Subgroup.center N) : kap hcl x m = 1 :=
  Subtype.ext (pcomm_of_comm_right _ _ (Subgroup.mem_center_iff.1 m.2 x))

theorem kap_cen_left (hcl : ∀ x y z : N, pcomm x y * z = z * pcomm x y) (x : N)
    (m : Subgroup.center N) : kap hcl m x = 1 :=
  Subtype.ext (pcomm_of_comm_left _ _ (Subgroup.mem_center_iff.1 m.2 x))

theorem theta_mul' (hcl : ∀ x y z : N, pcomm x y * z = z * pcomm x y) (ξ : G) (b b' : N) :
    theta N ξ (b * b') = theta N ξ b' * theta N ξ b * ((kap hcl (theta N ξ b) b' : Subgroup.center N) : N) :=
  theta_mul ξ b b'

theorem quad_aux (hcl : ∀ x y z : N, pcomm x y * z = z * pcomm x y) :
    ∀ (L : ℕ) (ξ : Fin L → G), ∃ C : (Fin L → N) → (Fin L → N) → Subgroup.center N,
      (∀ β β', (((C β β' : Subgroup.center N) : N) : G) ∈ ⁅N, N⁆) ∧
      (∀ β β' β'', C (β * β'') β' = C β β' * C β'' β') ∧
      (∀ β β' β'', C β (β' * β'') = C β β' * C β β'') ∧
      ∀ β β', pmap N ξ (β * β') = pmap N ξ β' * pmap N ξ β * ((C β β' : Subgroup.center N) : N) := by
  intro L
  induction L with
  | zero =>
    intro ξ
    refine ⟨fun _ _ => 1, ?_, ?_, ?_, ?_⟩
    · intro β β'; exact (Subgroup.one_mem _)
    · intro β β' β''; simp
    · intro β β' β''; simp
    · intro β β'; simp [pmap_zero]
  | succ L ih =>
    intro ξ
    obtain ⟨Ct, hm, hl, hr, he⟩ := ih (fun i => ξ i.succ)
    let tl : (Fin (L + 1) → N) → Fin L → N := fun β i => β i.succ
    have tl_mul : ∀ β β' : Fin (L + 1) → N, tl (β * β') = tl β * tl β' := fun _ _ => rfl
    let A : (Fin (L + 1) → N) → N := fun β' => pmap N (fun i => ξ i.succ) (tl β')
    let T : (Fin (L + 1) → N) → N := fun β => theta N (ξ 0) (β 0)
    have hA : ∀ β' β'' : Fin (L + 1) → N, A (β' * β'') = A β'' * A β' *
        ((Ct (tl β') (tl β'') : Subgroup.center N) : N) := by
      intro β' β''; simp only [A, tl_mul]; exact he _ _
    have hT : ∀ β β'' : Fin (L + 1) → N, T (β * β'') = T β'' * T β *
        ((kap hcl (T β) (β'' 0) : Subgroup.center N) : N) := by
      intro β β''; exact theta_mul' hcl _ _ _
    refine ⟨fun β β' => (kap hcl (A β') (T β))⁻¹ * kap hcl (T β) (β' 0) * Ct (tl β) (tl β'),
      ?_, ?_, ?_, ?_⟩
    · intro β β'
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (inv_mem (pcomm_mem _ _)) (pcomm_mem _ _))
        (hm _ _)
    · intro β β' β''
      have h1 := hT β β''
      have : T (β * β'') = T β'' * T β * ((kap hcl (T β) (β'' 0) : Subgroup.center N) : N) := h1
      beta_reduce; simp only [tl_mul, hl]
      rw [show (kap hcl (A β') (T (β * β'')) = _) from by
        rw [h1, kap_mul_right, kap_mul_right, kap_cen_right, mul_one]]
      rw [show (kap hcl (T (β * β'')) (β' 0) = _) from by
        rw [h1, kap_mul_left, kap_mul_left, kap_cen_left, mul_one]]
      simp only [mul_inv_rev]; simp only [mul_assoc, mul_comm, mul_left_comm]
      ac_rfl
    · intro β β' β''
      beta_reduce; simp only [tl_mul, hr]
      rw [show (kap hcl (A (β' * β'')) (T β) = _) from by
        rw [hA, kap_mul_left, kap_mul_left, kap_cen_left, mul_one]]
      rw [show (kap hcl (T β) ((β' * β'') 0) = _) from by
        rw [Pi.mul_apply, kap_mul_right]]
      simp only [mul_inv_rev]; simp only [mul_assoc, mul_comm, mul_left_comm]
      ac_rfl
    · intro β β'
      rw [pmap_succ ξ (β * β'), pmap_succ ξ β', pmap_succ ξ β]
      change T (β * β') * A (β * β') = (T β' * A β') * (T β * A β) * _
      rw [hT, hA]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      generalize hk : (kap hcl (A β') (T β) : Subgroup.center N) = k
      generalize hk2 : (kap hcl (T β) (β' 0) : Subgroup.center N) = k2
      generalize hc : (Ct (tl β) (tl β') : Subgroup.center N) = c
      have e : A β' * T β = T β * A β' * (k : N) := by
        rw [← hk]; change _ = _ * pcomm (A β') (T β); simp only [pcomm]; group
      have ck : ∀ x : N, (k : N) * x = x * k := fun x => (Subgroup.mem_center_iff.1 k.2 x).symm
      have ck2 : ∀ x : N, (k2 : N) * x = x * k2 := fun x => (Subgroup.mem_center_iff.1 k2.2 x).symm
      have cc : ∀ x : N, (c : N) * x = x * c := fun x => (Subgroup.mem_center_iff.1 c.2 x).symm
      generalize T β' = t'
      generalize T β = t at e ⊢
      generalize A β' = a' at e ⊢
      generalize A β = a
      have h1 : t' * a' * (t * a) = t' * (t * a' * (k : N)) * a := by
        rw [← e]; simp only [mul_assoc]
      rw [h1]
      have h2 : t' * (t * a' * (k : N)) * a * ((k : N)⁻¹ * k2 * c) = t' * t * a' * a * (k2 * c) := by
        calc _ = t' * t * a' * ((k : N) * a) * ((k : N)⁻¹ * k2 * c) := by simp only [mul_assoc]
          _ = t' * t * a' * a * ((k : N) * ((k : N)⁻¹ * k2 * c)) := by
            rw [ck a]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc, mul_inv_cancel_left]
      rw [h2]
      calc _ = t' * t * ((k2 : N) * (a' * a)) * c := by simp only [mul_assoc]
        _ = _ := by rw [ck2 (a' * a)]; simp only [mul_assoc]

end Aux


/-- `P(β β') = P(β') P(β) C(β, β')` with `C` bimultiplicative and valued in `[N,N]`
(`N` has class `≤ 2` with `[N,N]` central in `G`). -/
theorem pmap_quad {Z : Subgroup G} (hZc : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥) (hN'Z : ⁅N, N⁆ ≤ Z)
    {L : ℕ} (ξ : Fin L → G) :
    ∃ C : (Fin L → N) → (Fin L → N) → N,
      (∀ β β', (C β β' : G) ∈ ⁅N, N⁆) ∧
      (∀ β β' β'', C (β * β'') β' = C β β' * C β'' β') ∧
      (∀ β β' β'', C β (β' * β'') = C β β' * C β β'') ∧
      ∀ β β', pmap N ξ (β * β') = pmap N ξ β' * pmap N ξ β * C β β' := by
  obtain ⟨C, hm, hl, hr, he⟩ := quad_aux (hcl_N hZc hN'Z) L ξ
  exact ⟨fun β β' => (C β β' : N), hm, fun β β' β'' => congrArg Subtype.val (hl β β' β''), fun β β' β'' => congrArg Subtype.val (hr β β' β''),
    he⟩

/-- `P` only depends on `β` modulo the centre. -/
theorem pmap_mul_central {Z : Subgroup G} (hZc : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥) {L : ℕ}
    (ξ : Fin L → G) (β z : Fin L → N) (hz : ∀ j, (z j : G) ∈ Z) :
    pmap N ξ (β * z) = pmap N ξ β := by
  unfold pmap
  congr 1
  funext j
  apply Subtype.ext
  have h := comm_of_commutator_le hZc (hz j)
  have h1 : pcomm (ξ j) (z j : G) = 1 := pcomm_of_comm_right _ _ (h _).symm
  show pcomm (ξ j) ((β j : G) * (z j : G)) = pcomm (ξ j) (β j : G)
  rw [pcomm_mul_right_gen, h1, one_mul]
  exact conj_cen _ _ (h _).symm

theorem pmap_one {L : ℕ} (ξ : Fin L → G) : pmap N ξ 1 = 1 := by
  simp [pmap, theta_one, prodFin]

end NikolovSegal.KeyThm
