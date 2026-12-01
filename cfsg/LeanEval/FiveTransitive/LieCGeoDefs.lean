module

public import LeanEval.FiveTransitive.LieCIface
public import LeanEval.FiveTransitive.Heis2R

public section

/-!
# Geometry of the point-stabiliser parabolic of `Sp(2(k+1), K)` (skeleton: definitions + sorried statements)

`n = k+1`, `V = Fin n ⊕ Fin n → K`, `B` the symplectic form of `LieBCSpClass.lean`, `e0 = e_{inl 0}`,
`f0 = e_{inr 0}`, `W = {u | u (inl 0) = 0 ∧ u (inr 0) = 0}`.
`tauMat u c : x ↦ x + B(x,e0) u + B(x,u) e0 + c B(x,e0) e0` for `u ∈ W`.
Facts (all checked by hand, `B` alternating, `B(u,e0)=0`):
  `tauMat u c * tauMat u' c' = tauMat (u+u') (c+c'+B u' u)`,   `(tauMat u c)⁻¹ = tauMat (-u) (-c)`,
  commutator `[τ(u,0),τ(u',0)] = τ(0, -2 B(u,u'))`.
-/

namespace CFSG.Applications.LeanEval.FiveTransitive.SpGeo

open Matrix MulAction CFSG.Open CFSG.Applications.LeanEval.FiveTransitive.SpClass

set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] (k : ℕ)

/-- `f₀ = e_{inr 0}`. -/
@[expose] def f0 : Fin (k + 1) ⊕ Fin (k + 1) → K := Pi.single (Sum.inr 0) 1

/-- `u ∈ W`: vanishing on the hyperbolic pair `e₀, f₀`. -/
@[expose] def IsW (u : Fin (k + 1) ⊕ Fin (k + 1) → K) : Prop := u (Sum.inl 0) = 0 ∧ u (Sum.inr 0) = 0

/-- The matrix of `x ↦ x + B(x,e₀) u + B(x,u) e₀ + c B(x,e₀) e₀`. -/
@[expose] def tauMat (u : Fin (k + 1) ⊕ Fin (k + 1) → K) (c : K) :
    Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) K :=
  1 + Matrix.vecMulVec u (Jm (k + 1) K *ᵥ e0 k K) + Matrix.vecMulVec (e0 k K) (Jm (k + 1) K *ᵥ u) +
    c • Matrix.vecMulVec (e0 k K) (Jm (k + 1) K *ᵥ e0 k K)

theorem B_neg_left (x y : Fin (k + 1) ⊕ Fin (k + 1) → K) : B (-x) y = - B x y := by
  have := B_smul_left (-1 : K) x y
  simpa using this

theorem B_neg_right (x y : Fin (k + 1) ⊕ Fin (k + 1) → K) : B x (-y) = - B x y := by
  have := B_smul_right (-1 : K) x y
  simpa using this

theorem B_zero_left (y : Fin (k + 1) ⊕ Fin (k + 1) → K) : B (0 : Fin (k + 1) ⊕ Fin (k + 1) → K) y = 0 := by
  simp [B]

theorem B_zero_right (y : Fin (k + 1) ⊕ Fin (k + 1) → K) : B y (0 : Fin (k + 1) ⊕ Fin (k + 1) → K) = 0 := by
  simp [B]

theorem B_right_e0 (x : Fin (k + 1) ⊕ Fin (k + 1) → K) : B x (e0 k K) = - x (Sum.inr 0) := by
  rw [B_eq]
  simp [e0, Pi.single_apply]

theorem B_left_e0 (x : Fin (k + 1) ⊕ Fin (k + 1) → K) : B (e0 k K) x = x (Sum.inr 0) := by
  rw [B_skew, B_right_e0]; simp

theorem B_e0_e0 : B (e0 k K) (e0 k K) = 0 := B_self _

theorem IsW.B_right {u : Fin (k + 1) ⊕ Fin (k + 1) → K} (hu : IsW k u) : B u (e0 k K) = 0 := by
  rw [B_right_e0, hu.2]; simp

theorem IsW.B_left {u : Fin (k + 1) ⊕ Fin (k + 1) → K} (hu : IsW k u) : B (e0 k K) u = 0 := by
  rw [B_left_e0, hu.2]

theorem IsW.add {u u' : Fin (k + 1) ⊕ Fin (k + 1) → K} (hu : IsW k u) (hu' : IsW k u') : IsW k (u + u') :=
  ⟨by simp [hu.1, hu'.1], by simp [hu.2, hu'.2]⟩

theorem IsW.neg {u : Fin (k + 1) ⊕ Fin (k + 1) → K} (hu : IsW k u) : IsW k (-u) :=
  ⟨by simp [hu.1], by simp [hu.2]⟩

theorem isW_zero : IsW k (0 : Fin (k + 1) ⊕ Fin (k + 1) → K) := ⟨rfl, rfl⟩

theorem tauMat_mulVec (u : Fin (k + 1) ⊕ Fin (k + 1) → K) (c : K) (x : Fin (k + 1) ⊕ Fin (k + 1) → K) :
    tauMat k u c *ᵥ x = x + B x (e0 k K) • u + B x u • e0 k K + (c * B x (e0 k K)) • e0 k K := by
  have h : ∀ a : Fin (k + 1) ⊕ Fin (k + 1) → K, (Jm (k + 1) K *ᵥ a) ⬝ᵥ x = B x a := by
    intro a
    rw [dotProduct_comm]; rfl
  simp only [tauMat, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vmv_mulVec, h]
  module

theorem tauMat_mul {u u' : Fin (k + 1) ⊕ Fin (k + 1) → K} (hu : IsW k u) (hu' : IsW k u') (c c' : K) :
    tauMat k u c * tauMat k u' c' = tauMat k (u + u') (c + c' + B u' u) := by
  apply matrix_ext_mulVec; intro x
  rw [← Matrix.mulVec_mulVec]
  simp only [tauMat_mulVec, B_add_left, B_add_right, B_smul_left, B_smul_right, hu.B_right, hu'.B_right,
    hu.B_left, hu'.B_left, B_e0_e0]
  module

theorem tauMat_zero : tauMat k (0 : Fin (k + 1) ⊕ Fin (k + 1) → K) (0 : K) = 1 := by
  apply matrix_ext_mulVec; intro x
  simp [tauMat_mulVec, B_zero_right]

theorem tauMat_injective {u u' : Fin (k + 1) ⊕ Fin (k + 1) → K} {c c' : K} (hu : IsW k u) (hu' : IsW k u')
    (h : tauMat k u c = tauMat k u' c') : u = u' ∧ c = c' := by
  have h1 : ∀ x, tauMat k u c *ᵥ x = tauMat k u' c' *ᵥ x := fun x => by rw [h]
  have hf := h1 (f0 k)
  have hB : ∀ y : Fin (k + 1) ⊕ Fin (k + 1) → K, B (f0 k) y = - y (Sum.inl 0) := by
    intro y
    rw [B_eq]; simp [f0, Pi.single_apply]
  have hB' : B (f0 k) (e0 k K) = -1 := by
    rw [B_eq]; simp [f0, e0, Pi.single_apply]
  rw [tauMat_mulVec, tauMat_mulVec, hB', hB, hB, hu.1, hu'.1] at hf
  have hc : c = c' := by
    have := congrFun hf (Sum.inl 0)
    simp [e0, hu.1, hu'.1] at this
    exact this
  refine ⟨?_, hc⟩
  subst hc
  funext i
  have := congrFun hf i
  simp at this
  rcases i with i | i
  · by_cases h0 : i = 0
    · subst h0; rw [hu.1, hu'.1]
    · simpa [e0, Pi.single_apply, h0] using this
  · by_cases h0 : i = 0
    · subst h0; rw [hu.2, hu'.2]
    · simpa [e0, Pi.single_apply, h0] using this

/-- `τ(u,c)` is an isometry (for `u ∈ W`). -/
theorem tauMat_isometry {u : Fin (k + 1) ⊕ Fin (k + 1) → K} (hu : IsW k u) (c : K) (x y : Fin (k + 1) ⊕ Fin (k + 1) → K) :
    B (tauMat k u c *ᵥ x) (tauMat k u c *ᵥ y) = B x y := by
  simp only [tauMat_mulVec, B_add_left, B_add_right, B_smul_left, B_smul_right, hu.B_right, hu.B_left,
    B_e0_e0, B_self]
  rw [B_skew u y, B_skew (e0 k K) y]
  ring

theorem tauMat_mul_neg {u : Fin (k + 1) ⊕ Fin (k + 1) → K} (hu : IsW k u) (c : K) :
    tauMat k u c * tauMat k (-u) (-c) = 1 := by
  rw [tauMat_mul k hu (IsW.neg k hu), B_neg_left, B_self]
  simp [tauMat_zero]

theorem tauMat_neg_mul {u : Fin (k + 1) ⊕ Fin (k + 1) → K} (hu : IsW k u) (c : K) :
    tauMat k (-u) (-c) * tauMat k u c = 1 := by
  have := tauMat_mul_neg k (IsW.neg k hu) (-c)
  simpa using this

/-- `τ(u,c)` as an element of `GL`. -/
@[expose] def tauGL {u : Fin (k + 1) ⊕ Fin (k + 1) → K} (hu : IsW k u) (c : K) :
    GL (Fin (k + 1) ⊕ Fin (k + 1)) K where
  val := tauMat k u c
  inv := tauMat k (-u) (-c)
  val_inv := tauMat_mul_neg k hu c
  inv_val := tauMat_neg_mul k hu c

/-- `τ(u,c)` as an element of `StatedSp`. -/
@[expose] def tauS {u : Fin (k + 1) ⊕ Fin (k + 1) → K} (hu : IsW k u) (c : K) : StatedSp (k + 1) K :=
  ⟨tauGL k hu c, by
    rw [statedSp_eq]
    intro x y
    exact tauMat_isometry k hu c x y⟩

/-- `G = Sp(2(k+1),K)` acts on vectors. -/
@[expose] def vact (g : StatedSp (k + 1) K) (v : Fin (k + 1) ⊕ Fin (k + 1) → K) :
    Fin (k + 1) ⊕ Fin (k + 1) → K := (g : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val *ᵥ v

theorem coe_mul_val (a b : StatedSp (k + 1) K) :
    ((a * b : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val =
      (a : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val * (b : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val := rfl

theorem coe_one_val :
    ((1 : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val = 1 := rfl

theorem coe_inv_val (a : StatedSp (k + 1) K) :
    ((a⁻¹ : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val =
      ((a : GL (Fin (k + 1) ⊕ Fin (k + 1)) K)⁻¹).val := rfl

/-- inverse of `τ(u,c)` in `StatedSp`. -/
theorem tau_inv_val {g : StatedSp (k + 1) K} {u : Fin (k + 1) ⊕ Fin (k + 1) → K} {c : K} (hu : IsW k u)
    (hg : (g : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val = tauMat k u c) :
    ((g⁻¹ : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val = tauMat k (-u) (-c) := by
  rw [coe_inv_val]
  have h1 := (g : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).inv_val
  have h2 := (g : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val_inv
  rw [hg] at h1 h2
  show ((g : GL (Fin (k + 1) ⊕ Fin (k + 1)) K)).inv = _
  calc ((g : GL (Fin (k + 1) ⊕ Fin (k + 1)) K)).inv
      = ((g : GL (Fin (k + 1) ⊕ Fin (k + 1)) K)).inv * (tauMat k u c * tauMat k (-u) (-c)) := by
        rw [tauMat_mul_neg k hu, Matrix.mul_one]
    _ = tauMat k (-u) (-c) := by
        rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- The stabiliser `P₁` of the vector `e₀`. -/
@[expose] def P1g (K : Type) [Field K] : Subgroup (StatedSp (k + 1) K) where
  carrier := {g | vact k g (e0 k K) = e0 k K}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, vact] at *
    rw [coe_mul_val, ← Matrix.mulVec_mulVec, hb, ha]
  one_mem' := by
    simp only [Set.mem_setOf_eq, vact]
    rw [coe_one_val, Matrix.one_mulVec]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, vact] at *
    rw [coe_inv_val]
    conv_lhs => rw [← ha]
    rw [Matrix.mulVec_mulVec]
    have := (a : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).inv_val
    simp only [Units.inv_mul, Matrix.one_mulVec]

/-- The unipotent radical `E = {τ(u,c) : u ∈ W, c ∈ K}` of `P₁`. -/
@[expose] def Eg (K : Type) [Field K] : Subgroup (StatedSp (k + 1) K) where
  carrier := {g | ∃ u c, IsW k u ∧ (g : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val = tauMat k u c}
  mul_mem' := by
    rintro a b ⟨u, c, hu, ha⟩ ⟨u', c', hu', hb⟩
    exact ⟨u + u', c + c' + B u' u, IsW.add k hu hu', by rw [coe_mul_val, ha, hb, tauMat_mul k hu hu']⟩
  one_mem' := ⟨0, 0, isW_zero k, by rw [coe_one_val, tauMat_zero]⟩
  inv_mem' := by
    rintro a ⟨u, c, hu, ha⟩
    exact ⟨-u, -c, IsW.neg k hu, tau_inv_val k hu ha⟩

/-- The transvection group `Z = {τ(0,c)}` of `e₀`. -/
@[expose] def Zg (K : Type) [Field K] : Subgroup (StatedSp (k + 1) K) where
  carrier := {g | ∃ c, (g : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val = tauMat k 0 c}
  mul_mem' := by
    rintro a b ⟨c, ha⟩ ⟨c', hb⟩
    refine ⟨c + c' + B (0 : Fin (k + 1) ⊕ Fin (k + 1) → K) 0, ?_⟩
    rw [coe_mul_val, ha, hb, tauMat_mul k (isW_zero k) (isW_zero k), add_zero]
  one_mem' := ⟨0, by rw [coe_one_val, tauMat_zero]⟩
  inv_mem' := by
    rintro a ⟨c, ha⟩
    refine ⟨-c, ?_⟩
    have := tau_inv_val k (isW_zero k) ha
    rwa [neg_zero] at this

theorem Eg_le_P1g : Eg k K ≤ P1g k K := by
  rintro g ⟨u, c, hu, hg⟩
  show vact k g (e0 k K) = e0 k K
  rw [vact, hg, tauMat_mulVec, hu.B_left, B_e0_e0]
  simp
theorem Zg_le_Eg : Zg k K ≤ Eg k K := by
  rintro g ⟨c, hg⟩
  exact ⟨0, c, isW_zero k, hg⟩

/-- `E`, `Z` as subgroups of `P₁` (the group acting). -/
@[expose] def E' (K : Type) [Field K] : Subgroup ↥(P1g k K) := (Eg k K).subgroupOf (P1g k K)
@[expose] def Z' (K : Type) [Field K] : Subgroup ↥(P1g k K) := (Zg k K).subgroupOf (P1g k K)

/-- Conjugating `τ(u,c)` by an element of the stabiliser of `e₀`. -/
theorem conj_tau {p g : StatedSp (k + 1) K} (hp : vact k p (e0 k K) = e0 k K)
    {u : Fin (k + 1) ⊕ Fin (k + 1) → K} {c : K} (hu : IsW k u)
    (hg : (g : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val = tauMat k u c) :
    IsW k ((p : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val *ᵥ u +
        (-((p : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val *ᵥ u) (Sum.inl 0)) • e0 k K) ∧
    ((p * g * p⁻¹ : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val =
      tauMat k ((p : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val *ᵥ u +
        (-((p : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val *ᵥ u) (Sum.inl 0)) • e0 k K)
        (c + 2 * ((p : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val *ᵥ u) (Sum.inl 0)) := by
  have hM : ∀ x y, B ((p : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val *ᵥ x)
      ((p : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val *ᵥ y) = B x y := by
    have h : p.1 ∈ isoSp (k + 1) K := by rw [← statedSp_eq]; exact p.2
    exact h
  have hpe : (p : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val *ᵥ e0 k K = e0 k K := hp
  set M := (p : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val with hMdef
  set v := M *ᵥ u with hv
  set a := v (Sum.inl 0) with ha
  have hBv : B v (e0 k K) = 0 := by
    have := hM u (e0 k K)
    rw [hpe, hu.B_right] at this
    exact this
  have hv2 : v (Sum.inr 0) = 0 := by
    rw [B_right_e0] at hBv
    simpa using hBv
  have hW : IsW k (v + (-a) • e0 k K) := ⟨by simp [e0, ha], by simp [e0, hv2]⟩
  refine ⟨hW, ?_⟩
  apply matrix_ext_mulVec; intro x
  rw [coe_mul_val, coe_mul_val, hg, coe_inv_val, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hN : M *ᵥ (((p : GL (Fin (k + 1) ⊕ Fin (k + 1)) K)⁻¹).val *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec]
    simp [hMdef]
  set y := ((p : GL (Fin (k + 1) ⊕ Fin (k + 1)) K)⁻¹).val *ᵥ x with hy
  have h1 : B y (e0 k K) = B x (e0 k K) := by
    have := hM y (e0 k K)
    rw [hN, hpe] at this
    exact this.symm
  have h2 : B y u = B x v := by
    have := hM y u
    rw [hN] at this
    exact this.symm
  rw [tauMat_mulVec, tauMat_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hN, hpe, h1, h2]
  simp only [B_add_right, B_smul_right, B_e0_e0, ← hv]
  module

theorem E'_normal : (E' k K).Normal := by
  constructor
  intro n hn g
  obtain ⟨u, c, hu, hg⟩ := (Subgroup.mem_subgroupOf.1 hn)
  obtain ⟨hW, h⟩ := conj_tau k (p := g.1) (g := n.1) g.2 hu hg
  exact Subgroup.mem_subgroupOf.2 ⟨_, _, hW, h⟩

theorem Z'_normal : (Z' k K).Normal := by
  constructor
  intro n hn g
  obtain ⟨c, hg⟩ := (Subgroup.mem_subgroupOf.1 hn)
  obtain ⟨hW, h⟩ := conj_tau k (p := g.1) (g := n.1) g.2 (isW_zero k) hg
  refine Subgroup.mem_subgroupOf.2 ⟨c, ?_⟩
  change ((g.1 * n.1 * g.1⁻¹ : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val = _
  rw [h]
  simp

theorem Z'_le_E' : Z' k K ≤ E' k K := by
  intro x hx
  exact Subgroup.mem_subgroupOf.2 (Zg_le_Eg k (Subgroup.mem_subgroupOf.1 hx))

theorem tauS_val {u : Fin (k + 1) ⊕ Fin (k + 1) → K} (hu : IsW k u) (c : K) :
    ((tauS k hu c : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val = tauMat k u c := rfl

/-- `W ≃ K^{2k}`. -/
@[expose] def wEquiv : {u : Fin (k + 1) ⊕ Fin (k + 1) → K // IsW k u} ≃ (Fin k ⊕ Fin k → K) where
  toFun u := fun x => u.1 (Sum.map Fin.succ Fin.succ x)
  invFun v := ⟨fun x => Sum.elim (fun i => Fin.cases 0 (fun j => v (Sum.inl j)) i)
      (fun i => Fin.cases 0 (fun j => v (Sum.inr j)) i) x, ⟨by simp, by simp⟩⟩
  left_inv u := by
    apply Subtype.ext
    funext x
    rcases x with i | i
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp [u.2.1]
      · simp
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp [u.2.2]
      · simp
  right_inv v := by
    funext x
    rcases x with i | i <;> simp

theorem card_W [Finite K] :
    Nat.card {u : Fin (k + 1) ⊕ Fin (k + 1) → K // IsW k u} = Nat.card K ^ k * Nat.card K ^ k := by
  rw [Nat.card_congr (wEquiv k)]
  classical
  letI := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ← pow_add, ← Nat.card_eq_fintype_card]
  simp [Nat.card_eq_fintype_card, two_mul]

theorem card_Zg [Finite K] : Nat.card (Zg k K) = Nat.card K := by
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun c : K => (⟨tauS k (isW_zero k) c, c, rfl⟩ : Zg k K)) ⟨?_, ?_⟩)
  · intro c c' h
    have h1 := congrArg (fun z : Zg k K => ((z : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val) h
    exact (tauMat_injective k (isW_zero k) (isW_zero k) h1).2
  · rintro ⟨g, c, hg⟩
    refine ⟨c, Subtype.ext (Subtype.ext (Units.ext hg.symm))⟩

theorem card_Eg [Finite K] :
    Nat.card (Eg k K) = Nat.card K * Nat.card K ^ k * Nat.card K ^ k := by
  have h : Nat.card (Eg k K) = Nat.card ({u : Fin (k + 1) ⊕ Fin (k + 1) → K // IsW k u} × K) := by
    symm
    refine Nat.card_congr (Equiv.ofBijective
      (fun p : {u : Fin (k + 1) ⊕ Fin (k + 1) → K // IsW k u} × K =>
        (⟨tauS k p.1.2 p.2, p.1.1, p.2, p.1.2, rfl⟩ : Eg k K)) ⟨?_, ?_⟩)
    · rintro ⟨⟨u, hu⟩, c⟩ ⟨⟨u', hu'⟩, c'⟩ h
      have h1 := congrArg (fun z : Eg k K => ((z : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val) h
      obtain ⟨e1, e2⟩ := tauMat_injective k hu hu' h1
      subst e1; subst e2; rfl
    · rintro ⟨g, u, c, hu, hg⟩
      exact ⟨(⟨u, hu⟩, c), Subtype.ext (Subtype.ext (Units.ext hg.symm))⟩
  rw [h, Nat.card_prod, card_W]
  ring

theorem card_Z' [Finite K] : Nat.card (Z' k K) = Nat.card K := by
  rw [← card_Zg k (K := K)]
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_trans (Zg_le_Eg k) (Eg_le_P1g k))).toEquiv
theorem card_E' [Finite K] : Nat.card (E' k K) = Nat.card K * Nat.card K ^ k * Nat.card K ^ k := by
  rw [← card_Eg k (K := K)]
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Eg_le_P1g k)).toEquiv

theorem comm_mem_Zg {a b : StatedSp (k + 1) K} (ha : a ∈ Eg k K) (hb : b ∈ Eg k K) :
    a * b * a⁻¹ * b⁻¹ ∈ Zg k K := by
  obtain ⟨u, c, hu, ha⟩ := ha
  obtain ⟨u', c', hu', hb⟩ := hb
  show ∃ c'', _
  rw [coe_mul_val, coe_mul_val, coe_mul_val, ha, hb, tau_inv_val k hu ha, tau_inv_val k hu' hb,
    tauMat_mul k hu hu', tauMat_mul k (IsW.add k hu hu') (IsW.neg k hu),
    tauMat_mul k (IsW.add k (IsW.add k hu hu') (IsW.neg k hu)) (IsW.neg k hu')]
  have e : u + u' + -u + -u' = 0 := by abel
  rw [e]
  exact ⟨_, rfl⟩

theorem comm_Eg_Zg {e z : StatedSp (k + 1) K} (he : e ∈ Eg k K) (hz : z ∈ Zg k K) : e * z = z * e := by
  obtain ⟨u, c, hu, he⟩ := he
  obtain ⟨c', hz⟩ := hz
  apply Subtype.ext
  apply Units.ext
  rw [coe_mul_val, coe_mul_val, he, hz, tauMat_mul k hu (isW_zero k), tauMat_mul k (isW_zero k) hu]
  simp [B_zero_left, B_zero_right, add_comm]

theorem hEZ' : ∀ a ∈ E' k K, ∀ b ∈ E' k K, a * b * a⁻¹ * b⁻¹ ∈ Z' k K := by
  intro a ha b hb
  exact Subgroup.mem_subgroupOf.2
    (comm_mem_Zg k (Subgroup.mem_subgroupOf.1 ha) (Subgroup.mem_subgroupOf.1 hb))

theorem hcentral' : ∀ e ∈ E' k K, ∀ z ∈ Z' k K, e * z * e⁻¹ = z := by
  intro e he z hz
  rw [mul_inv_eq_iff_eq_mul]
  exact Subtype.ext (comm_Eg_Zg k (Subgroup.mem_subgroupOf.1 he) (Subgroup.mem_subgroupOf.1 hz))

end CFSG.Applications.LeanEval.FiveTransitive.SpGeo
