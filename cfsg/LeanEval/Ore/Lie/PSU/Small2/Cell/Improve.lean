module

public import LeanEval.Ore.Lie.PSU.Small2.Cell.Elt

/-!
# Making the Levi part nonscalar by conjugation (piece C1, `q ≥ 3`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2

open Matrix CFSG.LeanEval.Ore.SUn.Cell

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- `g` is conjugate in `SU` to `x · lev(l) · z` with `P l` -/
@[expose] def ReachGoodP (σ : K →+* K) (m : ℕ) (P : GL (Fin m) K → Prop)
    (g : GL (Fin (m + m)) K) : Prop :=
  ∃ c ∈ SUn σ (m + m), ∃ x ∈ radU σ m, ∃ z ∈ radV σ m, ∃ l : GL (Fin m) K,
    P l ∧ c * g * c⁻¹ = x * levElt σ m l * z

/-- the property "`l` is not scalar" -/
@[expose] def NonScal (l : GL (Fin m) K) : Prop := ∀ a : K, (l : Matrix (Fin m) (Fin m) K) ≠ a • 1

/-- `g` is conjugate in `SU` to `x · lev(l) · z` with `l` nonscalar -/
@[expose] def ReachGood (σ : K →+* K) (m : ℕ) (g : GL (Fin (m + m)) K) : Prop :=
  ReachGoodP σ m NonScal g

theorem reach_conj_P {P : GL (Fin m) K → Prop} {u g : GL (Fin (m + m)) K}
    (hu : u ∈ SUn σ (m + m)) (h : ReachGoodP σ m P (u * g * u⁻¹)) : ReachGoodP σ m P g := by
  obtain ⟨c, hc, x, hx, z, hz, l, hl, e⟩ := h
  refine ⟨c * u, (SUn σ (m + m)).mul_mem hc hu, x, hx, z, hz, l, hl, ?_⟩
  rw [← e]; group

theorem reach_conj {u g : GL (Fin (m + m)) K} (hu : u ∈ SUn σ (m + m))
    (h : ReachGood σ m (u * g * u⁻¹)) : ReachGood σ m g := reach_conj_P hu h

theorem scalar_ne_zero (hm : 1 ≤ m) {l : GL (Fin m) K} {a : K}
    (hla : (l : Matrix (Fin m) (Fin m) K) = a • 1) : a ≠ 0 := by
  rintro rfl
  have h : (l : Matrix (Fin m) (Fin m) K) * ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← Units.val_mul]; simp
  rw [hla, zero_smul, Matrix.zero_mul] at h
  have := congrFun (congrFun h ⟨0, hm⟩) ⟨0, hm⟩
  simp at this

theorem smul_nonscalar {a : K} (ha : a ≠ 0) {M : Matrix (Fin m) (Fin m) K}
    (hM : ∀ b : K, M ≠ b • 1) : ∀ b : K, a • M ≠ b • 1 := by
  intro b h
  apply hM (b / a)
  have : M = a⁻¹ • (a • M) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [this, h, smul_smul]; congr 1; field_simp

/-- constants hypothesis -/
@[expose] def Consts (σ : K →+* K) : Prop :=
  ∃ c0 t1 t2 : K, c0 ≠ 0 ∧ σ c0 = -c0 ∧ t1 ≠ 0 ∧ t2 ≠ 0 ∧ t1 ≠ t2 ∧ σ t1 = t1 ∧ σ t2 = t2

theorem reachU (hσ : ∀ x, σ (σ x) = x) (hm : 2 ≤ m) (hC : Consts σ)
    {x z : GL (Fin (m + m)) K} {X Y : Matrix (Fin m) (Fin m) K} {l : GL (Fin m) K} {a : K}
    (hla : (l : Matrix (Fin m) (Fin m) K) = a • 1)
    (hX : rr K m (x : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 X 0 1)
    (hY : rr K m (z : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 0 Y 1) (hY0 : Y ≠ 0)
    (hg : x * levElt σ m l * z ∈ SUn σ (m + m)) : ReachGood σ m (x * levElt σ m l * z) := by
  obtain ⟨c0, t1, t2, hc0, hc0s, ht1, ht2, h12, hf1, hf2⟩ := hC
  obtain ⟨U, E, hU, hE1, hE2, hns⟩ := exists_pert hm hc0 hc0s ht1 ht2 h12 hf1 hf2 Y hY0
  obtain ⟨u, hu, huU⟩ := exists_radU U hU
  obtain ⟨x', hx', z', hz', l', hl', hxb, hzb, hl''⟩ :=
    conjU_even hσ l hX hY huU (radU_le_SUn hσ hu) hg hE1 hE2
  refine reach_conj (radU_le_SUn hσ hu) ⟨1, (SUn σ (m + m)).one_mem, x', hx', z', hz', l', ?_,
    by simpa using hl'⟩
  unfold NonScal
  rw [hl'', hla, smul_mul_assoc, Matrix.one_mul]
  exact smul_nonscalar (scalar_ne_zero (by omega) hla) hns

theorem reachW (hσ : ∀ x, σ (σ x) = x) (hm : 2 ≤ m) (hC : Consts σ)
    {x z : GL (Fin (m + m)) K} {X Y : Matrix (Fin m) (Fin m) K} {l : GL (Fin m) K} {a : K}
    (hla : (l : Matrix (Fin m) (Fin m) K) = a • 1)
    (hX : rr K m (x : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 X 0 1)
    (hY : rr K m (z : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 0 Y 1) (hX0 : X ≠ 0)
    (hg : x * levElt σ m l * z ∈ SUn σ (m + m)) : ReachGood σ m (x * levElt σ m l * z) := by
  obtain ⟨c0, t1, t2, hc0, hc0s, ht1, ht2, h12, hf1, hf2⟩ := hC
  obtain ⟨V, E, hV, hE1, hE2, hns⟩ := exists_pertW hm hc0 hc0s ht1 ht2 h12 hf1 hf2 X hX0
  obtain ⟨w, hw, hwV⟩ := exists_radV V hV
  obtain ⟨x', hx', z', hz', l', hl', hxb, hzb, hl''⟩ :=
    conjW_even hσ l hX hY hwV (radV_le_SUn hσ hw) hg hE1 hE2
  refine reach_conj (radV_le_SUn hσ hw) ⟨1, (SUn σ (m + m)).one_mem, x', hx', z', hz', l', ?_,
    by simpa using hl'⟩
  unfold NonScal
  rw [hl'', hla, mul_smul_comm, Matrix.mul_one]
  exact smul_nonscalar (scalar_ne_zero (by omega) hla) hns

theorem adjM_scalar (a : K) : adjM σ ((a • 1 : Matrix (Fin m) (Fin m) K)) = σ a • 1 := by
  ext i j; by_cases h : i = j <;> simp [adjM, Matrix.one_apply, h, eq_comm]

theorem inv_scalar {l : GL (Fin m) K} {a : K} (hla : (l : Matrix (Fin m) (Fin m) K) = a • 1)
    (ha : a ≠ 0) : ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = a⁻¹ • 1 := by
  have h : (l : Matrix (Fin m) (Fin m) K) * ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← Units.val_mul]; simp
  rw [hla] at h
  have := congrArg (fun M => (a⁻¹ • (1 : Matrix (Fin m) (Fin m) K)) * M) h
  simpa [smul_mul_assoc, smul_smul, ha] using this

theorem reachLevi (hσ : ∀ x, σ (σ x) = x) (hm : 2 ≤ m) (hC : Consts σ)
    {x z : GL (Fin (m + m)) K} {l : GL (Fin m) K} {a : K}
    (hla : (l : Matrix (Fin m) (Fin m) K) = a • 1)
    (hX : rr K m (x : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 0 0 1)
    (hY : rr K m (z : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 0 0 1)
    (hg : x * levElt σ m l * z ∈ SUn σ (m + m))
    (hnc : ∀ b : K, ((x * levElt σ m l * z : GL (Fin (m + m)) K) :
      Matrix (Fin (m + m)) (Fin (m + m)) K) ≠ b • 1) :
    ReachGood σ m (x * levElt σ m l * z) := by
  obtain ⟨c0, t1, t2, hc0, hc0s, ht1, ht2, h12, hf1, hf2⟩ := hC
  have ha := scalar_ne_zero (by omega) hla
  set i : Fin m := ⟨0, by omega⟩ with hi
  set p : Fin m := Fin.rev i with hp
  have hip : i.val + p.val + 1 = m := by
    have := i.isLt; simp [hp, Fin.val_rev]; omega
  set U : Matrix (Fin m) (Fin m) K := c0 • Matrix.single i p (1 : K) with hU
  have hUs := skew_single (σ := σ) i p hip c0 hc0s
  obtain ⟨u, hu, huU⟩ := exists_radU U hUs
  have hE1 : (1 - (0 : Matrix (Fin m) (Fin m) K) * U) * (1 : Matrix (Fin m) (Fin m) K) = 1 := by simp
  have hE2 : (1 : Matrix (Fin m) (Fin m) K) * (1 - (0 : Matrix (Fin m) (Fin m) K) * U) = 1 := by simp
  obtain ⟨x', hx', z', hz', l', hl', hxb, hzb, hl''⟩ :=
    conjU_even hσ l hX hY huU (radU_le_SUn hσ hu) hg hE1 hE2
  have hDi : Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m = σ a • 1 := by
    rw [hla, adjM_scalar, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Jm_mul_Jm]
  have hXe : (0 : Matrix (Fin m) (Fin m) K) + U - (l : Matrix (Fin m) (Fin m) K) * U * 1 *
      (Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m) = (1 - a * σ a) • U := by
    rw [hDi, hla]
    simp [smul_mul_assoc, mul_smul_comm, sub_smul, smul_smul]
    rw [mul_comm (σ a) a]
  have hN : a * σ a ≠ 1 := by
    intro h
    apply hnc a
    apply (rr K m).injective
    rw [map_smul, map_one, Units.val_mul, Units.val_mul, map_mul, map_mul, hX, hY, rr_levElt,
      levBlk, inv_scalar hla ha, adjM_scalar, hla]
    have hs : σ a ≠ 0 := by rw [map_ne_zero]; exact ha
    have h2 : (σ a)⁻¹ = a := inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact h)
    simp [h2, Matrix.mul_smul, Matrix.smul_mul, Jm_mul_Jm, fromBlocks_smul, smul_smul]
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]; simp
  have hU0 : (1 - a * σ a) • U ≠ 0 := by
    intro h
    have := congrFun (congrFun h i) p
    simp [hU, Matrix.single_apply] at this
    rcases this with h1 | h1
    · exact hN (by linear_combination -h1)
    · exact hc0 h1
  rw [hXe] at hxb
  have hl'a : (l' : Matrix (Fin m) (Fin m) K) = a • 1 := by rw [hl'', hla]; simp
  have hg' : x' * levElt σ m l' * z' ∈ SUn σ (m + m) := by
    rw [← hl']
    exact (SUn σ (m + m)).mul_mem ((SUn σ (m + m)).mul_mem (radU_le_SUn hσ hu) hg)
      ((SUn σ (m + m)).inv_mem (radU_le_SUn hσ hu))
  refine reach_conj (radU_le_SUn hσ hu) ?_
  rw [hl']
  exact reachW hσ hm ⟨c0, t1, t2, hc0, hc0s, ht1, ht2, h12, hf1, hf2⟩ hl'a hxb hzb hU0 hg'

theorem improve_ge3 [Finite K] {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 3 ≤ q) (hm : 2 ≤ m)
    {x z : GL (Fin (m + m)) K} {l : GL (Fin m) K}
    (hx : x ∈ radU σ m) (hz : z ∈ radV σ m) (hg : x * levElt σ m l * z ∈ SUn σ (m + m))
    (hnc : ∀ b : K, ((x * levElt σ m l * z : GL (Fin (m + m)) K) :
      Matrix (Fin (m + m)) (Fin (m + m)) K) ≠ b • 1) :
    ReachGood σ m (x * levElt σ m l * z) := by
  have hC : Consts σ := field_consts hσq hσ hK hq
  obtain ⟨X, hXs, hX⟩ := hx
  obtain ⟨Y, hYs, hY⟩ := hz
  by_cases hl : ∀ a : K, (l : Matrix (Fin m) (Fin m) K) ≠ a • 1
  · exact ⟨1, (SUn σ (m + m)).one_mem, x, ⟨X, hXs, hX⟩, z, ⟨Y, hYs, hY⟩, l, hl, by simp⟩
  · push Not at hl
    obtain ⟨a, hla⟩ := hl
    by_cases hY0 : Y = 0
    · by_cases hX0 : X = 0
      · subst hY0; subst hX0
        exact reachLevi hσ hm hC hla hX hY hg hnc
      · exact reachW hσ hm hC hla hX hY hX0 hg
    · exact reachU hσ hm hC hla hX hY hY0 hg

end CFSG.LeanEval.Ore.SUn.Small2
