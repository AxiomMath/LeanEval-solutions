module

public import LeanEval.Ore.Lie.POmegaPlus.Peel.Schur
public import CFSG.LieType.Universal.SpinOmega.Range
public import CFSG.ClassicalGroups.Orthogonal.Matrix

/-!
# Levi decomposition: an isometry with pivot `1` is `E(e₀,y) · E(f₀,w) · emb(g')`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {K : Type} [Field K]

/-- Polar form of `StatedQuadPlus`. -/
@[expose] def Bp (n : ℕ) (v w : Fin n ⊕ Fin n → K) : K :=
  ∑ i, (v (.inl i) * w (.inr i) + v (.inr i) * w (.inl i))

theorem Bp_comm (n : ℕ) (v w : Fin n ⊕ Fin n → K) : Bp n v w = Bp n w v := by
  unfold Bp; exact Finset.sum_congr rfl fun i _ => by ring

theorem Bp_add_left (n : ℕ) (u v w : Fin n ⊕ Fin n → K) : Bp n (u + v) w = Bp n u w + Bp n v w := by
  unfold Bp; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

theorem Bp_smul_left (n : ℕ) (c : K) (v w : Fin n ⊕ Fin n → K) : Bp n (c • v) w = c * Bp n v w := by
  unfold Bp; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Bp_add_right (n : ℕ) (u v w : Fin n ⊕ Fin n → K) : Bp n u (v + w) = Bp n u v + Bp n u w := by
  rw [Bp_comm n u, Bp_add_left, Bp_comm n v, Bp_comm n w]

theorem Bp_smul_right (n : ℕ) (c : K) (v w : Fin n ⊕ Fin n → K) : Bp n v (c • w) = c * Bp n v w := by
  rw [Bp_comm n v, Bp_smul_left, Bp_comm n]

theorem Bp_sub_left (n : ℕ) (u v w : Fin n ⊕ Fin n → K) : Bp n (u - v) w = Bp n u w - Bp n v w := by
  have := Bp_add_left n (u - v) v w
  rw [sub_add_cancel] at this
  linear_combination (-1 : K) * this

theorem Bp_sub_right (n : ℕ) (u v w : Fin n ⊕ Fin n → K) : Bp n u (v - w) = Bp n u v - Bp n u w := by
  rw [Bp_comm n u, Bp_sub_left, Bp_comm n v, Bp_comm n w]

theorem Bp_zero_right (n : ℕ) (v : Fin n ⊕ Fin n → K) : Bp n v 0 = 0 := by
  simpa using Bp_smul_right n (0 : K) v 0

theorem Bp_zero_left (n : ℕ) (v : Fin n ⊕ Fin n → K) : Bp n 0 v = 0 := by
  rw [Bp_comm n, Bp_zero_right]

theorem Q_add_Bp (n : ℕ) (v w : Fin n ⊕ Fin n → K) :
    StatedQuadPlus n K (v + w) = StatedQuadPlus n K v + StatedQuadPlus n K w + Bp n v w :=
  quadPlus_add n v w

theorem Bp_self (n : ℕ) (v : Fin n ⊕ Fin n → K) : Bp n v v = 2 * StatedQuadPlus n K v := by
  simp only [Bp, StatedQuadPlus, CFSG.MatrixModel.plusQuadCore, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Q_smul_P (n : ℕ) (c : K) (v : Fin n ⊕ Fin n → K) :
    StatedQuadPlus n K (c • v) = c ^ 2 * StatedQuadPlus n K v := by
  simp only [StatedQuadPlus, CFSG.MatrixModel.plusQuadCore, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `ε`-part of a vector of the big model. -/
@[expose] def epV (n : ℕ) (v : Fin (n + 1) ⊕ Fin (n + 1) → K) : Fin n ⊕ Fin n → K :=
  fun b => v (epsP n b)

theorem Bp_split (n : ℕ) (v w : Fin (n + 1) ⊕ Fin (n + 1) → K) :
    Bp (n + 1) v w = v (.inl 0) * w (.inr 0) + v (.inr 0) * w (.inl 0) + Bp n (epV n v) (epV n w) := by
  unfold Bp epV
  rw [Fin.sum_univ_succ]
  simp [epsP_inl, epsP_inr]

theorem epV_add (n : ℕ) (v w : Fin (n + 1) ⊕ Fin (n + 1) → K) : epV n (v + w) = epV n v + epV n w := rfl
theorem epV_smul (n : ℕ) (c : K) (v : Fin (n + 1) ⊕ Fin (n + 1) → K) : epV n (c • v) = c • epV n v := rfl
theorem epV_sub (n : ℕ) (v w : Fin (n + 1) ⊕ Fin (n + 1) → K) : epV n (v - w) = epV n v - epV n w := rfl
theorem epV_extV (n : ℕ) (x : Fin n ⊕ Fin n → K) : epV n (extV n x) = x := by
  funext b; simp [epV, extV_eps]

/-- Every vector is `x̂ + v(e₀) e₀ + v(f₀) f₀`. -/
theorem vec_decomp (n : ℕ) (v : Fin (n + 1) ⊕ Fin (n + 1) → K) :
    v = extV n (epV n v) + v (.inl 0) • (Pi.single (.inl 0) 1 : Fin (n + 1) ⊕ Fin (n + 1) → K) +
      v (.inr 0) • (Pi.single (.inr 0) 1 : Fin (n + 1) ⊕ Fin (n + 1) → K) := by
  funext a
  obtain ⟨s, rfl⟩ := (splitP n).symm.surjective a
  rcases s with b | c
  · have h := epsP_ne_e0 n b
    have h' := epsP_ne_f0 n b
    simp only [epsP] at h h'
    simp [extV, epV, epsP, h, h']
  · cases c
    · have : (splitP n).symm (.inr false) = .inl 0 := rfl
      rw [this]; simp [extV_e0, Pi.single_apply]
    · have : (splitP n).symm (.inr true) = .inr 0 := rfl
      rw [this]; simp [extV_f0, Pi.single_apply]


/-- `e₀`, `f₀` of the big model. -/
@[expose] def e0P (n : ℕ) : Fin (n + 1) ⊕ Fin (n + 1) → K := Pi.single (.inl 0) 1
@[expose] def f0P (n : ℕ) : Fin (n + 1) ⊕ Fin (n + 1) → K := Pi.single (.inr 0) 1

theorem epV_e0P (n : ℕ) : epV n (e0P n : Fin (n + 1) ⊕ Fin (n + 1) → K) = 0 := by
  funext b; simp [epV, e0P, Pi.single_apply, epsP_ne_e0 n b |>.symm]

theorem epV_f0P (n : ℕ) : epV n (f0P n : Fin (n + 1) ⊕ Fin (n + 1) → K) = 0 := by
  funext b; simp [epV, f0P, Pi.single_apply, epsP_ne_f0 n b |>.symm]

theorem e0P_e (n : ℕ) : (e0P n : Fin (n + 1) ⊕ Fin (n + 1) → K) (.inl 0) = 1 := by simp [e0P]
theorem e0P_f (n : ℕ) : (e0P n : Fin (n + 1) ⊕ Fin (n + 1) → K) (.inr 0) = 0 := by simp [e0P]
theorem f0P_e (n : ℕ) : (f0P n : Fin (n + 1) ⊕ Fin (n + 1) → K) (.inl 0) = 0 := by simp [f0P]
theorem f0P_f (n : ℕ) : (f0P n : Fin (n + 1) ⊕ Fin (n + 1) → K) (.inr 0) = 1 := by simp [f0P]

theorem extV_e (n : ℕ) (x : Fin n ⊕ Fin n → K) : extV n x (.inl 0) = 0 := extV_e0 n x
theorem extV_f (n : ℕ) (x : Fin n ⊕ Fin n → K) : extV n x (.inr 0) = 0 := extV_f0 n x

theorem Bp_e0_right (n : ℕ) (u : Fin (n + 1) ⊕ Fin (n + 1) → K) :
    Bp (n + 1) u (e0P n) = u (.inr 0) := by
  rw [Bp_split, epV_e0P, Bp_zero_right, e0P_e, e0P_f]; ring

theorem Bp_f0_right (n : ℕ) (u : Fin (n + 1) ⊕ Fin (n + 1) → K) :
    Bp (n + 1) u (f0P n) = u (.inl 0) := by
  rw [Bp_split, epV_f0P, Bp_zero_right, f0P_e, f0P_f]; ring

theorem Bp_extV_right (n : ℕ) (u : Fin (n + 1) ⊕ Fin (n + 1) → K) (x : Fin n ⊕ Fin n → K) :
    Bp (n + 1) u (extV n x) = Bp n (epV n u) x := by
  rw [Bp_split, epV_extV, extV_e0, extV_f0]; ring

theorem Q_split_P (n : ℕ) (u : Fin (n + 1) ⊕ Fin (n + 1) → K) :
    StatedQuadPlus (n + 1) K u = u (.inl 0) * u (.inr 0) + StatedQuadPlus n K (epV n u) :=
  quadP_split n u

theorem embGLP_mulVec_extV (n : ℕ) (g : GL (Fin n ⊕ Fin n) K) (x : Fin n ⊕ Fin n → K) :
    (embGLP n g : Matrix _ _ K) *ᵥ extV n x = extV n ((g : Matrix _ _ K) *ᵥ x) := by
  rw [embGLP_val, embMatP_mulVec]
  have h1 : (fun b => extV n x (epsP n b)) = x := funext (extV_eps n x)
  have h2 : (fun c : Bool => extV n x ((splitP n).symm (.inr c))) = fun _ => 0 := by
    funext c; cases c
    · exact extV_e0 n x
    · exact extV_f0 n x
  rw [h1, h2]
  rfl

theorem embGLP_mulVec_single (n : ℕ) (g : GL (Fin n ⊕ Fin n) K) (c : Bool) :
    (embGLP n g : Matrix _ _ K) *ᵥ (Pi.single ((splitP n).symm (.inr c)) 1 : Fin (n + 1) ⊕ Fin (n + 1) → K) =
      Pi.single ((splitP n).symm (.inr c)) 1 := by
  rw [embGLP_val, embMatP_mulVec]
  have hz : (fun b => (Pi.single ((splitP n).symm (.inr c)) 1 : Fin (n + 1) ⊕ Fin (n + 1) → K)
      (epsP n b)) = 0 := by
    funext b
    have : epsP n b ≠ (splitP n).symm (.inr c) := by
      intro h
      have := congrArg (splitP n) h
      simp [epsP] at this
    simp [Pi.single_apply, this]
  rw [hz, Matrix.mulVec_zero]
  funext a
  obtain ⟨s, rfl⟩ := (splitP n).symm.surjective a
  simp only [Equiv.apply_symm_apply]
  rcases s with b | c'
  · have : (splitP n).symm (.inl b) ≠ (splitP n).symm (.inr c) := by
      intro h; have := (splitP n).symm.injective h; simp at this
    simp [Pi.single_apply, this]
  · rfl

theorem embGLP_mulVec_e0 (n : ℕ) (g : GL (Fin n ⊕ Fin n) K) :
    (embGLP n g : Matrix _ _ K) *ᵥ (e0P n : Fin (n + 1) ⊕ Fin (n + 1) → K) = e0P n :=
  embGLP_mulVec_single n g false

theorem embGLP_mulVec_f0 (n : ℕ) (g : GL (Fin n ⊕ Fin n) K) :
    (embGLP n g : Matrix _ _ K) *ᵥ (f0P n : Fin (n + 1) ⊕ Fin (n + 1) → K) = f0P n :=
  embGLP_mulVec_single n g true


/-- Eichler transformation `E(e,w)` of the big model. -/
@[expose] def eP (n : ℕ) (e w x : Fin (n + 1) ⊕ Fin (n + 1) → K) : Fin (n + 1) ⊕ Fin (n + 1) → K :=
  x + Bp (n + 1) x e • w - (Bp (n + 1) x w + StatedQuadPlus (n + 1) K w * Bp (n + 1) x e) • e

theorem Q_extV (n : ℕ) (y : Fin n ⊕ Fin n → K) :
    StatedQuadPlus (n + 1) K (extV n y) = StatedQuadPlus n K y := by
  rw [Q_split_P, extV_e0, zero_mul, zero_add, epV_extV]

theorem epV_eP_e0' (n : ℕ) (y : Fin n ⊕ Fin n → K) (u : Fin (n + 1) ⊕ Fin (n + 1) → K) :
    epV n (eP n (e0P n) (extV n y) u) = epV n u + u (.inr 0) • y := by
  funext b
  simp [eP, epV, Bp_e0_right, extV_eps, e0P, Pi.single_apply, epsP_ne_e0 n b |>.symm]
  left; exact Bp_e0_right n u

theorem eP_e0_e (n : ℕ) (y : Fin n ⊕ Fin n → K) (u : Fin (n + 1) ⊕ Fin (n + 1) → K) :
    eP n (e0P n) (extV n y) u (.inl 0) =
      u (.inl 0) - Bp n (epV n u) y - StatedQuadPlus n K y * u (.inr 0) := by
  simp [eP, Bp_e0_right, Bp_extV_right, Q_extV, extV_e0, e0P_e]
  ring

theorem eP_e0_f (n : ℕ) (y : Fin n ⊕ Fin n → K) (u : Fin (n + 1) ⊕ Fin (n + 1) → K) :
    eP n (e0P n) (extV n y) u (.inr 0) = u (.inr 0) := by
  simp [eP, Bp_e0_right, Bp_extV_right, Q_extV, extV_f0, e0P_f]

theorem epV_eP_f0 (n : ℕ) (w : Fin n ⊕ Fin n → K) (u : Fin (n + 1) ⊕ Fin (n + 1) → K) :
    epV n (eP n (f0P n) (extV n w) u) = epV n u + u (.inl 0) • w := by
  funext b
  simp [eP, epV, Bp_f0_right, extV_eps, f0P, Pi.single_apply, epsP_ne_f0 n b |>.symm]
  left; exact Bp_f0_right n u

theorem eP_f0_f (n : ℕ) (w : Fin n ⊕ Fin n → K) (u : Fin (n + 1) ⊕ Fin (n + 1) → K) :
    eP n (f0P n) (extV n w) u (.inr 0) =
      u (.inr 0) - Bp n (epV n u) w - StatedQuadPlus n K w * u (.inl 0) := by
  simp [eP, Bp_f0_right, Bp_extV_right, Q_extV, extV_f0, f0P_f]
  ring

theorem eP_f0_e (n : ℕ) (w : Fin n ⊕ Fin n → K) (u : Fin (n + 1) ⊕ Fin (n + 1) → K) :
    eP n (f0P n) (extV n w) u (.inl 0) = u (.inl 0) := by
  simp [eP, Bp_f0_right, Bp_extV_right, Q_extV, extV_e0, f0P_e]


theorem vec_ext (n : ℕ) {v w : Fin (n + 1) ⊕ Fin (n + 1) → K} (h1 : epV n v = epV n w)
    (h2 : v (.inl 0) = w (.inl 0)) (h3 : v (.inr 0) = w (.inr 0)) : v = w := by
  rw [vec_decomp n v, vec_decomp n w, h1, h2, h3]

theorem Q_sub_P (n : ℕ) (a b : Fin n ⊕ Fin n → K) (c : K) :
    StatedQuadPlus n K (a - c • b) =
      StatedQuadPlus n K a + c ^ 2 * StatedQuadPlus n K b - c * Bp n a b := by
  have h := Q_add_Bp n a ((-c) • b)
  rw [Bp_smul_right, Q_smul_P] at h
  rw [sub_eq_add_neg, ← neg_smul, h]; ring

theorem mulVec_f0P_f (n : ℕ) (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) :
    (M *ᵥ f0P n) (.inr 0) = M (.inr 0) (.inr 0) := by
  simp [f0P, Matrix.mulVec_single_one]

theorem levi_dec_vec (n : ℕ) (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K)
    (hM : ∀ v, StatedQuadPlus (n + 1) K (M *ᵥ v) = StatedQuadPlus (n + 1) K v)
    (hp : M (.inr 0) (.inr 0) = 1) (g' : GL (Fin n ⊕ Fin n) K)
    (hg' : (g' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = schurP n M) :
    ∃ y w : Fin n ⊕ Fin n → K, ∀ v, M *ᵥ v =
      eP n (e0P n) (extV n y) (eP n (f0P n) (extV n w) ((embGLP n g' : Matrix _ _ K) *ᵥ v)) := by
  have hB : ∀ u v, Bp (n + 1) (M *ᵥ u) (M *ᵥ v) = Bp (n + 1) u v := by
    intro u v
    have h := hM (u + v)
    rw [Matrix.mulVec_add, Q_add_Bp, Q_add_Bp, hM u, hM v] at h
    linear_combination h
  set Tf := M *ᵥ f0P n with hTf
  set Te := M *ᵥ e0P n with hTe
  set y := epV n Tf with hy
  set m := epV n Te with hm
  set φ := Te (.inr 0) with hφ
  set ε := Te (.inl 0) with hε
  have hpiv : Tf (.inr 0) = 1 := by rw [hTf, mulVec_f0P_f, hp]
  have hQf0 : StatedQuadPlus (n + 1) K (f0P n) = 0 := by
    rw [Q_split_P, f0P_e, zero_mul, zero_add, epV_f0P]
    simp [StatedQuadPlus, CFSG.MatrixModel.plusQuadCore]
  have hQe0 : StatedQuadPlus (n + 1) K (e0P n) = 0 := by
    rw [Q_split_P, e0P_f, mul_zero, zero_add, epV_e0P]
    simp [StatedQuadPlus, CFSG.MatrixModel.plusQuadCore]
  have hTfe : Tf (.inl 0) = - StatedQuadPlus n K y := by
    have := hM (f0P n)
    rw [hQf0, ← hTf, Q_split_P, hpiv] at this
    linear_combination this
  have h1 : ε - φ * StatedQuadPlus n K y + Bp n m y = 1 := by
    have := hB (e0P n) (f0P n)
    rw [← hTe, ← hTf, Bp_split, Bp_f0_right, e0P_e, hpiv, hTfe] at this
    simp only [← hy, ← hm, ← hφ, ← hε] at this
    linear_combination this
  have h2 : ε * φ + StatedQuadPlus n K m = 0 := by
    have := hM (e0P n)
    rw [hQe0, ← hTe, Q_split_P] at this
    linear_combination this
  -- the vector `w`
  set Qy := StatedQuadPlus n K y with hQy
  set w : Fin n ⊕ Fin n → K := m - φ • y with hw
  have hQw : StatedQuadPlus n K w = - φ := by
    rw [hw, Q_sub_P]
    -- Q m + φ² Qy - φ B(m,y) = -φ, using h1, h2
    have e1 : ε = 1 + φ * Qy - Bp n m y := by linear_combination h1
    rw [e1] at h2
    linear_combination h2
  have hε' : ε = 1 - Bp n w y - φ * Qy := by
    have e1 : Bp n w y = Bp n m y - 2 * φ * Qy := by
      rw [hw, Bp_sub_left, Bp_smul_left, Bp_self]; ring
    rw [e1]; linear_combination h1
  have hS : ∀ x, epV n (M *ᵥ extV n x) =
      schurP n M *ᵥ x + ((M *ᵥ extV n x) (.inr 0)) • y := by
    intro x
    obtain ⟨k1, -⟩ := schur_key n M hp x
    funext i
    have := k1 i
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    have e : (M *ᵥ (Pi.single (.inr 0) 1 : Fin (n + 1) ⊕ Fin (n + 1) → K)) (epsP n i) = y i := rfl
    rw [e] at this
    simp only [epV, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination this
  have hdc : ∀ x, (M *ᵥ extV n x) (.inl 0) =
        - Bp n (schurP n M *ᵥ x) y - (M *ᵥ extV n x) (.inr 0) * Qy ∧
      (M *ᵥ extV n x) (.inr 0) = - Bp n (schurP n M *ᵥ x) w := by
    intro x
    set s := schurP n M *ᵥ x with hs
    set c := (M *ᵥ extV n x) (.inr 0) with hc
    set d := (M *ᵥ extV n x) (.inl 0) with hd
    have e3 := hB (extV n x) (f0P n)
    rw [← hTf, Bp_f0_right, extV_e, Bp_split, hpiv, hTfe, hS x] at e3
    have e4 := hB (extV n x) (e0P n)
    rw [← hTe, Bp_e0_right, extV_f, Bp_split, hS x] at e4
    simp only [← hy, ← hm, ← hφ, ← hε, ← hs, ← hc, ← hd] at e3 e4
    rw [Bp_add_left, Bp_smul_left, Bp_self] at e3
    rw [Bp_add_left, Bp_smul_left] at e4
    have hd' : d = - Bp n s y - c * Qy := by linear_combination e3
    refine ⟨hd', ?_⟩
    have e5 : Bp n s w = Bp n s m - φ * Bp n s y := by
      rw [hw, Bp_sub_right, Bp_smul_right]
    rw [e5]
    rw [Bp_comm n y m] at e4
    rw [hd'] at e4
    linear_combination e4 - c * h1
  refine ⟨y, w, fun v => ?_⟩
  set x := epV n v with hx
  set s := schurP n M *ᵥ x with hs
  have hm' : m = w + φ • y := by rw [hw]; module
  have hMv : M *ᵥ v = M *ᵥ extV n x + v (.inl 0) • Te + v (.inr 0) • Tf := by
    conv_lhs => rw [vec_decomp n v]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rfl
  have hEv : (embGLP n g' : Matrix _ _ K) *ᵥ v =
      extV n s + v (.inl 0) • e0P n + v (.inr 0) • f0P n := by
    conv_lhs => rw [vec_decomp n v]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      embGLP_mulVec_extV, hg']
    have h3 : (embGLP n g' : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ
        (Pi.single (.inl 0) 1 : Fin (n + 1) ⊕ Fin (n + 1) → K) = Pi.single (.inl 0) 1 :=
      embGLP_mulVec_e0 n g'
    have h4 : (embGLP n g' : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ
        (Pi.single (.inr 0) 1 : Fin (n + 1) ⊕ Fin (n + 1) → K) = Pi.single (.inr 0) 1 :=
      embGLP_mulVec_f0 n g'
    rw [h3, h4]
    rfl
  obtain ⟨hdd, hcc⟩ := hdc x
  set c := (M *ᵥ extV n x) (.inr 0) with hc
  set d := (M *ᵥ extV n x) (.inl 0) with hd
  -- coordinates of the inner vector
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = (embGLP n g' : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ v := ⟨_, rfl⟩
  rw [← hu1]
  rw [← hu1] at hEv
  have u1ε : epV n u1 = s := by
    rw [hEv]; simp [epV_add, epV_smul, epV_extV, epV_e0P, epV_f0P]
  have u1e : u1 (.inl 0) = v (.inl 0) := by
    rw [hEv]; simp [extV_e, e0P_e, f0P_e]
  have u1f : u1 (.inr 0) = v (.inr 0) := by
    rw [hEv]; simp [extV_f, e0P_f, f0P_f]
  apply vec_ext
  · rw [hMv, epV_eP_e0', epV_eP_f0, eP_f0_f, u1ε, u1e, u1f]
    simp only [epV_add, epV_smul, hS x, ← hc]
    have e1 : epV n Tf = y := rfl
    have e2 : epV n Te = m := rfl
    rw [e1, e2, hcc, hQw, hm']
    module
  · rw [hMv, eP_e0_e, epV_eP_f0, eP_f0_f, eP_f0_e, u1ε, u1e, u1f]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hTfe, ← hd, ← hε]
    rw [Bp_add_left, Bp_smul_left, hQw]
    linear_combination hdd + v (.inl 0) * hε' - Qy * hcc
  · rw [hMv, eP_e0_f, eP_f0_f, u1ε, u1f, u1e]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpiv, ← hc, ← hφ]
    rw [hcc, hQw]; ring

end CFSG.LeanEval.Ore
