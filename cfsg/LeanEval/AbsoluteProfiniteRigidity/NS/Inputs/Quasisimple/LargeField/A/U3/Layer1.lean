module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.U3.Hat
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.U3.Pat

/-!
# Unip3: square of the layer action on the diagonal pattern
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- The diagonal element `diag(lu^{e_x})`. -/
@[expose] def etaF (n : ℕ) (lu : Kˣ) : Fin n → Kˣ := fun x => lu ^ (epat n x.val)

theorem mD_etaF (lu : Kˣ) {k a : ℕ} (h : a + k < n) :
    mD (etaF n lu) k a = (lu : K) ^ (epat n a - epat n (a + k)) := by
  unfold mD etaF
  rw [dif_pos h]
  simp only [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val]
  rw [zpow_sub₀ lu.ne_zero, div_eq_mul_inv]

theorem mD_out (η : Fin n → Kˣ) {k a : ℕ} (h : ¬ a + k < n) : mD η k a = 0 := by
  simp [mD, h]

theorem actv_out (η : Fin n → Kˣ) (σ : K ≃+* K) (ε k : ℕ) (v : ℕ → K) {a : ℕ} (h : ¬ a + k < n) :
    actv η σ ε k v a = 0 := by
  simp [actv, mD_out η h]

theorem Tv_out (j : ℕ) (v : ℕ → K) {a : ℕ} (h : ¬ a + j < n) : Tv n K j v a = 0 := by
  simp [Tv, h]

/-- The sign in `Tv`. -/
@[expose] noncomputable def cT (n : ℕ) (K : Type) [Field K] (k a : ℕ) : K :=
  if h : a + k < n then -(wsg n K (Fin.rev ⟨a, by omega⟩) * wsg n K (Fin.rev ⟨a + k, h⟩)) else 0

theorem Tv_eq (k : ℕ) (v : ℕ → K) (a : ℕ) (h : a + k < n) :
    Tv n K k v a = cT n K k a * v (n - 1 - k - a) := by
  simp [Tv, cT, h]

theorem wsg_pm (c : Fin n) : wsg n K c = 1 ∨ wsg n K c = -1 := by
  have h := wsg_mul_self (n := n) (K := K) c
  have : (wsg n K c - 1) * (wsg n K c + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · left; exact sub_eq_zero.1 h1
  · right; exact eq_neg_of_add_eq_zero_left h1

theorem cT_pm (k a : ℕ) (h : a + k < n) : cT n K k a = 1 ∨ cT n K k a = -1 := by
  unfold cT
  rw [dif_pos h]
  rcases wsg_pm (n := n) (K := K) (Fin.rev ⟨a, by omega⟩) with h1 | h1 <;>
    rcases wsg_pm (n := n) (K := K) (Fin.rev ⟨a + k, h⟩) with h2 | h2 <;> simp [h1, h2]

theorem cT_map (σ : K ≃+* K) (k a : ℕ) : σ (cT n K k a) = cT n K k a := by
  by_cases h : a + k < n
  · rcases cT_pm (n := n) (K := K) k a h with h1 | h1 <;> rw [h1] <;> simp
  · simp [cT, h]

theorem actv_add (η : Fin n → Kˣ) (σ : K ≃+* K) (ε k : ℕ) (v w : ℕ → K) :
    actv η σ ε k (v + w) = actv η σ ε k v + actv η σ ε k w := by
  funext a
  unfold actv Tpow
  split_ifs with h
  · simp [mul_add]
  · simp only [Tv, Pi.add_apply]
    split_ifs <;> simp [mul_add]

theorem actv_trk (η : Fin n → Kˣ) (σ : K ≃+* K) (ε k : ℕ) (v : ℕ → K) :
    actv η σ ε k (trk n K k v) = actv η σ ε k v := by
  funext a
  by_cases h : a + k < n
  · unfold actv Tpow
    split_ifs with h0
    · simp [trk, h]
    · rw [Tv_eq k _ a h, Tv_eq k _ a h]
      simp [trk, show n - 1 - k - a + k < n by omega]
  · rw [actv_out η σ ε k _ h, actv_out η σ ε k _ h]

theorem actv_zero (η : Fin n → Kˣ) (σ : K ≃+* K) (ε k : ℕ) : actv η σ ε k (0 : ℕ → K) = 0 := by
  funext a
  unfold actv Tpow
  split_ifs with h
  · simp
  · simp [Tv]

theorem epat_d_rev (k a : ℕ) (h : a + k < n) :
    epat n (n - 1 - k - a) - epat n (n - 1 - k - a + k) = epat n a - epat n (a + k) := by
  have h1 := epat_rev n (a + k) h
  have h2 := epat_rev n a (by omega)
  have e1 : n - 1 - k - a = n - 1 - (a + k) := by omega
  have e2 : n - 1 - (a + k) + k = n - 1 - a := by omega
  rw [e1, e2]
  omega

theorem A2_formula (lu : Kˣ) (σ : K ≃+* K) {ε : ℕ} (k : ℕ) (hodd : k % 2 = 1) (v : ℕ → K) {a : ℕ}
    (h : a + k < n) :
    actv (etaF n lu) σ ε k (actv (etaF n lu) σ ε k v) a =
      (if ε = 0 then 1 else cT n K k a * cT n K k (n - 1 - k - a)) *
        (((lu : K) * σ lu) ^ (epat n a - epat n (a + k))) * σ (σ (v a)) := by
  have hp : n - 1 - k - a + k < n := by omega
  have hpp : n - 1 - k - (n - 1 - k - a) = a := by omega
  have hd := epat_d_rev (n := n) k a h
  unfold actv Tpow
  by_cases hε : ε = 0
  · simp only [hε, if_true]
    rw [mD_etaF lu h]
    simp only [map_mul, map_zpow₀, mul_zpow]
    ring
  · simp only [hε, if_false]
    rw [Tv_eq k _ a h, Tv_eq k v _ hp, hpp, mD_etaF lu h, mD_etaF lu hp, hd]
    simp only [map_mul, cT_map, map_zpow₀, mul_zpow]
    ring

end NikolovSegal.Quasisimple.LargeField.A
