module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A.U3.Mat

/-!
# Unip3: action of the standard automorphisms on layer data
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- Multiplier of `conj(diag η)` on the entry `(a, a + j)`. -/
@[expose] noncomputable def mD (η : Fin n → Kˣ) (j a : ℕ) : K :=
  if h : a + j < n then ((η ⟨a, by omega⟩ : Kˣ) : K) * (((η ⟨a + j, h⟩)⁻¹ : Kˣ) : K) else 0

/-- The action of `τ` on a layer vector at level `j`. -/
@[expose] noncomputable def Tv (n : ℕ) (K : Type) [Field K] (j : ℕ) (v : ℕ → K) (a : ℕ) : K :=
  if h : a + j < n then
    -(wsg n K (Fin.rev ⟨a, by omega⟩) * wsg n K (Fin.rev ⟨a + j, h⟩)) * v (n - 1 - j - a)
  else 0

theorem lay_apply_of_lt (j : ℕ) (A : Matrix (Fin n) (Fin n) K) (a : ℕ) (h : a + j < n) :
    u3_lay n K j A a = A ⟨a, by omega⟩ ⟨a + j, h⟩ := by
  simp [u3_lay, h]

theorem lay_apply_of_ge (j : ℕ) (A : Matrix (Fin n) (Fin n) K) (a : ℕ) (h : ¬ a + j < n) :
    u3_lay n K j A a = 0 := by
  simp [u3_lay, h]

theorem sub_one_apply_of_lt {j : ℕ} (hj : 1 ≤ j) (A : Matrix (Fin n) (Fin n) K) (a : ℕ)
    (h : a + j < n) :
    u3_lay n K j (A - 1) a = A ⟨a, by omega⟩ ⟨a + j, h⟩ := by
  rw [lay_apply_of_lt j _ a h, Matrix.sub_apply, Matrix.one_apply_ne (by
    intro h'; rw [Fin.mk.injEq] at h'; omega), sub_zero]

theorem L2_conjD {k : ℕ} (hk : 2 ≤ k) (η : Fin n → Kˣ) (g : SL n K) :
    L2 n K k (slConjD η g) = (fun a => mD η k a * (L2 n K k g).1 a,
      fun a => mD η (k + 1) a * (L2 n K k g).2 a) := by
  have key : ∀ j : ℕ, 1 ≤ j → ∀ a : ℕ, u3_lay n K j
      (((slConjD η g : SL n K) : Matrix (Fin n) (Fin n) K) - 1) a =
      mD η j a * u3_lay n K j ((g : Matrix (Fin n) (Fin n) K) - 1) a := by
    intro j hj a
    by_cases h : a + j < n
    · rw [sub_one_apply_of_lt hj _ a h, sub_one_apply_of_lt hj _ a h, slConjD_apply]
      simp only [mD, dif_pos h]
      ring
    · rw [lay_apply_of_ge j _ a h, lay_apply_of_ge j _ a h]
      simp [mD, h]
  unfold L2
  exact Prod.ext (funext (key k (by omega))) (funext (key (k + 1) (by omega)))

theorem L2_fld {k : ℕ} (hk : 2 ≤ k) (σ : K ≃+* K) (g : SL n K) :
    L2 n K k (slFld σ g) = (fun a => σ ((L2 n K k g).1 a), fun a => σ ((L2 n K k g).2 a)) := by
  have key : ∀ j : ℕ, 1 ≤ j → ∀ a : ℕ, u3_lay n K j
      (((slFld σ g : SL n K) : Matrix (Fin n) (Fin n) K) - 1) a =
      σ (u3_lay n K j ((g : Matrix (Fin n) (Fin n) K) - 1) a) := by
    intro j hj a
    by_cases h : a + j < n
    · rw [sub_one_apply_of_lt hj _ a h, sub_one_apply_of_lt hj _ a h, slFld_apply]
    · rw [lay_apply_of_ge j _ a h, lay_apply_of_ge j _ a h]
      simp
  unfold L2
  exact Prod.ext (funext (key k (by omega))) (funext (key (k + 1) (by omega)))

theorem lay_tau {j : ℕ} (hj : 1 ≤ j) (g : SL n K) (a : ℕ) :
    u3_lay n K j (((slTau n K g : SL n K) : Matrix (Fin n) (Fin n) K) - 1) a =
      if h : a + j < n then
        (wsg n K (Fin.rev ⟨a, by omega⟩) * wsg n K (Fin.rev ⟨a + j, h⟩)) *
          u3_lay n K j (((g⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) - 1) (n - 1 - j - a)
      else 0 := by
  by_cases h : a + j < n
  · rw [dif_pos h, sub_one_apply_of_lt hj _ a h]
    have hp : n - 1 - j - a + j < n := by omega
    rw [sub_one_apply_of_lt hj _ _ hp, slTau_val, wconj_entry]
    have e1 : (Fin.rev ⟨a + j, h⟩ : Fin n) = ⟨n - 1 - j - a, by omega⟩ :=
      Fin.ext (by simp [Fin.val_rev]; omega)
    have e2 : (Fin.rev ⟨a, by omega⟩ : Fin n) = ⟨n - 1 - j - a + j, hp⟩ :=
      Fin.ext (by simp [Fin.val_rev]; omega)
    rw [e1, e2]
    ring
  · rw [dif_neg h, lay_apply_of_ge j _ a h]

theorem L2_tau {k : ℕ} (hk : 2 ≤ k) {g : SL n K} (hg : g ∈ Ulay n K k) :
    L2 n K k (slTau n K g) = (Tv n K k (L2 n K k g).1, Tv n K (k + 1) (L2 n K k g).2) := by
  have hinv := L2_inv hk hg
  unfold L2 at hinv ⊢
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hinv
  simp only [Prod.fst_neg, Prod.snd_neg] at h1 h2
  refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
  · dsimp only
    rw [lay_tau (by omega : 1 ≤ k)]
    simp only [Tv]
    split_ifs with h
    · rw [h1]; simp
    · rfl
  · dsimp only
    rw [lay_tau (by omega : 1 ≤ k + 1)]
    simp only [Tv]
    split_ifs with h
    · rw [h2]; simp
    · rfl


/-! ### The element `u = 1 + S` (all superdiagonal entries `1`) -/

theorem Bmat_zero (k : ℕ) : Bmat n K k (0 : ℕ → K) = 0 := by
  ext a b; simp [Bmat_apply]

theorem Pel_mem_Ulay {k : ℕ} (hk : 1 ≤ k) (p q : ℕ → K) : Pel k hk p q ∈ Ulay n K k := by
  rw [dist_one_sub, max_eq_left hk, Pel_val]
  have : (1 + Bmat n K k p + Bmat n K (k + 1) q - 1 : Matrix (Fin n) (Fin n) K) =
      Bmat n K k p + Bmat n K (k + 1) q := by abel
  rw [this]
  exact (Bmat_dist k p).add ((Bmat_dist (k + 1) q).mono (by omega))

/-- `u = 1 + S`. -/
@[expose] noncomputable def uS (n : ℕ) (K : Type) [Field K] : SL n K :=
  Pel 1 le_rfl (fun _ => 1) 0

theorem uS_val : ((uS n K : SL n K) : Matrix (Fin n) (Fin n) K) = 1 + Bmat n K 1 (fun _ => 1) := by
  rw [uS, Pel_val, Bmat_zero]; simp

theorem uS_mem : uS n K ∈ Uplus n K := Pel_mem_Ulay le_rfl _ _

/-- The difference operator. -/
@[expose] def Du (n : ℕ) (K : Type) [Field K] (k : ℕ) (v : ℕ → K) (a : ℕ) : K :=
  if a + k + 1 < n then v (a + 1) - v a else 0

theorem lay_comm_S {k : ℕ} (hk : 1 ≤ k) (M : Matrix (Fin n) (Fin n) K) (hM : Dist k M) (a : ℕ) :
    u3_lay n K (k + 1) (Bmat n K 1 (fun _ => 1) * M - M * Bmat n K 1 (fun _ => 1)) a =
      Du n K k (u3_lay n K k M) a := by
  by_cases h : a + k + 1 < n
  · rw [lay_apply_of_lt _ _ a (by omega)]
    simp only [Du, if_pos h]
    rw [lay_apply_of_lt k M (a + 1) (by omega), lay_apply_of_lt k M a (by omega)]
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    have h1 : ∑ c : Fin n, Bmat n K 1 (fun _ => 1) ⟨a, by omega⟩ c * M c ⟨a + (k + 1), by omega⟩ =
        M ⟨a + 1, by omega⟩ ⟨a + (k + 1), by omega⟩ := by
      rw [Finset.sum_eq_single ⟨a + 1, by omega⟩]
      · simp [Bmat_apply]
      · intro c _ hc
        simp only [Bmat_apply]
        rw [if_neg (by intro h'; apply hc; exact Fin.ext (by dsimp only at h' ⊢; omega))]
        simp
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have h2 : ∑ c : Fin n, M ⟨a, by omega⟩ c * Bmat n K 1 (fun _ => 1) c ⟨a + (k + 1), by omega⟩ =
        M ⟨a, by omega⟩ ⟨a + k, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨a + k, by omega⟩]
      · simp only [Bmat_apply]
        rw [if_pos (by omega)]
        simp
      · intro c _ hc
        simp only [Bmat_apply]
        rw [if_neg (by intro h'; apply hc; exact Fin.ext (by dsimp only at h' ⊢; omega))]
        simp
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [h1, h2]
    rw [show (⟨a + (k + 1), h⟩ : Fin n) = ⟨a + 1 + k, by omega⟩ from Fin.ext (by dsimp only; omega)]
  · rw [lay_apply_of_ge _ _ a (by omega)]
    simp only [Du, if_neg h]


theorem L2_conjU {k : ℕ} (hk : 2 ≤ k) {g : SL n K} (hg : g ∈ Ulay n K k) :
    L2 n K k (MulAut.conj (uS n K) g) =
      ((L2 n K k g).1, fun a => (L2 n K k g).2 a + Du n K k (u3_lay n K k ((g : Matrix (Fin n) (Fin
          n) K) - 1)) a) := by
  set M : Matrix (Fin n) (Fin n) K := (g : Matrix (Fin n) (Fin n) K) - 1 with hMdef
  have hM : Dist k M := by
    have := (dist_one_sub g k).1 hg
    rwa [max_eq_left (by omega)] at this
  set S : Matrix (Fin n) (Fin n) K := Bmat n K 1 (fun _ => 1) with hSdef
  set u := uS n K with hudef
  set ui : Matrix (Fin n) (Fin n) K := ((u⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) with huidef
  have hu : (u : Matrix (Fin n) (Fin n) K) = 1 + S := uS_val
  have hui : (u : Matrix (Fin n) (Fin n) K) * ui = 1 := coe_mul_inv u
  have hS1 : Dist 1 S := Bmat_dist 1 _
  have hcomm : Dist (k + 1) (S * M - M * S) := by
    have h1 : Dist (1 + k) (S * M) := hS1.mul hM
    have h2 : Dist (k + 1) (M * S) := hM.mul hS1
    rw [add_comm] at h1
    exact h1.sub h2
  have hcorr : Dist (k + 1 + 1) ((S * M - M * S) * (ui - 1)) :=
    hcomm.mul (unip_dist _ (inv_mem uS_mem))
  have key : (((MulAut.conj u g : SL n K)) : Matrix (Fin n) (Fin n) K) - 1 =
      M + (S * M - M * S) + (S * M - M * S) * (ui - 1) := by
    have e1 : S * M - M * S = (u : Matrix (Fin n) (Fin n) K) * M - M *
        (u : Matrix (Fin n) (Fin n) K) := by
      rw [hu]; simp only [add_mul, mul_add, one_mul, mul_one]; abel
    have e2 : (S * M - M * S) * (ui - 1) = (S * M - M * S) * ui - (S * M - M * S) := by
      rw [mul_sub, mul_one]
    rw [e2, e1]
    have e3 : (((MulAut.conj u g : SL n K)) : Matrix (Fin n) (Fin n) K) =
        (u : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K) * ui := by
      rw [MulAut.conj_apply, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    rw [e3, hMdef]
    have e4 : ((u : Matrix (Fin n) (Fin n) K) * ((g : Matrix (Fin n) (Fin n) K) - 1) -
        ((g : Matrix (Fin n) (Fin n) K) - 1) * (u : Matrix (Fin n) (Fin n) K)) * ui =
        (u : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K) * ui - 1 -
          ((g : Matrix (Fin n) (Fin n) K) - 1) := by
      have hA : ∀ A : Matrix (Fin n) (Fin n) K, A * (u : Matrix (Fin n) (Fin n) K) * ui = A :=
        fun A => by rw [mul_assoc, hui, mul_one]
      simp only [sub_mul, mul_sub, hA, hui, mul_one]
    rw [e4]; abel
  unfold L2
  rw [key]
  have hk0 : u3_lay n K k (S * M - M * S) = 0 := lay_of_dist (by omega) hcomm
  have hk1 : u3_lay n K (k + 1) (S * M - M * S) = Du n K k (u3_lay n K k M) :=
    funext fun a => lay_comm_S (by omega) M hM a
  have hz0 : u3_lay n K k ((S * M - M * S) * (ui - 1)) = 0 := lay_of_dist (by omega) hcorr
  have hz1 : u3_lay n K (k + 1) ((S * M - M * S) * (ui - 1)) = 0 := lay_of_dist (by omega) hcorr
  refine Prod.ext ?_ ?_
  · simp only [lay_add, hk0, hz0]; simp; rfl
  · simp only [lay_add, hk1, hz1]; funext a; simp; rfl

end NikolovSegal.Quasisimple.LargeField.A
