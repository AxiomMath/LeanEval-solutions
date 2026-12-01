module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.U3.Lin

/-!
# Unip3: layer action of the slot automorphisms
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- `τ^ε` on a layer vector (`ε ≤ 1`). -/
@[expose] noncomputable def Tpow (n : ℕ) (K : Type) [Field K] (ε j : ℕ) (v : ℕ → K) : ℕ → K :=
  if ε = 0 then v else Tv n K j v

/-- The layer action of `conj(diag η) · σ · τ^ε` at level `j`. -/
@[expose] noncomputable def actv (η : Fin n → Kˣ) (σ : K ≃+* K) (ε j : ℕ) (v : ℕ → K) (a : ℕ) : K :=
  mD η j a * σ (Tpow n K ε j v a)

/-- The slot automorphism. -/
@[expose] noncomputable def u3_bet (n : ℕ) (K : Type) [Field K] (u : SL n K) (η : Fin n → Kˣ)
    (σ : K ≃+* K) (ε : ℕ) : MulAut (SL n K) :=
  MulAut.conj u * slConjD η * (slFld σ * slTau n K ^ ε)

theorem bet_apply (u : SL n K) (η : Fin n → Kˣ) (σ : K ≃+* K) (ε : ℕ) (g : SL n K) :
    u3_bet n K u η σ ε g = MulAut.conj u (slConjD η (slFld σ ((slTau n K ^ ε) g))) := by
  simp [u3_bet, MulAut.mul_apply]

theorem hat_mem {m : ℕ} (η : Fin n → Kˣ) (σ : K ≃+* K) (ε : ℕ) {g : SL n K} (hg : g ∈ Ulay n K m) :
    slConjD η (slFld σ ((slTau n K ^ ε) g)) ∈ Ulay n K m := by
  refine slConjD_mem_Ulay _ _ _ (slFld_mem_Ulay _ _ _ ?_)
  induction ε with
  | zero => simpa using hg
  | succ e ih =>
    rw [pow_succ', MulAut.mul_apply]
    exact slTau_mem_Ulay _ _ ih

theorem L2_hat {k : ℕ} (hk : 2 ≤ k) (η : Fin n → Kˣ) (σ : K ≃+* K) {ε : ℕ} (hε : ε ≤ 1)
    {g : SL n K} (hg : g ∈ Ulay n K k) :
    L2 n K k (slConjD η (slFld σ ((slTau n K ^ ε) g))) =
      (actv η σ ε k (L2 n K k g).1, actv η σ ε (k + 1) (L2 n K k g).2) := by
  have hτ : L2 n K k ((slTau n K ^ ε) g) =
      (Tpow n K ε k (L2 n K k g).1, Tpow n K ε (k + 1) (L2 n K k g).2) := by
    interval_cases ε
    · simp [Tpow]
    · simp only [pow_one, Tpow]
      rw [L2_tau hk hg]; simp
  rw [L2_conjD hk, L2_fld hk, hτ]
  exact Prod.ext rfl rfl

theorem L2_bet_one {k : ℕ} (hk : 2 ≤ k) (η : Fin n → Kˣ) (σ : K ≃+* K) {ε : ℕ} (hε : ε ≤ 1)
    {g : SL n K} (hg : g ∈ Ulay n K k) :
    L2 n K k (u3_bet n K 1 η σ ε g) =
      (actv η σ ε k (L2 n K k g).1, actv η σ ε (k + 1) (L2 n K k g).2) := by
  rw [bet_apply]
  simp only [map_one, MulAut.one_apply]
  exact L2_hat hk η σ hε hg

theorem L2_bet_uS {k : ℕ} (hk : 2 ≤ k) (η : Fin n → Kˣ) (σ : K ≃+* K) {ε : ℕ} (hε : ε ≤ 1)
    {g : SL n K} (hg : g ∈ Ulay n K k) :
    L2 n K k (u3_bet n K (uS n K) η σ ε g) =
      (actv η σ ε k (L2 n K k g).1, fun a => actv η σ ε (k + 1) (L2 n K k g).2 a +
        Du n K k (actv η σ ε k (L2 n K k g).1) a) := by
  have hh := L2_hat hk η σ hε hg
  rw [bet_apply, L2_conjU hk (hat_mem η σ ε hg), hh]
  have h1 : u3_lay n K k (((slConjD η (slFld σ ((slTau n K ^ ε) g)) : SL n K) :
      Matrix (Fin n) (Fin n) K) - 1) = actv η σ ε k (L2 n K k g).1 :=
    congrArg Prod.fst (L2_hat hk η σ hε hg)
  rw [h1]

end NikolovSegal.Quasisimple.LargeField.A
