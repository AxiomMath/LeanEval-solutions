module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Alt.Invol
public import Mathlib.Data.ZMod.Basic

/-! # The Klein-group model (helper for node `pw-alt`)

On `ZMod s × K` (`K = (ℤ/2)²`, `s` odd) let `t (i, u) = (i + 1, u)` and
`vperm a (i, u) = (i, u + a i)`.  If `∑ aᵢ = 0` then `vperm a = b t b⁻¹ t⁻¹` for some `b = vperm c`,
so `vperm a` is a product of two `q`-th powers when `gcd (s, q) = 1`. -/

public section

namespace NikolovSegal.PowerWidth

open Equiv Equiv.Perm

/-- The Klein four-group. -/
abbrev Kl : Type := ZMod 2 × ZMod 2

theorem Kl.add_self (x : Kl) : x + x = 0 := by revert x; decide

section model

variable (s : ℕ) [NeZero s]

/-- `(i, u) ↦ (i, u + a i)`. -/
@[expose] def vperm (a : ZMod s → Kl) : Perm (ZMod s × Kl) where
  toFun p := (p.1, p.2 + a p.1)
  invFun p := (p.1, p.2 - a p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- `(i, u) ↦ (i + 1, u)`. -/
@[expose] def tperm : Perm (ZMod s × Kl) := Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl _)

variable {s}

@[simp] theorem vperm_apply (a : ZMod s → Kl) (p : ZMod s × Kl) :
    vperm s a p = (p.1, p.2 + a p.1) := rfl

@[simp] theorem tperm_apply (p : ZMod s × Kl) : tperm s p = (p.1 + 1, p.2) := rfl

theorem vperm_mul (a b : ZMod s → Kl) : vperm s a * vperm s b = vperm s (a + b) := by
  ext p <;> simp <;> ring

theorem vperm_zero : vperm s 0 = 1 := by ext p <;> simp

theorem vperm_inv (a : ZMod s → Kl) : (vperm s a)⁻¹ = vperm s a := by
  rw [inv_eq_iff_mul_eq_one, vperm_mul]
  convert vperm_zero (s := s) using 2
  ext i <;> simp [Kl.add_self]

theorem vperm_mul_self (a : ZMod s → Kl) : vperm s a * vperm s a = 1 := by
  rw [← inv_eq_iff_mul_eq_one, vperm_inv]

theorem vperm_inj {a b : ZMod s → Kl} (h : vperm s a = vperm s b) : a = b := by
  ext i : 1
  have := congrArg (fun v => (v (i, 0)).2) h
  simpa using this

theorem tperm_conj (a : ZMod s → Kl) :
    tperm s * vperm s a * (tperm s)⁻¹ = vperm s (fun i => a (i - 1)) := by
  ext p <;> simp [Equiv.Perm.mul_apply, tperm, sub_eq_add_neg]

theorem tperm_pow (k : ℕ) (p : ZMod s × Kl) : (tperm s ^ k) p = (p.1 + k, p.2) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_apply, tperm_apply, ih]; simp; ring

theorem tperm_pow_self : tperm s ^ s = 1 := by
  ext p <;> simp [tperm_pow]

theorem support_vperm (a : ZMod s → Kl) :
    (vperm s a).support.card = 4 * (Finset.univ.filter fun i => a i ≠ 0).card := by
  have : (vperm s a).support = (Finset.univ.filter fun i => a i ≠ 0) ×ˢ Finset.univ := by
    ext ⟨i, u⟩
    simp
  rw [this, Finset.card_product]
  simp [mul_comm]

/-- The subgroup `{vperm a | ∑ a = 0}`. -/
@[expose] def Vsub : Subgroup (Perm (ZMod s × Kl)) where
  carrier := {v | ∃ c : ZMod s → Kl, ∑ i, c i = 0 ∧ v = vperm s c}
  mul_mem' := by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    exact ⟨c + d, by simp [Finset.sum_add_distrib, hc, hd], vperm_mul c d⟩
  one_mem' := ⟨0, by simp, vperm_zero.symm⟩
  inv_mem' := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨c, hc, vperm_inv c⟩

theorem const_of_shift {a : ZMod s → Kl} (h : ∀ i, a (i + 1) = a i) : ∀ i, a i = a 0 := by
  have : ∀ n : ℕ, a (n : ZMod s) = a 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, h, ih]
  intro i
  simpa using this i.val

theorem sum_const_odd (hs : Odd s) (x : Kl) : ∑ _i : ZMod s, x = x := by
  obtain ⟨j, hj⟩ := hs
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, hj, add_nsmul, mul_nsmul', one_nsmul,
    two_nsmul, Kl.add_self]
  simp

theorem vperm_fpf (hs : Odd s) : ∀ v ∈ Vsub (s := s), tperm s * v = v * tperm s → v = 1 := by
  rintro _ ⟨c, hc, rfl⟩ hcomm
  have h1 : ∀ i, c (i + 1) = c i := by
    intro i
    have := congrArg (fun w : Perm (ZMod s × Kl) => (w (i, 0)).2) hcomm
    simpa [Equiv.Perm.mul_apply] using this.symm
  have h2 := const_of_shift h1
  have : c = fun _ => c 0 := funext h2
  rw [this, sum_const_odd hs] at hc
  rw [this, hc]
  exact vperm_zero

theorem tperm_normalizes : ∀ v ∈ Vsub (s := s), tperm s * v * (tperm s)⁻¹ ∈ Vsub (s := s) := by
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨fun i => c (i - 1), ?_, tperm_conj c⟩
  rw [← hc]
  exact Fintype.sum_equiv (Equiv.subRight 1) _ _ (fun _ => rfl)

theorem vperm_eq_comm (hs : Odd s) {a : ZMod s → Kl} (ha : ∑ i, a i = 0) :
    ∃ c : ZMod s → Kl, ∑ i, c i = 0 ∧
      vperm s a = vperm s c * tperm s * (vperm s c)⁻¹ * (tperm s)⁻¹ := by
  obtain ⟨b, ⟨c, hc, rfl⟩, hb⟩ := fpf_surj (Vsub (s := s)) (tperm s) tperm_normalizes
    (vperm_fpf hs) (vperm s a) ⟨a, ha, rfl⟩
  exact ⟨c, hc, hb⟩

end model

section transport

variable {α : Type*} [Fintype α] [DecidableEq α] {q h h₁ h₂ : ℕ}

/-- `σ` is an even permutation which is a product of `h` `q`-th powers of even permutations. -/
@[expose] def IsPowProdA (q h : ℕ) (σ : Perm α) : Prop :=
  ∃ hσ : σ ∈ alternatingGroup α, IsPowProd q h (⟨σ, hσ⟩ : alternatingGroup α)

theorem IsPowProdA.even {σ : Perm α} (hσ : IsPowProdA q h σ) : σ ∈ alternatingGroup α := hσ.1

theorem IsPowProdA.mul {σ τ : Perm α} (hσ : IsPowProdA q h₁ σ) (hτ : IsPowProdA q h₂ τ) :
    IsPowProdA q (h₁ + h₂) (σ * τ) := by
  obtain ⟨h1, p1⟩ := hσ
  obtain ⟨h2, p2⟩ := hτ
  exact ⟨mul_mem h1 h2, p1.mul p2⟩

theorem IsPowProdA.mono {σ : Perm α} (hh : h₁ ≤ h₂) (hσ : IsPowProdA q h₁ σ) :
    IsPowProdA q h₂ σ :=
  ⟨hσ.1, hσ.2.mono hh⟩

theorem IsPowProdA.one (q : ℕ) : IsPowProdA q 0 (1 : Perm α) :=
  ⟨one_mem _, IsPowProd.one q⟩

theorem IsPowProdA.conj {σ : Perm α} (hσ : IsPowProdA q h σ) (g : Perm α) :
    IsPowProdA q h (g * σ * g⁻¹) := by
  obtain ⟨h1, p1⟩ := hσ
  refine ⟨?_, ?_⟩
  · exact Subgroup.Normal.conj_mem inferInstance _ h1 g
  · have := p1.of_mulEquiv (MulAut.conjNormal (H := alternatingGroup α) g)
    convert this using 1
    apply Subtype.ext
    simp [MulAut.conjNormal_apply]

theorem IsPowProdA.of_isConj {σ τ : Perm α} (hc : IsConj σ τ) (hσ : IsPowProdA q h σ) :
    IsPowProdA q h τ := by
  obtain ⟨g, hg⟩ := isConj_iff.1 hc
  rw [← hg]
  exact hσ.conj _

open scoped Classical in
/-- Transport along an embedding. -/
@[expose] noncomputable def embHom {s : ℕ} [NeZero s] (e : ZMod s × Kl ↪ α) :
    Perm (ZMod s × Kl) →* Perm α :=
  Perm.extendDomainHom (Equiv.ofInjective e e.injective)

variable {s : ℕ} [NeZero s]

theorem sign_embHom (e : ZMod s × Kl ↪ α) (x : Perm (ZMod s × Kl)) :
    sign (embHom e x) = sign x := by
  classical
  exact sign_extendDomain x _

theorem support_card_embHom (e : ZMod s × Kl ↪ α) (x : Perm (ZMod s × Kl)) :
    (embHom e x).support.card = x.support.card := by
  classical
  exact card_support_extend_domain _

theorem sign_tperm (hs : Odd s) : sign (tperm s) = 1 := by
  have h := congrArg sign (tperm_pow_self (s := s))
  rw [map_pow, map_one] at h
  rcases Int.units_eq_one_or (sign (tperm s)) with h1 | h1
  · exact h1
  · rw [h1, hs.neg_one_pow] at h
    exact absurd h (by decide)

theorem sign_vperm (a : ZMod s → Kl) : sign (vperm s a) = 1 := by
  rw [sign_eq_one_iff_of_mul_self (vperm_mul_self a), support_vperm]
  exact Dvd.intro _ rfl

theorem isPowProdA_embHom_vperm (hs : Odd s) {q : ℕ} (hq : Nat.Coprime s q)
    (e : ZMod s × Kl ↪ α) {a : ZMod s → Kl} (ha : ∑ i, a i = 0) :
    IsPowProdA q 2 (embHom e (vperm s a)) := by
  obtain ⟨c, hc, heq⟩ := vperm_eq_comm hs ha
  have hB : embHom e (vperm s c) ∈ alternatingGroup α := by
    rw [mem_alternatingGroup, sign_embHom, sign_vperm]
  have hT : embHom e (tperm s) ∈ alternatingGroup α := by
    rw [mem_alternatingGroup, sign_embHom, sign_tperm hs]
  have hTs : (⟨embHom e (tperm s), hT⟩ : alternatingGroup α) ^ s = 1 := by
    apply Subtype.ext
    simp [← map_pow, tperm_pow_self]
  have hord : Nat.Coprime (orderOf (⟨embHom e (tperm s), hT⟩ : alternatingGroup α)) q :=
    Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hTs) hq
  have hA : embHom e (vperm s a) ∈ alternatingGroup α := by
    rw [mem_alternatingGroup, sign_embHom, sign_vperm]
  refine ⟨hA, ?_⟩
  have key := isPowProd_two_conj_mul_inv hord (⟨embHom e (vperm s c), hB⟩ : alternatingGroup α)
  convert key using 1
  apply Subtype.ext
  simp [heq]

end transport

end NikolovSegal.PowerWidth
