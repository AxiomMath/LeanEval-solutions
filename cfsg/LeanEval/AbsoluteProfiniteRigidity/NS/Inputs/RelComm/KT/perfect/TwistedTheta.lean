module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! # The derivative map on `(I → S)^L` and the bijection `Θ` (NS12 Lemma `L2`)

`twAct σ a` is the twisted permutation automorphism of `S^I`; `twDeriv` is `y ↦ ∏ⱼ [yⱼ, gⱼ]`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

open KeyThm

variable {S : Type u} [Group S] {I : Type u} [Fintype I] [DecidableEq I]

/-- Twisted permutation action on `S^I`: `(twAct σ a x) s = a s (x (σ s))`. -/
def twAct (σ : Equiv.Perm I) (a : I → MulAut S) (x : I → S) : I → S := fun s => a s (x (σ s))

/-- `y ↦ ∏ⱼ yⱼ⁻¹ · twAct (σⱼ) (aⱼ) yⱼ` (the image of `y` under `∏ⱼ [yⱼ, gⱼ]`). -/
def twDeriv {L : ℕ} (σ : Fin L → Equiv.Perm I) (a : Fin L → I → MulAut S) (y : Fin L → I → S) :
    I → S :=
  prodFin fun j => (y j)⁻¹ * twAct (σ j) (a j) (y j)

/-- The number of cycles (including fixed points) of a permutation. -/
noncomputable def cycCount (σ : Equiv.Perm I) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) I)

/-- Number of steps along the `σ`-cycle from `s` to its representative `δ s`. -/
private noncomputable def cycDist (σ : Equiv.Perm I) (δ : I → I) (s : I) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, (σ ^ m) s = δ s then Nat.find h else 0

private theorem cycDist_spec (σ : Equiv.Perm I) (δ : I → I) (h1 : ∀ s, σ.SameCycle s (δ s))
    (s : I) : (σ ^ cycDist σ δ s) s = δ s := by
  classical
  have h : ∃ m : ℕ, (σ ^ m) s = δ s := (h1 s).exists_nat_pow_eq
  unfold cycDist
  rw [dif_pos h]
  exact Nat.find_spec h

private theorem cycDist_eq_zero (σ : Equiv.Perm I) (δ : I → I) (h1 : ∀ s, σ.SameCycle s (δ s))
    (s : I) : cycDist σ δ s = 0 ↔ δ s = s := by
  classical
  constructor
  · intro h
    have := cycDist_spec σ δ h1 s
    rw [h] at this; simpa using this.symm
  · intro h
    have hh : ∃ m : ℕ, (σ ^ m) s = δ s := ⟨0, by simp [h]⟩
    unfold cycDist
    rw [dif_pos hh]
    exact Nat.find_eq_zero hh |>.2 (by simp [h])

private theorem cycDist_succ (σ : Equiv.Perm I) (δ : I → I) (h1 : ∀ s, σ.SameCycle s (δ s))
    (h2 : ∀ s, δ (σ s) = δ s) (s : I) (hs : δ s ≠ s) :
    cycDist σ δ s = cycDist σ δ (σ s) + 1 := by
  classical
  have hne : cycDist σ δ s ≠ 0 := fun h => hs ((cycDist_eq_zero σ δ h1 s).1 h)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hsp := cycDist_spec σ δ h1 s
  have hsp' := cycDist_spec σ δ h1 (σ s)
  rw [hm, pow_succ, Equiv.Perm.mul_apply] at hsp
  rw [← h2 s] at hsp
  -- hsp : (σ^m) (σ s) = δ (σ s)... after rewriting
  have hle : cycDist σ δ (σ s) ≤ m := by
    have h : ∃ k : ℕ, (σ ^ k) (σ s) = δ (σ s) := ⟨m, by rw [h2]; rw [h2] at hsp; exact hsp⟩
    unfold cycDist
    rw [dif_pos h]
    exact Nat.find_min' h (by rw [h2]; rw [h2] at hsp; exact hsp)
  have hge : m ≤ cycDist σ δ (σ s) := by
    by_contra hlt
    push Not at hlt
    have hk : (σ ^ (cycDist σ δ (σ s) + 1)) s = δ s := by
      rw [pow_succ, Equiv.Perm.mul_apply, hsp', h2]
    have : cycDist σ δ s ≤ cycDist σ δ (σ s) + 1 := by
      have h : ∃ k : ℕ, (σ ^ k) s = δ s := ⟨_, hk⟩
      unfold cycDist
      rw [dif_pos h]
      exact Nat.find_min' h hk
    omega
  omega

private def cycSolve (σ : Equiv.Perm I) (a : I → MulAut S) (c d : I → S) : ℕ → I → S
  | 0, s => c s
  | m + 1, s => a s (cycSolve σ a c d m (σ s)) * (d s)⁻¹

private theorem cycle_surj (σ : Equiv.Perm I) (a : I → MulAut S) (δ : I → I)
    (h1 : ∀ s, σ.SameCycle s (δ s)) (h2 : ∀ s, δ (σ s) = δ s) (c d : I → S) :
    ∃ y : I → S, (∀ s, δ s = s → y s = c s) ∧
      ∀ s, δ s ≠ s → (y s)⁻¹ * a s (y (σ s)) = d s := by
  refine ⟨fun s => cycSolve σ a c d (cycDist σ δ s) s, ?_, ?_⟩
  · intro s hs
    simp only [(cycDist_eq_zero σ δ h1 s).2 hs, cycSolve]
  · intro s hs
    simp only [cycDist_succ σ δ h1 h2 s hs, cycSolve]
    group

private theorem cycle_inj (σ : Equiv.Perm I) (a : I → MulAut S) (δ : I → I)
    (h1 : ∀ s, σ.SameCycle s (δ s)) (h2 : ∀ s, δ (σ s) = δ s) (y y' : I → S)
    (hc : ∀ s, δ s = s → y s = y' s)
    (hd : ∀ s, δ s ≠ s → (y s)⁻¹ * a s (y (σ s)) = (y' s)⁻¹ * a s (y' (σ s))) : y = y' := by
  have key : ∀ n s, cycDist σ δ s = n → y s = y' s := by
    intro n
    induction n with
    | zero => intro s hs; exact hc s ((cycDist_eq_zero σ δ h1 s).1 hs)
    | succ n ih =>
      intro s hs
      have hne : δ s ≠ s := fun h => by
        have := (cycDist_eq_zero σ δ h1 s).2 h; omega
      have h3 := cycDist_succ σ δ h1 h2 s hne
      have h4 := ih (σ s) (by omega)
      have := hd s hne
      rw [h4] at this
      exact inv_injective (by simpa using mul_right_cancel this) |> fun h => by
        simpa using h
  funext s; exact key _ s rfl

/-- **Lemma `L2` / bijection `Θ`** (NS12, proof of Prop `thm`).  Let `δ j s` be a chosen
representative of the `σⱼ`-cycle of `s` (constant on cycles).  Then
`y ↦ (y restricted to the representatives, ∏-free derivative `[yⱼ,gⱼ]` restricted to the
non-representatives)` is a bijection `(Fin L → I → S) ≃ (C → S) × (K → S)`, where
`C = {(j,s) | δ j s = s}`, `K = {(j,s) | δ j s ≠ s}`.  (Eliminate along each cycle: on a cycle
`δ, δ·σ, …` one has `y(σ s) = (twist) y(s) · (deriv)(σ s)⁻¹`, which determines `y` on the
whole cycle from `y(δ)` and the derivative on `K`, and then the equation at `δ` is the
single constraint `deriv(δ) = y(δ)⁻¹ y(δ)^* ∏ deriv(k)^{-*}`, which determines `deriv(δ)`.) -/
theorem theta_bijective {S : Type u} [Group S] {I : Type u} [Fintype I] [DecidableEq I] {L : ℕ}
    (σ : Fin L → Equiv.Perm I) (a : Fin L → I → MulAut S) (δ : Fin L → I → I)
    (hδ1 : ∀ j s, (σ j).SameCycle s (δ j s)) (hδ2 : ∀ j s, δ j (σ j s) = δ j s) :
    Function.Bijective fun y : Fin L → I → S =>
      ((fun c : {p : Fin L × I // δ p.1 p.2 = p.2} => y c.1.1 c.1.2),
       (fun k : {p : Fin L × I // δ p.1 p.2 ≠ p.2} =>
          ((y k.1.1)⁻¹ * twAct (σ k.1.1) (a k.1.1) (y k.1.1)) k.1.2)) := by
  constructor
  · intro y y' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hc, hd⟩ := h
    funext j
    refine cycle_inj (σ j) (a j) (δ j) (hδ1 j) (hδ2 j) _ _ ?_ ?_
    · intro s hs
      exact congrFun hc ⟨(j, s), hs⟩
    · intro s hs
      exact congrFun hd ⟨(j, s), hs⟩
  · rintro ⟨c, d⟩
    have : ∀ j, ∃ y : I → S, (∀ s, δ j s = s → y s = if h : δ j s = s then c ⟨(j, s), h⟩ else 1) ∧
        ∀ s, δ j s ≠ s → (y s)⁻¹ * a j s (y (σ j s)) =
          if h : δ j s ≠ s then d ⟨(j, s), h⟩ else 1 := by
      intro j
      obtain ⟨y, hy1, hy2⟩ := cycle_surj (σ j) (a j) (δ j) (hδ1 j) (hδ2 j)
        (fun s => if h : δ j s = s then c ⟨(j, s), h⟩ else 1)
        (fun s => if h : δ j s ≠ s then d ⟨(j, s), h⟩ else 1)
      exact ⟨y, hy1, hy2⟩
    choose y hy1 hy2 using this
    refine ⟨y, ?_⟩
    simp only [Prod.mk.injEq]
    constructor
    · funext ⟨⟨j, s⟩, hs⟩
      simp only [hy1 j s hs, dif_pos hs]
    · funext ⟨⟨j, s⟩, hs⟩
      show (y j s)⁻¹ * a j s (y j (σ j s)) = _
      rw [hy2 j s hs, dif_pos hs]

private theorem sameCycle_iff_orbitRel (σ : Equiv.Perm I) (x y : I) :
    MulAction.orbitRel (Subgroup.zpowers σ) I x y ↔ σ.SameCycle y x := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, k, rfl⟩, h⟩
    exact ⟨k, h⟩
  · rintro ⟨k, h⟩
    exact ⟨⟨_, k, rfl⟩, h⟩

/-- The number of representatives `{(j,s) | δ j s = s}` is `∑ⱼ cycCount (σⱼ)`. -/
theorem card_cycle_reps {I : Type u} [Fintype I] [DecidableEq I] {L : ℕ}
    (σ : Fin L → Equiv.Perm I) (δ : Fin L → I → I)
    (hδ1 : ∀ j s, (σ j).SameCycle s (δ j s)) (hδ2 : ∀ j s, δ j (σ j s) = δ j s) :
    Nat.card {p : Fin L × I // δ p.1 p.2 = p.2} = ∑ j, cycCount (σ j) := by
  classical
  have hconst : ∀ j s s', (σ j).SameCycle s s' → δ j s = δ j s' := by
    intro j s s' ⟨k, hk⟩
    rw [← hk]
    have hp : ∀ x, δ j (σ j x) = δ j x := hδ2 j
    have hm : ∀ x, δ j ((σ j)⁻¹ x) = δ j x := fun x => by
      rw [← hp ((σ j)⁻¹ x)]; simp
    have : ∀ k : ℤ, δ j (((σ j) ^ k) s) = δ j s := by
      intro k
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hp, ih]
      | pred n ih =>
        rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hm, ih]
    exact (this k).symm
  have hrep : ∀ j s, δ j (δ j s) = δ j s := fun j s => (hconst j _ _ (hδ1 j s)).symm
  let f : {p : Fin L × I // δ p.1 p.2 = p.2} →
      Σ j : Fin L, MulAction.orbitRel.Quotient (Subgroup.zpowers (σ j)) I :=
    fun p => ⟨p.1.1, Quotient.mk (MulAction.orbitRel _ _) p.1.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨j, s⟩, hs⟩ ⟨⟨j', s'⟩, hs'⟩ h
      simp only [f, Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have h' := Quotient.exact (eq_of_heq h)
      have := (sameCycle_iff_orbitRel (σ j) _ _).1 h'
      have := hconst j _ _ this
      simp only at hs hs' ⊢
      congr 2
      rw [← hs, ← hs', this]
    · rintro ⟨j, q⟩
      induction q using Quotient.inductionOn with
      | h s =>
        refine ⟨⟨(j, δ j s), hrep j s⟩, ?_⟩
        simp only [f]
        congr 1
        apply Quotient.sound
        exact (sameCycle_iff_orbitRel _ _ _).2 (hδ1 j s)
  rw [Nat.card_eq_of_bijective f hf, Nat.card_sigma]
  rfl

end NikolovSegal.RelComm
