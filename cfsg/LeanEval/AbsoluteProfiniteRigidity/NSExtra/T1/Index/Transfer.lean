module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Index.Blocks

/-!
# T1: transferring robustness along a reduction to blocks (end of NS12 Prop. 4.4)

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `Index`.

Reference: N. Nikolov, D. Segal, *Generators and commutators in finite groups; abstract quotients of compact groups*, Invent. Math. 190 (2012), §4.1 (arXiv:1102.3037), Prop. 4.4.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

variable {S : Type u} [Group S]

/-- Averaging over fibres: a dense subset of a product has a dense fibre. -/
theorem exists_dense_fibre {U Y : Type*} [Finite U] [Finite Y] [Nonempty U] (W : Set (U × Y))
    {ε : ℝ} (hW : (1 - ε) * (Nat.card (U × Y) : ℝ) ≤ Nat.card W) :
    ∃ u, (1 - ε) * (Nat.card Y : ℝ) ≤ Nat.card {y | (u, y) ∈ W} := by
  classical
  haveI := Fintype.ofFinite U
  haveI := Fintype.ofFinite Y
  by_contra hcon
  push Not at hcon
  have hsum : Nat.card W = ∑ u : U, Nat.card {y | (u, y) ∈ W} := by
    let e : W ≃ Σ u : U, {y | (u, y) ∈ W} :=
      ⟨fun w => ⟨w.1.1, ⟨w.1.2, w.2⟩⟩, fun s => ⟨(s.1, s.2.1), s.2.2⟩,
        fun w => rfl, fun s => rfl⟩
    rw [Nat.card_congr e, Nat.card_sigma]
  have hlt : (Nat.card W : ℝ) < (1 - ε) * (Nat.card (U × Y) : ℝ) := by
    rw [hsum, Nat.card_prod]
    push_cast
    have : ∑ u : U, (Nat.card {y | (u, y) ∈ W} : ℝ) < ∑ _u : U, (1 - ε) * (Nat.card Y : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ => hcon u
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at this
    calc _ < _ := this
      _ = _ := by ring
  linarith

/-- `twistProd` is `lprod` of the list of pairs, up to a bijection of the variables. -/
theorem exists_ofFn_equiv : ∀ (N : ℕ) (α β : Fin N → MulAut S),
    ∃ e : (Fin N → S × S) ≃ LDom (List.ofFn fun i => (α i, β i)),
      ∀ x, twistProd α β x = lprod (List.ofFn fun i => (α i, β i)) (e x)
  | 0, α, β => by
    rw [List.ofFn_zero]
    exact ⟨⟨fun _ => PUnit.unit, fun _ i => i.elim0, fun x => funext fun i => i.elim0,
      fun _ => rfl⟩, fun x => by simp [twistProd, prodFin, lprod]⟩
  | N + 1, α, β => by
    obtain ⟨e, he⟩ := exists_ofFn_equiv N (fun i => α i.succ) (fun i => β i.succ)
    rw [List.ofFn_succ]
    refine ⟨((Fin.consEquiv fun _ => S × S).symm).trans
      (Equiv.prodCongr (Equiv.refl _) e), fun x => ?_⟩
    change _ = twistComm (α 0) (β 0) (x 0).1 (x 0).2 * lprod _ (e fun i => x i.succ)
    rw [← he fun i => x i.succ]
    simp only [twistProd, prodFin]
    rw [List.ofFn_succ, List.prod_cons]

/-- **Transfer.** If `T_{α,β}` reduces to a block `T_{γ,δ}` and `P(γ, δ; D, ε)` holds,
then `P(α, β; N, ε)` holds with the same constant. -/
theorem RobustAt.of_rep [Finite S] {N D : ℕ} {α β : Fin N → MulAut S} {γ δ : Fin D → MulAut S}
    {ε lam : ℝ} (hγ : RobustAt γ δ ε lam)
    (h : Rep (List.ofFn fun i => (γ i, δ i)) (lprod (List.ofFn fun i => (α i, β i)))) :
    RobustAt α β ε lam := by
  obtain ⟨eL, heL⟩ := exists_ofFn_equiv N α β
  obtain ⟨eB, heB⟩ := exists_ofFn_equiv D γ δ
  obtain ⟨U, e, P, Q, hf⟩ := h
  let E : (Fin N → S × S) ≃ U × (Fin D → S × S) :=
    (eL.trans e).trans (Equiv.prodCongr (Equiv.refl U) eB.symm)
  have hE : ∀ x, twistProd α β x = P (E x).1 * twistProd γ δ (E x).2 * Q (E x).1 := by
    intro x
    simp only [E, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      Equiv.refl_apply, heB, Equiv.apply_symm_apply]
    rw [heL, hf]
  intro X hX
  haveI : Finite (U × (Fin D → S × S)) := Finite.of_equiv _ E
  haveI : Finite U := Finite.prod_left (Fin D → S × S)
  haveI : Nonempty U := ⟨(E 1).1⟩
  have hW : (1 - ε) * (Nat.card (U × (Fin D → S × S)) : ℝ) ≤ Nat.card (E '' X) := by
    rw [Nat.card_image_of_injective E.injective, ← Nat.card_congr E]
    exact hX
  obtain ⟨u, hu⟩ := exists_dense_fibre (E '' X) hW
  have h1 := hγ _ hu
  have hsub : (fun t => P u * t * Q u) '' (twistProd γ δ '' {y | (u, y) ∈ E '' X}) ⊆
      twistProd α β '' X := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨x, hx, hxy⟩ := hy
    refine ⟨x, hx, ?_⟩
    rw [hE, hxy]
  have hinj : Function.Injective (fun t : S => P u * t * Q u) :=
    (mul_left_injective (Q u)).comp (mul_right_injective (P u))
  have h2 := Nat.card_mono (Set.toFinite _) hsub
  rw [Nat.card_image_of_injective hinj] at h2
  exact h1.trans (by exact_mod_cast h2)

end NikolovSegal.KeyThm.T1
