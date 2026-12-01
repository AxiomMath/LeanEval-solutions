module

public import LeanEval.FiveTransitive.PattonCDef
public import LeanEval.FiveTransitive.PattonCTrans
public import LeanEval.FiveTransitive.PattonCNum
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Patton

open Module

variable {F : Type} [Field F] [Fintype F] {V : Type} [AddCommGroup V] [Module F V] [Finite V]

/-- An independent tuple of length `finrank (span A)` inside `A`. -/
theorem exists_indep_tuple (A : AddSubgroup V) :
    ∃ t : Fin (finrank F (Submodule.span F (A : Set V))) → V,
      LinearIndependent F t ∧ ∀ j, t j ∈ A := by
  classical
  obtain ⟨b, hbA, hspan, hli⟩ := exists_linearIndependent F (A : Set V)
  letI : Fintype b := Fintype.ofFinite b
  have hr : finrank F (Submodule.span F (A : Set V)) = Fintype.card b := by
    have e : Submodule.span F (Set.range (Subtype.val : b → V)) =
        Submodule.span F (A : Set V) := by
      rw [Subtype.range_coe]; exact hspan
    rw [← e]
    exact finrank_span_eq_card hli
  let e : Fin (finrank F (Submodule.span F (A : Set V))) ≃ b :=
    (finCongr hr).trans (Fintype.equivFin b).symm
  exact ⟨fun j => (e j : V), hli.comp e e.injective, fun j => hbA (e j).2⟩

/-- Double counting: independent `m`-tuples versus images of `A`. -/
theorem card_indep_le_orbit {m : ℕ} (hm : m < finrank F V) (A : AddSubgroup V)
    (t : Fin m → V) (htl : LinearIndependent F t) (htA : ∀ j, t j ∈ A) :
    ∏ i : Fin m, (Fintype.card F ^ finrank F V - Fintype.card F ^ (i : ℕ)) ≤
      (slOrbit F A).ncard * (Nat.card A - 1).descFactorial m := by
  classical
  haveI : FiniteDimensional F V := Module.Finite.of_finite
  let IT := {s : Fin m → V // LinearIndependent F s}
  let AT := {s : Fin m → V // LinearIndependent F s ∧ ∀ j, s j ∈ A}
  let X := ↥(slOrbit F A)
  haveI : Finite (AddSubgroup V) :=
    Finite.of_injective (fun H : AddSubgroup V => (H : Set V)) SetLike.coe_injective
  haveI : Finite X := inferInstanceAs (Finite ↥(slOrbit F A))
  haveI : Finite AT := inferInstanceAs (Finite {s : Fin m → V // LinearIndependent F s ∧ ∀ j, s j ∈ A})
  have hch : ∀ B : X, ∃ ℓ : V ≃ₗ[F] V, LinearEquiv.det ℓ = 1 ∧
      (B : AddSubgroup V) = A.map ℓ.toLinearMap.toAddMonoidHom := fun B => B.2
  choose ℓ hℓ1 hℓ2 using hch
  let f : X × AT → IT := fun p =>
    ⟨fun j => ℓ p.1 (p.2.1 j), p.2.2.1.map' (ℓ p.1).toLinearMap (LinearEquiv.ker _)⟩
  have hf : Function.Surjective f := by
    rintro ⟨s, hs⟩
    obtain ⟨ℓ0, h0, h0t⟩ := exists_sl_tuple hm htl hs
    let B : X := ⟨A.map ℓ0.toLinearMap.toAddMonoidHom, ℓ0, h0, rfl⟩
    have hsB : ∀ j, s j ∈ (B : AddSubgroup V) := fun j =>
      ⟨t j, htA j, by simpa using h0t j⟩
    have hsA : ∀ j, (ℓ B).symm (s j) ∈ A := by
      intro j
      have := hsB j
      rw [hℓ2 B] at this
      obtain ⟨x, hx, hxs⟩ := this
      have : (ℓ B).symm (s j) = x := by
        rw [LinearEquiv.symm_apply_eq]; simpa using hxs.symm
      rw [this]; exact hx
    refine ⟨(B, ⟨fun j => (ℓ B).symm (s j), ?_, hsA⟩), ?_⟩
    · exact hs.map' (ℓ B).symm.toLinearMap (LinearEquiv.ker _)
    · apply Subtype.ext
      funext j
      simp [f]
  have h1 : Nat.card IT ≤ Nat.card X * Nat.card AT := by
    rw [← Nat.card_prod]
    exact Nat.card_le_card_of_surjective f hf
  have h2 : Nat.card IT = ∏ i : Fin m, (Fintype.card F ^ finrank F V - Fintype.card F ^ (i : ℕ)) :=
    card_linearIndependent hm.le
  have h3 : Nat.card AT ≤ (Nat.card A - 1).descFactorial m := by
    let T := {x : A // x ≠ 0}
    let g : AT → (Fin m ↪ T) := fun s =>
      ⟨fun j => ⟨⟨s.1 j, s.2.2 j⟩, fun h => s.2.1.ne_zero j (by simpa using congrArg Subtype.val h)⟩,
        by
          intro i j hij
          have := congrArg (fun x : T => (x.1.1 : V)) hij
          exact s.2.1.injective this⟩
    have hg : Function.Injective g := by
      intro s s' h
      apply Subtype.ext
      funext j
      have := congrArg (fun e : Fin m ↪ T => (e j).1.1) h
      exact this
    calc Nat.card AT ≤ Nat.card (Fin m ↪ T) := Nat.card_le_card_of_injective g hg
      _ = (Nat.card A - 1).descFactorial m := by
        letI : Fintype T := Fintype.ofFinite T
        letI : Fintype A := Fintype.ofFinite A
        rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin]
        congr 1
        have : Fintype.card T = Fintype.card A - 1 := by
          simp only [T, ne_eq]
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        rw [this, Nat.card_eq_fintype_card]
  rw [← h2, ← Nat.card_coe_set_eq]
  exact h1.trans (Nat.mul_le_mul_left _ h3)


theorem card_mul_index_eq (A : AddSubgroup V) :
    Nat.card A * A.index = Fintype.card F ^ finrank F V := by
  haveI : Module.Finite F V := Module.Finite.of_finite
  rw [AddSubgroup.card_mul_index, Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]

/-- The count lemma when the index is at least `2q`. -/
theorem count_large (hV : 2 ≤ finrank F V) (A : AddSubgroup V) (h0 : A ≠ ⊥)
    (hi : 2 * Fintype.card F ≤ A.index) :
    Fintype.card F * (Fintype.card F ^ finrank F V - 1) ≤
      (Fintype.card F - 1) * ((slOrbit F A).ncard * A.index) := by
  classical
  haveI : Module.Finite F V := Module.Finite.of_finite
  set q := Fintype.card F with hqdef
  set n := finrank F V with hn
  have hq : 2 ≤ q := by
    have := Fintype.one_lt_card (α := F); omega
  have hAi := card_mul_index_eq (F := F) A
  set a := Nat.card A with hadef
  set i := A.index with hidef
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have h1 : a = 1 := by
      have : 0 < a := Nat.card_pos
      omega
    exact h0 ((AddSubgroup.card_eq_one).mp h1)
  have h2qa : 2 * q * a ≤ q ^ n := by
    rw [← hAi]
    calc 2 * q * a ≤ i * a := Nat.mul_le_mul_right _ hi
      _ = a * i := by ring
  -- the tuple
  obtain ⟨t, htl, htA⟩ := exists_indep_tuple (F := F) A
  generalize hr : finrank F (Submodule.span F (A : Set V)) = r at t htl htA
  have hr1 : 1 ≤ r := by
    by_contra hlt
    have : finrank F (Submodule.span F (A : Set V)) = 0 := by omega
    have hbot : Submodule.span F (A : Set V) = ⊥ := Submodule.finrank_eq_zero.mp this
    apply h0
    rw [eq_bot_iff]
    intro x hx
    have : x ∈ (⊥ : Submodule F V) := hbot ▸ Submodule.subset_span hx
    simpa using this
  have hqn : q ^ n = q * q ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  set m := min r (n - 1) with hm
  have hm1 : 1 ≤ m := by omega
  have hmn : m < n := by omega
  have ham : a ≤ q ^ m := by
    rcases le_total r (n - 1) with h | h
    · have hmr : m = r := by omega
      rw [hmr]
      have : Nat.card A ≤ Nat.card (Submodule.span F (A : Set V)) :=
        Nat.card_le_card_of_injective (fun x => ⟨x.1, Submodule.subset_span x.2⟩)
          (fun x y hxy => Subtype.ext (by simpa using congrArg Subtype.val hxy))
      calc a ≤ Nat.card (Submodule.span F (A : Set V)) := this
        _ = q ^ r := by
          rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, hr]
    · have hmr : m = n - 1 := by omega
      rw [hmr]
      have : 2 * a * q ≤ q * q ^ (n - 1) := by rw [← hqn]; nlinarith
      have : 2 * a ≤ q ^ (n - 1) := by nlinarith
      omega
  let t' : Fin m → V := fun j => t (Fin.castLE (min_le_left r (n - 1)) j)
  have ht'l : LinearIndependent F t' :=
    htl.comp (Fin.castLE (min_le_left r (n - 1))) (Fin.castLE_injective _)
  have ht'A : ∀ j, t' j ∈ A := fun j => htA _
  have hcount := card_indep_le_orbit (F := F) (by omega) A t' ht'l ht'A
  have hprod : (q ^ n) ^ m ≤ 2 * ∏ i : Fin m, (q ^ n - q ^ (i : ℕ)) := by
    rw [Fin.prod_univ_eq_prod_range (fun j => q ^ n - q ^ j) m]
    exact prod_sub_ge hq hmn
  have hdesc : (a - 1).descFactorial m ≤ (a - 1) ^ m := Nat.descFactorial_le_pow _ _
  set X := (slOrbit F A).ncard with hX
  have hQm : (q ^ n) ^ m ≤ 2 * (X * (a - 1) ^ m) :=
    hprod.trans (Nat.mul_le_mul_left _ (hcount.trans (Nat.mul_le_mul_left _ hdesc)))
  have hnum := num_main hq hm1 hmn (by omega : 1 ≤ a) ham h2qa
  have hpos : 0 < 2 * a * (a - 1) ^ m := by
    have : 0 < a - 1 := by omega
    positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc 2 * a * (a - 1) ^ m * (q * (q ^ n - 1)) = 2 * q * (q ^ n - 1) * (a * (a - 1) ^ m) := by ring
    _ ≤ (q - 1) * (q ^ n) ^ (m + 1) := hnum
    _ = (q - 1) * (q ^ n) * (q ^ n) ^ m := by ring
    _ ≤ (q - 1) * (q ^ n) * (2 * (X * (a - 1) ^ m)) := Nat.mul_le_mul_left _ hQm
    _ = 2 * a * (a - 1) ^ m * ((q - 1) * (X * i)) := by
        rw [← hAi]; ring

end CFSG.Applications.LeanEval.FiveTransitive.Patton
