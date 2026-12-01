module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Gowers.Final
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import Mathlib.GroupTheory.Schreier

/-!
# `δ*`: generic (CFSG-free) reductions from quasisimple to simple (node `qs-dstar-gen`)

For a finite group `S` with central subgroup `Z`, if `S ⧸ Z` has commutator width `δ`, then
`S = (cp S δ) · Z`.  If moreover `S` is `m`-quasirandom with `|Z|^t < m^{t-2}`, the
Gowers trick gives `S = (cp S δ)^t`, i.e. width `≤ t δ`.
-/

public section

namespace NikolovSegal.Quasisimple

universe u

variable {S : Type u} [Group S]

/-- Products of `k` commutators (exposed copy of `cp`). -/
@[expose] def cp (S : Type u) [Group S] (k : ℕ) : Set S :=
  {g | ∃ a b : Fin k → S, g = prodFin fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹}

theorem one_mem_cp' (k : ℕ) : (1 : S) ∈ cp S k := ⟨fun _ => 1, fun _ => 1, by simp [prodFin]⟩

theorem cp_mul_cp {k l : ℕ} {a b : S} (ha : a ∈ cp S k) (hb : b ∈ cp S l) :
    a * b ∈ cp S (k + l) := by
  obtain ⟨x, y, rfl⟩ := ha
  obtain ⟨x', y', rfl⟩ := hb
  refine ⟨Fin.append x x', Fin.append y y', ?_⟩
  have hf : (fun i : Fin (k + l) => Fin.append x x' i * Fin.append y y' i * (Fin.append x x' i)⁻¹ *
      (Fin.append y y' i)⁻¹) = Fin.append (fun i => x i * y i * (x i)⁻¹ * (y i)⁻¹)
        (fun i => x' i * y' i * (x' i)⁻¹ * (y' i)⁻¹) := by
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  rw [hf]
  simp [prodFin, List.ofFn_fin_append]

theorem prodFin_mem_cp {δ : ℕ} : ∀ (t : ℕ) (x : Fin t → S), (∀ i, x i ∈ cp S δ) →
    prodFin x ∈ cp S (t * δ)
  | 0, x, _ => by simpa [prodFin] using one_mem_cp' (S := S) 0
  | t + 1, x, hx => by
    have h1 := prodFin_mem_cp t (fun i => x i.castSucc) (fun i => hx _)
    have h2 := cp_mul_cp h1 (hx (Fin.last t))
    have : t * δ + δ = (t + 1) * δ := by ring
    rw [this] at h2
    have e : prodFin x = prodFin (fun i : Fin t => x i.castSucc) * x (Fin.last t) := by
      simp only [prodFin]; rw [List.ofFn_succ', List.prod_concat]
    rw [e]; exact h2

/-- Lifting commutator products through a central quotient. -/
theorem exists_cp_mul_central (Z : Subgroup S) [Z.Normal] {δ : ℕ}
    (h : CommWidthLE (S ⧸ Z) δ) (g : S) :
    ∃ x ∈ cp S δ, ∃ z ∈ Z, g = x * z := by
  obtain ⟨a, b, hab⟩ := h (g : S ⧸ Z)
  refine ⟨prodFin fun k => (a k).out * (b k).out * (a k).out⁻¹ * (b k).out⁻¹,
    ⟨fun k => (a k).out, fun k => (b k).out, rfl⟩, ?_⟩
  set x := prodFin fun k => (a k).out * (b k).out * (a k).out⁻¹ * (b k).out⁻¹ with hx
  have hmk : (x : S ⧸ Z) = (g : S ⧸ Z) := by
    rw [hab, hx]
    have := map_prodFin (QuotientGroup.mk' Z)
      (fun k => (a k).out * (b k).out * (a k).out⁻¹ * (b k).out⁻¹)
    simpa [QuotientGroup.mk'_apply] using this
  refine ⟨x⁻¹ * g, ?_, by simp⟩
  rw [← QuotientGroup.eq]; exact hmk

theorem card_le_cp_mul_card (Z : Subgroup S) [Z.Normal] [Finite S] {δ : ℕ}
    (h : CommWidthLE (S ⧸ Z) δ) :
    Nat.card S ≤ Nat.card (cp S δ) * Nat.card Z := by
  classical
  have hsurj : Function.Surjective (fun p : cp S δ × Z => (p.1 : S) * p.2) := by
    intro g
    obtain ⟨x, hx, z, hz, rfl⟩ := exists_cp_mul_central Z h g
    exact ⟨(⟨x, hx⟩, ⟨z, hz⟩), rfl⟩
  have := Nat.card_le_card_of_surjective _ hsurj
  simpa [Nat.card_prod] using this

/-- **Gowers reduction**: quasirandomness of `S` beyond `|Z|` upgrades width of `S/Z` to width of
`S`. -/
theorem CommWidthLE.of_quotient_gowers [Finite S] (Z : Subgroup S) [Z.Normal] {δ : ℕ}
    (h : CommWidthLE (S ⧸ Z) δ) {m : ℕ} (hm : KeyThm.IsQuasirandom S m) {t : ℕ} (ht : 3 ≤ t)
    (hZ : Nat.card Z ^ t < m ^ (t - 2)) : CommWidthLE S (t * δ) := by
  intro g
  have hX := card_le_cp_mul_card Z h
  have hpos : 0 < Nat.card (cp S δ) :=
    Nat.card_pos_iff.2 ⟨⟨⟨1, one_mem_cp' δ⟩⟩, inferInstance⟩
  have hineq : Nat.card S ^ t < (∏ _i : Fin t, Nat.card (cp S δ)) * m ^ (t - 2) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc Nat.card S ^ t ≤ (Nat.card (cp S δ) * Nat.card Z) ^ t := Nat.pow_le_pow_left hX t
      _ = Nat.card (cp S δ) ^ t * Nat.card Z ^ t := mul_pow _ _ _
      _ < Nat.card (cp S δ) ^ t * m ^ (t - 2) :=
          Nat.mul_lt_mul_of_pos_left hZ (pow_pos hpos t)
  obtain ⟨x, hx, rfl⟩ := KeyThm.Gowers.gowers_trick S m hm t ht (fun _ => cp S δ) hineq g
  exact prodFin_mem_cp t x hx

/-- The commutator map of `S` factors through `S ⧸ center`. -/
theorem card_commutatorSet_le_index_center_sq [Finite S] :
    Nat.card (commutatorSet S) ≤ (Subgroup.center S).index ^ 2 := by
  classical
  let f : (S ⧸ Subgroup.center S) × (S ⧸ Subgroup.center S) → commutatorSet S := fun p =>
    ⟨p.1.out * p.2.out * p.1.out⁻¹ * p.2.out⁻¹, p.1.out, p.2.out, commutatorElement_def _ _⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, a, b, hab⟩
    refine ⟨((a : S ⧸ Subgroup.center S), (b : S ⧸ Subgroup.center S)), Subtype.ext ?_⟩
    obtain ⟨⟨z, hz⟩, hza⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center S) a
    obtain ⟨⟨w, hw⟩, hwb⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center S) b
    show (a : S ⧸ Subgroup.center S).out * (b : S ⧸ Subgroup.center S).out *
      (a : S ⧸ Subgroup.center S).out⁻¹ * (b : S ⧸ Subgroup.center S).out⁻¹ = x
    rw [← hab, commutatorElement_def]
    simp only [Subgroup.coe_mk] at hza hwb
    rw [hza, hwb]
    have hz' := Subgroup.mem_center_iff.1 hz
    have hw' := Subgroup.mem_center_iff.1 hw
    have e1 : w * (a⁻¹ * (w⁻¹ * b⁻¹)) = a⁻¹ * b⁻¹ := by
      rw [← mul_assoc w a⁻¹, ← hw' a⁻¹, mul_assoc, mul_inv_cancel_left]
    have e2 : a * z * (b * w) = a * (b * w) * z := by
      rw [mul_assoc a z, ← hz' (b * w)]; simp only [mul_assoc]
    rw [mul_inv_rev, mul_inv_rev, e2]
    simp only [mul_assoc, mul_inv_cancel_left]
    rw [e1]
  have := Nat.card_le_card_of_surjective _ hf
  simpa [Nat.card_prod, sq, Subgroup.index, Nat.card_congr] using this

/-- Schur's bound: `|S| ≤ N^(N^3+1)` for a finite perfect group with `|S/Z(S)| ≤ N`. -/
theorem card_le_of_perfect_center [Finite S] (h : commutator S = ⊤) {N : ℕ}
    (hN : Nat.card (S ⧸ Subgroup.center S) ≤ N) : Nat.card S ≤ N ^ (N ^ 3 + 1) := by
  have hidx : (Subgroup.center S).index = Nat.card (S ⧸ Subgroup.center S) := rfl
  have hpos : 0 < (Subgroup.center S).index := Nat.card_pos
  have hd := Subgroup.card_commutator_dvd_index_center_pow S
  have hc : Nat.card (commutator S) = Nat.card S := by
    rw [h]; exact Nat.card_congr (Subgroup.topEquiv.toEquiv)
  rw [hc] at hd
  have hn := card_commutatorSet_le_index_center_sq (S := S)
  have hN' : (Subgroup.center S).index ≤ N := hidx ▸ hN
  refine (Nat.le_of_dvd (pow_pos hpos _) hd).trans ?_
  calc (Subgroup.center S).index ^ ((Subgroup.center S).index * Nat.card (commutatorSet S) + 1)
      ≤ N ^ ((Subgroup.center S).index * Nat.card (commutatorSet S) + 1) :=
        Nat.pow_le_pow_left hN' _
    _ ≤ N ^ (N ^ 3 + 1) := by
        apply Nat.pow_le_pow_right (lt_of_lt_of_le hpos hN')
        have : (Subgroup.center S).index * Nat.card (commutatorSet S) ≤ N * N ^ 2 :=
          Nat.mul_le_mul hN' (hn.trans (Nat.pow_le_pow_left hN' 2))
        nlinarith [this]

/-- Bounded `|S/Z|` gives bounded width (Schur + `CommWidthLE.of_perfect`). -/
theorem CommWidthLE.of_perfect_center_bounded [Finite S] (h : commutator S = ⊤) {N : ℕ}
    (hN : Nat.card (S ⧸ Subgroup.center S) ≤ N) : CommWidthLE S (N ^ (N ^ 3 + 1)) :=
  CommWidthLE.mono (card_le_of_perfect_center h hN) (CommWidthLE.of_perfect h)

end NikolovSegal.Quasisimple
