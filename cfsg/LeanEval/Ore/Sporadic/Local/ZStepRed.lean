module

public import LeanEval.Ore.Sporadic.Local.ZStep
public import LeanEval.Ore.Sporadic.Local.L2Two
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# L2, `Z`-step inputs from generator-level data

* `red_of_gen`: `hred` of `zstep` (every `c v` is `E`-conjugate to some `c · u^a · z`) follows from its
  generator form `(c⁻¹ e c) s e⁻¹ = u^a z` for generators `s` of `E`, when `u_j² ∈ Z`.
* `cov_of_two_var`: `hcov` of `zstep` from `two_var`.
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic.Local

variable {G : Type*} [Group G] (E Z : Subgroup G)

theorem cov_of_two_var {z₀ x y : G} (hZ2 : ∀ z ∈ Z, z = 1 ∨ z = z₀)
    (h : ∀ v ∈ E, ∃ e₁ ∈ E, ∃ e₂ ∈ E, ∃ z ∈ Z,
      x * e₁ * (y * e₂) * (x * e₁)⁻¹ * (y * e₂)⁻¹ = (x * y * x⁻¹ * y⁻¹) * v * z) :
    ∀ w ∈ E, (x * y * x⁻¹ * y⁻¹) * w ∈ commutatorSet G ∨
      (x * y * x⁻¹ * y⁻¹) * w * z₀ ∈ commutatorSet G := by
  intro w hw
  obtain ⟨e₁, -, e₂, -, z, hz, he⟩ := h w hw
  have hc : (x * y * x⁻¹ * y⁻¹) * w * z ∈ commutatorSet G :=
    ⟨x * e₁, y * e₂, by rw [commutatorElement_def, he]⟩
  rcases hZ2 z hz with rfl | rfl
  · left; simpa using hc
  · right; exact hc

theorem cg1 {Q : Type*} [CommGroup Q] (A m x : Q) : (A * m⁻¹)⁻¹ * (A * x * m⁻¹) = x := by
  rw [show A * x * m⁻¹ = x * (A * m⁻¹) by rw [mul_comm A x, mul_assoc], mul_comm x]; group

theorem cg2 {Q : Type*} [CommGroup Q] (A m p : Q) : A⁻¹ * (A * m⁻¹ * p) * m = p := by
  rw [mul_assoc, mul_comm (A * m⁻¹ * p) m, ← mul_assoc, ← mul_assoc, mul_comm A⁻¹ m]
  group

theorem red_of_gen (hZE : Z ≤ E) (hZc : ∀ z ∈ Z, ∀ x ∈ E, z * x = x * z)
    (hab : ∀ a ∈ E, ∀ b ∈ E, a * b * a⁻¹ * b⁻¹ ∈ Z) {c : G}
    (hcE : ∀ e ∈ E, c⁻¹ * e * c ∈ E) {k : ℕ} {u : Fin k → G} (hu : ∀ j, u j ∈ E)
    (hu2 : ∀ j, u j * u j ∈ Z) (S : Set G) (hS : E = Subgroup.closure S)
    (hgen : ∀ s ∈ S, ∃ e ∈ E, ∃ a : Fin k → Bool, ∃ z ∈ Z,
      (c⁻¹ * e * c) * s * e⁻¹ = uprod u a * z) :
    ∀ v ∈ E, ∃ e ∈ E, ∃ a : Fin k → Bool, ∃ z ∈ Z, e * (c * v) * e⁻¹ = c * uprod u a * z := by
  let N : Subgroup E := Z.subgroupOf E
  haveI : N.Normal := ⟨fun n hn g => Subgroup.mem_subgroupOf.2 (by
    have h1 := Subgroup.mem_subgroupOf.1 hn
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [← hZc _ h1 _ g.2]; simpa using h1)⟩
  have hcomm : ∀ a b : E ⧸ N, a * b = b * a := by
    intro a b
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    refine Subgroup.mem_subgroupOf.2 ?_
    have := hab _ (E.inv_mem b.2) _ (E.inv_mem a.2)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv] at this ⊢
    simpa [mul_assoc] using this
  letI : CommGroup (E ⧸ N) := { (inferInstance : Group (E ⧸ N)) with mul_comm := hcomm }
  let mk : E →* E ⧸ N := QuotientGroup.mk' N
  have hmk : ∀ a b : E, mk a = mk b ↔ (a : G)⁻¹ * b ∈ Z := fun a b => by
    rw [show mk a = (a : E ⧸ N) from rfl, show mk b = (b : E ⧸ N) from rfl, QuotientGroup.eq]
    exact Subgroup.mem_subgroupOf
  let ci : E →* E :=
    { toFun := fun e => ⟨c⁻¹ * e * c, hcE e e.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp only [Subgroup.coe_mul]; group }
  let D : E →* E ⧸ N := mk.comp ci / mk
  let ub : Fin k → E ⧸ N := fun j => mk ⟨u j, hu j⟩
  have hub : ∀ j, ub j * ub j = 1 := fun j => by
    rw [← map_mul, ← map_one mk, hmk]
    simpa using Z.inv_mem (hu2 j)
  let uE : (Fin k → Bool) → E := fun a =>
    ((List.finRange k).map fun j => if a j then (⟨u j, hu j⟩ : E) else 1).prod
  have huE : ∀ a, (uE a : G) = uprod u a := fun a => by
    simp only [uE, uprod]
    rw [show ((((List.finRange k).map fun j => if a j then (⟨u j, hu j⟩ : E) else 1).prod : E) : G) =
      E.subtype (((List.finRange k).map fun j => if a j then (⟨u j, hu j⟩ : E) else 1).prod) from rfl,
      map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    by_cases ha : a j <;> simp [ha]
  let P : (Fin k → Bool) → E ⧸ N := fun a => ((List.finRange k).map fun j => if a j then ub j else 1).prod
  have hmkuE : ∀ a, mk (uE a) = P a := fun a => by
    simp only [uE, P, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    by_cases ha : a j <;> simp [ha, ub]
  let R : Subgroup (E ⧸ N) := Subgroup.closure (Set.range ub)
  have hR : ∀ q ∈ R, ∃ a, q = P a := by
    intro q hq
    induction hq using Subgroup.closure_induction with
    | mem q hq =>
      obtain ⟨j, rfl⟩ := hq
      refine ⟨fun i => decide (i = j), ?_⟩
      simp only [P, decide_eq_true_eq]
      rw [show ((List.finRange k).map fun i => if i = j then ub i else 1) =
          ((List.finRange k).map fun i => if i = j then ub j else 1) from
        List.map_congr_left fun i _ => by split_ifs with h <;> simp [h],
        prod_map_single j (ub j) _ (List.nodup_finRange k)]
      simp [List.mem_finRange]
    | one => exact ⟨fun _ => false, by simp [P]⟩
    | mul q₁ q₂ _ _ h₁ h₂ =>
      obtain ⟨a₁, rfl⟩ := h₁
      obtain ⟨a₂, rfl⟩ := h₂
      refine ⟨fun j => xor (a₁ j) (a₂ j), ?_⟩
      simp only [P]
      rw [← List.prod_map_mul]
      congr 1
      apply List.map_congr_left
      intro j _
      by_cases h1 : a₁ j <;> by_cases h2 : a₂ j <;> simp [h1, h2, hub]
    | inv q _ h =>
      obtain ⟨a, rfl⟩ := h
      refine ⟨a, ?_⟩
      simp only [P]
      rw [List.prod_inv, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      have : (ub j)⁻¹ = ub j := inv_eq_of_mul_eq_one_right (hub j)
      by_cases ha : a j <;> simp [ha, this]
  let T : Subgroup (E ⧸ N) := D.range ⊔ R
  have hPR : ∀ a, P a ∈ R := by
    intro a
    simp only [P]
    refine prod_mem_E R _ fun q hq => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hq
    split_ifs
    · exact Subgroup.subset_closure ⟨j, rfl⟩
    · exact R.one_mem
  have hcl : Subgroup.closure S ≤ (T.comap mk).map E.subtype := by
    rw [Subgroup.closure_le]
    intro s hs
    have hsE : s ∈ E := hS ▸ Subgroup.subset_closure hs
    obtain ⟨e, he, a, z, hz, heq⟩ := hgen s hs
    refine ⟨⟨s, hsE⟩, ?_, rfl⟩
    show mk ⟨s, hsE⟩ ∈ T
    have h1 : mk (ci ⟨e, he⟩ * ⟨s, hsE⟩ * (⟨e, he⟩ : E)⁻¹) = P a := by
      rw [← hmkuE, eq_comm, hmk, huE]
      have : ((ci ⟨e, he⟩ * ⟨s, hsE⟩ * (⟨e, he⟩ : E)⁻¹ : E) : G) = uprod u a * z := by
        rw [← heq]; rfl
      rw [this]; simpa using hz
    have h2 : mk ⟨s, hsE⟩ = (D ⟨e, he⟩)⁻¹ * P a := by
      rw [← h1, map_mul, map_mul, map_inv]
      simp only [D, MonoidHom.div_apply, div_eq_mul_inv, MonoidHom.mul_apply, MonoidHom.inv_apply,
        MonoidHom.comp_apply]
      exact (cg1 _ _ _).symm
    rw [h2]
    exact T.mul_mem (Subgroup.mem_sup_left (D.range.inv_mem ⟨_, rfl⟩))
      (Subgroup.mem_sup_right (hPR a))
  intro v hv
  obtain ⟨w, hw, hwv⟩ := hcl (hS ▸ hv)
  have hw' : w = ⟨v, hv⟩ := Subtype.ext hwv
  subst hw'
  obtain ⟨_, ⟨e', rfl⟩, r, hr, hyr⟩ := Subgroup.mem_sup.1 hw
  obtain ⟨a, rfl⟩ := hR r hr
  set e : E := e'⁻¹ with he
  have hX : mk (ci e * ⟨v, hv⟩ * e⁻¹) = P a := by
    rw [map_mul, map_mul, map_inv, ← hyr]
    simp only [D, MonoidHom.div_apply, div_eq_mul_inv, MonoidHom.mul_apply, MonoidHom.inv_apply,
      MonoidHom.comp_apply, he, map_inv, inv_inv]
    exact cg2 _ _ _
  rw [← hmkuE, eq_comm, hmk, huE] at hX
  refine ⟨(e : G), e.2, a, (uprod u a)⁻¹ * ((ci e * ⟨v, hv⟩ * e⁻¹ : E) : G), hX, ?_⟩
  change (e : G) * (c * v) * (e : G)⁻¹ = c * uprod u a * ((uprod u a)⁻¹ *
    (c⁻¹ * (e : G) * c * v * (e : G)⁻¹))
  group

end CFSG.LeanEval.Ore.Sporadic.Local
