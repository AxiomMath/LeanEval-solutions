module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Index

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

/-- A proper additive subgroup `A` of a finite field, stable under multiplication by a set `S` of
nonzero elements, satisfies `(|S| + 1) · |A| ≤ |K|`. -/
theorem ree_coset_bound {K : Type*} [Field K] [Finite K] (A : AddSubgroup K) (S : Set K)
    (hS : ∀ s ∈ S, ∀ x ∈ A, s * x ∈ A) (h0 : (0 : K) ∉ S) (hA : A ≠ ⊤) :
    (Nat.card S + 1) * Nat.card A ≤ Nat.card K := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, k ∉ A := by
    by_contra hcon
    exact hA ((AddSubgroup.eq_top_iff' A).2 fun x => by by_contra hx; exact hcon ⟨x, hx⟩)
  let R : Subring K :=
    { carrier := {x | ∀ a ∈ A, x * a ∈ A}
      mul_mem' := fun {x y} hx hy a ha => by rw [mul_assoc]; exact hx _ (hy a ha)
      one_mem' := fun a ha => by simpa using ha
      add_mem' := fun {x y} hx hy a ha => by rw [add_mul]; exact A.add_mem (hx a ha) (hy a ha)
      zero_mem' := fun a ha => by simpa using A.zero_mem
      neg_mem' := fun {x} hx a ha => by rw [neg_mul]; exact A.neg_mem (hx a ha) }
  have hRS : ∀ s ∈ S, s ∈ R := fun s hs a ha => hS s hs a ha
  have hinvR : ∀ c ∈ R, c ≠ 0 → c⁻¹ ∈ R := by
    intro c hc hc0
    have hq : Nat.card K - 1 = (Nat.card K - 2) + 1 := by
      have : 2 ≤ Nat.card K := Finite.one_lt_card
      omega
    have h1 : c ^ (Nat.card K - 1) = 1 := by
      haveI : Fintype K := Fintype.ofFinite K
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.pow_card_sub_one_eq_one c hc0
    have h2 : c⁻¹ = c ^ (Nat.card K - 2) := by
      rw [hq, pow_succ] at h1
      exact inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact h1)
    rw [h2]
    exact R.pow_mem hc _
  have hc : ∀ c ∈ R, c ≠ 0 → c * k ∈ A → False := by
    intro c hc hc0 hck
    apply hk
    have := hinvR c hc hc0 _ hck
    rwa [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at this
  let val : Option S → K := fun o => o.elim 0 (fun s => (s : K))
  have hvalR : ∀ o, val o ∈ R := by
    intro o
    cases o with
    | none => exact R.zero_mem
    | some s => exact hRS s s.2
  have hvalinj : Function.Injective val := by
    intro o o' h
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some s' =>
        exfalso
        have h' : (0 : K) = s' := h
        exact h0 (h' ▸ s'.2)
    | some s =>
      cases o' with
      | none =>
        exfalso
        have h' : (s : K) = 0 := h
        exact h0 (h' ▸ s.2)
      | some s' => simpa [val, Subtype.ext_iff] using h
  let f : Option S × A → K := fun p => val p.1 * k + (p.2 : K)
  have hf : Function.Injective f := by
    rintro ⟨o, a⟩ ⟨o', a'⟩ h
    simp only [f] at h
    have hdiff : (val o - val o') * k = (a' : K) - a := by linear_combination h
    have hA' : ((a' : K) - a) ∈ A := A.sub_mem a'.2 a.2
    have heq : val o = val o' := by
      by_contra hne
      exact hc (val o - val o') (R.sub_mem (hvalR o) (hvalR o')) (sub_ne_zero.2 hne)
        (hdiff ▸ hA')
    have ho : o = o' := hvalinj heq
    subst ho
    have : (a : K) = a' := by rw [heq] at h; linear_combination h
    exact Prod.ext rfl (Subtype.ext this)
  have := Nat.card_le_card_of_injective f hf
  have hopt : Nat.card (Option S) = Nat.card S + 1 := by
    haveI : Fintype S := Fintype.ofFinite S
    simp [Nat.card_eq_fintype_card]
  rwa [Nat.card_prod, hopt] at this


section Frob

variable {Γ Y K : Type*} [Group Γ] [MulAction Γ Y] [Field K] [Finite K]

/-- Frobenius orbit bound: if the "translation" group `φ(K)` moves `y`, then `Y` has at least
`|K|` points. -/
theorem ree_frob_orbit [Finite Y]
    (φ : K → Γ) (hφ : ∀ a b, φ (a + b) = φ a * φ b)
    (τ : Kˣ →* Γ) (ψ : Kˣ →* Kˣ) (hψ : Function.Injective ψ)
    (hconj : ∀ s c, τ s * φ c * (τ s)⁻¹ = φ ((ψ s : K) * c))
    (y : Y) (hy : ∃ c, φ c • y ≠ y) : Nat.card K ≤ Nat.card Y := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Fintype Y := Fintype.ofFinite Y
  have hφ0 : φ 0 = 1 := by
    have h := hφ 0 0
    rw [add_zero] at h
    exact mul_left_cancel (a := φ 0) (by rw [mul_one]; exact h.symm)
  have hφneg : ∀ a, φ (-a) = (φ a)⁻¹ := fun a =>
    eq_inv_of_mul_eq_one_right (by rw [← hφ, add_neg_cancel, hφ0])
  have hφcomm : ∀ a b, φ a * φ b = φ b * φ a := fun a b => by rw [← hφ, ← hφ, add_comm]
  let A : AddSubgroup K :=
    { carrier := {c | φ c • y = y}
      add_mem' := fun {a b} ha hb => by
        have ha' : φ a • y = y := ha
        have hb' : φ b • y = y := hb
        show φ (a + b) • y = y
        rw [hφ, mul_smul, hb', ha']
      zero_mem' := by
        show φ 0 • y = y
        rw [hφ0, one_smul]
      neg_mem' := fun {a} ha => by
        have ha' : φ a • y = y := ha
        show φ (-a) • y = y
        rw [hφneg, inv_smul_eq_iff, ha'] }
  have hAmem : ∀ c, c ∈ A ↔ φ c • y = y := fun c => Iff.rfl
  let Mset : Set Kˣ := {s | ∃ c, (φ c * τ s) • y = y}
  let w : Kˣ → K := fun s => if h : s ∈ Mset then h.choose else 0
  have hw : ∀ s ∈ Mset, (φ (w s) * τ s) • y = y := by
    intro s hs
    simp only [w, dif_pos hs]
    exact hs.choose_spec
  -- the stabiliser set embeds in `A × M`
  let Sset : Finset (K × Kˣ) := Finset.univ.filter (fun p => (φ p.1 * τ p.2) • y = y)
  let Af : Finset K := Finset.univ.filter (fun c => c ∈ A)
  let Mf : Finset Kˣ := Finset.univ.filter (fun s => s ∈ Mset)
  have hSle : Sset.card ≤ (Af ×ˢ Mf).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1 - w p.2, p.2)) ?_ ?_
    · intro p hp
      simp only [Sset, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp
      have hM : p.2 ∈ Mset := ⟨p.1, hp⟩
      simp only [Finset.coe_product, Af, Mf, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_prod, Set.mem_setOf_eq]
      refine ⟨?_, hM⟩
      rw [hAmem]
      have h1 := hw _ hM
      have h2 : τ p.2 • y = (φ (w p.2))⁻¹ • y := by
        rw [eq_inv_smul_iff, ← mul_smul]; exact h1
      rw [sub_eq_add_neg, hφ, hφneg, mul_smul, ← h2, ← mul_smul]
      exact hp
    · intro p hp q hq h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have : p.2 = q.2 := h2
      have h3 : p.1 = q.1 := by
        rw [this] at h1
        exact sub_left_inj.1 h1
      exact Prod.ext h3 this
  -- coset bound
  have hAne : A ≠ ⊤ := by
    obtain ⟨c, hc⟩ := hy
    intro htop
    exact hc ((hAmem c).1 (htop ▸ AddSubgroup.mem_top c))
  let Sm : Set K := (fun s : Kˣ => ((ψ s : Kˣ) : K)) '' Mset
  have hS : ∀ s ∈ Sm, ∀ x ∈ A, s * x ∈ A := by
    rintro _ ⟨s, hs, rfl⟩ x hx
    have hh := hw s hs
    set h := φ (w s) * τ s with hhdef
    have e : φ (((ψ s : Kˣ) : K) * x) = h * φ x * h⁻¹ := by
      have : h * φ x * h⁻¹ = φ (w s) * (τ s * φ x * (τ s)⁻¹) * (φ (w s))⁻¹ := by
        simp only [hhdef, mul_inv_rev]; group
      rw [this, hconj s x, hφcomm, mul_assoc, mul_inv_cancel, mul_one]
    have hy' : h⁻¹ • y = y := inv_smul_eq_iff.2 hh.symm
    rw [hAmem, e, mul_smul, mul_smul, hy', (hAmem x).1 hx, hh]
  have h0 : (0 : K) ∉ Sm := by
    rintro ⟨s, -, hs⟩
    exact (ψ s).ne_zero hs
  have hcb := ree_coset_bound A Sm hS h0 hAne
  have hSc : Nat.card Sm = Nat.card Mset := by
    refine Nat.card_image_of_injective ?_ Mset
    intro a b hab
    exact hψ (Units.ext hab)
  rw [hSc] at hcb
  have hAcard : Nat.card A = Af.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hMcard : Nat.card Mset = Mf.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hAcard, hMcard] at hcb
  have hApos : 0 < Af.card := Finset.card_pos.2 ⟨0, by simp [Af]⟩
  have hSbound : Sset.card ≤ Nat.card K - 1 := by
    have h1 : (Af ×ˢ Mf).card = Af.card * Mf.card := Finset.card_product _ _
    have : Af.card * Mf.card + Af.card ≤ Nat.card K := by nlinarith
    omega
  -- orbit counting
  let f : K × Kˣ → Y := fun p => (φ p.1 * τ p.2) • y
  have hfib : ∀ a ∈ (Finset.univ : Finset (K × Kˣ)).image f,
      ((Finset.univ : Finset (K × Kˣ)).filter fun x => f x = a).card ≤ Nat.card K - 1 := by
    intro a ha
    obtain ⟨p0, -, rfl⟩ := Finset.mem_image.1 ha
    refine le_trans ?_ hSbound
    refine Finset.card_le_card_of_injOn
      (fun x => (((ψ x.2⁻¹ : Kˣ) : K) * (p0.1 - x.1), x.2⁻¹ * p0.2)) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, f] at hx
      simp only [Sset, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      have e : φ (((ψ x.2⁻¹ : Kˣ) : K) * (p0.1 - x.1)) * τ (x.2⁻¹ * p0.2) =
          (φ x.1 * τ x.2)⁻¹ * (φ p0.1 * τ p0.2) := by
        rw [← hconj, map_mul, map_inv]
        have : φ (p0.1 - x.1) = (φ x.1)⁻¹ * φ p0.1 := by
          rw [sub_eq_add_neg, hφ, hφneg]
          apply eq_inv_mul_iff_mul_eq.2
          rw [← mul_assoc, hφcomm, mul_assoc, mul_inv_cancel, mul_one]
        rw [this]; group
      rw [e, mul_smul, ← hx, inv_smul_smul]
    · intro x hx x' hx' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hs : x.2 = x'.2 := inv_injective (mul_right_cancel h2)
      have hu : ((ψ x.2⁻¹ : Kˣ) : K) ≠ 0 := (ψ x.2⁻¹).ne_zero
      rw [← hs] at h1
      have := mul_left_cancel₀ hu h1
      exact Prod.ext (sub_right_injective this) hs
  have hcard := Finset.card_le_mul_card_image (Finset.univ : Finset (K × Kˣ)) _ hfib
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_units] at hcard
  have himg : ((Finset.univ : Finset (K × Kˣ)).image f).card ≤ Nat.card Y := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have hq2 : 2 ≤ Nat.card K := Finite.one_lt_card
  rw [← Nat.card_eq_fintype_card] at hcard
  have : Nat.card K * (Nat.card K - 1) ≤ (Nat.card K - 1) * Nat.card Y :=
    hcard.trans (Nat.mul_le_mul_left _ himg)
  have hpos : 0 < Nat.card K - 1 := by omega
  nlinarith

end Frob

end CFSG.Applications.LeanEval.FiveTransitive
