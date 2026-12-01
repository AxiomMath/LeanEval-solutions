module

public import CFSG.LieType.Ree.SuzukiBorelStructure
public import CFSG.LieType.Ree.SuzukiFrobeniusExponents
public import CFSG.LieType.Ree.SuzukiUnipotentStructure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.Basic

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

/-- A proper additive subgroup `A` of a finite field, stable under multiplication by a set `S` of
nonzero elements, satisfies `(|S| + 1) · |A| ≤ |K|`. -/
theorem coset_bound {K : Type*} [Field K] [Finite K] (A : AddSubgroup K) (S : Set K)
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


open CFSG.Blueprint CFSG.LieType.Ree MulAction

section Frob

variable {a : ℕ} {K : Type} [Field K] [Finite K]

private theorem sz0_mul (hK : Nat.card K = 2 ^ (2 * a + 1)) (v w : K) :
    suzukiSElt a K 0 v * suzukiSElt a K 0 w = suzukiSElt a K 0 (v + w) := by
  rw [suzukiSElt_mul hK, suzukiSElt_inj]
  refine ⟨by simp, ?_⟩
  simp [zero_pow (pow_ne_zero (a + 1) (two_ne_zero : (2 : ℕ) ≠ 0))]

private theorem sz0_inv (hK : Nat.card K = 2 ^ (2 * a + 1)) (v : K) :
    (suzukiSElt a K 0 v)⁻¹ = suzukiSElt a K 0 v := by
  rw [suzukiSElt_inv hK, suzukiSElt_inj]
  refine ⟨rfl, ?_⟩
  simp [zero_pow (Nat.succ_ne_zero (2 ^ (a + 1)))]

private theorem sz0_zero (hK : Nat.card K = 2 ^ (2 * a + 1)) :
    suzukiSElt a K 0 0 = 1 := suzukiSElt_zero_zero hK

private theorem two_eq_zero (hK : Nat.card K = 2 ^ (2 * a + 1)) (x : K) : x + x = 0 := by
  obtain ⟨h2, -⟩ := suzuki_frob_data a hK
  linear_combination x * h2

/-- conjugation by `D l` on the centre coordinate -/
private theorem sz0_conj (hK : Nat.card K = 2 ^ (2 * a + 1)) (l : Kˣ) (v : K) :
    (suzukiDElt a K l)⁻¹ * suzukiSElt a K 0 v * suzukiDElt a K l =
      suzukiSElt a K 0 ((l : K) ^ (2 ^ (a + 1) + 1) * v) := by
  rw [suzukiDElt_conj hK, mul_zero]

private theorem sz0_conj' (hK : Nat.card K = 2 ^ (2 * a + 1)) (l : Kˣ) (v : K) :
    suzukiDElt a K l * suzukiSElt a K 0 v * (suzukiDElt a K l)⁻¹ =
      suzukiSElt a K 0 (((l⁻¹ : Kˣ) : K) ^ (2 ^ (a + 1) + 1) * v) := by
  rw [suzukiDElt_conj' hK, mul_zero]

/-- The subgroup `Z₀ ⋊ T` of the Suzuki group. -/
noncomputable def szFrob (hK : Nat.card K = 2 ^ (2 * a + 1)) : Subgroup (suzukiGroup a K) where
  carrier := {g | ∃ (v : K) (l : Kˣ), g = suzukiSElt a K 0 v * suzukiDElt a K l}
  mul_mem' := by
    rintro _ _ ⟨v, l, rfl⟩ ⟨v', l', rfl⟩
    refine ⟨v + ((l⁻¹ : Kˣ) : K) ^ (2 ^ (a + 1) + 1) * v', l * l', ?_⟩
    rw [← sz0_mul hK, ← sz0_conj' hK, ← suzukiDElt_mul]
    group
  one_mem' := ⟨0, 1, by rw [sz0_zero hK, suzukiDElt_one, one_mul]⟩
  inv_mem' := by
    rintro _ ⟨v, l, rfl⟩
    refine ⟨(l : K) ^ (2 ^ (a + 1) + 1) * v, l⁻¹, ?_⟩
    have h1 : suzukiDElt a K l⁻¹ * suzukiSElt a K 0 v * (suzukiDElt a K l⁻¹)⁻¹ =
        suzukiSElt a K 0 ((((l⁻¹)⁻¹ : Kˣ) : K) ^ (2 ^ (a + 1) + 1) * v) := sz0_conj' hK _ _
    rw [inv_inv] at h1
    rw [mul_inv_rev, sz0_inv hK, suzukiDElt_inv, ← h1, inv_mul_cancel_right]

theorem mem_szFrob {hK : Nat.card K = 2 ^ (2 * a + 1)} {g : suzukiGroup a K} :
    g ∈ szFrob hK ↔ ∃ (v : K) (l : Kˣ), g = suzukiSElt a K 0 v * suzukiDElt a K l := Iff.rfl

theorem szFrob_coord_inj (hK : Nat.card K = 2 ^ (2 * a + 1)) {v v' : K} {l l' : Kˣ}
    (h : suzukiSElt a K 0 v * suzukiDElt a K l = suzukiSElt a K 0 v' * suzukiDElt a K l') :
    v = v' ∧ l = l' := by
  have hB : ∀ (v : K) (l : Kˣ), suzukiSElt a K 0 v * suzukiDElt a K l ∈ suzukiB a K := fun v l =>
    mul_mem (suzukiU_le_suzukiB a K (suzukiSElt_mem_suzukiU a K _ _))
      (le_sup_right (a := suzukiU a K) (b := suzukiT a K) (suzukiDElt_mem_suzukiT a K l))
  obtain ⟨-, -, -, -, -, -, huniq, -⟩ := suzuki_borel_structure hK
  obtain ⟨p, hp, hpu⟩ := huniq _ (hB v l)
  have h1 := hpu ((0, v), l) rfl
  have h2 := hpu ((0, v'), l') (by exact h)
  have := h1.trans h2.symm
  simp only [Prod.mk.injEq] at this
  exact ⟨this.1.2, this.2⟩

theorem szFrob_card (hK : Nat.card K = 2 ^ (2 * a + 1)) :
    Nat.card (szFrob hK) = Nat.card K * (Nat.card K - 1) := by
  have e : (K × Kˣ) ≃ szFrob hK :=
    Equiv.ofBijective (fun p => ⟨suzukiSElt a K 0 p.1 * suzukiDElt a K p.2, p.1, p.2, rfl⟩)
      ⟨fun p q h => by
        have := szFrob_coord_inj hK (Subtype.ext_iff.1 h)
        exact Prod.ext this.1 this.2,
       fun g => by
        obtain ⟨g, v, l, rfl⟩ := g
        exact ⟨(v, l), rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_units]



private theorem pow_theta_injective (hK : Nat.card K = 2 ^ (2 * a + 1)) :
    Function.Injective fun l : Kˣ => (l : K) ^ (2 ^ (a + 1) + 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hbij, -⟩ := suzuki_frobenius_exponents a K hK
  intro l l' h
  have h1 : l ^ (2 ^ (a + 1) + 1) = l' ^ (2 ^ (a + 1) + 1) := by
    apply Units.ext
    simpa using h
  apply hbij.1
  simp only
  have e : ((2 : ℤ) ^ (a + 1) + 1) = ((2 ^ (a + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, zpow_natCast, zpow_natCast]
  exact h1

/-- **Frobenius orbit bound.** If `Z₀` does not fix a point `y`, the `Z₀ ⋊ T`-orbit of `y` has at
least `q` points. -/
theorem szFrob_orbit {Y : Type} [Finite Y] [MulAction (suzukiGroup a K) Y]
    (hK : Nat.card K = 2 ^ (2 * a + 1)) (y : Y)
    (hy : ∃ v : K, suzukiSElt a K 0 v • y ≠ y) : Nat.card K ≤ Nat.card Y := by
  classical
  have hneg : ∀ v : K, -v = v := fun v => by
    have := two_eq_zero hK v
    linear_combination (-1 : K) * this
  let A : AddSubgroup K :=
    { carrier := {v | suzukiSElt a K 0 v • y = y}
      add_mem' := fun {v w} hv hw => by
        have hv' : suzukiSElt a K 0 v • y = y := hv
        have hw' : suzukiSElt a K 0 w • y = y := hw
        show suzukiSElt a K 0 (v + w) • y = y
        rw [← sz0_mul hK, mul_smul, hw', hv']
      zero_mem' := by
        show suzukiSElt a K 0 0 • y = y
        rw [sz0_zero hK, one_smul]
      neg_mem' := fun {v} hv => by
        show suzukiSElt a K 0 (-v) • y = y
        rw [hneg]; exact hv }
  have hAmem : ∀ v, v ∈ A ↔ suzukiSElt a K 0 v • y = y := fun v => Iff.rfl
  let Mset : Set Kˣ := {l | ∃ v : K, (suzukiSElt a K 0 v * suzukiDElt a K l) • y = y}
  let w : Kˣ → K := fun l => if h : l ∈ Mset then h.choose else 0
  have hw : ∀ l ∈ Mset, (suzukiSElt a K 0 (w l) * suzukiDElt a K l) • y = y := by
    intro l hl
    simp only [w, dif_pos hl]
    exact hl.choose_spec
  -- the stabiliser embeds in `A × Mset`
  let Stab := MulAction.stabilizer (szFrob hK) y
  let coord : szFrob hK → K × Kˣ := fun g => (g.2.choose, g.2.choose_spec.choose)
  have hcoord : ∀ g : szFrob hK,
      g.1 = suzukiSElt a K 0 (coord g).1 * suzukiDElt a K (coord g).2 :=
    fun g => g.2.choose_spec.choose_spec
  have hstab : ∀ g : Stab, (suzukiSElt a K 0 (coord g.1).1 * suzukiDElt a K (coord g.1).2) • y = y := by
    intro g
    have h1 : (g.1 : szFrob hK) • y = y := g.2
    have h2 : (g.1.1 : suzukiGroup a K) • y = y := h1
    rwa [hcoord g.1] at h2
  have hF : ∀ g : Stab, ((coord g.1).1 + w (coord g.1).2, (coord g.1).2) ∈ ((A : Set K) ×ˢ Mset) := by
    intro g
    have hl : (coord g.1).2 ∈ Mset := ⟨_, hstab g⟩
    refine ⟨?_, hl⟩
    show suzukiSElt a K 0 ((coord g.1).1 + w (coord g.1).2) • y = y
    have e : suzukiSElt a K 0 ((coord g.1).1 + w (coord g.1).2) =
        (suzukiSElt a K 0 (coord g.1).1 * suzukiDElt a K (coord g.1).2) *
          (suzukiSElt a K 0 (w (coord g.1).2) * suzukiDElt a K (coord g.1).2)⁻¹ := by
      rw [← sz0_mul hK, mul_inv_rev, sz0_inv hK]
      group
    rw [e, mul_smul, inv_smul_eq_iff.2 (hw _ hl).symm, hstab g]
  let F : Stab → ↥((A : Set K) ×ˢ Mset) := fun g => ⟨_, hF g⟩
  have hFinj : Function.Injective F := by
    intro g g' h
    have h' := congrArg Subtype.val h
    simp only [F, Prod.mk.injEq] at h'
    obtain ⟨h1, h2⟩ := h'
    have h3 : (coord g.1).2 = (coord g'.1).2 := h2
    have h4 : (coord g.1).1 = (coord g'.1).1 := by
      rw [← h3] at h1
      exact add_right_cancel h1
    apply Subtype.ext
    apply Subtype.ext
    rw [hcoord g.1, hcoord g'.1, h3, h4]
  have hstabA : Nat.card Stab ≤ Nat.card A * Nat.card Mset := by
    have := Nat.card_le_card_of_injective F hFinj
    rwa [Nat.card_congr (Equiv.Set.prod (A : Set K) Mset), Nat.card_prod] at this
  -- coset bound
  have hAne : A ≠ ⊤ := by
    obtain ⟨v, hv⟩ := hy
    intro htop
    exact hv ((hAmem v).1 (htop ▸ AddSubgroup.mem_top v))
  let S : Set K := (fun l : Kˣ => (l : K) ^ (2 ^ (a + 1) + 1)) '' Mset
  have hS : ∀ s ∈ S, ∀ x ∈ A, s * x ∈ A := by
    rintro _ ⟨l, hl, rfl⟩ x hx
    have hh := hw l hl
    set h := suzukiSElt a K 0 (w l) * suzukiDElt a K l with hhdef
    have hcomm : suzukiSElt a K 0 (w l) * suzukiSElt a K 0 x * suzukiSElt a K 0 (w l) =
        suzukiSElt a K 0 x := by
      rw [sz0_mul hK, sz0_mul hK]
      congr 1
      linear_combination two_eq_zero hK (w l)
    have e : suzukiSElt a K 0 ((l : K) ^ (2 ^ (a + 1) + 1) * x) =
        h⁻¹ * suzukiSElt a K 0 x * h := by
      rw [← sz0_conj hK, hhdef, mul_inv_rev, sz0_inv hK]
      rw [show (suzukiDElt a K l)⁻¹ * suzukiSElt a K 0 (w l) * suzukiSElt a K 0 x *
          (suzukiSElt a K 0 (w l) * suzukiDElt a K l) =
          (suzukiDElt a K l)⁻¹ * (suzukiSElt a K 0 (w l) * suzukiSElt a K 0 x *
            suzukiSElt a K 0 (w l)) * suzukiDElt a K l by group, hcomm]
    show suzukiSElt a K 0 ((l : K) ^ (2 ^ (a + 1) + 1) * x) • y = y
    rw [e, mul_smul, mul_smul, hh, (hAmem x).1 hx, inv_smul_eq_iff.2 hh.symm]
  have h0 : (0 : K) ∉ S := by
    rintro ⟨l, -, hl⟩
    exact pow_ne_zero _ l.ne_zero hl
  have hcb := coset_bound A S hS h0 hAne
  have hSc : Nat.card S = Nat.card Mset :=
    Nat.card_image_of_injective (pow_theta_injective hK) Mset
  rw [hSc] at hcb
  have hApos : 0 < Nat.card A := Nat.card_pos
  have hStabLe : Nat.card Stab ≤ Nat.card K - 1 := by
    have : Nat.card A * Nat.card Mset + Nat.card A ≤ Nat.card K := by nlinarith
    omega
  have horb' : Nat.card (MulAction.stabilizer (szFrob hK) y) *
      (MulAction.stabilizer (szFrob hK) y).index = Nat.card (szFrob hK) := Subgroup.card_mul_index _
  have hidx : (MulAction.stabilizer (szFrob hK) y).index =
      Nat.card (MulAction.orbit (szFrob hK) y) := by
    rw [MulAction.index_stabilizer, Nat.card_coe_set_eq]
  have horb : Nat.card (MulAction.orbit (szFrob hK) y) *
      Nat.card (MulAction.stabilizer (szFrob hK) y) = Nat.card K * (Nat.card K - 1) := by
    rw [← szFrob_card hK, ← horb', hidx, mul_comm]
  have hq2 : 2 ≤ Nat.card K := Finite.one_lt_card
  have hq : Nat.card K ≤ Nat.card (MulAction.orbit (szFrob hK) y) := by
    by_contra hlt
    push Not at hlt
    have h1 : Nat.card (MulAction.orbit (szFrob hK) y) ≤ Nat.card K - 1 := by omega
    have hStabLe' : Nat.card (MulAction.stabilizer (szFrob hK) y) ≤ Nat.card K - 1 := hStabLe
    have h2 := Nat.mul_le_mul h1 hStabLe'
    have h3 : Nat.card K * (Nat.card K - 1) = (Nat.card (MulAction.orbit (szFrob hK) y)) *
        Nat.card (MulAction.stabilizer (szFrob hK) y) := horb.symm
    have h4 : (Nat.card K - 1) * (Nat.card K - 1) < Nat.card K * (Nat.card K - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  exact hq.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

end Frob

end CFSG.Applications.LeanEval.FiveTransitive
