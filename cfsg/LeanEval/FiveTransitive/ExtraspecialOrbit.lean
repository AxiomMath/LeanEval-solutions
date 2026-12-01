module

public import CFSG.Foundations.Basic
public import CFSG.ThirdParty.QiuzhenCFSG.Theory.Frattini.PGroup
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.ZMod.Torsion
public import Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open MulAction Subgroup
open scoped commutatorElement

/-- Counting core: if `H ≤ E` meets the center `Z` of the extraspecial group `E` trivially, then
`2 * |H|^2 ≤ |E|`. -/
theorem two_mul_card_sq_le_of_inf_center_eq_bot {E : Type*} [Group E] [Finite E]
    (hE : CFSG.IsExtraspecialPGroup 2 E) (H : Subgroup E) (hHZ : H ⊓ center E = ⊥) :
    2 * Nat.card H ^ 2 ≤ Nat.card E := by
  obtain ⟨hp, hcomm, hfr, hZc⟩ := hE
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (IsPGroup 2 E) := ⟨hp⟩
  set Z := center E with hZdef
  have hcommZ : ∀ a b : E, ⁅a, b⁆ ∈ Z := fun a b => by
    rw [← hcomm]; exact commutator_mem_commutator (mem_top a) (mem_top b)
  have hsqZ : ∀ x : E, x ^ 2 ∈ Z := fun x => by
    rw [← hfr]; exact pth_power_mem_frattini_of_isPGroup (p := 2) x
  have hcen : ∀ z ∈ Z, ∀ g : E, g * z = z * g := fun z hz g => mem_center_iff.mp hz g
  set N : Subgroup E := H ⊔ Z with hN
  have hZN : Z ≤ N := le_sup_right
  have hHN : H ≤ N := le_sup_left
  haveI : N.Normal := by
    refine ⟨fun n hn g => ?_⟩
    have : g * n * g⁻¹ = ⁅g, n⁆ * n := by simp [commutatorElement_def]
    rw [this]
    exact mul_mem (hZN (hcommZ g n)) hn
  have hcommN : commutator E ≤ N := by
    rw [hcomm]; exact hZN
  haveI : IsMulCommutative (E ⧸ N) :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := N)).2 hcommN
  letI : CommGroup (E ⧸ N) := IsMulCommutative.instCommGroup
  have hexp : Monoid.exponent (E ⧸ N) ∣ 2 := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hZN (hsqZ x)
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI h2 : HasEnoughRootsOfUnity (ZMod 3) 2 :=
    inferInstanceAs (HasEnoughRootsOfUnity (ZMod 3) (3 - 1))
  haveI : HasEnoughRootsOfUnity (ZMod 3) (Monoid.exponent (E ⧸ N)) :=
    HasEnoughRootsOfUnity.of_dvd (ZMod 3) hexp
  have hQ := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (E ⧸ N) (ZMod 3)
  haveI : IsCyclic Z := isCyclic_of_prime_card (p := 2) hZc
  have hU : Nat.card Z = Nat.card (ZMod 3)ˣ := by
    rw [hZc, Nat.card_eq_fintype_card, ZMod.card_units]
  let ι : Z ≃* (ZMod 3)ˣ := mulEquivOfCyclicCardEq hU
  -- commutator with `a`, as a homomorphism `E →* Z`
  have hmul : ∀ a e e' : E, ⁅a, e * e'⁆ = ⁅a, e⁆ * ⁅a, e'⁆ := fun a e e' => by
    have h1 : ⁅a, e * e'⁆ = ⁅a, e⁆ * (e * ⁅a, e'⁆ * e⁻¹) := by
      simp [commutatorElement_def]; group
    rw [h1, hcen _ (hcommZ a e') e, mul_inv_cancel_right]
  let ψ : E → E →* (ZMod 3)ˣ := fun a =>
    ι.toMonoidHom.comp (MonoidHom.mk' (fun e => (⟨⁅a, e⁆, hcommZ a e⟩ : Z)) (fun e e' =>
      Subtype.ext (hmul a e e')))
  have hψ : ∀ a e, ψ a e = ι ⟨⁅a, e⁆, hcommZ a e⟩ := fun _ _ => rfl
  have hker : ∀ a ∈ H, N ≤ (ψ a).ker := by
    intro a ha
    refine sup_le ?_ ?_
    · intro e he
      rw [MonoidHom.mem_ker, hψ]
      have hm : ⁅a, e⁆ ∈ H ⊓ Z := ⟨(H.mul_mem (H.mul_mem (H.mul_mem ha he) (H.inv_mem ha))
        (H.inv_mem he)), hcommZ a e⟩
      rw [hHZ] at hm
      have : (⟨⁅a, e⁆, hcommZ a e⟩ : Z) = 1 := Subtype.ext (by simpa using hm)
      rw [this, map_one]
    · intro e he
      rw [MonoidHom.mem_ker, hψ]
      have : (⟨⁅a, e⁆, hcommZ a e⟩ : Z) = 1 := Subtype.ext (by
        simp [commutatorElement_def, mul_inv_eq_one, hcen e he a])
      rw [this, map_one]
  let F : H → (E ⧸ N →* (ZMod 3)ˣ) := fun a => QuotientGroup.lift N (ψ a) (hker a a.2)
  have hF : ∀ (a : H) (e : E), F a (e : E ⧸ N) = ψ a e := fun a e => rfl
  have hFinj : Function.Injective F := by
    intro a b hab
    have hψab : ∀ e : E, ⁅(a : E), e⁆ = ⁅(b : E), e⁆ := by
      intro e
      have := congrArg (fun f => f (e : E ⧸ N)) hab
      simp only [hF, hψ] at this
      exact congrArg Subtype.val (ι.injective this)
    have hc : (b : E)⁻¹ * a ∈ Z := by
      rw [mem_center_iff]
      intro g
      have := hψab g
      simp only [commutatorElement_def] at this
      have h3 : (a : E) * g * (a : E)⁻¹ = b * g * (b : E)⁻¹ := by
        simpa using this
      calc g * ((b : E)⁻¹ * a) = (b : E)⁻¹ * ((b : E) * g * (b : E)⁻¹) * a := by group
        _ = (b : E)⁻¹ * ((a : E) * g * (a : E)⁻¹) * a := by rw [h3]
        _ = (b : E)⁻¹ * a * g := by group
    have hH : (b : E)⁻¹ * a ∈ H := H.mul_mem (H.inv_mem b.2) a.2
    have : (b : E)⁻¹ * a ∈ H ⊓ Z := ⟨hH, hc⟩
    rw [hHZ, mem_bot, inv_mul_eq_one] at this
    exact Subtype.ext this.symm
  haveI : Finite (E ⧸ N →* (ZMod 3)ˣ) :=
    Finite.of_injective (fun f : E ⧸ N →* (ZMod 3)ˣ => (f : E ⧸ N → (ZMod 3)ˣ))
      DFunLike.coe_injective
  have h1 : Nat.card H ≤ Nat.card (E ⧸ N) := hQ ▸ Nat.card_le_card_of_injective F hFinj
  let G : H × Z → N := fun p => ⟨(p.1 : E) * p.2, mul_mem (hHN p.1.2) (hZN p.2.2)⟩
  have hGinj : Function.Injective G := by
    rintro ⟨a, z⟩ ⟨b, w⟩ h
    have h' : (a : E) * z = b * w := congrArg Subtype.val h
    have : (b : E)⁻¹ * a ∈ H ⊓ Z := by
      refine ⟨H.mul_mem (H.inv_mem b.2) a.2, ?_⟩
      have : (b : E)⁻¹ * a = w * (z : E)⁻¹ := by
        have h4 : (a : E) = b * w * (z : E)⁻¹ := by rw [← h']; group
        rw [h4]
        group
      rw [this]
      exact Z.mul_mem w.2 (Z.inv_mem z.2)
    rw [hHZ, mem_bot, inv_mul_eq_one] at this
    have hab : a = b := Subtype.ext this.symm
    subst hab
    have : (z : E) = w := mul_left_cancel h'
    exact Prod.ext rfl (Subtype.ext this)
  have h2' : Nat.card H * 2 ≤ Nat.card N := by
    have := Nat.card_le_card_of_injective G hGinj
    rwa [Nat.card_prod, hZc] at this
  have hE := Subgroup.card_eq_card_quotient_mul_card_subgroup N
  calc 2 * Nat.card H ^ 2 = Nat.card H * (Nat.card H * 2) := by ring
    _ ≤ Nat.card (E ⧸ N) * Nat.card N := Nat.mul_le_mul h1 h2'
    _ = Nat.card E := hE.symm

/-- **Node XORB.** A faithful action of an extraspecial 2-group of order `2^(2m+1)` has an orbit
of size at least `2^(m+1)`. -/
theorem exists_large_orbit_of_extraspecial {E X : Type*} [Group E] [Finite E]
    [MulAction E X] [FaithfulSMul E X] (hE : CFSG.IsExtraspecialPGroup 2 E) {m : ℕ}
    (hcard : Nat.card E = 2 ^ (2 * m + 1)) :
    ∃ x : X, 2 ^ (m + 1) ≤ Nat.card (orbit E x) := by
  have hZc : Nat.card (center E) = 2 := hE.2.2.2
  -- some central element acts nontrivially
  obtain ⟨z, hz, hz1⟩ : ∃ z ∈ center E, z ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have : Nat.card (center E) = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => Subtype.ext ((hcon a a.2).trans (hcon b b.2).symm)⟩, ⟨1⟩⟩
    omega
  obtain ⟨x, hx⟩ : ∃ x : X, z • x ≠ x := by
    by_contra hcon
    push Not at hcon
    exact hz1 (eq_of_smul_eq_smul (fun y => by rw [one_smul]; exact hcon y))
  set H := stabilizer E x with hH
  have hHZ : H ⊓ center E = ⊥ := by
    have hdvd : Nat.card (H ⊓ center E : Subgroup E) ∣ 2 :=
      hZc ▸ Subgroup.card_dvd_of_le inf_le_right
    rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h | h
    · exact Subgroup.card_eq_one.1 h
    · exfalso
      have heq : H ⊓ center E = center E :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h, hZc])
      have hzK : z ∈ center E := hz
      rw [← heq] at hzK
      exact hx (mem_stabilizer_iff.1 hzK.1)
  have h2 := two_mul_card_sq_le_of_inf_center_eq_bot hE H hHZ
  have horb : Nat.card (orbit E x) * Nat.card H = Nat.card E := by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer E x),
      Subgroup.card_eq_card_quotient_mul_card_subgroup H]
  rw [hcard] at h2 horb
  have hHle : Nat.card H ≤ 2 ^ m := by
    by_contra hlt
    push Not at hlt
    have : 2 ^ (2 * m + 1) < 2 * Nat.card H ^ 2 := by
      calc 2 ^ (2 * m + 1) = 2 * (2 ^ m) ^ 2 := by ring
        _ < 2 * Nat.card H ^ 2 := by
          have := Nat.pow_lt_pow_left hlt (two_ne_zero)
          omega
    omega
  refine ⟨x, ?_⟩
  by_contra hlt
  push Not at hlt
  have : Nat.card (orbit E x) * Nat.card H < 2 ^ (m + 1) * 2 ^ m := by
    calc Nat.card (orbit E x) * Nat.card H ≤ Nat.card (orbit E x) * 2 ^ m :=
          Nat.mul_le_mul_left _ hHle
      _ < 2 ^ (m + 1) * 2 ^ m := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
  have e : 2 ^ (m + 1) * 2 ^ m = 2 ^ (2 * m + 1) := by ring
  omega

end CFSG.Applications.LeanEval.FiveTransitive
