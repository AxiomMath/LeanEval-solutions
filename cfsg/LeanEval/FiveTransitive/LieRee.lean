module

public import LeanEval.FiveTransitive.LieReeAssembly
public import CFSG.LieType.Ree.SmallReeFixedGroupSchreier
public import CFSG.LieType.Ree.SmallReeTorusAction
public import CFSG.LieType.Ree.SmallReeFrattini
public import CFSG.LieType.Ree.SmallReeModelSchreier
public import CFSG.Adapters.TauCetiExceptional.ReeBridge
public import LeanEval.FiveTransitive.Hyp
public import CFSG.Permutation.FiveTransitive.Reduction

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.LieType.Ree CFSG.LieType.Ree.ReeTag CFSG.LieType.Chevalley CFSG.Blueprint CFSG.Blueprint.Chevalley
open MulAction Subgroup

/-- The concrete data of the small Ree group `Γ = ²G₂(K)` needed by `ree_abstract`. -/
theorem ree_concrete (a : ℕ) (ha : 1 ≤ a) (K : Type) [Field K] [Finite K]
    [CharP K ReeTag.G2.prime] (hK : Nat.card K = 3 ^ (2 * a + 1)) :
    ∃ (U : Subgroup (ReeTag.G2.reeGamma K a))
      (φ : K → ReeTag.G2.reeGamma K a) (τ : Kˣ →* ReeTag.G2.reeGamma K a) (ψ : Kˣ →* Kˣ),
      Nat.card (ReeTag.G2.reeGamma K a) =
        (3 ^ (2 * a + 1)) ^ 3 * ((3 ^ (2 * a + 1)) ^ 3 + 1) * (3 ^ (2 * a + 1) - 1) ∧
      Nat.card U = (3 ^ (2 * a + 1)) ^ 3 ∧
      (∀ g : ReeTag.G2.reeGamma K a, g ∉ normalizer (U : Set (ReeTag.G2.reeGamma K a)) →
        U ⊓ cj g U = ⊥) ∧
      Nat.card (normalizer (U : Set (ReeTag.G2.reeGamma K a))) =
        (3 ^ (2 * a + 1)) ^ 3 * (3 ^ (2 * a + 1) - 1) ∧
      (∀ x y, φ (x + y) = φ x * φ y) ∧ (∃ c, φ c ≠ 1) ∧ Function.Injective ψ ∧
      (∀ s c, τ s * φ c * (τ s)⁻¹ = φ ((ψ s : K) * c)) := by
  classical
  obtain ⟨w₀, hw₀, -⟩ := weyl_longest_element ReeTag.G2.tag
  obtain ⟨hn, hne, hfaith, htrans, hbij, hmul, hreg, hcardΩ, hcardB, hcardΓ, hP, hstab, hUn, hNU,
    hNUV⟩ := small_Ree_Borel_coset_Sylow_action a K hK w₀ hw₀
  set Γ := ReeTag.G2.reeGamma K a with hΓdef
  set B' := (ReeTag.G2.reeFixedBorel K a).subgroupOf Γ with hB'
  set U' := (ReeTag.G2.reeFixedPosUnipotent K a).subgroupOf Γ with hU'
  have hUΓ : ReeTag.G2.reeFixedPosUnipotent K a ≤ Γ := ReeTag.reeFixedPosUnipotent_le_reeGamma
  have hBΓ : ReeTag.G2.reeFixedBorel K a ≤ Γ := ReeTag.reeFixedBorel_le_reeGamma
  have hTΓ : ReeTag.G2.reeFixedTorus K a ≤ Γ :=
    ReeTag.reeFixedTorus_le_reeFixedBorel.trans hBΓ
  obtain ⟨-, hcardU⟩ := small_Ree_positive_fixed_coordinates a K hK
  have hcardU' : Nat.card U' = (3 ^ (2 * a + 1)) ^ 3 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hUΓ).toEquiv, hcardU]
  have hcardB' : Nat.card B' = (3 ^ (2 * a + 1)) ^ 3 * (3 ^ (2 * a + 1) - 1) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hBΓ).toEquiv, hcardB]
  -- translation group
  let φ : K → Γ := fun c =>
    ⟨smallReeCoord a K 0 0 c, hUΓ (smallReeCoord_mem_reeFixedPosUnipotent hK 0 0 c)⟩
  -- torus
  let τ : Kˣ →* Γ :=
    { toFun := fun s => ⟨smallReeTorusElt a K s, hTΓ (ReeTag.smallReeTorusElt_mem hK s)⟩
      map_one' := Subtype.ext smallReeTorusElt_one
      map_mul' := fun s t => Subtype.ext (smallReeTorusElt_mul s t) }
  have h3 : CharP K 3 := inferInstanceAs (CharP K ReeTag.G2.prime)
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI : ExpChar K 3 := ExpChar.prime Nat.prime_three
  let ψ : Kˣ →* Kˣ := powMonoidHom (3 ^ a)
  refine ⟨U', φ, τ, ψ, ?_, hcardU', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcardΓ]; ring
  · -- TI
    intro g hg
    rw [hNU] at hg
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxU, hxc⟩ := hx
    have hgω : g • (QuotientGroup.mk 1 : Γ ⧸ B') ≠ QuotientGroup.mk 1 := by
      intro h
      apply hg
      have : g ∈ MulAction.stabilizer Γ (QuotientGroup.mk 1 : Γ ⧸ B') := h
      rwa [hstab] at this
    obtain ⟨u, hu1, hu2⟩ := hreg (g • QuotientGroup.mk 1) (g • QuotientGroup.mk 1) hgω hgω
    have hUB : ∀ y : Γ, y ∈ U' → y • (QuotientGroup.mk 1 : Γ ⧸ B') = QuotientGroup.mk 1 := by
      intro y hy
      have : y ∈ MulAction.stabilizer Γ (QuotientGroup.mk 1 : Γ ⧸ B') := by
        rw [hstab]
        rw [Subgroup.mem_subgroupOf] at hy ⊢
        exact ReeTag.reeFixedPosUnipotent_le_reeFixedBorel hy
      exact this
    have hx'' : x • (g • (QuotientGroup.mk 1 : Γ ⧸ B')) = g • QuotientGroup.mk 1 := by
      have e : x * g = g * (g⁻¹ * x * g) := by group
      rw [← mul_smul, e, mul_smul, hUB _ (mem_cj.1 hxc)]
    have h1 : (⟨x, hxU⟩ : U') = u := hu2 _ hx''
    have h2 : (1 : U') = u := hu2 _ (by simp)
    have : x = 1 := congrArg Subtype.val (h1.trans h2.symm)
    rw [this]; exact Subgroup.one_mem _
  · rw [hNU]; exact hcardB'
  · intro x y
    apply Subtype.ext
    have := smallReeCoord_zero_mul (a := a) (K := K) 0 x 0 y
    rw [add_zero] at this
    exact this.symm
  · refine ⟨1, fun h => ?_⟩
    have h1 : smallReeCoord a K 0 0 1 = smallReeCoord a K 0 0 0 := by
      have := congrArg Subtype.val h
      have e1 : ((1 : Γ) : ModGL ReeTag.G2.tag K) = smallReeCoord a K 0 0 0 :=
        (smallReeCoord_zero (K := K) (a := a)).symm
      rw [e1] at this
      exact this
    have := (bijOn_smallReeCoord hK).2.1 (Set.mem_univ ((0 : K), (0 : K), (1 : K)))
      (Set.mem_univ ((0 : K), (0 : K), (0 : K))) h1
    simp at this
  · intro s t hst
    have h1 : (s : K) ^ 3 ^ a = (t : K) ^ 3 ^ a := by
      have := congrArg (fun u : Kˣ => (u : K)) hst
      simpa [ψ] using this
    have h2 := (iterateFrobenius K 3 a).injective (by simpa [iterateFrobenius_def] using h1)
    exact Units.ext h2
  · intro s c
    apply Subtype.ext
    have := (small_Ree_positive_torus_action a K hK).2.1 s 0 0 c
    simp only [mul_zero] at this
    show smallReeTorusElt a K s * smallReeCoord a K 0 0 c * (smallReeTorusElt a K s)⁻¹ =
      smallReeCoord a K 0 0 ((s : K) ^ 3 ^ a * c)
    exact this

open Equiv in
/-- **Ree groups.** The socle `N` of a `SocleSetup` is not a small Ree group `²G₂(3^(2m+1))`. -/
theorem SocleSetup.not_lie_ree {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N) (m : ℕ) (hm : 1 ≤ m)
    (hv : (TauCeti.LieTypeIndex.reeG2 m).Valid)
    (e : N ≃* (TauCeti.CFSGIndex.lie ⟨.reeG2 m, hv⟩).Group) : False := by
  classical
  let K := GaloisField 3 (2 * m + 1)
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hK : Nat.card K = 3 ^ (2 * m + 1) := GaloisField.card 3 (2 * m + 1) (by omega)
  haveI : Finite K := inferInstance
  haveI : CharP K ReeTag.G2.prime := inferInstanceAs (CharP K 3)
  obtain ⟨b⟩ := CFSG.TauCetiBridge.reeG2Bridge m hv K hK
  obtain ⟨E⟩ := nonempty_derivedCentralQuotient_mulEquiv_reeGamma_G2 (K := K) (a := m) hm hK
  have e' : N ≃* DerivedCentralQuotient (ReeTag.G2.reeGamma K m) :=
    (e.trans b.symm).trans (by rw [ReeTag.reeGamma_eq_reeFixedGroup]; exact MulEquiv.refl _)
  let Eg : N ≃* ReeTag.G2.reeGamma K m := e'.trans E
  obtain ⟨U, φ, τ, ψ, hΓ, hUc, hTI, hB, hφ, hφ1, hψ, hconj⟩ := ree_concrete m hm K hK
  haveI : Finite (ReeTag.G2.reeGamma K m) := Finite.of_equiv N Eg.toEquiv
  letI : MulAction (ReeTag.G2.reeGamma K m) X := MulAction.compHom X Eg.symm.toMonoidHom
  have hsmul : ∀ (g : ReeTag.G2.reeGamma K m) (x : X), g • x = (Eg.symm g) • x := fun g x => rfl
  haveI : FaithfulSMul (ReeTag.G2.reeGamma K m) X := by
    refine ⟨fun {g g'} hgg => ?_⟩
    apply Eg.symm.injective
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have := hgg x
    rw [hsmul, hsmul] at this
    exact this
  have h3 : IsMultiplyPretransitive (ReeTag.G2.reeGamma K m) X 3 := by
    haveI := h.three
    refine ⟨fun x y => ?_⟩
    obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N x y
    refine ⟨Eg n, ?_⟩
    ext i
    have h1 : (Eg.symm (Eg n)) = n := Eg.symm_apply_apply n
    show (Eg.symm (Eg n)) • (x i) = y i
    rw [h1]
    exact DFunLike.congr_fun hn i
  have hd : (Fintype.card X).descFactorial 4 ∣ Nat.card (ReeTag.G2.reeGamma K m) := by
    have := CFSG.FiveTransitive.descFactorial_dvd_card_of_isMultiplyPretransitive N X 4
      (by have := h.card_ge; omega) h.four
    rwa [Nat.card_congr Eg.toEquiv] at this
  exact ree_abstract (2 * m + 1) (by omega) hK hΓ U hUc hTI hB φ hφ hφ1 τ ψ hψ hconj h3
    h.card_ge hd

end CFSG.Applications.LeanEval.FiveTransitive
