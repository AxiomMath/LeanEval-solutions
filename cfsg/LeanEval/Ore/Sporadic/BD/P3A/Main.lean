module

public import LeanEval.Ore.Sporadic.BD.P3A.ShatMain

/-!
# P3A: `hodd3A` in native `B`, conditional on the outer-coset facts

`P3AOuter` is the one remaining input: for `w ∈ sphereThree v`, every `q ∈ Q \ Q′`
(`Q = vStab v ⊓ vStab w`, `Q′ = cnGroup v w`) has `q` and `s q` commutators in `Shat`
(`s = clabelS v * clabelS w`).  `ore_fi22P` is taken as a hypothesis here.
-/

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Monster.B CFSG.Monster.B.TwoA CFSG.Monster.B.TwoA.Amalgam
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Blueprint CFSG.Monster.GMS CFSG.Monster.Existence

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- The outer-coset input of P3A. -/
def P3AOuter : Prop :=
  ∀ v w : CVert, w ∈ sphereThree v → ∀ q ∈ vStab v ⊓ vStab w, q ∉ cnGroup v w →
    q ∈ commutatorSet Shat ∧ clabelS v * clabelS w * q ∈ commutatorSet Shat

theorem mem_commutatorSet_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) {g : G}
    (h : e g ∈ commutatorSet H) : g ∈ commutatorSet G := by
  obtain ⟨a, b, hab⟩ := mem_commutatorSet_iff.1 h
  refine mem_commutatorSet_iff.2 ⟨e.symm a, e.symm b, e.injective ?_⟩
  rw [map_commutatorElement, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, hab]

theorem centralizer_transfer {G H : Type*} [Group G] [Group H] (e : G ≃* H) (x : G)
    (h : ∀ g ∈ Subgroup.centralizer ({e x} : Set H), g ∈ commutatorSet H) :
    ∀ g ∈ Subgroup.centralizer ({x} : Set G), g ∈ commutatorSet G := by
  intro g hg
  refine mem_commutatorSet_of_mulEquiv e (h _ ?_)
  rw [Subgroup.mem_centralizer_singleton_iff] at hg ⊢
  rw [← map_mul, ← map_mul, hg]

theorem hodd3A_of_outer (hF : commutatorSet CFSG.Monster.B.Fischer.fi22P = Set.univ)
    (hout : P3AOuter) :
    ∀ s : NativeSporadic.B, orderOf s = 3 →
      (∃ d : NativeSporadic.B, BabyInv 0 d ∧ d * s * d⁻¹ = s⁻¹) →
      ∀ g ∈ Subgroup.centralizer ({s} : Set NativeSporadic.B), g ∈ commutatorSet NativeSporadic.B := by
  rintro s hs ⟨d, hd, hinv⟩
  obtain ⟨v, w, hw, hvw⟩ := tabBThree_typeThree_of_inverted hs hd hinv
  have h := P3A_Shat hw hF (hout v w hw)
  rw [← hvw] at h
  with_reducible_and_instances exact centralizer_transfer babyToShat s h


/-- The restricted outer-coset input of P3A: only `q ∈ Q \ Q′` with `3 ∤ o(q)` whose involution
power is not conjugate to `z` (= `zB`, the 2B class) need `s q` to be a commutator. -/
@[expose] def P3AOuterR (z : NativeSporadic.B) : Prop :=
  ∀ v w : CVert, w ∈ sphereThree v → ∀ q ∈ vStab v ⊓ vStab w, q ∉ cnGroup v w →
    ¬ 3 ∣ orderOf q →
    (orderOf q % 2 = 0 → ¬ IsConj (babyToShat.symm (q ^ (orderOf q / 2))) z) →
    clabelS v * clabelS w * q ∈ commutatorSet Shat

theorem restricted_transfer {G H : Type*} [Group G] [Group H] (e : G ≃* H) (s z : G)
    (h : ∀ g' ∈ Subgroup.centralizer ({e s} : Set H), e s ∈ Subgroup.zpowers g' →
      (orderOf g' % 2 = 0 → ¬ IsConj (e.symm (g' ^ (orderOf g' / 2))) z) → g' ∈ commutatorSet H) :
    ∀ g ∈ Subgroup.centralizer ({s} : Set G), s ∈ Subgroup.zpowers g →
      (orderOf g % 2 = 0 → ¬ IsConj (g ^ (orderOf g / 2)) z) → g ∈ commutatorSet G := by
  intro g hg hsg hz
  refine mem_commutatorSet_of_mulEquiv e (h (e g) ?_ ?_ ?_)
  · rw [Subgroup.mem_centralizer_singleton_iff] at hg ⊢
    rw [← map_mul, ← map_mul, hg]
  · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hsg
    exact Subgroup.mem_zpowers_iff.2 ⟨n, by rw [← map_zpow, hn]⟩
  · intro he
    rw [MulEquiv.orderOf_eq] at he ⊢
    rw [← map_pow, MulEquiv.symm_apply_apply]
    exact hz he

theorem hodd3A_restricted (z : NativeSporadic.B)
    (hF : commutatorSet CFSG.Monster.B.Fischer.fi22P = Set.univ) (hout : P3AOuterR z) :
    ∀ s : NativeSporadic.B, orderOf s = 3 →
      (∃ d : NativeSporadic.B, BabyInv 0 d ∧ d * s * d⁻¹ = s⁻¹) →
      ∀ g ∈ Subgroup.centralizer ({s} : Set NativeSporadic.B), s ∈ Subgroup.zpowers g →
        (¬ ∃ k, orderOf g = 3 ^ k) →
        (orderOf g % 2 = 0 → ¬ IsConj (g ^ (orderOf g / 2)) z) →
        g ∈ commutatorSet NativeSporadic.B := by
  rintro s hs ⟨d, hd, hinv⟩ g hg hsg -
  obtain ⟨v, w, hw, hvw⟩ := tabBThree_typeThree_of_inverted hs hd hinv
  have h := P3A_Shat_restricted hw hF (fun j => IsConj (babyToShat.symm j) z) (hout v w hw)
  rw [← hvw] at h
  exact fun hz => by
    with_reducible_and_instances exact restricted_transfer babyToShat s z h g hg hsg hz


/-- The outer-class cover: for every outer `q` with `3 ∤ o(q)` (all outer classes of `Fi22:2`
of that kind, 19 of them), `s q` is `Shat`-conjugate to one of the representatives `R c`. -/
def H_Fi22_2cover (R : Fin 19 → Shat) : Prop :=
  ∀ v w : CVert, w ∈ sphereThree v → ∀ q ∈ vStab v ⊓ vStab w, q ∉ cnGroup v w →
    ¬ 3 ∣ orderOf q → ∃ c : Fin 19, IsConj (clabelS v * clabelS w * q) (R c)

theorem P3AOuterR_of_cover (z : NativeSporadic.B) (R : Fin 19 → Shat)
    (hcov : H_Fi22_2cover R) (hwit : ∀ c, R c ∈ commutatorSet Shat) : P3AOuterR z := by
  intro v w hw q hq hqn h3 _
  obtain ⟨c, hc⟩ := hcov v w hw q hq hqn h3
  obtain ⟨u, hu⟩ := isConj_iff.1 hc
  have := CFSG.LeanEval.Ore.P3A.conj_mem_commutatorSet (u : Shat)⁻¹ (hwit c)
  rw [← hu] at this
  simpa [mul_assoc] using this

end CFSG.HardMathSupport.Dickson.I271
