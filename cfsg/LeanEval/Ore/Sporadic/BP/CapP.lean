module

public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BThirteenCap

/-!
# Centraliser bound through a double cover with an index-2 subgroup

`card_centralizer_le_of_coverP`: let `E` be finite with an index-2 subgroup `K`, a normal
subgroup `Z` of order 2 and an isomorphism `K / Z ≃* T`.  If every centraliser of an element of
odd prime order `p` in `T` has order `≤ M`, then every centraliser in `E` of an element of order `p`
has order `≤ 4 M`.  (Elements of odd order lie in `K`; the kernel of `C_K(y) → C_T(ȳ)` has order `≤ 2`
and `[C_E(y) : C_K(y)] ≤ 2`.)  Used by `BP/CapB` with `E = Eam`, the centraliser of a 2A-involution of `B`.
-/

public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BP

open Subgroup CFSG.EvenSporadicStandard.HypOne.BabyHyp.B68

/-- Centraliser bound through an index-2 double cover: `|C_E(y)| ≤ 4 M` for `y` of odd prime order `p`. -/
theorem card_centralizer_le_of_coverP {E T : Type*} (p M : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) [Group E] [Finite E] [Group T] [Finite T]
    {K Z : Subgroup E} [Z.Normal] (hK : K.index = 2) (hZ : Nat.card Z = 2)
    (e : K ⧸ Z.subgroupOf K ≃* T)
    (hT : ∀ y : T, orderOf y = p → Nat.card (centralizer ({y} : Set T)) ≤ M) {y : E}
    (hy : orderOf y = p) : Nat.card (centralizer ({y} : Set E)) ≤ 4 * M := by
  have hyK : y ∈ K := mem_of_odd_orderOf_of_index_eq_two hK (by rw [hy]; exact (Fact.out : p.Prime).odd_of_ne_two hp2)
  let y₀ : K := ⟨y, hyK⟩
  have hy₀ : orderOf y₀ = p := by rw [← hy]; exact Subgroup.orderOf_mk _ _
  let π : K →* T := e.toMonoidHom.comp (QuotientGroup.mk' (Z.subgroupOf K))
  have hπ : ∀ g : K, π g = 1 → (g : E) ∈ Z := by
    intro g hg
    have : QuotientGroup.mk' (Z.subgroupOf K) g = 1 := (MulEquiv.map_eq_one_iff e).1 hg
    exact (QuotientGroup.eq_one_iff g).1 this
  have hπy : orderOf (π y₀) = p := by
    refine orderOf_eq_prime (p := p) ?_ ?_
    · rw [← map_pow, ← hy₀, pow_orderOf_eq_one, map_one]
    · intro h1
      have hz : y ∈ Z := hπ y₀ h1
      have hz2 : y ^ 2 = 1 := by
        have := pow_card_eq_one' (x := (⟨y, hz⟩ : Z))
        rw [hZ] at this
        exact congrArg Subtype.val this
      have := orderOf_dvd_of_pow_eq_one hz2
      rw [hy] at this
      have h2 := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 this
      exact hp2 h2
  let ψ : centralizer ({y₀} : Set K) →* T := π.comp (centralizer ({y₀} : Set K)).subtype
  have hrange : ψ.range ≤ centralizer ({π y₀} : Set T) := by
    rintro _ ⟨c, rfl⟩
    rw [mem_centralizer_singleton_iff]
    have hc : (c : K) * y₀ = y₀ * c := mem_centralizer_singleton_iff.1 c.2
    show π c * π y₀ = π y₀ * π c
    rw [← map_mul, ← map_mul, hc]
  have hker : Nat.card ψ.ker ≤ 2 := by
    let j : ψ.ker → Z := fun c => ⟨((c.1 : K) : E), hπ c.1 c.2⟩
    have hj : Function.Injective j := by
      intro a b h
      have := congrArg (fun z : Z => (z : E)) h
      exact Subtype.ext (Subtype.ext (Subtype.ext this))
    calc Nat.card ψ.ker ≤ Nat.card Z := Nat.card_le_card_of_injective j hj
      _ = 2 := hZ
  have hCK : Nat.card (centralizer ({y₀} : Set K)) ≤ 2 * M := by
    have h1 := Subgroup.card_ker_mul_card_range ψ
    have h2 : Nat.card ψ.range ≤ M :=
      (Subgroup.card_le_of_le hrange).trans (hT _ hπy)
    rw [← h1]
    exact Nat.mul_le_mul hker h2
  have hKC : Nat.card (K ⊓ centralizer ({y} : Set E) : Subgroup E) ≤ 2 * M := by
    let m : (K ⊓ centralizer ({y} : Set E) : Subgroup E) → centralizer ({y₀} : Set K) :=
      fun g => ⟨⟨g.1, g.2.1⟩,
        mem_centralizer_singleton_iff.2 (Subtype.ext (mem_centralizer_singleton_iff.1 g.2.2))⟩
    have hm : Function.Injective m := by
      intro a b h
      have := congrArg (fun z : centralizer ({y₀} : Set K) => ((z : K) : E)) h
      exact Subtype.ext this
    exact (Nat.card_le_card_of_injective m hm).trans hCK
  have hrel : K.relIndex (centralizer ({y} : Set E)) ∣ 2 := by
    have : K.Normal := Subgroup.normal_of_index_eq_two hK
    exact hK ▸ Subgroup.relIndex_dvd_index_of_normal K (centralizer ({y} : Set E))
  have hrel' := Subgroup.relIndex_mul_card (H := K) (K := centralizer ({y} : Set E))
  have hle : K.relIndex (centralizer ({y} : Set E)) ≤ 2 := Nat.le_of_dvd (by norm_num) hrel
  rw [← hrel']
  calc K.relIndex (centralizer ({y} : Set E)) *
        Nat.card (K ⊓ centralizer ({y} : Set E) : Subgroup E) ≤ 2 * (2 * M) :=
      Nat.mul_le_mul hle hKC
    _ = 4 * M := by ring


end CFSG.LeanEval.Ore.BP
