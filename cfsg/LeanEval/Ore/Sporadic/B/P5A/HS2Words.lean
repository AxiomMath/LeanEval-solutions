module

public import LeanEval.Ore.Sporadic.B.P5A.HS2Inst3
public import LeanEval.Ore.Sporadic.B.P5A.Words

/-!
# `HS2Cover` for the concrete word representatives (abstract version)

The representatives of the outer classes are given as words `v k` in the generators
`a, b ∈ E` and `q ∈ C_Q(t)`; their images under `Φ′` are the words `evalW a0 b0 u1 (v k)` in `R`.
The lifts are corrected to the exact orders by the exponents `liftExp = ![5,5,5,5,5,25,25,15]`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.P5A

open Subgroup

variable {Q S : Type*} [Group Q] [Group S]

/-- Lift exponents: `≡ 1 mod` the order and divisible by 5. -/
def liftExp : Fin 8 → ℕ := ![5, 5, 5, 5, 5, 25, 25, 15]

theorem liftExp_spec (k : Fin 8) : liftExp k ≡ 1 [MOD ![2, 2, 4, 4, 4, 8, 8, 14] k] ∧ 5 ∣ liftExp k := by
  fin_cases k <;> decide

theorem hs2cover_of_words [Finite Q] [Finite S] (t : Q) (E : Subgroup Q) (ht : orderOf t = 5)
    (hEt : E ≤ centralizer ({t} : Set Q)) (Rg Pg : Subgroup S) (hPR : Pg ≤ Rg)
    (hidx : (Pg.subgroupOf Rg).index = 2) (hPn : (Pg.subgroupOf Rg).Normal)
    (hcent : centralizer (Pg : Set S) = ⊥) (ψ : E ≃* Pg)
    (Φ' : centralizer ({t} : Set Q) →* Rg) (hsurj : Function.Surjective Φ')
    (hker : ∀ c, Φ' c = 1 ↔ (c : Q) ∈ zpowers t)
    (hcompat : ∀ (c : centralizer ({t} : Set Q)) (x y : E), (y : Q) = c * x * (c : Q)⁻¹ →
      (ψ y : S) = (Φ' c : S) * (ψ x : S) * (Φ' c : S)⁻¹)
    (a b q : Q) (haC : a ∈ centralizer ({t} : Set Q)) (hbC : b ∈ centralizer ({t} : Set Q))
    (hqC : q ∈ centralizer ({t} : Set Q)) (a0 b0 u1 : Rg)
    (hΦa : Φ' ⟨a, haC⟩ = a0) (hΦb : Φ' ⟨b, hbC⟩ = b0) (hΦq : Φ' ⟨q, hqC⟩ = u1)
    (v : Fin 8 → List Letter)
    (hrepP : ∀ k, ((evalW a0 b0 u1 (v k) : Rg) : S) ∉ Pg)
    (hrepo : ∀ k, orderOf (evalW a0 b0 u1 (v k)) = ![2, 2, 4, 4, 4, 8, 8, 14] k)
    (hcov : ∀ r : Rg, (r : S) ∉ Pg → ¬ 3 ∣ orderOf r → ¬ 5 ∣ orderOf r →
      ∃ (k : Fin 8) (c : Rg) (n : ℕ), c * r * c⁻¹ = evalW a0 b0 u1 (v k) ^ n) :
    (∀ i, evalW a b q (v i) ^ liftExp i ∈ centralizer ({t} : Set Q) ∧
        evalW a b q (v i) ^ liftExp i ∉ zpowers t ⊔ E) ∧
      (∀ i, orderOf (evalW a b q (v i) ^ liftExp i) = ![2, 2, 4, 4, 4, 8, 8, 14] i) ∧
      ∀ g ∈ centralizer ({t} : Set Q), g ∉ zpowers t ⊔ E → t ∈ zpowers g → ¬ 3 ∣ orderOf g →
        ∃ (i : Fin 8) (c : Q) (a' n : ℕ), c ∈ centralizer ({t} : Set Q) ∧
          c * g * c⁻¹ = t ^ a' * (evalW a b q (v i) ^ liftExp i) ^ n := by
  classical
  haveI : Finite (centralizer ({t} : Set Q)) := inferInstance
  haveI : Finite Rg := inferInstance
  have htC : t ∈ (centralizer ({t} : Set Q)) :=
    mem_centralizer_iff.mpr fun h hh => by rw [Set.mem_singleton_iff.mp hh]
  set tC : (centralizer ({t} : Set Q)) := ⟨t, htC⟩ with htCdef
  have hzmem : ∀ c : (centralizer ({t} : Set Q)), c ∈ zpowers tC ↔ (c : Q) ∈ zpowers t := by
    intro c
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, by simp [tC]⟩
    · rintro ⟨k, hk⟩; exact ⟨k, Subtype.ext (by simpa [tC] using hk)⟩
  have hker' : ∀ c : (centralizer ({t} : Set Q)), Φ' c = 1 ↔ c ∈ zpowers tC :=
    fun c => (hker c).trans (hzmem c).symm
  have htoC : orderOf tC = 5 := by rw [htCdef, Subgroup.orderOf_mk]; exact ht
  -- the word lifts
  have hmem : ∀ k, evalW a b q (v k) ∈ centralizer ({t} : Set Q) := fun k =>
    evalW_mem _ haC hbC hqC (v k)
  let l0 : Fin 8 → (centralizer ({t} : Set Q)) := fun k => ⟨evalW a b q (v k), hmem k⟩
  have hl0 : ∀ k, l0 k = evalW (⟨a, haC⟩ : (centralizer ({t} : Set Q))) ⟨b, hbC⟩ ⟨q, hqC⟩ (v k) := by
    intro k
    have := map_evalW (centralizer ({t} : Set Q)).subtype (⟨a, haC⟩ : (centralizer ({t} : Set Q)))
      ⟨b, hbC⟩ ⟨q, hqC⟩ (v k)
    simp only [Subgroup.coe_subtype] at this
    exact Subtype.ext this.symm
  have hΦl0 : ∀ k, Φ' (l0 k) = evalW a0 b0 u1 (v k) := by
    intro k
    rw [hl0, map_evalW, hΦa, hΦb, hΦq]
  have hlift := fun k => lift_pow_order Φ' tC htoC hker' (l0 k) (m := ![2, 2, 4, 4, 4, 8, 8, 14] k)
    (by rw [hΦl0]; exact hrepo k) (liftExp_spec k).1 (liftExp_spec k).2
  have hcoe : ∀ k, (((l0 k ^ liftExp k : (centralizer ({t} : Set Q))) : Q)) =
      evalW a b q (v k) ^ liftExp k := fun k => rfl
  have hrC : ∀ k, evalW a b q (v k) ^ liftExp k ∈ centralizer ({t} : Set Q) :=
    fun k => (l0 k ^ liftExp k).2
  have hrΦ : ∀ k, Φ' ⟨evalW a b q (v k) ^ liftExp k, hrC k⟩ = evalW a0 b0 u1 (v k) := by
    intro k
    have h1 := (hlift k).1
    rw [hΦl0] at h1
    exact h1
  obtain ⟨hmemK, hcover⟩ := hs2cover_of_lifts_Q t E ht hEt Rg Pg hPR hidx hPn hcent ψ Φ' hsurj hker
    hcompat (fun k => evalW a0 b0 u1 (v k)) (fun k => evalW a b q (v k) ^ liftExp k) hrC hrΦ
    hrepP hcov
  refine ⟨hmemK, fun i => ?_, hcover⟩
  rw [← hcoe, Subgroup.orderOf_coe]
  exact (hlift i).2

end CFSG.LeanEval.Ore.P5A
