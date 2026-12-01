module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gen5

/-!
# C(5B), generic group theory VI: the Sylow `r`-subgroup of `N` (`r ∤ |Z|`) is bounded by the centralisers of `a, b, ab`
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

variable {G : Type*} [Group G]

/-- Conjugation by an involution composed with itself is trivial. -/
theorem conjAut_conjAut {N : Subgroup G} {a : G} (ha : a⁻¹ = a) (haN : ∀ n ∈ N, a * n * a⁻¹ ∈ N)
    (n : N) : conjAut a ha haN (conjAut a ha haN n) = n := by
  apply Subtype.ext
  have : a * a = 1 := by have := mul_inv_cancel a; rwa [ha] at this
  calc a * (a * (n : G) * a⁻¹) * a⁻¹ = (a * a) * n * (a⁻¹ * a⁻¹) := by group
    _ = n := by rw [this, ha, this]; group

/-- Conjugation automorphisms by commuting involutions commute. -/
theorem conjAut_comm {N : Subgroup G} {a b : G} (ha : a⁻¹ = a) (hb : b⁻¹ = b) (hab : a * b = b * a)
    (haN : ∀ n ∈ N, a * n * a⁻¹ ∈ N) (hbN : ∀ n ∈ N, b * n * b⁻¹ ∈ N) (n : N) :
    conjAut a ha haN (conjAut b hb hbN n) = conjAut b hb hbN (conjAut a ha haN n) := by
  apply Subtype.ext
  show a * (b * (n : G) * b⁻¹) * a⁻¹ = b * (a * (n : G) * a⁻¹) * b⁻¹
  calc a * (b * (n : G) * b⁻¹) * a⁻¹ = (a * b) * n * (a * b)⁻¹ := by group
    _ = (b * a) * n * (b * a)⁻¹ := by rw [hab]
    _ = _ := by group

/-- an `r`-subgroup of `N` fixed by `c` has order at most the `r`-part of a multiple of `|C_G(c)|` -/
theorem pgroup_fix_bound {N : Subgroup G} [Finite G] {r : ℕ} [Fact r.Prime] (K : Subgroup ↥N)
    (hK : IsPGroup r K) (c : G) (hc : ∀ x ∈ K, c * (x : G) * c⁻¹ = x) {C : ℕ} (hC0 : C ≠ 0)
    (hC : Nat.card (Subgroup.centralizer ({c} : Set G)) ∣ C) :
    Nat.card K ≤ r ^ C.factorization r := by
  let φ : K →* Subgroup.centralizer ({c} : Set G) :=
    { toFun := fun x => ⟨(x : G), by
        rw [Subgroup.mem_centralizer_singleton_iff]
        have := hc x x.2
        calc (x : G) * c = (c * (x : G) * c⁻¹) * c := by rw [this]
          _ = c * (x : G) := by group⟩
      map_one' := rfl
      map_mul' := fun x y => rfl }
  have hinj : Function.Injective φ := by
    intro x y hxy
    have h := congrArg (fun z : Subgroup.centralizer ({c} : Set G) => (z : G)) hxy
    exact Subtype.ext (Subtype.ext h)
  have hdvd := Subgroup.card_dvd_of_injective φ hinj
  obtain ⟨k, hk⟩ := hK.exists_card_eq
  rw [hk] at hdvd ⊢
  have h2 : r ^ k ∣ C := hdvd.trans hC
  have := (Nat.Prime.pow_dvd_iff_le_factorization (Fact.out : r.Prime) hC0).1 h2
  exact Nat.pow_le_pow_right (Fact.out : r.Prime).pos this

end CFSG.LeanEval.Ore.M.C5B
