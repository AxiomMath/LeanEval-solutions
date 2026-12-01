module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Families.MinBlock
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.SL2.Main
public import CFSG.LieType.Steinberg.CentralExt.MinusculeCenter

/-!
# `δ*`: `E₇`, the centre is a single commutator (node `qs-dstar-asm`)

In the simply connected `E₇(K)`, `K` finite of odd characteristic, the three pairwise orthogonal
simple roots `α₂, α₅, α₇` give commuting `SL₂(K)`'s.  In each take `A_i = [[0,1],[-1,0]]` and
`B_i = [[x,y],[y,-x]]` with `x² + y² = -1`; then `[∏A_i, ∏B_i] = h_2(-1) h_5(-1) h_7(-1)`, which is
the generator `tvec (-1) e7c` of the centre.
-/

public section

namespace NikolovSegal.Quasisimple.DStarFam

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley
  CFSG.LieType.Steinberg.CentralExt.MinusculeClosed CFSG.LieType.Steinberg.CentralExt.AdjointClosed
open scoped commutatorElement

theorem commute_of_mem_closure_closure {G : Type*} [Group G] {S T : Set G}
    (h : ∀ s ∈ S, ∀ t ∈ T, Commute s t) :
    ∀ u ∈ Subgroup.closure S, ∀ v ∈ Subgroup.closure T, Commute u v := by
  have h1 : ∀ s ∈ S, ∀ v ∈ Subgroup.closure T, Commute s v := by
    intro s hs v hv
    induction hv using Subgroup.closure_induction with
    | mem t ht => exact h s hs t ht
    | one => exact Commute.one_right _
    | mul x y _ _ hx hy => exact hx.mul_right hy
    | inv x _ hx => exact hx.inv_right
  intro u hu v hv
  induction hu using Subgroup.closure_induction with
  | mem s hs => exact h1 s hs v hv
  | one => exact Commute.one_left _
  | mul x y _ _ hx hy => exact hx.mul_left hy
  | inv x _ hx => exact hx.inv_left

/-- Commutators of products of commuting factors. -/
theorem commutatorElement_mul_mul_of_commute {G : Type*} [Group G] {x₁ y₁ x₂ y₂ : G}
    (h1 : Commute x₁ x₂) (h2 : Commute x₁ y₂) (h3 : Commute y₁ x₂) (h4 : Commute y₁ y₂) :
    ⁅x₁ * x₂, y₁ * y₂⁆ = ⁅x₁, y₁⁆ * ⁅x₂, y₂⁆ := by
  set U := Subgroup.closure ({x₁, y₁} : Set G)
  set V := Subgroup.closure ({x₂, y₂} : Set G)
  have hUV : ∀ u : U, ∀ v : V, Commute (U.subtype u) (V.subtype v) := fun u v =>
    commute_of_mem_closure_closure (S := {x₁, y₁}) (T := {x₂, y₂}) (by
      intro s hs t ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> assumption) u.1 u.2 v.1 v.2
  let φ : U × V →* G := MonoidHom.noncommCoprod U.subtype V.subtype hUV
  have hx₁ : x₁ ∈ U := Subgroup.subset_closure (by simp)
  have hy₁ : y₁ ∈ U := Subgroup.subset_closure (by simp)
  have hx₂ : x₂ ∈ V := Subgroup.subset_closure (by simp)
  have hy₂ : y₂ ∈ V := Subgroup.subset_closure (by simp)
  have := congrArg φ (show ⁅((⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩) : U × V), (⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩)⁆ =
    (⁅(⟨x₁, hx₁⟩ : U), ⟨y₁, hy₁⟩⁆, ⁅(⟨x₂, hx₂⟩ : V), ⟨y₂, hy₂⟩⁆) from rfl)
  rw [map_commutatorElement] at this
  simpa [φ] using this

/-- The nodes `α₂, α₅, α₇` of `E₇` (Bourbaki), `0`-indexed. -/
abbrev n2 : Fin (Tag.rank .E7) := ⟨1, by decide⟩
abbrev n5 : Fin (Tag.rank .E7) := ⟨4, by decide⟩
abbrev n7 : Fin (Tag.rank .E7) := ⟨6, by decide⟩

theorem e7_witness (K : Type) [Field K] [Finite K] (hK : ringChar K ≠ 2) :
    ∃ A B : e7Data_valid.minGroup K,
      ⁅A, B⁆ ∈ Subgroup.center (e7Data_valid.minGroup K) ∧
        Subgroup.center (e7Data_valid.minGroup K) ≤ Subgroup.zpowers ⁅A, B⁆ := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  obtain ⟨x, y, hxy⟩ := DStarSL2.exists_sq_add_sq_eq_neg_one K hK
  have hV := e7Data_valid
  let A : e7Data_valid.minGroup K :=
    slMin hV K n2 DStarSL2.matA * slMin hV K n5 DStarSL2.matA * slMin hV K n7 DStarSL2.matA
  let B : e7Data_valid.minGroup K :=
    slMin hV K n2 (DStarSL2.matB x y hxy) * slMin hV K n5 (DStarSL2.matB x y hxy) *
      slMin hV K n7 (DStarSL2.matB x y hxy)
  have c25 : Tag.cartan .E7 n2 n5 = 0 := by decide
  have c52 : Tag.cartan .E7 n5 n2 = 0 := by decide
  have c27 : Tag.cartan .E7 n2 n7 = 0 := by decide
  have c72 : Tag.cartan .E7 n7 n2 = 0 := by decide
  have c57 : Tag.cartan .E7 n5 n7 = 0 := by decide
  have c75 : Tag.cartan .E7 n7 n5 = 0 := by decide
  have hneg : ∀ i : Fin (Tag.rank .E7),
      slMin hV K i (DStarSL2.negOne : Matrix.SpecialLinearGroup (Fin 2) K) =
      e7Data_valid.hm K i (-1) := fun i =>
    slMin_neg_one hV K i _ (by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [DStarSL2.negOne])
  have hblock : ∀ i : Fin (Tag.rank .E7),
      ⁅slMin hV K i DStarSL2.matA, slMin hV K i (DStarSL2.matB x y hxy)⁆ =
      e7Data_valid.hm K i (-1) := fun i => by
    rw [← map_commutatorElement, commutatorElement_def, DStarSL2.comm_matA_matB, hneg]
  have com25 : ∀ M N, Commute (slMin hV K n2 M) (slMin hV K n5 N) := fun M N =>
    slMin_commute hV K c52 c25 M N
  have com27 : ∀ M N, Commute (slMin hV K n2 M) (slMin hV K n7 N) := fun M N =>
    slMin_commute hV K c72 c27 M N
  have com57 : ∀ M N, Commute (slMin hV K n5 M) (slMin hV K n7 N) := fun M N =>
    slMin_commute hV K c75 c57 M N
  have hz : ⁅A, B⁆ = e7Data_valid.hm K n2 (-1) * e7Data_valid.hm K n5 (-1) *
      e7Data_valid.hm K n7 (-1) := by
    simp only [A, B]
    rw [commutatorElement_mul_mul_of_commute ((com27 _ _).mul_left (com57 _ _).symm.symm.symm.symm)
      ((com27 _ _).mul_left (com57 _ _).symm.symm.symm.symm) ((com27 _ _).mul_left (com57 _ _)) ((com27 _ _).mul_left (com57 _ _)),
      commutatorElement_mul_mul_of_commute (com25 _ _) (com25 _ _) (com25 _ _).symm.symm (com25 _ _), hblock, hblock, hblock]
  -- the torus element
  let u : Fin (Tag.rank .E7) → Kˣ :=
    Pi.mulSingle n2 (-1) * Pi.mulSingle n5 (-1) * Pi.mulSingle n7 (-1)
  have hzu : ⁅A, B⁆ = minTorus hV K u := by
    rw [hz]
    simp only [u, map_mul, minTorus_mulSingle]
  have he7c : e7c = fun j : Fin (Tag.rank .E7) =>
      if (j : ℕ) = 1 ∨ (j : ℕ) = 4 ∨ (j : ℕ) = 6 then 1 else 0 := by
    funext j
    fin_cases j <;> rfl
  have hu : u = tvec (-1 : Kˣ) e7c := by
    funext j
    rw [he7c]
    fin_cases j <;> simp [u, tvec, n2, n5, n7, Pi.mulSingle_apply, Fin.ext_iff]
  have hcen : ⁅A, B⁆ ∈ Subgroup.center (e7Data_valid.minGroup K) := by
    rw [hzu, minTorus_mem_center_iff, hu]
    exact tvec_mem_centerChars (n := 2) (by simp) e7c_dvd
  refine ⟨A, B, hcen, ?_⟩
  have hne : ⁅A, B⁆ ≠ 1 := by
    intro h1
    rw [hzu, ← map_one (minTorus hV K)] at h1
    have h2 := congrFun (minTorus_injective hV K h1) n5
    simp [u, n2, n5, n7, Pi.mulSingle_apply, Fin.ext_iff] at h2
    have h3 := congrArg Units.val h2
    simp at h3
    exact Ring.neg_one_ne_one_of_char_ne_two hK h3
  obtain ⟨hcard, -⟩ := card_center_e7 K
  have hodd : Odd (Nat.card K) := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.odd_iff.2 (FiniteField.odd_card_of_char_ne_two hK)
  have h2 : Nat.gcd 2 (Nat.card K - 1) = 2 := by
    apply Nat.gcd_eq_left
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m, by omega⟩
  rw [h2] at hcard
  haveI : Finite (Subgroup.center (e7Data_valid.minGroup K)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have hle : Subgroup.zpowers ⁅A, B⁆ ≤ Subgroup.center (e7Data_valid.minGroup K) :=
    Subgroup.zpowers_le.2 hcen
  have hdvd : orderOf ⁅A, B⁆ ∣ 2 := by
    rw [← hcard, ← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le hle
  have hord : orderOf ⁅A, B⁆ = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hne
    · exact h
  exact (Subgroup.eq_of_le_of_card_ge hle (by
    rw [hcard, Nat.card_zpowers, hord])).ge

end NikolovSegal.Quasisimple.DStarFam
