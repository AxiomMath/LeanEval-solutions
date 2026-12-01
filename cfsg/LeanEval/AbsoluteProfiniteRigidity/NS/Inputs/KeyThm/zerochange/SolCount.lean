module

public import Mathlib.Algebra.Group.Commutator
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.zerochange.QG
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.zerochange.Struct
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.zerochange.Gens
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.zerochange.Quadratic

/-! # Counting zeros of `β ↦ ∏ⱼ [ξⱼ, βⱼ]` on `N^L` — node `kt-zerochange` -/

public section

namespace NikolovSegal.KeyThm

universe u

attribute [local instance] commutatorElement

variable {G : Type u} [Group G]

/-- An element of `[N,N]` (as an element of `N`) is in the commutator subgroup of `N`. -/
theorem mem_commutator_iff {N : Subgroup G} (x : N) :
    (x : G) ∈ ⁅N, N⁆ ↔ x ∈ commutator N := by
  rw [← Subgroup.map_subtype_commutator]
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 hx
    have : y = x := Subtype.ext hyx
    simpa [this] using hy
  · intro hx
    exact Subgroup.mem_map.2 ⟨x, hx, rfl⟩

theorem central_of_comm_eq_bot {Z : Subgroup G} (hZc : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥) {z : G}
    (hz : z ∈ Z) (g : G) : g * z = z * g := by
  have h := Subgroup.commutator_mem_commutator hz (Subgroup.mem_top g)
  rw [hZc, Subgroup.mem_bot] at h
  exact (commutatorElement_eq_one_iff_mul_comm.1 h).symm

/-- Elements of `[N,N]` have order dividing `p`. -/
theorem pow_eq_one_of_mem_commutator {N Z : Subgroup G} (hZc : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥)
    (hN'Z : ⁅N, N⁆ ≤ Z) {p : ℕ} (hpow : ∀ n ∈ N, n ^ p ∈ Z) {w : G} (hw : w ∈ ⁅N, N⁆) :
    w ^ p = 1 := by
  have key : w ∈ Z ∧ w ^ p = 1 := by
    rw [Subgroup.commutator_def] at hw
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      have hxZ : (⁅a, b⁆ : G) ∈ Z := hN'Z (Subgroup.commutator_mem_commutator ha hb)
      refine ⟨hxZ, ?_⟩
      have hc : Commute a (⁅a, b⁆ : G) := central_of_comm_eq_bot hZc hxZ a
      rw [hc.commutatorElement_pow_left]
      have : a ^ p ∈ Z := hpow a ha
      have h2 := central_of_comm_eq_bot hZc this b
      rw [commutatorElement_def, ← h2]
      simp
    | one => exact ⟨Subgroup.one_mem _, one_pow _⟩
    | mul x y _ _ hx hy =>
      refine ⟨Subgroup.mul_mem _ hx.1 hy.1, ?_⟩
      have hc : Commute x y := (central_of_comm_eq_bot hZc hx.1 y).symm
      rw [hc.mul_pow, hx.2, hy.2, one_mul]
    | inv x _ hx =>
      exact ⟨Subgroup.inv_mem _ hx.1, by rw [inv_pow, hx.2, inv_one]⟩
  exact key.2

/-- The number of zeros of `β ↦ ∏ⱼ [ξⱼ, βⱼ]` on `N^L` is at least `|N|^L / |N/Z|^(d+2)`. -/
theorem sol_card [Finite G] {d : ℕ} (g : Fin d → G) (hg : Subgroup.closure (Set.range g) = ⊤)
    {N Z : Subgroup G} [N.Normal] [Z.Normal] (hN : IsQMN N) (hZ : IsZOf N Z)
    (hZc : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥) (hN'Z : ⁅N, N⁆ ≤ Z) {L : ℕ} (ξ : Fin L → G) :
    Nat.card (Fin L → N) ≤ Nat.card (N ⧸ Z.subgroupOf N) ^ (d + 2) *
      Nat.card {β : Fin L → N // pmap N ξ β = 1} := by
  obtain ⟨p, hp, hpow⟩ := exists_prime_pow_mem hN hZ hN'Z
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨C, hCmem, hCl, hCr, hP⟩ := pmap_quad (N := N) hZc hN'Z ξ
  -- the homomorphism to the abelianization
  let Θ : (Fin L → N) →* Abelianization N :=
    { toFun := fun β => Abelianization.of (pmap N ξ β)
      map_one' := by simp [pmap_one]
      map_mul' := by
        intro β β'
        have hC : Abelianization.of (C β β') = 1 := by
          have := (mem_commutator_iff (C β β')).1 (hCmem β β')
          rwa [← Abelianization.ker_of, MonoidHom.mem_ker] at this
        simp only [hP, map_mul, hC, mul_one]
        exact mul_comm _ _ }
  have hΘ : ∀ β, β ∈ Θ.ker ↔ ((pmap N ξ β : N) : G) ∈ ⁅N, N⁆ := by
    intro β
    rw [mem_commutator_iff, ← Abelianization.ker_of, MonoidHom.mem_ker, MonoidHom.mem_ker]
    rfl
  haveI : Finite (Abelianization N) := inferInstanceAs (Finite (N ⧸ commutator N))
  have hidx : Nat.card (Fin L → N) ≤ Nat.card Θ.ker * Nat.card (Abelianization N) := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup Θ.ker, mul_comm]
    refine Nat.mul_le_mul_left _ ?_
    exact Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective Θ)
  -- the quadratic structure on the kernel
  have hcen : ∀ z ∈ Z, ∀ x : G, x * z = z * x := fun z hz x => central_of_comm_eq_bot hZc hz x
  haveI : IsMulCommutative (⁅N, N⁆ : Subgroup G) :=
    ⟨⟨fun x y => Subtype.ext (by
      have := hcen (x : G) (hN'Z x.2) (y : G)
      exact this.symm)⟩⟩
  letI : CommGroup (⁅N, N⁆ : Subgroup G) := IsMulCommutative.instCommGroup
  let Zn : Subgroup (Fin L → N) := Subgroup.pi Set.univ fun _ => Z.subgroupOf N
  let Z0 : Subgroup Θ.ker := Zn.comap Θ.ker.subtype
  have hZ0 : ∀ x : Θ.ker, x ∈ Z0 ↔ ∀ j, ((x.1 j : N) : G) ∈ Z := by
    intro x
    simp [Z0, Zn, Subgroup.mem_pi, Subgroup.mem_subgroupOf]
  haveI : Z0.Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [hZ0] at hn ⊢
    intro j
    have h1 := hcen _ (hn j) ((g.1 j : N) : G)
    have : ((g * n * g⁻¹).1 j : G) = (n.1 j : G) := by
      simp only [Subgroup.coe_mul, Pi.mul_apply, Pi.inv_apply, InvMemClass.coe_inv, MulMemClass.coe_mul]
      rw [h1, mul_inv_cancel_right]
    rw [this]; exact hn j
  let E : Θ.ker → (⁅N, N⁆ : Subgroup G) := fun x => ⟨(pmap N ξ x.1 : G), (hΘ x.1).1 x.2⟩
  let D : Θ.ker → Θ.ker → (⁅N, N⁆ : Subgroup G) := fun x y => ⟨(C x.1 y.1 : G), hCmem _ _⟩
  have hE1 : E 1 = 1 := Subtype.ext (by simp [E, pmap_one])
  have hEz : ∀ x, ∀ z ∈ Z0, E (x * z) = E x := by
    intro x z hz
    refine Subtype.ext ?_
    have := pmap_mul_central (N := N) hZc ξ x.1 z.1 ((hZ0 z).1 hz)
    simp only [E, Subgroup.coe_mul]
    rw [this]
  have hE : ∀ x y, E (x * y) = E x * E y * D x y := by
    intro x y
    have key : E (x * y) = E y * E x * D x y := Subtype.ext (by
      simp only [E, D, Subgroup.coe_mul]
      rw [hP]; simp)
    rw [key]
    exact congrArg (· * D x y) (mul_comm (E y) (E x))
  have hDl : ∀ x x' y, D (x * x') y = D x y * D x' y := by
    intro x x' y
    exact Subtype.ext (by simp only [D, Subgroup.coe_mul]; rw [hCl]; simp)
  have hDr : ∀ x y y', D x (y * y') = D x y * D x y' := by
    intro x y y'
    exact Subtype.ext (by simp only [D, Subgroup.coe_mul]; rw [hCr]; simp)
  have hcomm : ∀ x y : Θ.ker, x * y * x⁻¹ * y⁻¹ ∈ Z0 := by
    intro x y
    rw [hZ0]
    intro j
    have := hN'Z (Subgroup.commutator_mem_commutator (x.1 j).2 (y.1 j).2)
    simpa [commutatorElement_def] using this
  have hexp : ∀ x : Θ.ker, x ^ p ∈ Z0 := by
    intro x
    rw [hZ0]
    intro j
    have := hpow _ (x.1 j).2
    simpa using this
  have hW : ∀ w : (⁅N, N⁆ : Subgroup G), w ^ p = 1 := by
    intro w
    exact Subtype.ext (pow_eq_one_of_mem_commutator hZc hN'Z hpow w.2)
  have hquad := quad_zeros_group p Z0 hcomm hexp hW E D hE1 hEz hE hDl hDr
  have hWcard := card_commutator_le hN hZ hZc hN'Z
  have hA := card_abelianization_le g hg hN hZ hZc
  have hz : Nat.card {x : Θ.ker // E x = 1} ≤ Nat.card {β : Fin L → N // pmap N ξ β = 1} := by
    refine Nat.card_le_card_of_injective (fun x => ⟨x.1.1, ?_⟩) ?_
    · have := congrArg Subtype.val x.2
      exact Subtype.ext (by simpa [E] using this)
    · intro x y hxy
      have := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext this)
  calc Nat.card (Fin L → N) ≤ Nat.card Θ.ker * Nat.card (Abelianization N) := hidx
    _ ≤ (Nat.card (⁅N, N⁆ : Subgroup G) ^ 2 * Nat.card {x : Θ.ker // E x = 1}) *
          Nat.card (N ⧸ Z.subgroupOf N) ^ d := Nat.mul_le_mul hquad hA
    _ ≤ ((Nat.card (N ⧸ Z.subgroupOf N)) ^ 2 * Nat.card {β : Fin L → N // pmap N ξ β = 1}) *
          Nat.card (N ⧸ Z.subgroupOf N) ^ d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hWcard 2) hz)
    _ = _ := by ring

end NikolovSegal.KeyThm
