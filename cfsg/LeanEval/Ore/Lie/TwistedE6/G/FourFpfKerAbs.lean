module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwLayer
import Mathlib.Tactic.Group

/-!
# Kernel of a homomorphism on an abelian layer (abstract group theory)

`A = ⨆ i ∈ I, X i` (`I` finite), `N ≤ A` with `[A, A] ≤ N` and `A` normalising `N`; `Θ` is
multiplicative on `A` with values in a commutative group, trivial on `N`, and the product map
`∏ X i → M` has kernel inside `N`.  Then `ker Θ ∩ A ≤ N`.
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core.Kernel

open CFSG.LeanEval.Ore.TrialityD4Core

theorem prod_mem_iSup_finset {Q : Type*} [CommGroup Q] {ι : Type*} [DecidableEq ι]
    (S : ι → Subgroup Q) (J : Finset ι) :
    ∀ q ∈ ⨆ i ∈ J, S i, ∃ f : ι → Q, (∀ i ∈ J, f i ∈ S i) ∧ q = ∏ i ∈ J, f i := by
  induction J using Finset.induction_on with
  | empty =>
    intro q hq
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Subgroup.mem_bot] at hq
    exact ⟨fun _ => 1, by simp, by simp [hq]⟩
  | insert a J ha ih =>
    intro q hq
    rw [Finset.iSup_insert, Subgroup.mem_sup] at hq
    obtain ⟨y, hy, z, hz, rfl⟩ := hq
    obtain ⟨f, hf, rfl⟩ := ih z hz
    refine ⟨fun i => if i = a then y else f i, fun i hi => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi'
      · simpa using hy
      · have : i ≠ a := fun h => ha (h ▸ hi')
        simpa [this] using hf i hi'
    · rw [Finset.prod_insert ha]
      simp only [if_true]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have : i ≠ a := fun h => ha (h ▸ hi)
      simp [this]

variable {G : Type*} [Group G]

theorem kernel_abstract {ι : Type*} [DecidableEq ι] (X : ι → Subgroup G) (I : Finset ι)
    (N : Subgroup G) {M : Type*} [CommGroup M]
    (hnorm : ∀ i ∈ I, ∀ x ∈ X i, ∀ n ∈ N, x * n * x⁻¹ ∈ N)
    (hcomm : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ X i, ∀ x' ∈ X j, x * x' * x⁻¹ * x'⁻¹ ∈ N)
    (hNA : N ≤ ⨆ i ∈ (I : Set ι), X i)
    (Θ : G → M)
    (hmul : ∀ a ∈ (⨆ i ∈ (I : Set ι), X i), ∀ b ∈ (⨆ i ∈ (I : Set ι), X i), Θ (a * b) = Θ a * Θ b)
    (hN : ∀ n ∈ N, Θ n = 1)
    (hind : ∀ x : ι → G, (∀ i ∈ I, x i ∈ X i) → ∏ i ∈ I, Θ (x i) = 1 → ∀ i ∈ I, x i ∈ N) :
    ∀ y ∈ (⨆ i ∈ (I : Set ι), X i), Θ y = 1 → y ∈ N := by
  classical
  set A : Subgroup G := ⨆ i ∈ (I : Set ι), X i with hA
  have hnorm' : ∀ i ∈ (I : Set ι), ∀ x ∈ X i, ∀ n ∈ N, x * n * x⁻¹ ∈ N :=
    fun i hi => hnorm i hi
  have hcomm' : ∀ i ∈ (I : Set ι), ∀ j ∈ (I : Set ι), ∀ x ∈ X i, ∀ x' ∈ X j,
      x * x' * x⁻¹ * x'⁻¹ ∈ N := fun i hi j hj => hcomm i hi j hj
  have hcA := Layer.comm_mem X (I : Set ι) N hnorm' hcomm'
  have hNn := Layer.le_normalizer X (I : Set ι) N hnorm'
  let B : Subgroup A := N.subgroupOf A
  haveI : B.Normal := ⟨fun n hn a => Subgroup.mem_subgroupOf.2 (by
    have := (Subgroup.mem_normalizer_iff.1 (hNn a.2) n).1 (Subgroup.mem_subgroupOf.1 hn)
    simpa using this)⟩
  letI : CommGroup (A ⧸ B) :=
    { (inferInstance : Group (A ⧸ B)) with
      mul_comm := fun p q => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
          Subgroup.mem_subgroupOf]
        have h := hcA _ (A.inv_mem b.2) _ (A.inv_mem a.2)
        change (((a * b)⁻¹ * (b * a) : A) : G) ∈ N
        simpa [mul_assoc] using h }
  let Θ' : A →* M := MonoidHom.mk' (fun a => Θ a) (fun a b => hmul a a.2 b b.2)
  have hB : B ≤ Θ'.ker := fun n hn => by
    rw [MonoidHom.mem_ker]
    exact hN n (Subgroup.mem_subgroupOf.1 hn)
  let Θbar : A ⧸ B →* M := QuotientGroup.lift B Θ' hB
  let mk : A →* A ⧸ B := QuotientGroup.mk' B
  let Qi : ι → Subgroup (A ⧸ B) := fun i => ((X i).subgroupOf A).map mk
  have hT : ∀ q : A ⧸ B, q ∈ ⨆ i ∈ I, Qi i := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    set T : Subgroup (A ⧸ B) := ⨆ i ∈ I, Qi i with hTdef
    let S : Subgroup A := T.comap mk
    have hS : A ≤ S.map A.subtype := iSup₂_le fun i hi x hx => by
      have hxA : x ∈ A := Layer.mem_biSup X (I : Set ι) hi hx
      refine ⟨⟨x, hxA⟩, ?_, rfl⟩
      change mk ⟨x, hxA⟩ ∈ T
      exact (le_iSup₂ (f := fun i (_ : i ∈ I) => Qi i) i hi)
        (Subgroup.mem_map_of_mem mk (Subgroup.mem_subgroupOf.2 hx))
    obtain ⟨s, hs, hsa⟩ := hS a.2
    have : s = a := Subtype.ext hsa
    subst this
    exact hs
  intro y hy hΘy
  obtain ⟨f, hf, hq⟩ := prod_mem_iSup_finset Qi I (mk ⟨y, hy⟩) (hT _)
  have hfx : ∀ i, ∃ x : G, i ∈ I → x ∈ X i ∧ ∃ h : x ∈ A, mk ⟨x, h⟩ = f i := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨a, ha, hfa⟩ := hf i hi
      exact ⟨a.1, fun _ => ⟨Subgroup.mem_subgroupOf.1 ha, a.2, by simpa using hfa⟩⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose x hx using hfx
  have hΘf : ∀ i ∈ I, Θbar (f i) = Θ (x i) := by
    intro i hi
    obtain ⟨-, h, hh⟩ := hx i hi
    rw [← hh]
    rfl
  have hprod : ∏ i ∈ I, Θ (x i) = 1 := by
    have h1 : Θbar (mk ⟨y, hy⟩) = 1 := hΘy
    rw [hq, map_prod] at h1
    rw [← h1]
    exact (Finset.prod_congr rfl fun i hi => (hΘf i hi).symm)
  have hxN := hind x (fun i hi => (hx i hi).1) hprod
  have hf1 : ∀ i ∈ I, f i = 1 := by
    intro i hi
    obtain ⟨-, h, hh⟩ := hx i hi
    rw [← hh]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 (hxN i hi))
  rw [Finset.prod_eq_one hf1] at hq
  exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 hq)

end CFSG.LeanEval.Ore.TwistedE6Core.Kernel
