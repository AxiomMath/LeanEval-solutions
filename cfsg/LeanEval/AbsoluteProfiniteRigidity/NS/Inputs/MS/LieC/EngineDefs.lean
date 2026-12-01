module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.Normalizer
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.NoRegular
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.Rank
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.TwoGen
public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.ONS.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.ONS.Abelian

/-!
# Bounded-dimension engine: linear models, the case split, `|A| ≤ |S|^c`

See `Engine.lean` and `BLUEPRINT-MSLie.md`.
-/

@[expose] public section

namespace NikolovSegal.MS.LieC

open NikolovSegal.RelComm

universe u

/-- A faithful `N`-dimensional representation of `S` over `K` such that a subgroup of index
`≤ 6` of `Aut S` acts semilinearly: for `α` in it there are a field automorphism `σ` and a
`σ`-semilinear additive bijection `ψ` of `K^N` with `ρ (α s) ∘ ψ = ψ ∘ ρ s`. -/
structure LinearModel (S : Type u) [Group S] (N : ℕ) (K : Type) [Field K] where
  ρ : S →* GL (Fin N) K
  inj : Function.Injective ρ
  semilin : ∃ Γ : Subgroup (MulAut S), Γ.index ≤ 6 ∧ ∀ α ∈ Γ, ∃ σ : K ≃+* K,
    ∃ ψ : (Fin N → K) ≃+ (Fin N → K), (∀ (a : K) v, ψ (a • v) = σ a • ψ v) ∧
      ∀ (s : S) (v : Fin N → K),
        (ρ (α s) : Matrix (Fin N) (Fin N) K).mulVec (ψ v) = ψ ((ρ s : Matrix (Fin N) (Fin N) K).mulVec v)

variable {A : Type u} [Group A] [Finite A] {S' : Subgroup A}

open NikolovSegal.MS.ONS in
/-- (e) `A` embeds in `Aut S'` (trivial centraliser), and an automorphism of a `c`-generated
group is determined by the images of the generators: `|A| ≤ |S'| ^ c`. -/
theorem card_le_of_isASSocle {c : ℕ} (hS : IsASSocle S') (x : Fin c → S')
    (hx : Subgroup.closure (Set.range x) = ⊤) : Nat.card A ≤ Nat.card S' ^ c := by
  classical
  haveI : Finite S' := inferInstance
  let f : A → (Fin c → S') := fun a i =>
    ⟨a * (x i : A) * a⁻¹, hS.1.conj_mem _ (x i).2 a⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hc : ∀ i, (a⁻¹ * b) * (x i : A) = (x i : A) * (a⁻¹ * b) := by
      intro i
      have h := congrArg (fun y : S' => (y : A)) (congrFun hab i)
      simp only [f] at h
      calc (a⁻¹ * b) * (x i : A) = a⁻¹ * (b * (x i : A) * b⁻¹) * b := by group
        _ = a⁻¹ * (a * (x i : A) * a⁻¹) * b := by rw [h]
        _ = (x i : A) * (a⁻¹ * b) := by group
    have hle : Subgroup.closure (Set.range x) ≤
        (Subgroup.centralizer {a⁻¹ * b}).comap S'.subtype := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_iff,
        Set.mem_singleton_iff, forall_eq]
      exact hc i
    rw [hx] at hle
    have hmem : a⁻¹ * b ∈ Subgroup.centralizer (S' : Set A) := by
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      have := hle (Subgroup.mem_top (⟨h, hh⟩ : S'))
      simp only [Subgroup.mem_comap, Subgroup.mem_centralizer_iff,
        Set.mem_singleton_iff, forall_eq] at this
      exact this.symm
    rw [hS.2.2.2, Subgroup.mem_bot] at hmem
    exact (inv_mul_eq_one.mp hmem)
  calc Nat.card A ≤ Nat.card (Fin c → S') := Nat.card_le_card_of_injective f hinj
    _ = Nat.card S' ^ c := by simp [Nat.card_pi]

open NikolovSegal.MS.ONS in
/-- (d) Case split: every `M ∈ Fam S' t` has a minimal normal subgroup `L ≤ M ⊓ S'`
(`inf_ne_bot`; a minimal member of `{1 ≠ L ⊴ M, L ≤ M ⊓ S'}` is minimal normal in `M`), which is
non-abelian, or abelian of prime exponent `r` (`ONS.exponent_prime_of_minNormal_comm`). -/
theorem exists_minNormal_of_mem_fam (hS : IsASSocle S') (hsol : ∃ l : ℕ, derivedSeries A l ≤ S')
    {t : ℕ} {M : Subgroup A} (hM : M ∈ Fam S' t) :
    ∃ L : Subgroup A, IsMinNormalIn L M ∧ L ≤ S' ∧
      (¬ IsMulCommutative L ∨ (IsMulCommutative L ∧ ∃ r : ℕ, r.Prime ∧ ∀ x ∈ L, x ^ r = 1)) := by
  classical
  obtain ⟨hMc, hMS, -⟩ := hM
  have hne : M ⊓ S' ≠ ⊥ := inf_ne_bot hS hsol hMc hMS
  have hnorm : ((M ⊓ S').subgroupOf M).Normal := by
    haveI := hS.1
    have h : (M ⊓ S').subgroupOf M = S'.subgroupOf M := by
      ext x; simp
    rw [h]; exact Subgroup.Normal.subgroupOf inferInstance M
  obtain ⟨L, hL, hmin⟩ := wellFounded_lt.has_min
    {K : Subgroup A | K ≤ M ⊓ S' ∧ K ≠ ⊥ ∧ (K.subgroupOf M).Normal}
    ⟨M ⊓ S', le_rfl, hne, hnorm⟩
  have hLM : IsMinNormalIn L M := by
    refine ⟨hL.1.trans inf_le_left, hL.2.1, hL.2.2, fun K hK hK0 hKn => ?_⟩
    by_contra hne'
    exact hmin K ⟨hK.trans hL.1, hK0, hKn⟩ (lt_of_le_of_ne hK hne')
  refine ⟨L, hLM, hL.1.trans inf_le_right, ?_⟩
  by_cases hc : IsMulCommutative L
  · right
    exact ⟨hc, NikolovSegal.MS.ONS.exponent_prime_of_minNormal_comm hLM hc⟩
  · left; exact hc

end NikolovSegal.MS.LieC
