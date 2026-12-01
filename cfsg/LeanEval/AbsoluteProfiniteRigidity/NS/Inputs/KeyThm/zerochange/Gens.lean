module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.QMN
public import Mathlib.GroupTheory.Abelianization.Defs

/-! # Generation bound for `N / [N,N]` — node `kt-zerochange` -/

public section

namespace NikolovSegal.KeyThm

universe u

variable {G : Type u} [Group G]

/-- conjugation by `γ` on a normal subgroup. -/
@[expose] def cN (N : Subgroup G) [N.Normal] (γ : G) (n : N) : N := ⟨γ * n * γ⁻¹, Subgroup.Normal.conj_mem ‹_› _ n.2 γ⟩

/-- `n ↦ [γ,n]` as a homomorphism into the abelianization. -/
@[expose] def phiH (N : Subgroup G) [N.Normal] (γ : G) : N →* Abelianization N where
  toFun n := Abelianization.of (cN N γ n * n⁻¹)
  map_one' := by simp [cN]; rfl
  map_mul' a b := by
    have : cN N γ (a * b) * (a * b)⁻¹ = (cN N γ a * a⁻¹) * ((a * (cN N γ b * b⁻¹) * a⁻¹)) := by
      apply Subtype.ext; simp [cN]; group
    rw [this]
    simp [map_mul, map_inv, mul_comm, mul_left_comm, mul_assoc]

theorem phiH_apply (N : Subgroup G) [N.Normal] (γ : G) (n : N) :
    phiH N γ n = Abelianization.of (cN N γ n * n⁻¹) := rfl

theorem card_abelianization_le [Finite G] {d : ℕ} (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) {N Z : Subgroup G} [N.Normal] [Z.Normal]
    (hN : IsQMN N) (hZ : IsZOf N Z) (hZc : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥) :
    Nat.card (Abelianization N) ≤ Nat.card (N ⧸ Z.subgroupOf N) ^ d := by
  classical
  set H : Subgroup (Abelianization N) :=
    Subgroup.closure (⋃ i, Set.range (phiH N (g i))) with hH
  -- Step 1
  have step1 : ∀ γ : G, ∀ n : N, phiH N γ n ∈ H := by
    let Γ0 : Subgroup G :=
      { carrier := {γ | ∀ n : N, phiH N γ n ∈ H}
        one_mem' := by
          intro n; have : phiH N 1 n = 1 := by
            rw [phiH_apply]; have : cN N 1 n = n := Subtype.ext (by simp [cN]); simp [this]
          rw [this]; exact H.one_mem
        mul_mem' := by
          intro γ δ hγ hδ n
          have : phiH N (γ * δ) n = phiH N γ (cN N δ n) * phiH N δ n := by
            rw [phiH_apply, phiH_apply, phiH_apply, ← map_mul]
            congr 1
            have : cN N (γ * δ) n = cN N γ (cN N δ n) := Subtype.ext (by simp [cN, mul_assoc])
            rw [this]; group
          rw [this]; exact H.mul_mem (hγ _) (hδ _)
        inv_mem' := by
          intro γ hγ n
          have : phiH N γ⁻¹ n = (phiH N γ (cN N γ⁻¹ n))⁻¹ := by
            rw [phiH_apply, phiH_apply, ← map_inv]
            congr 1
            have : cN N γ (cN N γ⁻¹ n) = n := Subtype.ext (by simp [cN, mul_assoc])
            rw [this]; group
          rw [this]; exact H.inv_mem (hγ _) }
    have hle : Subgroup.closure (Set.range g) ≤ Γ0 := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩ n
      exact Subgroup.subset_closure (Set.mem_iUnion.2 ⟨i, n, rfl⟩)
    intro γ n
    exact hle (by rw [hg]; trivial) n
  -- Step 2
  have step2 : H = ⊤ := by
    have hK : ⁅N, (⊤ : Subgroup G)⁆ ≤ (H.comap (Abelianization.of : N →* Abelianization N)).map N.subtype := by
      rw [Subgroup.commutator_le]
      intro x hx y _
      refine ⟨(cN N y ⟨x, hx⟩ * ⟨x, hx⟩⁻¹)⁻¹, ?_, ?_⟩
      · have hm : phiH N y ⟨x, hx⟩ ∈ H := step1 y _
        rw [phiH_apply] at hm
        simpa using H.inv_mem hm
      · simp [cN, commutatorElement_def]; group
    have hN' : ⁅N, (⊤ : Subgroup G)⁆ = N := hN.2.1
    have hall : ∀ b : Abelianization N, b ∈ H := by
      intro b
      induction b using QuotientGroup.induction_on with | H n => ?_
      change Abelianization.of n ∈ H
      have : (n : G) ∈ ⁅N, (⊤ : Subgroup G)⁆ := by rw [hN']; exact n.2
      obtain ⟨m, hm, hmn⟩ := hK this
      have : m = n := Subtype.ext hmn
      subst this; exact hm
    exact eq_top_iff.2 fun b _ => hall b
  -- Step 3
  have hcent : ∀ z ∈ Z, ∀ γ : G, γ * z * γ⁻¹ = z := by
    intro z hz γ
    have h1 := Subgroup.commutator_mem_commutator hz (Subgroup.mem_top γ⁻¹)
    rw [hZc, Subgroup.mem_bot] at h1
    simp only [commutatorElement_def, inv_inv] at h1
    have h2 : z * γ⁻¹ = γ⁻¹ * z := by
      have := congrArg (· * γ⁻¹) h1; simp at this
      calc z * γ⁻¹ = z * γ⁻¹ * z⁻¹ * γ * (γ⁻¹ * z) := by group
        _ = γ⁻¹ * z := by rw [h1]; group
    calc γ * z * γ⁻¹ = γ * (z * γ⁻¹) := by group
      _ = z := by rw [h2]; group
  have hker : ∀ i, Z.subgroupOf N ≤ (phiH N (g i)).ker := by
    intro i n hn
    rw [MonoidHom.mem_ker, phiH_apply]
    have : cN N (g i) n = n := Subtype.ext (hcent _ hn _)
    simp [this]
  let ψ : ∀ i, (N ⧸ Z.subgroupOf N) →* Abelianization N := fun i =>
    QuotientGroup.lift _ (phiH N (g i)) (hker i)
  let F : (Fin d → N ⧸ Z.subgroupOf N) →* Abelianization N :=
    ∏ i, (ψ i).comp (Pi.evalMonoidHom _ i)
  have hF : ∀ q, F q = ∏ i, ψ i (q i) := by
    intro q; simp [F, MonoidHom.finset_prod_apply]
  have hsurj : Function.Surjective F := by
    have hle : H ≤ F.range := by
      rw [hH, Subgroup.closure_le]
      intro b hb
      obtain ⟨i, n, rfl⟩ := Set.mem_iUnion.1 hb
      refine ⟨Pi.mulSingle i (QuotientGroup.mk n), ?_⟩
      rw [hF, Finset.prod_eq_single i]
      · simp [ψ]
      · intro j _ hj; simp [Pi.mulSingle_eq_of_ne hj]
      · simp
    intro b
    exact hle (by rw [step2]; trivial)
  haveI : Finite (N ⧸ Z.subgroupOf N) := inferInstance
  calc Nat.card (Abelianization N) ≤ Nat.card (Fin d → N ⧸ Z.subgroupOf N) :=
        Nat.card_le_card_of_surjective _ hsurj
    _ = _ := by simp [Nat.card_fun]

end NikolovSegal.KeyThm
