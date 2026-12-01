module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.SubdirectDep
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.Tactic.Group

/-! # Internal-product model for NS07 Lemma `subdirect` (i)

Let `A s` (`s ∈ I`) be pairwise commuting subgroups of `G` forming an internal direct product
`N0 = ∏ A s`, `y'` a "monomial" element (`y'⁻¹ A (σ s) y' = A s`) and `U = ∏ B s`,
`B s ≤ A s` with `y'⁻¹ B (σ s) y' ≤ B s`.  Then
`|C_{N0}(y')| · |{[n, y'] | n ∈ N0} ∩ U| ≤ ∏_{cycles} |A root| · b^{|I| - #cycles}`.
Obtained from `card_fix_mul_card_comm_le_dep` through `N0 ≅ ∏ A s`
(`MonoidHom.noncommPiCoprod`), `g := conj y'⁻¹`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u v

theorem card_comm_mul_card_commutators_le {G : Type u} [Group G] [Finite G] {I : Type v}
    [Fintype I] [DecidableEq I]
    (A B : I → Subgroup G) (N0 U : Subgroup G) (hBA : ∀ s, B s ≤ A s)
    (hcomm : ∀ s t, s ≠ t → ∀ x ∈ A s, ∀ y ∈ A t, x * y = y * x)
    (hN0 : (⨆ s, A s) = N0) (hcard : Nat.card N0 = ∏ s, Nat.card (A s))
    (hU : U = ⨆ s, B s) (σ : Equiv.Perm I) (y' : G)
    (hA : ∀ s, ∀ x ∈ A (σ s), y'⁻¹ * x * y' ∈ A s)
    (b : ℕ) (hb : ∀ s, Nat.card (B s) = b)
    (hB : ∀ s, ∀ x ∈ B (σ s), y'⁻¹ * x * y' ∈ B s) :
    Nat.card {c : N0 // (c : G) * y' = y' * (c : G)} *
        Nat.card {z : G // (∃ n : N0, z = (n : G)⁻¹ * y'⁻¹ * (n : G) * y') ∧ z ∈ U} ≤
      (∏ᶠ c : Quotient (Equiv.Perm.SameCycle.setoid σ), Nat.card (A c.out)) *
        b ^ (Fintype.card I - Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))) := by
  classical
  have hcommP : Pairwise fun i j => ∀ x y : G, x ∈ A i → y ∈ A j → Commute x y :=
    fun i j h x y hx hy => hcomm i j h x hx y hy
  have hcommB : Pairwise fun i j => ∀ x y : G, x ∈ B i → y ∈ B j → Commute x y :=
    fun i j h x y hx hy => hcomm i j h x (hBA i hx) y (hBA j hy)
  let ψ : (∀ s, A s) →* G := Subgroup.noncommPiCoprod hcommP
  let ψB : (∀ s, B s) →* G := Subgroup.noncommPiCoprod hcommB
  have hψ_range : ψ.range = N0 := by
    rw [Subgroup.noncommPiCoprod_range, hN0]
  have hψB_range : ψB.range = U := by
    rw [Subgroup.noncommPiCoprod_range, hU]
  -- the bijection onto `N0`
  have hsurj : Function.Surjective (ψ.codRestrict N0 (fun x => hψ_range ▸ ⟨x, rfl⟩)) := by
    intro n
    have : (n : G) ∈ ψ.range := hψ_range ▸ n.2
    obtain ⟨x, hx⟩ := this
    exact ⟨x, Subtype.ext hx⟩
  have hinj : Function.Injective ψ := by
    have h1 : Nat.card (∀ s, A s) = Nat.card N0 := by
      rw [hcard, Nat.card_pi]
    have h2 := (hsurj.bijective_of_nat_card_le h1.le).1
    intro x y hxy
    apply h2
    exact Subtype.ext hxy
  let a : ∀ s, A (σ s) →* A s := fun s =>
    { toFun := fun x => ⟨y'⁻¹ * x * y', hA s x x.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp; group) }
  have ha : ∀ s (x : A (σ s)), ((a s x : A s) : G) = y'⁻¹ * x * y' := fun _ _ => rfl
  let M : (∀ s, A s) →* (∀ s, A s) :=
    { toFun := monoActDep σ a
      map_one' := by funext s; simp [monoActDep]
      map_mul' := fun x y => monoActDep_mul σ a x y }
  have hψM : ∀ x, ψ (monoActDep σ a x) = y'⁻¹ * ψ x * y' := by
    intro x
    have : ψ.comp M = (MulAut.conj y'⁻¹).toMonoidHom.comp ψ := by
      apply MonoidHom.pi_ext
      intro j x
      obtain ⟨i, rfl⟩ := σ.surjective j
      have e1 : M (Pi.mulSingle (σ i) x) = Pi.mulSingle i (a i x) := by
        funext s
        by_cases h : s = i
        · subst h; simp [M, monoActDep]
        · have : σ s ≠ σ i := fun h' => h (σ.injective h')
          simp [M, monoActDep, Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne this]
      simp only [MonoidHom.comp_apply, e1]
      simp [ψ, ha]
    have h := DFunLike.congr_fun this x
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply] at h
    refine h.trans ?_
    simp [MulAut.conj_apply]
  -- the equivalence
  let e : (∀ s, A s) ≃* N0 := MulEquiv.ofBijective _ ⟨fun x y h => hinj (congrArg Subtype.val h), hsurj⟩
  have he : ∀ x, ((e x : N0) : G) = ψ x := fun _ => rfl
  have hfix : Nat.card {x : ∀ s, A s // monoActDep σ a x = x} =
      Nat.card {c : N0 // (c : G) * y' = y' * (c : G)} := by
    refine Nat.card_congr (e.toEquiv.subtypeEquiv fun x => ?_)
    show _ ↔ ((e x : N0) : G) * y' = y' * ((e x : N0) : G)
    rw [he]
    constructor
    · intro h
      have h2 : y'⁻¹ * ψ x * y' = ψ x := by rw [← hψM x, h]
      calc ψ x * y' = y' * (y'⁻¹ * ψ x * y') := by group
        _ = y' * ψ x := by rw [h2]
    · intro h
      apply hinj
      rw [hψM]
      calc y'⁻¹ * ψ x * y' = y'⁻¹ * (ψ x * y') := by group
        _ = ψ x := by rw [h]; group
  -- the restriction to `B`
  let incl : (∀ s, B s) →* (∀ s, A s) :=
    { toFun := fun w s => ⟨w s, hBA s (w s).2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hψincl : ψ.comp incl = ψB := by
    apply MonoidHom.pi_ext
    intro i x
    have : incl (Pi.mulSingle i x) = Pi.mulSingle i ⟨x, hBA i x.2⟩ := by
      funext s
      by_cases h : s = i
      · subst h; simp [incl]
      · simp [incl, Pi.mulSingle_eq_of_ne h]
    simp [this, ψ, ψB]
  have hmemU : ∀ y : ∀ s, A s, ψ y ∈ U ↔ ∀ s, (y s : G) ∈ B s := by
    intro y
    constructor
    · intro hy
      rw [← hψB_range] at hy
      obtain ⟨w, hw⟩ := hy
      have : y = incl w := by
        apply hinj
        rw [← hw, ← hψincl]; rfl
      intro s
      rw [this]; exact (w s).2
    · intro hy
      have : y = incl (fun s => ⟨y s, hy s⟩) := rfl
      rw [← hψB_range, this]
      exact ⟨_, by rw [← hψincl]; rfl⟩
  -- the commutator set
  let B' : ∀ s, Subgroup (A s) := fun s => (B s).subgroupOf (A s)
  have hB'card : ∀ s, Nat.card (B' s) = b := fun s => by
    rw [← hb s]; exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hBA s)).toEquiv
  have hB'inv : ∀ s, ∀ x ∈ B' (σ s), a s x ∈ B' s := fun s x hx => hB s x hx
  have hcomm_card : Nat.card {y : ∀ s, A s // (∃ x, y = x⁻¹ * monoActDep σ a x) ∧ ∀ s, y s ∈ B' s} =
      Nat.card {z : G // (∃ n : N0, z = (n : G)⁻¹ * y'⁻¹ * (n : G) * y') ∧ z ∈ U} := by
    refine Nat.card_eq_of_bijective
      (fun y => ⟨ψ y.1, ?_, (hmemU y.1).2 y.2.2⟩) ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := y.2.1
      refine ⟨e x, ?_⟩
      rw [hx, map_mul, map_inv, hψM, he]; group
    · intro y1 y2 h
      exact Subtype.ext (hinj (congrArg Subtype.val h))
    · rintro ⟨z, ⟨n, hn⟩, hzU⟩
      obtain ⟨x, rfl⟩ := e.surjective n
      have hz : z = ψ (x⁻¹ * monoActDep σ a x) := by
        rw [hn, map_mul, map_inv, hψM, he]; group
      refine ⟨⟨x⁻¹ * monoActDep σ a x, ⟨x, rfl⟩, ?_⟩, Subtype.ext hz.symm⟩
      rw [hz] at hzU
      exact (hmemU _).1 hzU
  rw [← hfix, ← hcomm_card]
  exact card_fix_mul_card_comm_le_dep σ a B' b hB'card hB'inv

end NikolovSegal.RelComm
