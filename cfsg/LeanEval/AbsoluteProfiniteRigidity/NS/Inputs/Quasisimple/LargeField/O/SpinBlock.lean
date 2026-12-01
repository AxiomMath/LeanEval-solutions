module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.CoverUtil

/-!
# Block covers (node `om_lf_spinblock`)

If a central element is a product of elements of subgroups `B_k` each having `AutCover`, and the
automorphisms preserve every `B_k`, then it is a product of twisted commutators with a common
inner correction.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open NikolovSegal.Quasisimple.LargeField.A

variable {G : Type*} [Group G]

/-- restriction of an automorphism preserving a subgroup -/
@[expose] def restrictAut (B : Subgroup G) (φ : MulAut G) (hφ : ∀ x, x ∈ B ↔ φ x ∈ B) :
    MulAut B where
  toFun x := ⟨φ x, (hφ x).1 x.2⟩
  invFun x := ⟨φ.symm x, (hφ _).2 (by simpa using x.2)⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_mul' x y := by ext; simp

theorem block_cover (B : Subgroup G) {L : ℕ} (hA : AutCover B L) (φ : Fin L → MulAut G)
    (hφ : ∀ i x, x ∈ B ↔ φ i x ∈ B) :
    ∃ a : Fin L → G, (∀ i, a i ∈ B) ∧ ∀ b ∈ B, ∃ y : Fin L → G, (∀ i, y i ∈ B) ∧
      b = prodFin fun i => twComm (φ i * MulAut.conj (a i)) (y i) := by
  obtain ⟨a, ha⟩ := hA fun i => restrictAut B (φ i) (hφ i)
  refine ⟨fun i => (a i : G), fun i => (a i).2, fun b hb => ?_⟩
  obtain ⟨x, hx⟩ := ha ⟨b, hb⟩
  refine ⟨fun i => (x i : G), fun i => (x i).2, ?_⟩
  have key : ∀ f : Fin L → B, ((prodFin f : B) : G) = prodFin fun i => (f i : G) := fun f => by
    simp only [prodFin]
    exact (map_list_prod B.subtype _).trans (by simp [List.map_ofFn, Function.comp_def])
  have := congrArg (fun t : B => (t : G)) hx
  simp only [key] at this
  refine this.trans ?_
  congr 1

theorem blocks_cover {r L : ℕ} (B : Fin r → Subgroup G) (hA : ∀ k, AutCover (B k) L)
    (φ : Fin (r * L) → MulAut G)
    (hφ : ∀ k j x, x ∈ B k ↔ φ (finProdFinEquiv (k, j)) x ∈ B k) (Z : Set G)
    (hZ : ∀ z ∈ Z, ∃ s : Fin r → G, (∀ k, s k ∈ B k) ∧ z = prodFin s) :
    ∃ a : Fin (r * L) → G, ∀ z ∈ Z, ∃ y : Fin (r * L) → G,
      z = prodFin fun i => twComm (φ i * MulAut.conj (a i)) (y i) := by
  choose a ha hc using fun k => block_cover (B k) (hA k) (fun j => φ (finProdFinEquiv (k, j)))
    (fun j => hφ k j)
  refine ⟨fun i => a (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2, fun z hz => ?_⟩
  obtain ⟨s, hs, rfl⟩ := hZ z hz
  have hcov : ∀ k, CoverSet (B k : Set G) (Set.univ : Set G)
      (fun j => φ (finProdFinEquiv (k, j)) * MulAut.conj (a k j)) := fun k g hg => by
    obtain ⟨y, -, e⟩ := hc k g hg
    exact ⟨y, fun _ => trivial, e⟩
  obtain ⟨x, -, e⟩ := CoverSet.blocks hcov s hs
  refine ⟨x, e.trans ?_⟩
  congr 1
  funext i
  simp only [Prod.mk.eta, Equiv.apply_symm_apply]

end NikolovSegal.Quasisimple.LargeField.O

open scoped commutatorElement

namespace NikolovSegal.Quasisimple.LargeField.O

theorem comm_mul_central {E : Type*} [Group E] (y y' c c' : E) (hc : c ∈ Subgroup.center E)
    (hc' : c' ∈ Subgroup.center E) : ⁅y * c, y' * c'⁆ = ⁅y, y'⁆ := by
  have e1 : ∀ w : E, c * w * c⁻¹ = w := fun w => by
    rw [← Subgroup.mem_center_iff.1 hc w, mul_inv_cancel_right]
  have e2 : ∀ w : E, c' * w * c'⁻¹ = w := fun w => by
    rw [← Subgroup.mem_center_iff.1 hc' w, mul_inv_cancel_right]
  have s1 : ∀ a w : E, ⁅a * c, w⁆ = ⁅a, w⁆ := fun a w => by
    calc ⁅a * c, w⁆ = a * (c * w * c⁻¹) * a⁻¹ * w⁻¹ := by simp only [commutatorElement_def]; group
      _ = ⁅a, w⁆ := by rw [e1]; rfl
  have s2 : ∀ a w : E, ⁅a, w * c'⁆ = ⁅a, w⁆ := fun a w => by
    calc ⁅a, w * c'⁆ = a * w * (c' * a⁻¹ * c'⁻¹) * w⁻¹ := by
          simp only [commutatorElement_def]; group
      _ = ⁅a, w⁆ := by rw [e2]; rfl
  rw [s1, s2]

/-- **Perfect-subgroup trick.** An automorphism of `E` whose image under `π` (central kernel)
sends `π B` into `π B` preserves the perfect subgroup `B`. -/
theorem mem_iff_of_perfect {E Q : Type*} [Group E] [Finite E] [Group Q] (π : E →* Q)
    (hker : π.ker ≤ Subgroup.center E) (B : Subgroup E) (hB : ⁅B, B⁆ = B) (γ : MulAut E)
    (hγ : ∀ x ∈ B, ∃ y ∈ B, π (γ x) = π y) : ∀ x, x ∈ B ↔ γ x ∈ B := by
  have hle : B.map γ.toMonoidHom ≤ B := by
    have h1 : B.map γ.toMonoidHom = ⁅B.map γ.toMonoidHom, B.map γ.toMonoidHom⁆ := by
      rw [← Subgroup.map_commutator, hB]
    rw [h1, Subgroup.commutator_le]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    obtain ⟨y, hy, hxy⟩ := hγ x hx
    obtain ⟨y', hy', hxy'⟩ := hγ x' hx'
    have z1 : y⁻¹ * γ x ∈ Subgroup.center E := hker (by simp [MonoidHom.mem_ker, hxy])
    have z2 : y'⁻¹ * γ x' ∈ Subgroup.center E := hker (by simp [MonoidHom.mem_ker, hxy'])
    show ⁅γ x, γ x'⁆ ∈ B
    rw [show γ x = y * (y⁻¹ * γ x) by group, show γ x' = y' * (y'⁻¹ * γ x') by group,
      comm_mul_central _ _ _ _ z1 z2]
    rw [commutatorElement_def]
    exact B.mul_mem (B.mul_mem (B.mul_mem hy hy') (B.inv_mem hy)) (B.inv_mem hy')
  have heq : B.map γ.toMonoidHom = B := by
    refine Subgroup.eq_of_le_of_card_ge hle ?_
    have : Nat.card (B.map γ.toMonoidHom) = Nat.card B :=
      Nat.card_congr (Subgroup.equivMapOfInjective B γ.toMonoidHom γ.injective).toEquiv.symm
    rw [this]
  intro x
  constructor
  · intro hx; exact hle ⟨x, hx, rfl⟩
  · intro hx
    rw [← heq] at hx
    obtain ⟨x', hx', e⟩ := hx
    have : x' = x := γ.injective e
    exact this ▸ hx'

end NikolovSegal.Quasisimple.LargeField.O

namespace NikolovSegal.Quasisimple.LargeField.O

/-- **Perfect-subgroup trick, two groups.** If `B` is perfect and `π (γ B) ⊆ π B'` with central
kernel, then `γ B ⊆ B'`. -/
theorem map_le_of_perfect {E Q : Type*} [Group E] [Group Q] (π : E →* Q)
    (hker : π.ker ≤ Subgroup.center E) (B B' : Subgroup E) (hB : ⁅B, B⁆ = B) (γ : MulAut E)
    (hγ : ∀ x ∈ B, ∃ y ∈ B', π (γ x) = π y) : ∀ x ∈ B, γ x ∈ B' := by
  have hle : B.map γ.toMonoidHom ≤ B' := by
    have h1 : B.map γ.toMonoidHom = ⁅B.map γ.toMonoidHom, B.map γ.toMonoidHom⁆ := by
      rw [← Subgroup.map_commutator, hB]
    rw [h1, Subgroup.commutator_le]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    obtain ⟨y, hy, hxy⟩ := hγ x hx
    obtain ⟨y', hy', hxy'⟩ := hγ x' hx'
    have z1 : y⁻¹ * γ x ∈ Subgroup.center E := hker (by simp [MonoidHom.mem_ker, hxy])
    have z2 : y'⁻¹ * γ x' ∈ Subgroup.center E := hker (by simp [MonoidHom.mem_ker, hxy'])
    show ⁅γ x, γ x'⁆ ∈ B'
    rw [show γ x = y * (y⁻¹ * γ x) by group, show γ x' = y' * (y'⁻¹ * γ x') by group,
      comm_mul_central _ _ _ _ z1 z2]
    rw [commutatorElement_def]
    exact B'.mul_mem (B'.mul_mem (B'.mul_mem hy hy') (B'.inv_mem hy)) (B'.inv_mem hy')
  intro x hx
  exact hle ⟨x, hx, rfl⟩

end NikolovSegal.Quasisimple.LargeField.O
