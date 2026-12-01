module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs
import Mathlib.Tactic.Group
import Mathlib.Data.Fin.VecNotation

/-! # NS12 Lemma `4 factors` (node `rc-four`)

With `t(m) = m⁻¹ α⁻¹ m α` and `x' = α⁻¹ x α`: for `a, b ∈ S₁`, `c = b⁻¹a⁻¹`,
`t(a) t(b) t(c) = a⁻¹ a' b⁻¹ b' (ab) b'⁻¹ a'⁻¹ = [a,b]`, since `a', b' ∈ S₂` commute with `S₁` and
`c' = b'⁻¹a'⁻¹`.  A fourth factor `t(1) = 1` pads to 4 (so 3 factors suffice). -/

public section

namespace NikolovSegal.RelComm

universe u

variable {G : Type u} [Group G]

/-- The set `[M,α] = {m⁻¹ α⁻¹ m α | m ∈ M}`. -/
@[expose] def twistSet (M : Subgroup G) (α : G) : Set G := {g | ∃ m ∈ M, g = m⁻¹ * α⁻¹ * m * α}

theorem comm_mem_twistSet_four (S₁ S₂ : Subgroup G) (hc : ∀ s ∈ S₁, ∀ t ∈ S₂, s * t = t * s)
    (α : G) (hα : ∀ s ∈ S₁, α⁻¹ * s * α ∈ S₂) (hα' : ∀ t ∈ S₂, α⁻¹ * t * α ∈ S₁)
    (a b : G) (ha : a ∈ S₁) (hb : b ∈ S₁) :
    ∃ p : Fin 4 → G, (∀ i, p i ∈ twistSet (S₁ ⊔ S₂) α) ∧ a⁻¹ * b⁻¹ * a * b = prodFin p := by
  have hmem : ∀ m ∈ S₁, m⁻¹ * α⁻¹ * m * α ∈ twistSet (S₁ ⊔ S₂) α :=
    fun m hm => ⟨m, Subgroup.mem_sup_left hm, rfl⟩
  have hc' : ∀ s ∈ S₁, ∀ t ∈ S₂, Commute s t := hc
  have h1 := hα a ha
  have h2 := hα b hb
  have hab : b⁻¹ * a⁻¹ ∈ S₁ := S₁.mul_mem (S₁.inv_mem hb) (S₁.inv_mem ha)
  refine ⟨(![a⁻¹ * α⁻¹ * a * α, b⁻¹ * α⁻¹ * b * α, (b⁻¹ * a⁻¹)⁻¹ * α⁻¹ * (b⁻¹ * a⁻¹) * α,
    (1 : G)⁻¹ * α⁻¹ * 1 * α] : Fin 4 → G), ?_, ?_⟩
  · intro i
    match i with
    | ⟨0, _⟩ => exact hmem a ha
    | ⟨1, _⟩ => exact hmem b hb
    | ⟨2, _⟩ => exact hmem _ hab
    | ⟨3, _⟩ => exact hmem 1 S₁.one_mem
  · have key : ∀ a' b' : G, Commute a' a → Commute a' b → Commute b' a → Commute b' b →
        a⁻¹ * b⁻¹ * a * b = a⁻¹ * a' * (b⁻¹ * b') * (a * b) * (b'⁻¹ * a'⁻¹) := by
      intro a' b' ca cb da db
      have h1 : b' * (a * b) * b'⁻¹ = a * b := by
        rw [(da.mul_right db).eq]; group
      have h2 : a' * (b⁻¹ * (a * b)) = (b⁻¹ * (a * b)) * a' :=
        ((cb.inv_right).mul_right (ca.mul_right cb)).eq
      calc a⁻¹ * b⁻¹ * a * b = a⁻¹ * (b⁻¹ * (a * b)) := by group
        _ = a⁻¹ * ((b⁻¹ * (a * b)) * a' * a'⁻¹) := by group
        _ = a⁻¹ * (a' * (b⁻¹ * (a * b)) * a'⁻¹) := by rw [h2]
        _ = a⁻¹ * (a' * (b⁻¹ * (b' * (a * b) * b'⁻¹)) * a'⁻¹) := by rw [h1]
        _ = _ := by group
    have := key _ _ (hc' a ha _ h1).symm (hc' b hb _ h1).symm (hc' a ha _ h2).symm
      (hc' b hb _ h2).symm
    show _ = (a⁻¹ * α⁻¹ * a * α) * ((b⁻¹ * α⁻¹ * b * α) * (((b⁻¹ * a⁻¹)⁻¹ * α⁻¹ * (b⁻¹ * a⁻¹) * α) *
      (((1 : G)⁻¹ * α⁻¹ * 1 * α) * 1)))
    rw [this]; group

end NikolovSegal.RelComm
