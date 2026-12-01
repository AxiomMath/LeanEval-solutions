module

public import LeanEval.Ore.Sporadic.Local.L2
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# L2, two-variable form: `[x e₁, y e₂]` sweeps `[x, y] · E` modulo `Z`

Exactly, `[x e₁, y e₂] = [x, y] · W e₁ e₂` with
`W e₁ e₂ = (y x) (y⁻¹ e₁ y · e₂ · e₁⁻¹) (y x)⁻¹ · (y e₂⁻¹ y⁻¹) ∈ E` (`comm_mul_eq`).  When `E / Z` is
abelian and `x, y` normalise `E`, `W` is a homomorphism `E × E → E / Z`, so it is onto as soon as its
image contains generators of `E` modulo `Z` (`two_var`).  This is the `rank (A | B) = dim E/Z` check
with `A = y x y⁻¹ - y x`, `B = y x - y` acting on `E / Z`.
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic.Local

variable {G : Type*} [Group G]

/-- the correction term -/
@[expose] def Wt (x y e₁ e₂ : G) : G :=
  (y * x) * (y⁻¹ * e₁ * y * e₂ * e₁⁻¹) * (y * x)⁻¹ * (y * e₂⁻¹ * y⁻¹)

theorem comm_mul_eq (x y e₁ e₂ : G) :
    x * e₁ * (y * e₂) * (x * e₁)⁻¹ * (y * e₂)⁻¹ = (x * y * x⁻¹ * y⁻¹) * Wt x y e₁ e₂ := by
  simp only [Wt]; group

variable (E Z : Subgroup G)

/-- **Two-variable sweep.** -/
theorem two_var (hZE : Z ≤ E) (hZc : ∀ z ∈ Z, ∀ x ∈ E, z * x = x * z)
    (hab : ∀ a ∈ E, ∀ b ∈ E, a * b * a⁻¹ * b⁻¹ ∈ Z) (x y : G)
    (hx : ∀ e ∈ E, x * e * x⁻¹ ∈ E) (hy : ∀ e ∈ E, y * e * y⁻¹ ∈ E)
    (hy' : ∀ e ∈ E, y⁻¹ * e * y ∈ E) (S : Set G) (hS : E = Subgroup.closure S)
    (hgen : ∀ s ∈ S, ∃ e₁ ∈ E, ∃ e₂ ∈ E, ∃ z ∈ Z, Wt x y e₁ e₂ = s * z) :
    ∀ v ∈ E, ∃ e₁ ∈ E, ∃ e₂ ∈ E, ∃ z ∈ Z,
      x * e₁ * (y * e₂) * (x * e₁)⁻¹ * (y * e₂)⁻¹ = (x * y * x⁻¹ * y⁻¹) * v * z := by
  -- conjugation homomorphisms of `E`
  have hyx : ∀ e ∈ E, (y * x) * e * (y * x)⁻¹ ∈ E := fun e he => by
    have := hy _ (hx e he); simpa [mul_assoc] using this
  let cE : ∀ g : G, (∀ e ∈ E, g * e * g⁻¹ ∈ E) → E →* E := fun g hg =>
    { toFun := fun e => ⟨g * e * g⁻¹, hg e e.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp only [Subgroup.coe_mul]; group }
  have hyi : ∀ e ∈ E, y⁻¹ * e * y⁻¹⁻¹ ∈ E := fun e he => by simpa using hy' e he
  let N : Subgroup E := Z.subgroupOf E
  haveI : N.Normal := ⟨fun n hn g => Subgroup.mem_subgroupOf.2 (by
    have h1 := Subgroup.mem_subgroupOf.1 hn
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [← hZc _ h1 _ g.2]; simpa using h1)⟩
  let mk : E →* E ⧸ N := QuotientGroup.mk' N
  have hcomm : ∀ a b : E ⧸ N, a * b = b * a := by
    intro a b
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    refine Subgroup.mem_subgroupOf.2 ?_
    have := hab _ (E.inv_mem b.2) _ (E.inv_mem a.2)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv] at this ⊢
    simpa [mul_assoc] using this
  letI : CommGroup (E ⧸ N) := { (inferInstance : Group (E ⧸ N)) with mul_comm := hcomm }
  let A := mk.comp ((cE _ hyx).comp (cE _ hyi))
  let B := mk.comp (cE _ hyx)
  let D := mk.comp (cE _ hy)
  let F : E × E →* E ⧸ N :=
    { toFun := fun p => A p.1 * B p.2 * (B p.1)⁻¹ * (D p.2)⁻¹
      map_one' := by simp
      map_mul' := fun p q => by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_inv_rev]
        ac_rfl }
  have hWmem : ∀ e₁ e₂ : E, Wt x y e₁ e₂ ∈ E := fun e₁ e₂ =>
    E.mul_mem (hyx _ (E.mul_mem (E.mul_mem (hy' _ e₁.2) e₂.2) (E.inv_mem e₁.2)))
      (by simpa [mul_assoc] using hy _ (E.inv_mem e₂.2))
  have hFW : ∀ e₁ e₂ : E, F (e₁, e₂) = mk ⟨Wt x y e₁ e₂, hWmem e₁ e₂⟩ := by
    intro e₁ e₂
    have : (⟨Wt x y e₁ e₂, hWmem e₁ e₂⟩ : E) =
        cE _ hyx ((cE _ hyi e₁) * e₂ * e₁⁻¹) * (cE _ hy e₂)⁻¹ := by
      apply Subtype.ext
      simp only [Wt, cE, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_mul, Subgroup.coe_inv]
      group
    rw [this]
    simp only [F, A, B, D, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_inv,
      MonoidHom.coe_comp, Function.comp_apply]
  have hcl : Subgroup.closure S ≤ ((F.range).comap mk).map E.subtype := by
    rw [Subgroup.closure_le]
    intro s hs
    have hsE : s ∈ E := hS ▸ Subgroup.subset_closure hs
    obtain ⟨e₁, he₁, e₂, he₂, z, hz, hW⟩ := hgen s hs
    refine ⟨⟨s, hsE⟩, ?_, rfl⟩
    refine ⟨(⟨e₁, he₁⟩, ⟨e₂, he₂⟩), ?_⟩
    rw [hFW]
    change mk _ = mk _
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [hW]; simpa using Z.inv_mem hz
  intro v hv
  obtain ⟨w, hw, hwv⟩ := hcl (hS ▸ hv)
  obtain ⟨⟨e₁, e₂⟩, he⟩ := hw
  have hw' : w = ⟨v, hv⟩ := Subtype.ext hwv
  subst hw'
  rw [hFW] at he
  have hq := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 he)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hq
  refine ⟨e₁, e₁.2, e₂, e₂.2, v⁻¹ * Wt x y e₁ e₂, ?_, ?_⟩
  · have := Z.inv_mem hq; simpa using this
  · rw [comm_mul_eq]; group

end CFSG.LeanEval.Ore.Sporadic.Local
