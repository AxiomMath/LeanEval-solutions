module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.ONS.Defs

/-!
# Transitive permutation groups are determined by (group, point stabiliser) up to conjugacy
-/

@[expose] public section

namespace NikolovSegal.MS.ONS

open Equiv

/-- **D1.**  Two transitive subgroups `N, N'` of `Perm Ω` with an isomorphism `ψ : N ≃* N'`
carrying the stabiliser of `α` onto the stabiliser of `β` are conjugate in `Perm Ω`.
Proof: `Ω ≃ N ⧸ N_α` and `Ω ≃ N' ⧸ N'_β` (orbit–stabiliser,
`MulAction.orbitEquivQuotientStabilizer`); `ψ` induces an equivariant bijection
`N ⧸ N_α ≃ N' ⧸ N'_β`; the composite `g : Perm Ω` satisfies `g (x • ω) = ψ x • g ω`, hence
`g x g⁻¹ = ψ x`. -/
theorem exists_conj_of_mulEquiv {Ω : Type*} [Finite Ω] {N N' : Subgroup (Perm Ω)}
    [MulAction.IsPretransitive N Ω] [MulAction.IsPretransitive N' Ω] (ψ : N ≃* N') (α β : Ω)
    (hψ : ∀ x : N, x • α = α ↔ ψ x • β = β) :
    ∃ g : Perm Ω, N.map (MulAut.conj g).toMonoidHom = N' := by
  classical
  let f : Ω → Ω := fun ω => ψ (Classical.choose (MulAction.exists_smul_eq N α ω)) • β
  have key : ∀ x : N, f (x • α) = ψ x • β := by
    intro x
    have h := Classical.choose_spec (MulAction.exists_smul_eq N α (x • α))
    set y := Classical.choose (MulAction.exists_smul_eq N α (x • α))
    have h1 : (x⁻¹ * y) • α = α := by rw [mul_smul, h, inv_smul_smul]
    have h2 := (hψ _).1 h1
    rw [map_mul, map_inv, mul_smul, inv_smul_eq_iff] at h2
    show ψ y • β = _
    exact h2
  have hinj : Function.Injective f := by
    intro a b hab
    obtain ⟨x, rfl⟩ := MulAction.exists_smul_eq N α a
    obtain ⟨y, rfl⟩ := MulAction.exists_smul_eq N α b
    rw [key, key] at hab
    have : (ψ (x⁻¹ * y)) • β = β := by
      rw [map_mul, map_inv, mul_smul, ← hab, inv_smul_smul]
    have h3 := (hψ _).2 this
    rw [mul_smul, inv_smul_eq_iff] at h3
    exact h3.symm
  have hbij : Function.Bijective f := ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
  let g : Perm Ω := Equiv.ofBijective f hbij
  have hg : ∀ (x : N) ω, g (x • ω) = ψ x • g ω := by
    intro x ω
    obtain ⟨y, rfl⟩ := MulAction.exists_smul_eq N α ω
    show f _ = _ • f _
    rw [← mul_smul, key, key, map_mul, mul_smul]
  refine ⟨g, ?_⟩
  ext z
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have : g * x * g⁻¹ = (ψ ⟨x, hx⟩ : Perm Ω) := by
      ext ω
      have := hg ⟨x, hx⟩ (g.symm ω)
      rw [Equiv.apply_symm_apply] at this
      exact this
    rw [this]; exact (ψ ⟨x, hx⟩).2
  · intro hz
    obtain ⟨x, hx⟩ := ψ.surjective ⟨z, hz⟩
    refine ⟨x, x.2, ?_⟩
    ext ω
    have := hg x (g.symm ω)
    have hx' : ((ψ x : N') : Perm Ω) = z := congrArg Subtype.val hx
    simp only [Perm.coe_mul, Function.comp_apply]
    rw [← hx', Equiv.apply_symm_apply] at *
    exact this

end NikolovSegal.MS.ONS
