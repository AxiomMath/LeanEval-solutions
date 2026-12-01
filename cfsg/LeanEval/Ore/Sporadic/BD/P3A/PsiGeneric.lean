module

public import CFSG.Monster.B.Fischer.Fi22Model

/-!
# P3A: `Q ≃* fi22R` from a normal subgroup `N ≃* fi22P` with trivial centraliser

Generic group theory: if `N ⊴ Q` with `χ : N ≃* fi22P`, `C_Q(N) = 1` and `|Q| = |fi22R|`, then the
conjugation action `Q → Aut N ≃ Aut fi22P ≃ fi22R` is an isomorphism `Ψ`, with the characterising
property `Ψ q · χ a · (Ψ q)⁻¹ = χ (q a q⁻¹)`, and `Ψ q ∈ fi22P ↔ q ∈ N`.
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.Monster.B.Fischer

/-- Transport of an automorphism of `N` along `χ : N ≃* fi22P`. -/
noncomputable def autMap {N : Type*} [Group N] (χ : N ≃* fi22P) (α : MulAut N) : MulAut fi22P :=
  χ.symm.trans (α.trans χ)

theorem autMap_apply {N : Type*} [Group N] (χ : N ≃* fi22P) (α : MulAut N) (a : N) :
    autMap χ α (χ a) = χ (α a) := by
  simp [autMap]

theorem psi_generic {Q : Type*} [Group Q] [Finite Q] (N : Subgroup Q) [N.Normal]
    (χ : N ≃* fi22P) (hC : ∀ q : Q, (∀ h ∈ N, q * h = h * q) → q = 1)
    (hcard : Nat.card Q = Nat.card fi22R) :
    ∃ Ψ : Q ≃* fi22R,
      (∀ (q : Q) (a : N), ((Ψ q : fi22R) : Equiv.Perm (Fin 3510)) * (χ a : Equiv.Perm (Fin 3510)) *
          ((Ψ q : fi22R) : Equiv.Perm (Fin 3510))⁻¹ =
        ((χ ⟨q * a * q⁻¹, Subgroup.Normal.conj_mem inferInstance _ a.2 q⟩ : fi22P) :
          Equiv.Perm (Fin 3510))) ∧
      (∀ q : Q, ((Ψ q : fi22R) : Equiv.Perm (Fin 3510)) ∈ fi22P ↔ q ∈ N) := by
  classical
  let κ : Q →* MulAut N := MulAut.conjNormal
  let Θ : Q →* MulAut fi22P :=
    { toFun := fun q => autMap χ (κ q)
      map_one' := by ext x; simp [autMap, κ]
      map_mul' := by
        intro p q
        ext x
        simp only [autMap, MulEquiv.trans_apply, MulAut.mul_apply, map_mul, MulEquiv.symm_apply_apply,
          κ]
        }
  let Ψ0 : Q →* fi22R := fi22RAut.symm.toMonoidHom.comp Θ
  have hΘ : ∀ q a, Θ q (χ a) = χ (κ q a) := fun q a => autMap_apply χ (κ q) a
  have hκ : ∀ q (a : N), (κ q a : Q) = q * a * q⁻¹ := fun q a => by simp [κ]
  have hinj : Function.Injective Ψ0 := by
    rw [injective_iff_map_eq_one]
    intro q hq
    apply hC
    intro h hh
    have h1 : Θ q = 1 := by
      have : fi22RAut (Ψ0 q) = fi22RAut 1 := by rw [hq]
      simpa [Ψ0] using this
    have h2 := hΘ q ⟨h, hh⟩
    rw [h1] at h2
    have h3 : (χ (κ q ⟨h, hh⟩)) = χ ⟨h, hh⟩ := by simpa using h2.symm
    have h4 := χ.injective h3
    have h5 : q * h * q⁻¹ = h := by
      have := congrArg Subtype.val h4
      rwa [hκ] at this
    calc q * h = q * h * q⁻¹ * q := by group
      _ = h * q := by rw [h5]
  have hbij : Function.Bijective Ψ0 := hinj.bijective_of_nat_card_le hcard.ge
  let Ψ : Q ≃* fi22R := MulEquiv.ofBijective Ψ0 hbij
  have hΨ : ∀ q a, fi22RAut (Ψ q) (χ a) = χ (κ q a) := by
    intro q a
    have : fi22RAut (Ψ q) = Θ q := by
      show fi22RAut (Ψ0 q) = Θ q
      simp [Ψ0]
    rw [this]; exact hΘ q a
  refine ⟨Ψ, ?_, ?_⟩
  · intro q a
    have h := hΨ q a
    rw [fi22RAut_apply] at h
    have h2 := congrArg (fun x : fi22P => (x : Equiv.Perm (Fin 3510))) h
    simp only [fi22ConjHom_apply] at h2
    rw [h2]
    congr 1
  · intro q
    constructor
    · intro hq
      have hmem : (Ψ q : fi22R) ∈ fi22P.subgroupOf fi22R := hq
      have hr : fi22RAut (Ψ q) ∈ (fi22P.subgroupOf fi22R).map fi22RAut.toMonoidHom :=
        Subgroup.mem_map.2 ⟨_, hmem, rfl⟩
      rw [fi22RAut_inn] at hr
      obtain ⟨g, hg⟩ := MonoidHom.mem_range.1 hr
      have hA : ∀ a : N, χ (κ q a) = (g : fi22P) * χ a * (g : fi22P)⁻¹ := by
        intro a
        have := hΨ q a
        rw [← hg] at this
        rw [← this]
        simp [MulAut.conj_apply]
      let h : N := χ.symm g
      have hh : χ h = g := by simp [h]
      have hcomm : ∀ x ∈ N, (q⁻¹ * (h : Q)) * x = x * (q⁻¹ * (h : Q)) := by
        intro x hx
        have e := hA ⟨x, hx⟩
        have e2 : χ (κ q ⟨x, hx⟩) = χ (h * ⟨x, hx⟩ * h⁻¹) := by
          rw [e, map_mul, map_mul, map_inv, hh]
        have e3 := congrArg Subtype.val (χ.injective e2)
        rw [hκ] at e3
        simp only [Subgroup.coe_mul, Subgroup.coe_inv] at e3
        calc q⁻¹ * ↑h * x = q⁻¹ * (↑h * x * (↑h)⁻¹) * ↑h := by group
          _ = q⁻¹ * (q * x * q⁻¹) * ↑h := by rw [← e3]
          _ = x * (q⁻¹ * ↑h) := by group
      have hq' : q = (h : Q) := inv_mul_eq_one.1 (hC _ hcomm)
      rw [hq']; exact h.2
    · intro hq
      have hr : fi22RAut (Ψ q) ∈ (MulAut.conj : fi22P →* MulAut fi22P).range := by
        refine MonoidHom.mem_range.2 ⟨χ ⟨q, hq⟩, ?_⟩
        refine MulEquiv.ext fun x => ?_
        obtain ⟨a, rfl⟩ := χ.surjective x
        have h1 := hΨ q a
        have h2 : κ q a = (⟨q, hq⟩ : N) * a * (⟨q, hq⟩ : N)⁻¹ := Subtype.ext (by rw [hκ]; rfl)
        rw [MulAut.conj_apply, h1, h2, map_mul, map_mul, map_inv]
      rw [← fi22RAut_inn] at hr
      obtain ⟨r, hr, hre⟩ := Subgroup.mem_map.1 hr
      have : r = Ψ q := fi22RAut.injective hre
      rw [this] at hr
      exact Subgroup.mem_subgroupOf.1 hr

end CFSG.LeanEval.Ore.P3A
