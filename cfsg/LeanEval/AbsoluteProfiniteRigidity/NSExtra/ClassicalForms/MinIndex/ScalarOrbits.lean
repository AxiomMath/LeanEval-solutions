module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.OrbitBound

/-!
# Landazuri–Seitz step with a family of "scalar" automorphisms

Let `Z = φ(V)` be an elementary abelian `p`-subgroup of `G` (a faithful permutation group), and let
`E` be a finite set of additive automorphisms of `V` realised by conjugation inside `G`, such that
the difference of two distinct members is surjective (e.g. multiplications by distinct elements of a
field acting on a one-dimensional space). Then `|E| + 1 ≤ |Ω|`.
-/

@[expose] public section

namespace RandomGeneration

theorem le_card_of_scalar_orbits {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    [FaithfulSMul G Ω] (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Finite V]
    [Nontrivial V] (hV : ∀ v : V, p • v = 0) (φ : Multiplicative V →* G)
    (hφ : Function.Injective φ) (E : Set (V →+ V)) (hE : E.Finite)
    (hbij : ∀ f ∈ E, Function.Bijective f)
    (hreal : ∀ f ∈ E, ∃ g : G, ∀ v : V,
      g * φ (Multiplicative.ofAdd v) * g⁻¹ = φ (Multiplicative.ofAdd (f v)))
    (hsurj : ∀ f ∈ E, ∀ f' ∈ E, f ≠ f' → Function.Surjective (f - f')) :
    E.ncard + 1 ≤ Nat.card Ω := by
  classical
  refine le_card_of_character_orbits p φ.range (Subgroup.normalizer (φ.range : Set G))
    ?_ ?_ ?_ le_rfl E.ncard ?_
  · intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h1 : φ (Multiplicative.ofAdd v) = 1 := by
      have : φ (Multiplicative.ofAdd v) ∈ φ.range := ⟨_, rfl⟩
      rw [h] at this
      simpa using this
    exact hv (Multiplicative.ofAdd.injective (hφ (h1.trans (map_one φ).symm)))
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  · rintro _ ⟨a, rfl⟩
    rw [← map_pow]
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective a
    rw [← ofAdd_nsmul, hV x]
    simp
  · intro χ hχ
    let η : Multiplicative V ≃* φ.range := MonoidHom.ofInjective hφ
    have hη : ∀ u, (η u : G) = φ u := fun u => rfl
    -- the normalising elements
    have hnorm : ∀ f ∈ E, ∃ g ∈ Subgroup.normalizer (φ.range : Set G),
        ∀ v : V, g * φ (Multiplicative.ofAdd v) * g⁻¹ = φ (Multiplicative.ofAdd (f v)) := by
      intro f hf
      obtain ⟨g, hg⟩ := hreal f hf
      refine ⟨g, ?_, hg⟩
      rw [Subgroup.mem_normalizer_iff]
      intro z
      constructor
      · rintro ⟨u, rfl⟩
        obtain ⟨v, rfl⟩ := Multiplicative.ofAdd.surjective u
        exact ⟨Multiplicative.ofAdd (f v), by rw [hg]⟩
      · rintro ⟨w, hw⟩
        obtain ⟨w', rfl⟩ := Multiplicative.ofAdd.surjective w
        obtain ⟨v, rfl⟩ := (hbij f hf).2 w'
        refine ⟨Multiplicative.ofAdd v, ?_⟩
        have h3 : g * φ (Multiplicative.ofAdd v) * g⁻¹ = g * z * g⁻¹ := (hg v).trans hw
        exact (MulAut.conj g).injective h3
    -- the characters
    choose! gs hgs hgsact using hnorm
    let ψ : (V →+ V) → (φ.range →* Multiplicative (ZMod p)) := fun f =>
      χ.comp ((η.toMonoidHom).comp ((AddMonoidHom.toMultiplicative f).comp η.symm.toMonoidHom))
    have hψ : ∀ f ∈ E, ∀ (z : φ.range) (h : gs f * (z : G) * (gs f)⁻¹ ∈ φ.range),
        ψ f z = χ ⟨_, h⟩ := by
      intro f hf z h
      obtain ⟨u, rfl⟩ := η.surjective z
      obtain ⟨v, rfl⟩ := Multiplicative.ofAdd.surjective u
      simp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
      congr 1
      apply Subtype.ext
      rw [hη]
      simp only [hη] at h ⊢
      rw [hgsact f hf v]
      rfl
    have hinj : Set.InjOn ψ E := by
      intro f hf f' hf' hff
      by_contra hne
      apply hχ
      refine MonoidHom.ext fun z => ?_
      obtain ⟨u, rfl⟩ := η.surjective z
      obtain ⟨w, rfl⟩ := Multiplicative.ofAdd.surjective u
      obtain ⟨v, rfl⟩ := hsurj f hf f' hf' hne w
      have := congrArg (fun F => F (η (Multiplicative.ofAdd v))) hff
      simp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
        AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd] at this
      have e : η (Multiplicative.ofAdd ((f - f') v)) =
          η (Multiplicative.ofAdd (f v)) * (η (Multiplicative.ofAdd (f' v)))⁻¹ := by
        rw [AddMonoidHom.sub_apply, ofAdd_sub, map_div, div_eq_mul_inv]
      rw [MonoidHom.one_apply, e, map_mul, map_inv, this]
      exact mul_inv_cancel _
    have himg : ψ '' E ⊆ {ψ' : φ.range →* Multiplicative (ZMod p) |
        ∃ g ∈ Subgroup.normalizer (φ.range : Set G), ∀ (z : φ.range)
          (h : g * (z : G) * g⁻¹ ∈ φ.range), ψ' z = χ ⟨_, h⟩} := by
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨gs f, hgs f hf, hψ f hf⟩
    calc E.ncard = (ψ '' E).ncard := hinj.ncard_image.symm
      _ ≤ _ := by
        haveI : Finite φ.range := Finite.of_surjective
          (fun v : V => η (Multiplicative.ofAdd v)) (fun z => by
            obtain ⟨u, rfl⟩ := η.surjective z
            exact ⟨Multiplicative.toAdd u, rfl⟩)
        haveI : Finite (φ.range →* Multiplicative (ZMod p)) :=
          Finite.of_injective (fun f => (f : φ.range → Multiplicative (ZMod p)))
            DFunLike.coe_injective
        exact Set.ncard_le_ncard himg (Set.toFinite _)

end RandomGeneration
