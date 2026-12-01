module

public import StacksFrontier.RingTheory.Etale.FilteredColimit.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Isomorphisms between ind-étale henselian local algebras with matching residue fields

Ring-theoretic input to `exists_strictHenselization_iso_of_sepClosed`: two henselian local
algebras `R, R'` that are ind-étale over `B`, with an isomorphism of residue fields compatible with
the `B`-structures, are isomorphic over `B` compatibly with the residue fields (Stacks 08HT), and
`B`-algebra maps out of an ind-étale algebra into a henselian local ring are determined by their
residue-field reductions (Stacks 08HR).
-/

@[expose] public section

namespace ChowlaDraft
namespace LocalModel

open IsLocalRing

universe u

/-- Two `B`-algebra homomorphisms from an ind-étale `B`-algebra to a henselian local `B`-algebra
with the same reduction to the residue field are equal (Stacks 08HR). -/
theorem ringHom_eq_of_residue_eq {B R T : Type u} [CommRing B] [CommRing R] [CommRing T]
    [Algebra B R] [Algebra B T] [IsLocalRing T] [HenselianLocalRing T]
    (hR : (CommAlgCat.etale.{u} B).ind.{u} (CommAlgCat.of B R))
    (m₁ m₂ : R →+* T) (h₁ : ∀ b, m₁ (algebraMap B R b) = algebraMap B T b)
    (h₂ : ∀ b, m₂ (algebraMap B R b) = algebraMap B T b)
    (h : (residue T).comp m₁ = (residue T).comp m₂) : m₁ = m₂ := by
  letI : Algebra B (ResidueField T) := ((residue T).comp (algebraMap B T)).toAlgebra
  have halg : ∀ b, algebraMap B (ResidueField T) b = residue T (algebraMap B T b) := fun b => rfl
  let p' : T →ₐ[B] ResidueField T :=
    { toRingHom := residue T, commutes' := fun b => (halg b).symm }
  let a₁ : R →ₐ[B] T := { toRingHom := m₁, commutes' := fun b => (h₁ b) }
  let a₂ : R →ₐ[B] T := { toRingHom := m₂, commutes' := fun b => (h₂ b) }
  let p : R →ₐ[B] ResidueField T := p'.comp a₁
  obtain ⟨f, -, hu⟩ := HenselianLocalRing.existsUnique_algHom_comp_of_ind_etale hR p p'
    residue_surjective
  have e1 : a₁ = f := hu a₁ rfl
  have e2 : a₂ = f := hu a₂ (AlgHom.ext fun r => (congrArg (fun k : R →+* ResidueField T => k r) h).symm)
  exact congrArg AlgHom.toRingHom (e1.trans e2.symm)

/-- **Uniqueness of the henselization, with prescribed residue field isomorphism** (Stacks 08HT):
two henselian local `B`-algebras `R, R'`, ind-étale over `B`, with an isomorphism `ψ` of residue
fields compatible with the `B`-structures, are isomorphic over `B` by an isomorphism inducing
`ψ`. -/
theorem exists_ringEquiv_of_residueEquiv {B R R' : Type u} [CommRing B] [CommRing R]
    [CommRing R'] [Algebra B R] [Algebra B R'] [IsLocalRing R] [IsLocalRing R']
    [HenselianLocalRing R] [HenselianLocalRing R']
    (hR : (CommAlgCat.etale.{u} B).ind.{u} (CommAlgCat.of B R))
    (hR' : (CommAlgCat.etale.{u} B).ind.{u} (CommAlgCat.of B R'))
    (ψ : ResidueField R ≃+* ResidueField R')
    (h : ∀ b, ψ (residue R (algebraMap B R b)) = residue R' (algebraMap B R' b)) :
    ∃ e : R ≃+* R', (∀ b, e (algebraMap B R b) = algebraMap B R' b) ∧
      ∀ r, residue R' (e r) = ψ (residue R r) := by
  letI : Algebra B (ResidueField R') := ((residue R').comp (algebraMap B R')).toAlgebra
  have halg : ∀ b, algebraMap B (ResidueField R') b = residue R' (algebraMap B R' b) :=
    fun b => rfl
  let p' : R' →ₐ[B] ResidueField R' :=
    { toRingHom := residue R', commutes' := fun b => (halg b).symm }
  let p : R →ₐ[B] ResidueField R' :=
    { toRingHom := (ψ : ResidueField R →+* ResidueField R').comp (residue R)
      commutes' := fun b => by
        change ψ (residue R (algebraMap B R b)) = _
        rw [h, halg] }
  obtain ⟨e, he⟩ := HenselianLocalRing.existsUnique_algEquiv_of_ind_etale hR hR' p p'
    (by
      intro y
      obtain ⟨x, rfl⟩ := ψ.surjective y
      obtain ⟨r, rfl⟩ := residue_surjective x
      exact ⟨r, rfl⟩) residue_surjective
  have hpe := (he (e : R →ₐ[B] R')).2 rfl
  refine ⟨e.toRingEquiv, fun b => e.commutes b, fun r => ?_⟩
  exact congrArg (fun k : R →ₐ[B] ResidueField R' => k r) hpe


/-- A ring homomorphism from a field is an isomorphism onto its range. -/
noncomputable def rangeEquiv {F K : Type u} [Field F] [Field K] (θ : F →+* K) : F ≃+* θ.range :=
  RingEquiv.ofBijective θ.rangeRestrict ⟨by
    intro a b h; exact θ.injective (congrArg Subtype.val h), θ.rangeRestrict_surjective⟩

/-- Two embeddings `e₁ : F₁ → Ω₁`, `e₂ : F₂ → Ω₂` of fields whose ranges lie in the ranges of
embeddings `j₁, j₂` of a common field `K`, and which correspond to the same subfield of `K`, give
an isomorphism `F₁ ≃+* F₂` matching the preimages in `K`. -/
theorem exists_ringEquiv_of_range {F₁ F₂ K Ω₁ Ω₂ : Type u} [Field F₁] [Field F₂] [Field K]
    [Field Ω₁] [Field Ω₂] (e₁ : F₁ →+* Ω₁) (e₂ : F₂ →+* Ω₂) (j₁ : K →+* Ω₁) (j₂ : K →+* Ω₂)
    (hr₁ : ∀ c, e₁ c ∈ j₁.range) (hr₂ : ∀ c, e₂ c ∈ j₂.range)
    (hP : ∀ k, j₁ k ∈ e₁.range ↔ j₂ k ∈ e₂.range) :
    ∃ ψ : F₁ ≃+* F₂, ∀ c k, j₁ k = e₁ c → j₂ k = e₂ (ψ c) := by
  have hex : ∀ (F Ω : Type u) [Field F] [Field Ω] (e : F →+* Ω) (j : K →+* Ω),
      (∀ c, e c ∈ j.range) → ∃ θ : F →+* K, ∀ c, j (θ c) = e c := by
    intro F Ω _ _ e j hr
    choose g hg using hr
    refine ⟨{ toFun := g, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hg⟩
    · exact j.injective (by rw [hg, map_one, map_one])
    · intro a b; exact j.injective (by rw [map_mul, hg, hg, hg, map_mul])
    · exact j.injective (by rw [hg, map_zero, map_zero])
    · intro a b; exact j.injective (by rw [map_add, hg, hg, hg, map_add])
  obtain ⟨θ₁, h₁⟩ := hex F₁ Ω₁ e₁ j₁ hr₁
  obtain ⟨θ₂, h₂⟩ := hex F₂ Ω₂ e₂ j₂ hr₂
  have hrange : θ₁.range = θ₂.range := by
    have key : ∀ k, k ∈ θ₁.range ↔ k ∈ θ₂.range := by
      intro k
      constructor
      · rintro ⟨c, rfl⟩
        have : j₁ (θ₁ c) ∈ e₁.range := ⟨c, (h₁ c).symm⟩
        obtain ⟨c', hc'⟩ := (hP _).1 this
        exact ⟨c', j₂.injective (by rw [h₂, hc'])⟩
      · rintro ⟨c, rfl⟩
        have : j₂ (θ₂ c) ∈ e₂.range := ⟨c, (h₂ c).symm⟩
        obtain ⟨c', hc'⟩ := (hP _).2 this
        exact ⟨c', j₁.injective (by rw [h₁, hc'])⟩
    exact Subring.ext key
  let ψ : F₁ ≃+* F₂ := (rangeEquiv θ₁).trans
    ((RingEquiv.subringCongr hrange).trans (rangeEquiv θ₂).symm)
  have hψ : ∀ c, θ₂ (ψ c) = θ₁ c := by
    intro c
    have := (rangeEquiv θ₂).apply_symm_apply
      (RingEquiv.subringCongr hrange (rangeEquiv θ₁ c))
    exact congrArg Subtype.val this
  refine ⟨ψ, fun c k hk => ?_⟩
  have hk' : k = θ₁ c := j₁.injective (by rw [h₁, hk])
  rw [hk', ← hψ, h₂]

/-- **Strict henselizations with matching geometric residue data.** Let `R₁, R₂` be henselian local
ind-étale `B`-algebras, with residue-field embeddings `e_i : κ(R_i) → Ω_i`, and `j_i : K → Ω_i`
embeddings of a common field with `B → K`, compatible with the `B`-structures, such that `e_i`
and `j_i` have "the same" image in `K`.  Then `R₁ ≅ R₂` over `B`, compatibly with the embeddings
into `K`. -/
theorem exists_ringEquiv_of_embeddings {B R₁ R₂ K Ω₁ Ω₂ : Type u} [CommRing B] [CommRing R₁]
    [CommRing R₂] [Algebra B R₁] [Algebra B R₂] [IsLocalRing R₁] [IsLocalRing R₂]
    [HenselianLocalRing R₁] [HenselianLocalRing R₂]
    (hR₁ : (CommAlgCat.etale.{u} B).ind.{u} (CommAlgCat.of B R₁))
    (hR₂ : (CommAlgCat.etale.{u} B).ind.{u} (CommAlgCat.of B R₂))
    [Field K] [Field Ω₁] [Field Ω₂]
    (e₁ : ResidueField R₁ →+* Ω₁) (e₂ : ResidueField R₂ →+* Ω₂) (j₁ : K →+* Ω₁)
    (j₂ : K →+* Ω₂) (ρ : B →+* K)
    (hr₁ : ∀ c, e₁ c ∈ j₁.range) (hr₂ : ∀ c, e₂ c ∈ j₂.range)
    (hP : ∀ k, j₁ k ∈ e₁.range ↔ j₂ k ∈ e₂.range)
    (hρ₁ : ∀ b, e₁ (residue R₁ (algebraMap B R₁ b)) = j₁ (ρ b))
    (hρ₂ : ∀ b, e₂ (residue R₂ (algebraMap B R₂ b)) = j₂ (ρ b)) :
    ∃ e : R₁ ≃+* R₂, (∀ b, e (algebraMap B R₁ b) = algebraMap B R₂ b) ∧
      ∀ r k, j₁ k = e₁ (residue R₁ r) → j₂ k = e₂ (residue R₂ (e r)) := by
  obtain ⟨ψ, hψ⟩ := exists_ringEquiv_of_range e₁ e₂ j₁ j₂ hr₁ hr₂ hP
  obtain ⟨e, he, hres⟩ := exists_ringEquiv_of_residueEquiv hR₁ hR₂ ψ (fun b => by
    apply e₂.injective
    rw [← hψ _ (ρ b) (by rw [hρ₁]), hρ₂])
  refine ⟨e, he, fun r k hk => ?_⟩
  rw [hres, hψ _ k hk]

end LocalModel
end ChowlaDraft
