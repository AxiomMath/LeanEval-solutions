module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2b.CentreAdj
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2b.NoFixed

/-!
# O2b, quadratic kind: assembly of `ctr2b_three_quad`

BLUEPRINT-MSForms.md §3, node O2b, quadratic version (`ctr2b_orbits_quad`
`ctr2b_three_quad`).  Three centres `C₁ C₂ C₃ ∈ ctr2b (isomQ Q)` of the same `K`-dimension and
self-adjointness are `K`-isomorphic to one finite field `E` (finite fields of equal degree are
isomorphic); their adjoint involutions correspond to a common `τ` (`τ = 1` or the unique
involution of the cyclic group `Gal(E/K)`), so the three embeddings `E → End_K V` are `τ`-adjoint
for `B = polarBilin Q`, and `Twisted.qconj_three` applies to give a `Q`-isometry conjugating two
of them.

## Main results
* `exists_algEquiv_of_finrank_eq`: finite fields of the same `K`-dimension are `K`-isomorphic.
* `eq_of_involutions`, `tau_eq_of_iff`: uniqueness of the nontrivial involution in a cyclic group /
  of a finite field.
* `centre_pkg`: attached data `τ`, adjointness of `rhoOf ψ`, self-adjointness criterion and the
  char-2 compatibility.
* `gconj_of_qconj`: a `Q`-isometry intertwining the `E`-structures conjugates the centres.
* `ctr2b_three_quad_main`: three centres of equal type contain a conjugate pair.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

/-- Two finite fields of the same `K`-dimension are `K`-isomorphic. -/
theorem exists_algEquiv_of_finrank_eq {E E' : Type*} [Field E] [Field E'] [Algebra K E]
    [Algebra K E'] [Finite E] [Finite E'] (h : Module.finrank K E = Module.finrank K E') :
    Nonempty (E ≃ₐ[K] E') := by
  haveI : FiniteDimensional K E := inferInstance
  haveI : FiniteDimensional K E' := inferInstance
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := K) (K := E) (L := E')
    (by rw [h])
  have hinj : Function.Injective f := f.toRingHom.injective
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) h).1 hinj
  exact ⟨AlgEquiv.ofBijective f ⟨hinj, hsurj⟩⟩

/-- Two involutions `≠ 1` of a finite cyclic group coincide. -/
theorem eq_of_involutions {G : Type*} [Group G] [Finite G] [IsCyclic G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) (ha1 : a ≠ 1) (hb1 : b ≠ 1) : a = b := by
  classical
  haveI := Fintype.ofFinite G
  by_contra hab
  have h := IsCyclic.card_pow_eq_one_le (α := G) (n := 2) (by norm_num)
  have hsub : ({1, a, b} : Finset G) ⊆ Finset.univ.filter (fun x => x ^ 2 = 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl <;> simp [pow_two, ha, hb]
  have h1 := Finset.card_le_card hsub
  have h3 : ({1, a, b} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
    simp [ha1.symm, hb1.symm]
  omega

/-- Involutive `K`-automorphisms of a finite field, both `≠ 1` or both `= 1`, coincide. -/
theorem tau_eq_of_iff {E : Type*} [Field E] [Algebra K E] [Finite E] {τ τ' : E ≃ₐ[K] E}
    (h : ∀ x, τ (τ x) = x) (h' : ∀ x, τ' (τ' x) = x)
    (hiff : (∀ x, τ x = x) ↔ (∀ x, τ' x = x)) : τ = τ' := by
  by_cases hid : ∀ x, τ x = x
  · exact AlgEquiv.ext fun x => (hid x).trans ((hiff.1 hid x).symm)
  · have hid' : ¬ ∀ x, τ' x = x := fun h => hid (hiff.2 h)
    refine eq_of_involutions (G := E ≃ₐ[K] E) (AlgEquiv.ext fun x => h x) (AlgEquiv.ext fun x => h' x)
      (fun h1 => hid fun x => by rw [h1]; rfl) (fun h1 => hid' fun x => by rw [h1]; rfl)

section Main

variable {Q : QuadraticForm K (ι → K)}

/-- Every element of `C` is self-adjoint for the polar form of `Q`. -/
def QSelfAdj (Q : QuadraticForm K (ι → K)) (C : Subalgebra K (Matrix ι ι K)) : Prop :=
  ∀ X ∈ C, ∀ u v, QuadraticMap.polarBilin Q (X *ᵥ u) v = QuadraticMap.polarBilin Q u (X *ᵥ v)

/-- The `E`-structure on `K^ι` given by an isomorphism `ψ : E ≃ C`. -/
noncomputable def rhoOf {E : Type*} [Field E] [Algebra K E] {C : Subalgebra K (Matrix ι ι K)}
    (ψ : E ≃ₐ[K] C) : E →ₐ[K] Module.End K (ι → K) :=
  (Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K)).toAlgHom.comp
    ((C.val).comp ψ.toAlgHom)

/-- `rhoOf ψ x` acts on `K^ι` as the matrix `ψ x`. -/
theorem rhoOf_apply {E : Type*} [Field E] [Algebra K E] {C : Subalgebra K (Matrix ι ι K)}
    (ψ : E ≃ₐ[K] C) (x : E) (v : ι → K) : rhoOf ψ x v = ((ψ x : C) : Matrix ι ι K) *ᵥ v := by
  simp [rhoOf]

/-- The linear automorphism given by an invertible matrix. -/
noncomputable def glEquiv (g : GL ι K) : (ι → K) ≃ₗ[K] (ι → K) :=
  Matrix.toLinearEquiv' (g : Matrix ι ι K) (Units.invertible g)

/-- `glEquiv g` acts on vectors as multiplication by the matrix `g`. -/
theorem glEquiv_apply (g : GL ι K) (v : ι → K) : glEquiv g v = (g : Matrix ι ι K) *ᵥ v := rfl

/-- A centre `commCenter H` is self-adjoint for the polar form of `Q` iff the adjoint involution `τ`
of its model field is trivial. -/
theorem qselfAdj_iff (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) {H : Subgroup (GL ι K)}
    {E : Type*} [Field E] [Algebra K E] (ψ : E ≃ₐ[K] commCenter H) (τ : E ≃ₐ[K] E)
    (hspec : ∀ x u v, QuadraticMap.polarBilin Q (((ψ x : commCenter H) : Matrix ι ι K) *ᵥ u) v =
      QuadraticMap.polarBilin Q u (((ψ (τ x) : commCenter H) : Matrix ι ι K) *ᵥ v)) :
    QSelfAdj Q (commCenter H) ↔ ∀ x, τ x = x := by
  constructor
  · intro hsa x
    have h1 : ∀ u v, QuadraticMap.polarBilin Q u (((ψ (τ x) : commCenter H) : Matrix ι ι K) *ᵥ v) =
        QuadraticMap.polarBilin Q u (((ψ x : commCenter H) : Matrix ι ι K) *ᵥ v) :=
      fun u v => (hspec x u v).symm.trans (hsa _ (ψ x).2 u v)
    have h2 : ((ψ (τ x) : commCenter H) : Matrix ι ι K) = ((ψ x : commCenter H) : Matrix ι ι K) := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      have : ((ψ (τ x) : commCenter H) : Matrix ι ι K) *ᵥ v - ((ψ x : commCenter H) : Matrix ι ι K) *ᵥ v
          = 0 := hnd.1 _ fun u => by
        have e := fun A : Matrix ι ι K => polar_symm' (Q := Q) (A *ᵥ v) u
        rw [map_sub, LinearMap.sub_apply, e ((ψ (τ x) : commCenter H) : Matrix ι ι K),
          e ((ψ x : commCenter H) : Matrix ι ι K), h1 u v, sub_self]
      simpa [sub_eq_zero] using this
    exact ψ.injective (Subtype.ext h2)
  · intro hτ X hX u v
    obtain ⟨x, hx⟩ : ∃ x, ((ψ x : commCenter H) : Matrix ι ι K) = X :=
      ⟨ψ.symm ⟨X, hX⟩, by simp⟩
    have := hspec x u v
    rw [hτ x, hx] at this
    exact this

/-- `QConj` is symmetric: a `Q`-isometry `g` intertwining `ρ'` with `ρ` has inverse intertwining `ρ`
with `ρ'`. -/
theorem Twisted.QConj.symm' {E : Type*} [Field E] [Algebra K E]
    {ρ ρ' : E →ₐ[K] Module.End K (ι → K)} (h : Twisted.QConj Q ρ' ρ) : Twisted.QConj Q ρ ρ' := by
  obtain ⟨g, hg, hgρ⟩ := h
  refine ⟨g.symm, fun u => ?_, fun x v => ?_⟩
  · have := hg (g.symm u)
    simpa using this.symm
  · apply g.injective
    simp [hgρ]

/-- The data attached to a centre `ψ : E ≃ C`: its adjoint involution `τ` on `E`, the resulting
`τ`-adjointness of `rhoOf ψ`, and the quadratic compatibility in characteristic 2. -/
theorem centre_pkg (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) {C : Subalgebra K (Matrix ι ι K)}
    (hC : C ∈ ctr2b (isomQ Q)) {E : Type*} [Field E] [Algebra K E] [Finite E] (ψ : E ≃ₐ[K] C) :
    ∃ τ : E ≃ₐ[K] E, (∀ x, τ (τ x) = x) ∧
      Twisted.TwAdj (QuadraticMap.polarBilin Q) τ (rhoOf ψ) ∧
      (QSelfAdj Q C ↔ ∀ x, τ x = x) ∧
      ((2 : K) = 0 → (∃ x, τ x ≠ x) → ∀ c : E, c + τ c = 1 → ∀ u,
        Q u = QuadraticMap.polarBilin Q (rhoOf ψ c u) u) := by
  have hC0 := hC
  obtain ⟨H, hH, hss, hid, hsc, rfl⟩ := hC
  obtain ⟨τ, hτ, hspec⟩ := exists_tau hnd hH ψ
  have hA : Twisted.TwAdj (QuadraticMap.polarBilin Q) τ (rhoOf ψ) := by
    intro x v w
    rw [rhoOf_apply, rhoOf_apply]
    exact hspec x v w
  refine ⟨τ, hτ, hA, qselfAdj_iff hnd ψ τ hspec, ?_⟩
  intro h2 hne c hc u
  refine Twisted.Q_eq_of_noFixed h2 hτ hA hc
    {g | ∃ h ∈ H, g = glEquiv h} ?_ ?_ ?_ u
  · rintro g ⟨h, hh, rfl⟩ u
    rw [glEquiv_apply]
    exact hH hh u
  · rintro g ⟨h, hh, rfl⟩ x u
    rw [glEquiv_apply, rhoOf_apply, rhoOf_apply, glEquiv_apply, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← (ψ x).2.1 h hh]
  · intro φ hφ
    exact no_fixed_functional hss (fun X hX h0 => ctr2b_inv hC0 hX h0) hsc φ
      (fun h hh u => by simpa [glEquiv_apply] using hφ (glEquiv h) ⟨h, hh, rfl⟩ u)

/-- A `Q`-isometry intertwining the `E`-structures conjugates the centres. -/
theorem gconj_of_qconj {C C' : Subalgebra K (Matrix ι ι K)} {E : Type*} [Field E] [Algebra K E]
    (ψ : E ≃ₐ[K] C) (ψ' : E ≃ₐ[K] C') (h : Twisted.QConj Q (rhoOf ψ') (rhoOf ψ)) :
    GConj (isomQ Q) C' C := by
  obtain ⟨g, hg, hgρ⟩ := h
  let M : Matrix ι ι K := LinearMap.toMatrix' (g : (ι → K) →ₗ[K] (ι → K))
  let M' : Matrix ι ι K := LinearMap.toMatrix' (g.symm : (ι → K) →ₗ[K] (ι → K))
  have hM : ∀ v, M *ᵥ v = g v := fun v => by simp [M, LinearMap.toMatrix'_mulVec]
  have hM' : ∀ v, M' *ᵥ v = g.symm v := fun v => by simp [M', LinearMap.toMatrix'_mulVec]
  have h1 : M * M' = 1 := by
    apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
    simp [← Matrix.mulVec_mulVec, hM, hM']
  have h2 : M' * M = 1 := by
    apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
    simp [← Matrix.mulVec_mulVec, hM, hM']
  let G : GL ι K := ⟨M, M', h1, h2⟩
  have hGv : ∀ v, (G : Matrix ι ι K) *ᵥ v = g v := hM
  have hGiv : ∀ v, ((G⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ v = g.symm v := hM'
  refine ⟨G, fun v => ?_, ?_⟩
  · show Q ((G : Matrix ι ι K) *ᵥ v) = Q v
    rw [hGv]; exact hg v
  · have key : ∀ x : E, (G : Matrix ι ι K) * ((ψ' x : C') : Matrix ι ι K) *
        ((G⁻¹ : GL ι K) : Matrix ι ι K) = ((ψ x : C) : Matrix ι ι K) := by
      intro x
      apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
      simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hGv, hGiv]
      have := hgρ x (g.symm v)
      rw [rhoOf_apply, rhoOf_apply] at this
      simpa using this
    ext X
    constructor
    · intro hX
      refine ⟨((ψ' (ψ.symm ⟨X, hX⟩) : C') : Matrix ι ι K), (ψ' _).2, ?_⟩
      beta_reduce
      rw [key]; simp
    · rintro ⟨Y, hY, rfl⟩
      obtain ⟨x, hx⟩ : ∃ x, ((ψ' x : C') : Matrix ι ι K) = Y := ⟨ψ'.symm ⟨Y, hY⟩, by simp⟩
      show (G : Matrix ι ι K) * Y * ((G⁻¹ : GL ι K) : Matrix ι ι K) ∈ C
      rw [← hx, key]
      exact (ψ x).2

/-- **Three centres, quadratic kind.**  (The statement of `ctr2b_three_quad`.) -/
theorem ctr2b_three_quad_main (Q : QuadraticForm K (ι → K))
    (hnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {C₁ C₂ C₃ : Subalgebra K (Matrix ι ι K)} (h₁ : C₁ ∈ ctr2b (isomQ Q))
    (h₂ : C₂ ∈ ctr2b (isomQ Q)) (h₃ : C₃ ∈ ctr2b (isomQ Q))
    (hd₁ : Module.finrank K C₁ = Module.finrank K C₂)
    (hd₂ : Module.finrank K C₂ = Module.finrank K C₃)
    (hs₁ : QSelfAdj Q C₁ ↔ QSelfAdj Q C₂) (hs₂ : QSelfAdj Q C₂ ↔ QSelfAdj Q C₃) :
    GConj (isomQ Q) C₁ C₂ ∨ GConj (isomQ Q) C₁ C₃ ∨ GConj (isomQ Q) C₂ C₃ := by
  obtain ⟨E₁, f₁, a₁, fin₁, ⟨e₁⟩⟩ := ctr2b_field_model h₁
  obtain ⟨E₂, f₂, a₂, fin₂, ⟨e₂⟩⟩ := ctr2b_field_model h₂
  obtain ⟨E₃, f₃, a₃, fin₃, ⟨e₃⟩⟩ := ctr2b_field_model h₃
  have r₁ : Module.finrank K E₁ = Module.finrank K C₁ := e₁.toLinearEquiv.finrank_eq
  have r₂ : Module.finrank K E₂ = Module.finrank K C₂ := e₂.toLinearEquiv.finrank_eq
  have r₃ : Module.finrank K E₃ = Module.finrank K C₃ := e₃.toLinearEquiv.finrank_eq
  obtain ⟨u₂⟩ := exists_algEquiv_of_finrank_eq (K := K) (E := E₁) (E' := E₂)
    (by rw [r₁, r₂, hd₁])
  obtain ⟨u₃⟩ := exists_algEquiv_of_finrank_eq (K := K) (E := E₁) (E' := E₃)
    (by rw [r₁, r₃, hd₁, hd₂])
  let ψ₂ : E₁ ≃ₐ[K] C₂ := u₂.trans e₂
  let ψ₃ : E₁ ≃ₐ[K] C₃ := u₃.trans e₃
  obtain ⟨τ₁, hτ₁, hA₁, hi₁, hc₁⟩ := centre_pkg hnd h₁ e₁
  obtain ⟨τ₂, hτ₂, hA₂, hi₂, hc₂⟩ := centre_pkg hnd h₂ ψ₂
  obtain ⟨τ₃, hτ₃, hA₃, hi₃, hc₃⟩ := centre_pkg hnd h₃ ψ₃
  have e12 : τ₂ = τ₁ := tau_eq_of_iff hτ₂ hτ₁ (hi₂.symm.trans (hs₁.symm.trans hi₁))
  have e13 : τ₃ = τ₁ :=
    tau_eq_of_iff hτ₃ hτ₁ (hi₃.symm.trans (hs₂.symm.trans (hs₁.symm.trans hi₁)))
  subst e12 e13
  rcases Twisted.qconj_three hnd hτ₂ hA₁ hA₂ hA₃ hc₁ hc₂ hc₃ with h | h | h
  · exact Or.inl (gconj_of_qconj ψ₂ e₁ (Twisted.QConj.symm' h))
  · exact Or.inr (Or.inl (gconj_of_qconj ψ₃ e₁ (Twisted.QConj.symm' h)))
  · exact Or.inr (Or.inr (gconj_of_qconj ψ₃ ψ₂ (Twisted.QConj.symm' h)))

end Main

end NikolovSegal.MS.Forms
