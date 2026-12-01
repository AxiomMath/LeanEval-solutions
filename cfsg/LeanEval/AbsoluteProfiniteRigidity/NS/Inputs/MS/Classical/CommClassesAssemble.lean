module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.CommClassesStruct

/-!
# Assembling the conjugating isomorphism from matched decompositions
-/

@[expose] public section

namespace NikolovSegal.MS.PSL.CommClasses

open Module

section Conj

variable {R : Type*} [Ring R] {K : Type*} [Field K]
  {M N : Type*} [AddCommGroup M] [Module K M] [Module R M]
  [AddCommGroup N] [Module K N] [Module R N]

theorem isLin_conj_iff_of_commute (e : M ≃ₗ[K] N) (he : ∀ (r : R) m, e (r • m) = r • e m)
    (f : M →ₗ[K] M) : IsLin R f ↔ IsLin R (e.conj f) := by
  have hs : ∀ (r : R) n, e.symm (r • n) = r • e.symm n := by
    intro r n
    apply e.injective
    rw [he]; simp
  constructor
  · intro hf r n
    simp only [LinearEquiv.conj_apply_apply, hs, hf r, he]
  · intro hf r m
    have := hf r (e m)
    simp only [LinearEquiv.conj_apply_apply, hs, he, LinearEquiv.symm_apply_apply] at this
    apply e.injective
    rw [he]; exact this

end Conj


section Assemble

variable {K : Type} [Field K] [Finite K]
  {R R' : Type} [Ring R] [Ring R'] [Algebra K R] [Algebra K R']
  {V V' : Type} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower K R V]
  [AddCommGroup V'] [Module K V'] [Module R' V'] [IsScalarTower K R' V']
  [Module.Finite K V] [Module.Finite K V']

/-- **Assembly.**  Two decompositions with matched simple summands (same `K`-dimension, same
commutant dimension, same multiplicity) yield a `K`-isomorphism `V ≃ V'` carrying `R`-linear
endomorphisms to `R'`-linear ones, and conversely. -/
theorem exists_equiv_of_decomp (D : Decomp R V) (D' : Decomp R' V') (ε : D.C ≃ D'.C)
    (hd : ∀ c, finrank K (D.T c) = finrank K (D'.T (ε c)))
    (he : ∀ c, finrank K (linHom K R (D.T c) (D.T c)) =
      finrank K (linHom K R' (D'.T (ε c)) (D'.T (ε c))))
    (hμ : ∀ c, D'.μ (ε c) = D.μ c) :
    ∃ Φ : V ≃ₗ[K] V', ∀ f : V →ₗ[K] V, IsLin R f ↔ IsLin R' (Φ.conj f) := by
  classical
  haveI : IsNoetherian K V := inferInstance
  haveI : ∀ c, Module.Finite K (D.T c) := fun c =>
    Module.Finite.of_injective ((D.T c).subtype.restrictScalars K) (D.T c).injective_subtype
  haveI : ∀ c, Module.Finite K (D'.T c) := fun c =>
    Module.Finite.of_injective ((D'.T c).subtype.restrictScalars K) (D'.T c).injective_subtype
  haveI := D.simple
  haveI := D'.simple
  have hψ : ∀ c, ∃ ψ : D.T c ≃ₗ[K] D'.T (ε c), ∀ h : D.T c →ₗ[K] D.T c,
      IsLin R h ↔ IsLin R' (ψ.toLinearMap ∘ₗ h ∘ₗ ψ.symm.toLinearMap) :=
    fun c => exists_conj_simple (hd c) (he c)
  choose ψ hψ using hψ
  haveI := D.fin
  haveI := D'.fin
  let κ : (Σ c, Fin (D.μ c)) ≃ (Σ c', Fin (D'.μ c')) :=
    Equiv.sigmaCongr ε (fun c => finCongr (hμ c).symm)
  have hblock : ∀ x y : (Σ c, Fin (D.μ c)), ∀ h : D.T y.1 →ₗ[K] D.T x.1, IsLin R h ↔
      IsLin R' ((ψ x.1).toLinearMap ∘ₗ h ∘ₗ (ψ y.1).symm.toLinearMap) := by
    rintro ⟨c, a⟩ ⟨c', b⟩ h
    by_cases hcc : c = c'
    · subst hcc
      exact hψ c h
    · refine isLin_conj_not_iso (R := R) (R' := R') ?_ ?_ (ψ c) (ψ c') h
      · rintro ⟨φ⟩
        exact hcc (D.noniso _ _ ⟨φ⟩).symm
      · rintro ⟨φ⟩
        exact hcc (ε.injective (D'.noniso _ _ ⟨φ⟩)).symm
  let θK : V ≃ₗ[K] (Π x : (Σ c, Fin (D.μ c)), D.T x.1) := D.θ.restrictScalars K
  let Ψ : (Π x : (Σ c, Fin (D.μ c)), D.T x.1) ≃ₗ[K] (Π x : (Σ c, Fin (D.μ c)), D'.T (ε x.1)) :=
    LinearEquiv.piCongrRight (fun x : (Σ c, Fin (D.μ c)) => ψ x.1)
  let P : (Π x : (Σ c, Fin (D.μ c)), D'.T (ε x.1)) ≃ₗ[K] (Π y : (Σ c', Fin (D'.μ c')), D'.T y.1) :=
    LinearEquiv.piCongrLeft K (fun y : (Σ c', Fin (D'.μ c')) => D'.T y.1) κ
  let θ'K : V' ≃ₗ[K] (Π y : (Σ c', Fin (D'.μ c')), D'.T y.1) := D'.θ.restrictScalars K
  refine ⟨θK.trans (Ψ.trans (P.trans θ'K.symm)), fun f => ?_⟩
  have h1 : IsLin R f ↔ IsLin R (θK.conj f) :=
    isLin_conj_iff_of_commute θK (fun r m => D.θ.map_smul r m) f
  have h2 : IsLin R (θK.conj f) ↔ IsLin R' (Ψ.conj (θK.conj f)) :=
    isLin_conj_pi_iff (fun x : (Σ c, Fin (D.μ c)) => ψ x.1) hblock _
  have h3 : IsLin R' (Ψ.conj (θK.conj f)) ↔ IsLin R' (P.conj (Ψ.conj (θK.conj f))) :=
    isLin_conj_iff_of_commute P (fun r m => (LinearEquiv.piCongrLeft R'
      (fun y : (Σ c', Fin (D'.μ c')) => D'.T y.1) κ).map_smul r m) _
  have h4 : IsLin R' (P.conj (Ψ.conj (θK.conj f))) ↔
      IsLin R' (θ'K.symm.conj (P.conj (Ψ.conj (θK.conj f)))) :=
    isLin_conj_iff_of_commute θ'K.symm (fun r m => D'.θ.symm.map_smul r m) _
  have h5 : (θK.trans (Ψ.trans (P.trans θ'K.symm))).conj f =
      θ'K.symm.conj (P.conj (Ψ.conj (θK.conj f))) := by
    ext v
    simp [LinearEquiv.conj_apply_apply]
  rw [h5, h1, h2, h3, h4]

end Assemble


section Hom

variable {K : Type} [Field K] {R : Type} [Ring R]
  {M N N' : Type} [AddCommGroup M] [Module K M] [Module R M]
  [AddCommGroup N] [Module K N] [Module R N] [SMulCommClass R K N]
  [AddCommGroup N'] [Module K N'] [Module R N'] [SMulCommClass R K N']

/-- Post-composition with an `R`-compatible `K`-isomorphism. -/
def linHomCongr (e : N ≃ₗ[K] N') (he : ∀ (r : R) n, e (r • n) = r • e n) :
    linHom K R M N ≃ₗ[K] linHom K R M N' where
  toFun f := ⟨e.toLinearMap ∘ₗ f.1, fun r m => by
    have := f.2 r m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [show f.1 (r • m) = r • f.1 m from this, he]⟩
  invFun f := ⟨e.symm.toLinearMap ∘ₗ f.1, fun r m => by
    have := f.2 r m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [show f.1 (r • m) = r • f.1 m from this]
    apply e.injective
    rw [he]; simp⟩
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp
  left_inv f := by ext; simp
  right_inv f := by ext; simp

/-- Maps into a product are tuples of maps. -/
def linHomPi {ι : Type} (Nn : ι → Type) [∀ i, AddCommGroup (Nn i)] [∀ i, Module K (Nn i)]
    [∀ i, Module R (Nn i)] [∀ i, SMulCommClass R K (Nn i)] :
    linHom K R M (Π i, Nn i) ≃ₗ[K] Π i, linHom K R M (Nn i) where
  toFun f := fun i => ⟨(LinearMap.proj i) ∘ₗ f.1, fun r m => by
    have := f.2 r m
    simp only [LinearMap.comp_apply, LinearMap.proj_apply]
    rw [show f.1 (r • m) = r • f.1 m from this]; rfl⟩
  invFun g := ⟨LinearMap.pi (fun i => (g i).1), fun r m => by
    funext i
    have := (g i).2 r m
    exact this⟩
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp
  left_inv f := by ext; simp
  right_inv f := by ext; simp

end Hom

section Mult

variable {K : Type} [Field K]
  {R : Type} [Ring R] [Algebra K R]
  {V : Type} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower K R V]
  [Module.Finite K V]

/-- Multiplicity formula: `dim Hom_R(T_c, V) = μ_c · dim End_R(T_c)`. -/
theorem Decomp.finrank_linHom (D : Decomp R V) (c : D.C) :
    finrank K (linHom K R (D.T c) V) =
      D.μ c * finrank K (linHom K R (D.T c) (D.T c)) := by
  classical
  haveI := D.fin
  haveI := D.simple
  let e1 : linHom K R (D.T c) V ≃ₗ[K] linHom K R (D.T c) (Π x : (Σ c, Fin (D.μ c)), D.T x.1) :=
    linHomCongr (D.θ.restrictScalars K) (fun r m => D.θ.map_smul r m)
  let e2 := linHomPi (K := K) (R := R) (M := D.T c) (fun x : (Σ c, Fin (D.μ c)) => D.T x.1)
  haveI : ∀ c, Module.Finite K (D.T c) := fun c =>
    Module.Finite.of_injective ((D.T c).subtype.restrictScalars K) (D.T c).injective_subtype
  have hz : ∀ c', c' ≠ c → finrank K (linHom K R (D.T c) (D.T c')) = 0 := by
    intro c' hc'
    haveI : Subsingleton (linHom K R (D.T c) (D.T c')) := ⟨fun f g => by
      apply Subtype.ext
      have hne : ¬ Nonempty (D.T c ≃ₗ[R] D.T c') := fun h => hc' (D.noniso _ _ h).symm
      rw [(isLin_iff_eq_zero_of_not_iso hne f.1).1 f.2, (isLin_iff_eq_zero_of_not_iso hne g.1).1 g.2]⟩
    exact Module.finrank_zero_of_subsingleton
  rw [(e1.trans e2).finrank_eq, Module.finrank_pi_fintype, Fintype.sum_sigma,
    Finset.sum_eq_single c]
  · show ∑ _y : Fin (D.μ c), finrank K (linHom K R (D.T c) (D.T c)) = _
    simp
  · intro c' _ hc'
    exact Finset.sum_eq_zero fun b _ => hz c' hc'
  · intro h; exact absurd (Finset.mem_univ c) h

end Mult

end NikolovSegal.MS.PSL.CommClasses
