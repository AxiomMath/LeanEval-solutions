module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.CommClassesDict

/-!
# Equal simple-module data gives conjugate commutants
-/

@[expose] public section

namespace NikolovSegal.MS.PSL.CommClasses

open Matrix Module General

variable {n : ℕ} {K : Type} [Field K] {S : Set (Matrix (Fin n) (Fin n) K)}

/-- Number of isomorphism classes with a given triple, in terms of a decomposition. -/
theorem simpleData_eq_card (D : Decomp (GenRing S) (Fin n → K)) (t : ℕ × ℕ × ℕ) :
    simpleData S t = Nat.card {c : D.C // tau S (D.T c) = t} := by
  classical
  haveI := D.simple
  have hsimple : ∀ c, IsSimpleStable S ((D.T c).restrictScalars K) := fun c =>
    (isSimpleStable_iff _).2 (D.simple c)
  let F : {c : D.C // tau S (D.T c) = t} →
      {C : Set (Submodule K (Fin n → K)) // ∃ T, IsSimpleStable S T ∧ tripleOf S T = t ∧
        C = {T' | IsSimpleStable S T' ∧ SIso S T T'}} :=
    fun c => ⟨{T' | IsSimpleStable S T' ∧ SIso S ((D.T c.1).restrictScalars K) T'},
      (D.T c.1).restrictScalars K, hsimple c.1, by rw [tripleOf_restrict]; exact c.2, rfl⟩
  have hrefl : ∀ c, SIso S ((D.T c).restrictScalars K) ((D.T c).restrictScalars K) :=
    fun c => (siso_iff _ _).2 ⟨LinearEquiv.refl _ _⟩
  refine (Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)).symm
  · intro c c' h
    have h' := congrArg Subtype.val h
    have hmem : (D.T c.1).restrictScalars K ∈ (F c).1 := ⟨hsimple c.1, hrefl c.1⟩
    rw [h'] at hmem
    obtain ⟨-, hiso⟩ := hmem
    obtain ⟨e⟩ := (siso_iff _ _).1 hiso
    exact Subtype.ext (D.noniso _ _ ⟨e⟩).symm
  · rintro ⟨C, T, hT, htrip, rfl⟩
    obtain ⟨U, rfl⟩ : ∃ U, U.restrictScalars K = T := ⟨toSub hT.1, toSub_restrict hT.1⟩
    haveI : IsSimpleModule (GenRing S) U := (isSimpleStable_iff U).1 hT
    obtain ⟨c, ⟨e⟩⟩ := D.cover U inferInstance
    refine ⟨⟨c, ?_⟩, ?_⟩
    · rw [← tau_congr e, ← tripleOf_restrict]; exact htrip
    · apply Subtype.ext
      ext T'
      simp only [Set.mem_setOf_eq]
      refine and_congr_right fun hT' => ?_
      obtain ⟨U', rfl⟩ : ∃ U', U'.restrictScalars K = T' := ⟨toSub hT'.1, toSub_restrict hT'.1⟩
      rw [siso_iff, siso_iff]
      exact ⟨fun ⟨f⟩ => ⟨e.trans f⟩, fun ⟨f⟩ => ⟨e.symm.trans f⟩⟩


section LinHom

variable {R : Type} [Ring R] [Algebra K R] {M N : Type} [AddCommGroup M] [Module K M]
  [Module R M] [IsScalarTower K R M] [AddCommGroup N] [Module K N] [Module R N]
  [IsScalarTower K R N]

/-- `linHom` is the space of `R`-linear maps. -/
def linHomEquiv : linHom K R M N ≃ₗ[K] (M →ₗ[R] N) where
  toFun f := { toFun := f.1, map_add' := f.1.map_add, map_smul' := f.2 }
  invFun g := ⟨g.restrictScalars K, fun r m => g.map_smul r m⟩
  map_add' f g := rfl
  map_smul' c f := rfl
  left_inv f := rfl
  right_inv g := rfl

end LinHom


variable {S' : Set (Matrix (Fin n) (Fin n) K)}

/-- A decomposition of `K^n` over `K[S]` for semisimple `S`. -/
theorem nonempty_decomp_genAlg [Finite K] (hS : SemisimpleSet S) :
    Nonempty (Decomp (GenRing S) (Fin n → K)) := by
  haveI := isSemisimple hS
  haveI : IsNoetherian (GenRing S) (Fin n → K) := isNoetherian_of_tower K inferInstance
  exact nonempty_decomp _ _

/-- Matching of decompositions with equal data. -/
theorem exists_match [Finite K] (D : Decomp (GenRing S) (Fin n → K))
    (D' : Decomp (GenRing S') (Fin n → K))
    (h : simpleData S = simpleData S') :
    ∃ ε : D.C ≃ D'.C, ∀ c, tau S' (D'.T (ε c)) = tau S (D.T c) := by
  classical
  haveI := D.fin
  haveI := D'.fin
  have hcard : ∀ t, Nat.card {c : D.C // tau S (D.T c) = t} =
      Nat.card {c : D'.C // tau S' (D'.T c) = t} := by
    intro t
    rw [← simpleData_eq_card D t, ← simpleData_eq_card D' t, h]
  have e : ∀ t, Nonempty ({c : D.C // tau S (D.T c) = t} ≃
      {c : D'.C // tau S' (D'.T c) = t}) := fun t => Finite.card_eq.1 (hcard t)
  refine ⟨Equiv.ofFiberEquiv (fun t => (e t).some), fun c => ?_⟩
  exact Equiv.ofFiberEquiv_map (fun t => (e t).some) c


instance finite_hom_semiring {R : Type} [Semiring R] [Algebra K R] {T N : Type}
    [AddCommGroup T] [Module K T] [Module R T] [IsScalarTower K R T]
    [AddCommGroup N] [Module K N] [Module R N] [IsScalarTower K R N]
    [Module.Finite K T] [Module.Finite K N] : Module.Finite K (T →ₗ[R] N) :=
  Module.Finite.of_injective
    ({ toFun := fun f => f.restrictScalars K
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (T →ₗ[R] N) →ₗ[K] (T →ₗ[K] N))
    (fun f g h => by ext x; exact LinearMap.congr_fun h x)

set_option synthInstance.maxHeartbeats 200000 in
/-- The multiplicity in terms of the triple. -/
theorem Decomp.mult_eq [Finite K] (D : Decomp (GenRing S) (Fin n → K)) (c : D.C) :
    D.μ c = (tau S (D.T c)).2.2 := by
  haveI := D.simple c
  have h := D.finrank_linHom (K := K) c
  rw [(linHomEquiv (K := K)).finrank_eq, (linHomEquiv (K := K)).finrank_eq] at h
  haveI : Module.Finite K (D.T c) :=
    Module.Finite.of_injective ((D.T c).subtype.restrictScalars K) (D.T c).injective_subtype
  haveI : Nontrivial (D.T c) := IsSimpleModule.nontrivial (GenRing S) (D.T c)
  haveI : Nontrivial (D.T c →ₗ[GenRing S] D.T c) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : D.T c)
    exact ⟨⟨LinearMap.id, 0, fun h => hx (by simpa using LinearMap.congr_fun h x)⟩⟩
  have hpos : 0 < finrank K (D.T c →ₗ[GenRing S] D.T c) :=
    Module.finrank_pos (R := K) (M := D.T c →ₗ[GenRing S] D.T c)
  simp only [tau]
  rw [h, Nat.mul_div_cancel _ hpos]

theorem exists_equiv_genAlg [Finite K] (hS : SemisimpleSet S) (hS' : SemisimpleSet S')
    (h : simpleData S = simpleData S') :
    ∃ Φ : (Fin n → K) ≃ₗ[K] (Fin n → K), ∀ f : (Fin n → K) →ₗ[K] (Fin n → K),
      IsLin (GenRing S) f ↔ IsLin (GenRing S') (Φ.conj f) := by
  obtain ⟨D⟩ := nonempty_decomp_genAlg hS
  obtain ⟨D'⟩ := nonempty_decomp_genAlg hS'
  obtain ⟨ε, hε⟩ := exists_match D D' h
  haveI := D.simple
  haveI := D'.simple
  refine exists_equiv_of_decomp D D' ε (fun c => ?_) (fun c => ?_) (fun c => ?_)
  · exact (congrArg Prod.fst (hε c)).symm
  · have := congrArg (fun t => t.2.1) (hε c)
    simp only [tau] at this
    rw [(linHomEquiv (K := K)).finrank_eq, (linHomEquiv (K := K)).finrank_eq]
    exact this.symm
  · rw [D.mult_eq, D'.mult_eq, hε]


/-- **Conjugacy from data.**  Semisimple sets of matrices with equal simple-module data have
`GL_n`-conjugate commutants. -/
theorem exists_conj_of_simpleData_eq' [Finite K] (hS : SemisimpleSet S) (hS' : SemisimpleSet S')
    (h : simpleData S = simpleData S') :
    ∃ A : (Matrix (Fin n) (Fin n) K)ˣ, ∀ x : Matrix (Fin n) (Fin n) K,
      x ∈ Subalgebra.centralizer K S ↔
        ((A⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) * x *
        (A : Matrix (Fin n) (Fin n) K) ∈ Subalgebra.centralizer K S' := by
  obtain ⟨Φ, hΦ⟩ := exists_equiv_genAlg hS hS' h
  let P : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' Φ.symm.toLinearMap
  let Q : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' Φ.toLinearMap
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    simp [P, Q]
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    simp [P, Q]
  refine ⟨⟨P, Q, hPQ, hQP⟩, fun x => ?_⟩
  show _ ↔ Q * x * P ∈ _
  rw [mem_centralizer_iff_isLin, mem_centralizer_iff_isLin, hΦ]
  have : Matrix.toLin' (Q * x * P) = Φ.conj (Matrix.toLin' x) := by
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
    ext v
    simp [Q, P, LinearEquiv.conj_apply_apply]
  rw [this]

end NikolovSegal.MS.PSL.CommClasses
