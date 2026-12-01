module

public import LeanEval.AbsoluteProfiniteRigidity.D1.RepresentationCount
public import LeanEval.AbsoluteProfiniteRigidity.D1.Cassels
public import LeanEval.AbsoluteProfiniteRigidity.D1.CoefficientRings
public import LeanEval.AbsoluteProfiniteRigidity.D1.FieldAutomorphism

/-!
# D1 node FIN: `Δ` has at most two characters over any algebraically closed field of
characteristic `0`, and they are algebraic (BMRS Prop. 4.1, Lemma 4.6(ii))

`two_of_three`: given three, let `s` be the entries of lifts of the images of a finite generating
set of `Δ` (and their inverses); every `φᵢ` factors through `PSL2 (Subring.closure s)`. Embed
this ring into `ℤ_[p]` (CAS), compose (still NVS: `PSL2.map_injective`, `NVS.comp_injective`),
apply `count` with `A = ℤ_[p]` and `ringHom_O_two`, and pull back with `charOf_map` and
injectivity of the embedding.

`isAlgebraic`: if `charOf φ l` were transcendental, three automorphisms of `k` moving it to
distinct values (`IsAlgClosed.equivOfTranscendenceBasis` with a transcendence basis containing
it) contradict `two_of_three`.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open Group

variable {Δ : Type} [Group Δ] [FG Δ] [ResiduallyFinite Δ]
  (e : profiniteCompletion Δ ≃ₜ* profiniteCompletion Γ)
  (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

/-- A representation of a finitely generated group into `PSL2 k` factors through `PSL2 R` for
every subring `R` containing finitely many entries of lifts of the images of the generators. -/
theorem exists_finset_factor (φ : Δ →* PSL2 k) :
    ∃ s : Finset k, ∀ R : Subring k, (s : Set k) ⊆ R →
      ∃ φ' : Δ →* PSL2 R, (PSL2.map R.subtype).comp φ' = φ := by
  classical
  obtain ⟨T, hT, hTfin⟩ := Group.fg_iff.mp ‹FG Δ›
  choose M hM using fun g : Δ => PSL2.proj_surjective (φ g)
  refine ⟨(Finset.univ : Finset (Fin 2 × Fin 2)).biUnion fun ij =>
    hTfin.toFinset.image fun g => ((M g : SL2 k) : Matrix (Fin 2) (Fin 2) k) ij.1 ij.2, ?_⟩
  intro R hR
  have hinj : Function.Injective (PSL2.map R.subtype) :=
    PSL2.map_injective Subtype.val_injective
  have hmem : ∀ g ∈ T, φ g ∈ (PSL2.map R.subtype).range := by
    intro g hg
    have hent : ∀ i j, ((M g : SL2 k) : Matrix (Fin 2) (Fin 2) k) i j ∈ R := by
      intro i j
      apply hR
      simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
        Finset.coe_image, Set.mem_iUnion, Set.mem_image, Set.Finite.coe_toFinset]
      exact ⟨(i, j), g, hg, rfl⟩
    let A : Matrix (Fin 2) (Fin 2) R := fun i j => ⟨_, hent i j⟩
    have hA : A.map R.subtype = ((M g : SL2 k) : Matrix (Fin 2) (Fin 2) k) := rfl
    have hdet : A.det = 1 := by
      apply Subtype.val_injective
      change R.subtype A.det = R.subtype 1
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hA, map_one]
      exact (M g).2
    refine ⟨PSL2.proj ⟨A, hdet⟩, ?_⟩
    rw [← hM g]
    rfl
  have hle : φ.range ≤ (PSL2.map R.subtype).range := by
    rw [MonoidHom.range_eq_map, ← hT, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨g, hg, rfl⟩
    exact hmem g hg
  refine ⟨((MonoidHom.ofInjective hinj).symm : _ →* _).comp
    (φ.codRestrict _ fun g => hle ⟨g, rfl⟩), ?_⟩
  ext g
  simp [MonoidHom.apply_ofInjective_symm]

include e in
/-- Two-of-three: among any three not virtually solvable representations `Δ → PSL2 k` (`k` algebraically closed, char `0`), two have equal characters. -/
theorem two_of_three (φ₁ φ₂ φ₃ : Δ →* PSL2 k) (h₁ : NVS φ₁) (h₂ : NVS φ₂) (h₃ : NVS φ₃) :
    charOf φ₁ = charOf φ₂ ∨ charOf φ₁ = charOf φ₃ ∨ charOf φ₂ = charOf φ₃ := by
  classical
  obtain ⟨s₁, hs₁⟩ := exists_finset_factor k φ₁
  obtain ⟨s₂, hs₂⟩ := exists_finset_factor k φ₂
  obtain ⟨s₃, hs₃⟩ := exists_finset_factor k φ₃
  set s : Finset k := s₁ ∪ s₂ ∪ s₃ with hs
  set R : Subring k := Subring.closure (s : Set k) with hR
  have hsR : (s : Set k) ⊆ R := Subring.subset_closure
  obtain ⟨φ₁', hφ₁'⟩ := hs₁ R (fun x hx => hsR (by simp [hs, hx]))
  obtain ⟨φ₂', hφ₂'⟩ := hs₂ R (fun x hx => hsR (by simp [hs, hx]))
  obtain ⟨φ₃', hφ₃'⟩ := hs₃ R (fun x hx => hsR (by simp [hs, hx]))
  obtain ⟨p, hp, -, θ, hθ⟩ := exists_padic_embedding k s
  have hsub : Function.Injective (PSL2.map R.subtype) := PSL2.map_injective Subtype.val_injective
  have hθ' : Function.Injective (PSL2.map θ) := PSL2.map_injective hθ
  have nvs' : ∀ (φ : Δ →* PSL2 k) (φ' : Δ →* PSL2 R), (PSL2.map R.subtype).comp φ' = φ →
      NVS φ → NVS ((PSL2.map θ).comp φ') := by
    intro φ φ' h hφ
    rw [NVS.comp_injective φ' _ hθ']
    rw [← NVS.comp_injective φ' _ hsub, h]
    exact hφ
  have key : ∀ (a b : Δ →* PSL2 k) (a' b' : Δ →* PSL2 R), (PSL2.map R.subtype).comp a' = a →
      (PSL2.map R.subtype).comp b' = b →
      charOf ((PSL2.map θ).comp a') = charOf ((PSL2.map θ).comp b') → charOf a = charOf b := by
    intro a b a' b' ha hb h
    subst ha hb
    rw [charOf_map, charOf_map] at h ⊢
    funext l
    have := hθ (congrFun h l)
    simp only [Function.comp_apply, this]
  obtain ⟨σ₁, hσ₁⟩ := count ℤ_[p] e _ (nvs' _ _ hφ₁' h₁)
  obtain ⟨σ₂, hσ₂⟩ := count ℤ_[p] e _ (nvs' _ _ hφ₂' h₂)
  obtain ⟨σ₃, hσ₃⟩ := count ℤ_[p] e _ (nvs' _ _ hφ₃' h₃)
  rcases ringHom_O_two ℤ_[p] σ₁ σ₂ σ₃ with h | h | h
  · exact Or.inl (key _ _ _ _ hφ₁' hφ₂' (by rw [hσ₁, hσ₂, h]))
  · exact Or.inr (Or.inl (key _ _ _ _ hφ₁' hφ₃' (by rw [hσ₁, hσ₃, h])))
  · exact Or.inr (Or.inr (key _ _ _ _ hφ₂' hφ₃' (by rw [hσ₂, hσ₃, h])))

include e in
/-- The character values of a not virtually solvable representation over an algebraically closed field are algebraic over `ℚ`. -/
theorem charOf_isAlgebraic (φ : Δ →* PSL2 k) (hφ : NVS φ) (l : List Δ) :
    IsAlgebraic ℚ (charOf φ l) := by
  by_contra hx
  obtain ⟨σ₀, h₀⟩ := exists_ringEquiv_add k (charOf φ l) hx 0
  obtain ⟨σ₁, h₁⟩ := exists_ringEquiv_add k (charOf φ l) hx 1
  obtain ⟨σ₂, h₂⟩ := exists_ringEquiv_add k (charOf φ l) hx 2
  have nv : ∀ σ : k ≃+* k, NVS ((PSL2.map (σ : k →+* k)).comp φ) := fun σ =>
    (NVS.comp_injective φ _ (PSL2.map_injective σ.injective)).mpr hφ
  have ev : ∀ σ : k ≃+* k, charOf ((PSL2.map (σ : k →+* k)).comp φ) l = σ (charOf φ l) := by
    intro σ
    rw [charOf_map]
    rfl
  rcases two_of_three e k _ _ _ (nv σ₀) (nv σ₁) (nv σ₂) with h | h | h
  · have := congrFun h l
    rw [ev, ev, h₀, h₁] at this
    simp at this
  · have := congrFun h l
    rw [ev, ev, h₀, h₂] at this
    simp at this
  · have := congrFun h l
    rw [ev, ev, h₁, h₂] at this
    norm_num at this

end AbsoluteProfiniteRigidity.Submission.D1
