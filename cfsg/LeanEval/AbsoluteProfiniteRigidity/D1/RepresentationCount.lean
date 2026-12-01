module

public import LeanEval.AbsoluteProfiniteRigidity.D1.ContinuousExtension
public import LeanEval.AbsoluteProfiniteRigidity.D1.NotVirtuallySolvable
public import LeanEval.AbsoluteProfiniteRigidity.D1.GaloisRigidity
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# D1 node CNT: representations of `Δ` into `PSL(2, A)` (BMRS Lemmas 4.3, 4.5, 4.6)

For a profinite coefficient domain `A` of characteristic `0`, every not virtually solvable
`φ : Δ → PSL(2, A)` has the character of `Psi e A σ` for some `σ : ℤ[ω] → A`.

Proof: extend `φ` continuously to `Δ̂ ≅ Γ̂` (EXT), restrict to `Γ`; the restriction is not
virtually solvable (`NotVirtuallySolvable.of_le_closure`: its image is dense in the image of
`Γ̂`, which contains `φ(Δ)`). Embed `A` into `k = AlgebraicClosure (FractionRing A)` and apply
Galois rigidity: the restriction is conjugate to `PSL2.map σ'` with `σ' : 𝓞 → k`; using
`exists_sqTr_omega`, `σ'(ω) - 2 ∈ A`, so `σ'` factors through `A`. Conjugation invariance of
`sqTr` gives equality of characters on `Γ`, then on `Γ̂` by continuity and density, then on `Δ`.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open Group

variable (A : Type) [CommRing A] [TopologicalSpace A] [ProfDomain A]

/-- A ring hom out of `𝓞 = ℤ[ω]` is determined by its value at `ω`. -/
theorem ringHom_eq_of_omega {R : Type} [Ring R] (ω : 𝓞) (hgen : ∀ x : 𝓞, ∃ a b : ℤ, x = a + b * ω)
    (τ₁ τ₂ : 𝓞 →+* R) (h : τ₁ ω = τ₂ ω) : τ₁ = τ₂ := by
  ext x
  obtain ⟨a, b, rfl⟩ := hgen x
  simp only [map_add, map_mul, map_intCast, h]

/-- Ring homs `ℤ[ω] → A` into a domain of characteristic `0` are injective. -/
theorem injective_of_ringHom (σ : 𝓞 →+* A) : Function.Injective σ := by
  haveI := ProfDomain.domain (A := A)
  haveI := ProfDomain.charZero (A := A)
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hne
  have hint : IsIntegral ℤ x := Algebra.IsIntegral.isIntegral x
  have hI := Ideal.comap_ne_bot_of_integral_mem hne (show x ∈ RingHom.ker σ from hx) hint
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hn' : σ (algebraMap ℤ 𝓞 n) = 0 := hn
  rw [eq_intCast, map_intCast] at hn'
  exact hn0 (by exact_mod_cast hn')

/-- There are at most two ring homs `ℤ[ω] → A` (`σ(ω)` is a root of `X² + X + 1`). -/
theorem ringHom_O_two (σ₁ σ₂ σ₃ : 𝓞 →+* A) : σ₁ = σ₂ ∨ σ₁ = σ₃ ∨ σ₂ = σ₃ := by
  haveI := ProfDomain.domain (A := A)
  obtain ⟨γ, ω, hω, hgen, -⟩ := exists_sqTr_omega
  have key := ringHom_eq_of_omega (R := A) ω hgen
  have root : ∀ τ : 𝓞 →+* A, τ ω ^ 2 + τ ω + 1 = 0 := by
    intro τ
    have := congrArg τ hω
    simpa using this
  by_cases h12 : σ₁ ω = σ₂ ω
  · exact Or.inl (key _ _ h12)
  by_cases h13 : σ₁ ω = σ₃ ω
  · exact Or.inr (Or.inl (key _ _ h13))
  right; right
  apply key
  have e12 : σ₁ ω + σ₂ ω + 1 = 0 := by
    have : (σ₁ ω - σ₂ ω) * (σ₁ ω + σ₂ ω + 1) = 0 := by
      linear_combination root σ₁ - root σ₂
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) h12
    · exact h
  have e13 : σ₁ ω + σ₃ ω + 1 = 0 := by
    have : (σ₁ ω - σ₃ ω) * (σ₁ ω + σ₃ ω + 1) = 0 := by
      linear_combination root σ₁ - root σ₃
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) h13
    · exact h
  linear_combination e12 - e13

/-- The closure of the image of a dense-range hom contains the image of the target. -/
theorem range_le_closure {X Y : Type} [Group X] [Group Y] [TopologicalSpace Y]
    [IsTopologicalGroup (PSL2 A)]
    (ρ : Y →* PSL2 A) (hρ : Continuous ρ) (d : X →* Y) (hd : DenseRange d) :
    ρ.range ≤ (ρ.comp d).range.topologicalClosure := by
  rintro _ ⟨y, rfl⟩
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe]
  have hy : y ∈ closure (Set.range d) := by rw [hd.closure_eq]; trivial
  refine map_mem_closure hρ hy ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x, rfl⟩

/-- Two continuous representations of a topological group with equal traces on a dense set of
lists have equal traces on all lists. -/
theorem sqTr_eq_of_dense {X Y : Type} [Group Y] [TopologicalSpace Y]
    (ρ ρ' : Y →* PSL2 A) (hρ : Continuous ρ) (hρ' : Continuous ρ') (d : X → Y)
    (hd : DenseRange d)
    (h : ∀ l : List X, PSL2.sqTr (l.map (ρ ∘ d)) = PSL2.sqTr (l.map (ρ' ∘ d)))
    (l' : List Y) : PSL2.sqTr (l'.map ρ) = PSL2.sqTr (l'.map ρ') := by
  haveI := ProfDomain.t2 (A := A)
  have hc : ∀ r : Y →* PSL2 A, Continuous r →
      Continuous (fun g : Fin l'.length → Y => PSL2.sqTr (List.ofFn (r ∘ g))) := fun r hr =>
    (continuous_sqTr_ofFn A l'.length).comp (continuous_pi fun i => hr.comp (continuous_apply i))
  have hdd : DenseRange (fun x : Fin l'.length → X => d ∘ x) := DenseRange.piMap fun _ => hd
  have := congrFun (hdd.equalizer (hc ρ hρ) (hc ρ' hρ') (funext fun x => by
    simp only [Function.comp_apply]
    have := h (List.ofFn x)
    rw [List.map_ofFn, List.map_ofFn] at this
    exact this)) l'.get
  simpa [← List.map_ofFn, List.ofFn_get] using this

variable {Δ : Type} [Group Δ] [FG Δ] [ResiduallyFinite Δ]
  (e : profiniteCompletion Δ ≃ₜ* profiniteCompletion Γ)

/-- The image of `Δ` in `Γ̂` (via `ι` and `e`) is dense. -/
theorem dense_eι : DenseRange (e.toMulEquiv.toMonoidHom.comp (ι Δ)) := by
  have h1 : DenseRange e := e.toMulEquiv.surjective.denseRange
  exact h1.comp (dense_ι Δ) e.continuous

/-- `rhoHat A σ` restricts to `PSL2.map σ` on the image of `Γ` in `Γ̂`. -/
theorem rhoHat_ι (σ : 𝓞 →+* A) (x : Γ) : rhoHat A σ (ι Γ x) = PSL2.map σ x :=
  DFunLike.congr_fun (rhoHat_comp A σ) x

/-- The canonical-square trace of `rhoHat A σ (ι γ)` is `σ` applied to that of `γ`. -/
theorem sqTr_rhoHat_ι (σ : 𝓞 →+* A) (γ : Γ) :
    PSL2.sqTr [rhoHat A σ (ι Γ γ)] = σ (PSL2.sqTr [γ]) := by
  rw [rhoHat_ι]
  exact PSL2.sqTr_map σ [γ]

/-- The representation `Psi A e σ` of `Δ` is not virtually solvable. -/
theorem nvs_Psi (σ : 𝓞 →+* A) : NVS (Psi A e σ) := by
  haveI := isTopologicalGroup_PSL2 A
  haveI := t2Space_PSL2 A
  have h1 : NVS ((PSL2.map σ).comp (MonoidHom.id Γ)) :=
    (NVS.comp_injective _ _ (PSL2.map_injective (injective_of_ringHom A σ))).2 nvs_Γ
  rw [MonoidHom.comp_id] at h1
  refine NotVirtuallySolvable.of_le_closure (M := (PSL2.map σ).range) ?_ h1
  have h2 := range_le_closure A (rhoHat A σ) (rhoHat_continuous A σ) _ (dense_eι e)
  refine le_trans ?_ h2
  rintro _ ⟨γ, rfl⟩
  exact ⟨ι Γ γ, rhoHat_ι A σ γ⟩

/-- Distinct embeddings give distinct characters (use `exists_sqTr_omega`, continuity and
density). -/
theorem charOf_Psi_injective (σ τ : 𝓞 →+* A) (h : charOf (Psi A e σ) = charOf (Psi A e τ)) :
    σ = τ := by
  haveI := ProfDomain.t2 (A := A)
  obtain ⟨γ0, ω, hω, hgen, htr⟩ := exists_sqTr_omega
  have key := sqTr_eq_of_dense A (rhoHat A σ) (rhoHat A τ) (rhoHat_continuous A σ)
    (rhoHat_continuous A τ) _ (dense_eι e) (fun l => congrFun h l) [ι Γ γ0]
  have k1 := sqTr_rhoHat_ι A σ γ0
  have k2 := sqTr_rhoHat_ι A τ γ0
  simp only [List.map_cons, List.map_nil] at key
  rw [key, k2, htr] at k1
  refine ringHom_eq_of_omega ω hgen σ τ ?_
  have : τ (ω - 2) = σ (ω - 2) := k1
  rw [map_sub, map_sub, map_ofNat, map_ofNat] at this
  linear_combination (-1 : A) * this

/-- Counting theorem: every not virtually solvable `φ : Δ → PSL(2, A)` has the same character as `Psi A e σ` for some ring hom `σ : 𝓞 → A`. -/
theorem count (φ : Δ →* PSL2 A) (hφ : NVS φ) :
    ∃ σ : 𝓞 →+* A, charOf φ = charOf (Psi A e σ) := by
  haveI := ProfDomain.domain (A := A)
  haveI := ProfDomain.charZero (A := A)
  haveI := ProfDomain.t2 (A := A)
  haveI := isTopologicalGroup_PSL2 A
  haveI := t2Space_PSL2 A
  obtain ⟨F, hFc, hF⟩ := exists_continuous_extension A Δ φ
  let ρ : profiniteCompletion Γ →* PSL2 A := F.comp e.symm.toMulEquiv.toMonoidHom
  have hρc : Continuous ρ := hFc.comp e.symm.continuous
  have hρD : ∀ x, ρ (e (ι Δ x)) = φ x := by
    intro x
    have : e.symm (e (ι Δ x)) = ι Δ x := e.toMulEquiv.symm_apply_apply _
    show F (e.symm (e (ι Δ x))) = φ x
    rw [this]
    exact DFunLike.congr_fun hF x
  let f : Γ →* PSL2 A := ρ.comp (ι Γ)
  have hfn : NVS f := by
    refine NotVirtuallySolvable.of_le_closure (M := φ.range) ?_ hφ
    refine le_trans ?_ (range_le_closure A ρ hρc (ι Γ) (dense_ι Γ))
    rintro _ ⟨x, rfl⟩
    exact ⟨e (ι Δ x), hρD x⟩
  -- embed `A` into an algebraically closed field
  let j : A →+* AlgebraicClosure (FractionRing A) :=
    (algebraMap (FractionRing A) (AlgebraicClosure (FractionRing A))).comp
      (algebraMap A (FractionRing A))
  have hj : Function.Injective j :=
    (algebraMap (FractionRing A) (AlgebraicClosure (FractionRing A))).injective.comp
      (IsFractionRing.injective A (FractionRing A))
  haveI : CharZero (AlgebraicClosure (FractionRing A)) := (RingHom.charZero_iff hj).1 inferInstance
  have hnv : NVS ((PSL2.map j).comp f) :=
    (NVS.comp_injective f (PSL2.map j) (PSL2.map_injective hj)).2 hfn
  obtain ⟨σ', g, hg⟩ := galois_rigid _ ((PSL2.map j).comp f) hnv
  obtain ⟨γ0, ω, hω, hgen, htr⟩ := exists_sqTr_omega
  have hmem : σ' ω ∈ j.range := by
    have h1 := PSL2.sqTr_map j [f γ0]
    have h3 := PSL2.sqTr_conj g [PSL2.map σ' γ0]
    have h4 := PSL2.sqTr_map σ' [γ0]
    simp only [List.map_cons, List.map_nil] at h1 h3 h4
    have h5 : (PSL2.map j (f γ0)) = g * PSL2.map σ' γ0 * g⁻¹ := hg γ0
    rw [h5, h3, h4, htr] at h1
    refine ⟨PSL2.sqTr [f γ0] + 2, ?_⟩
    rw [map_add, ← h1, map_sub, map_ofNat, map_ofNat]
    ring
  have hall : ∀ x : 𝓞, σ' x ∈ j.range := by
    intro x
    obtain ⟨a, b, rfl⟩ := hgen x
    simp only [map_add, map_mul, map_intCast]
    exact Subring.add_mem _ (intCast_mem _ a)
      (Subring.mul_mem _ (intCast_mem _ b) hmem)
  choose s hs using hall
  let σ : 𝓞 →+* A :=
    { toFun := s
      map_one' := hj (by rw [hs, map_one, map_one])
      map_mul' := fun x y => hj (by rw [hs, map_mul, map_mul, hs, hs])
      map_zero' := hj (by rw [hs, map_zero, map_zero])
      map_add' := fun x y => hj (by rw [hs, map_add, map_add, hs, hs]) }
  have hσ : ∀ x, j (σ x) = σ' x := hs
  have hσ' : σ' = j.comp σ := RingHom.ext fun x => (hσ x).symm
  refine ⟨σ, ?_⟩
  have hΓ : ∀ l : List Γ, PSL2.sqTr (l.map f) = PSL2.sqTr (l.map (PSL2.map σ)) := by
    intro l
    apply hj
    have h1 := PSL2.sqTr_map j (l.map f)
    have h2 := PSL2.sqTr_map j (l.map (PSL2.map σ))
    have h3 := PSL2.sqTr_conj g (l.map (PSL2.map σ'))
    have hz : (l.map f).map (PSL2.map j) =
        (l.map (PSL2.map σ')).map (fun x => g * x * g⁻¹) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun x _ => hg x
    have hz2 : l.map (PSL2.map σ') = (l.map (PSL2.map σ)).map (PSL2.map j) := by
      rw [List.map_map, hσ', PSL2.map_comp]
      rfl
    rw [← h1, hz, h3, hz2, h2]
  have hdense : ∀ l' : List (profiniteCompletion Γ),
      PSL2.sqTr (l'.map ρ) = PSL2.sqTr (l'.map (rhoHat A σ)) :=
    sqTr_eq_of_dense A ρ (rhoHat A σ) hρc (rhoHat_continuous A σ) (ι Γ) (dense_ι Γ) (by
      intro l
      have e1 : l.map (⇑ρ ∘ ⇑(ι Γ)) = l.map f := rfl
      have e2 : l.map (⇑(rhoHat A σ) ∘ ⇑(ι Γ)) = l.map (PSL2.map σ) :=
        List.map_congr_left fun x _ => rhoHat_ι A σ x
      rw [e1, e2]
      exact hΓ l)
  funext l
  have := hdense (l.map (e.toMulEquiv.toMonoidHom.comp (ι Δ)))
  rw [List.map_map, List.map_map] at this
  unfold charOf
  have e1 : l.map (⇑ρ ∘ ⇑(e.toMulEquiv.toMonoidHom.comp (ι Δ))) = l.map φ :=
    List.map_congr_left fun x _ => hρD x
  rw [e1] at this
  exact this

end AbsoluteProfiniteRigidity.Submission.D1
