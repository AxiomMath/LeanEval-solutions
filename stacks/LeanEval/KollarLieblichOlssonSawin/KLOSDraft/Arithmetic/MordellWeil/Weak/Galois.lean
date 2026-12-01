module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Geometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Kummer

set_option maxSynthPendingDepth 3

/-!
# Galois-theoretic glue (nodes `G1`, `G2`, `G3`)

Setting: `K` of characteristic `0`, `A` an abelian variety over `K`, `Kb` an algebraic closure,
`Γ = Gal(Kb/K)` acting on `D = A(Kb)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.Weak

variable {K : Type u} [Field K] [CharZero K] (A : Over (Spec (.of K))) [GrpObj A]
  [IsCommMonObj A] [IsAbelianVariety K A] (Kb : Type u) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb]

/-- **(G1)** The `2`-torsion of `A(Kb)` is fixed by `Gal(Kb/K')` for a finite `K'/K` (from `D2`,
`D3`: take the compositum of the finitely many fields of definition). -/
theorem exists_finite_rational_torsion :
    ∃ K' : IntermediateField K Kb, FiniteDimensional K K' ∧
      ∀ t : Pts A Kb, 2 • t = 0 → ∀ g ∈ K'.fixingSubgroup, g • t = t := by
  haveI := finite_pts_two_torsion A Kb
  choose E hE hfix using fun t : {x : Pts A Kb // 2 • x = 0} => exists_finite_fixed A Kb t.1
  haveI : ∀ t, FiniteDimensional K (E t) := hE
  refine ⟨⨆ t, E t, inferInstance, fun t ht g hg => ?_⟩
  exact hfix ⟨t, ht⟩ g (IntermediateField.fixingSubgroup_antitone (le_iSup E ⟨t, ht⟩) hg)

/-- **(G2)** For a finite subextension `M/K` of the algebraic closure, `Gal(Kb/M)` has finite
index in `Gal(Kb/K)`. -/
theorem finiteIndex_fixingSubgroup (M : IntermediateField K Kb) [FiniteDimensional K M] :
    M.fixingSubgroup.FiniteIndex := by
  haveI : IsGalois K Kb := IsAlgClosure.isGalois K Kb
  have hopen := IntermediateField.fixingSubgroup_isOpen M
  haveI : Finite ((Kb ≃ₐ[K] Kb) ⧸ M.fixingSubgroup) := Subgroup.quotient_finite_of_isOpen _ hopen
  exact Subgroup.finiteIndex_of_finite_quotient

/-- **(G3)** If every finite Galois exponent-`2` subextension of `Kb/K'` that is unramified in
codimension one over `R` lies in `M`, then every half `Q` of a `K`-rational point is fixed by
`Gal(Kb/M)`.  (Proof: by `D3` `K'(Q)` is finite over `K'`; `stabSub K' Q` is open and normal in
`Gal(Kb/K')` with quotient `↪ A[2]` by `g ↦ gQ − Q` (as `A[2]` is `Gal(Kb/K')`-fixed), so `K'(Q)/K'`
is finite Galois of exponent `2`; apply the hypothesis and `InfiniteGalois.fixingSubgroup_fixedField`.) -/
theorem fixed_of_unramified_halves (K' : IntermediateField K Kb) [FiniteDimensional K K']
    (hK'tors : ∀ t : Pts A Kb, 2 • t = 0 → ∀ g ∈ K'.fixingSubgroup, g • t = t)
    (R : Subalgebra ℤ K') [IsModel R] (M : IntermediateField K' Kb)
    (hM : ∀ F : IntermediateField K' Kb, FiniteDimensional K' F → IsGalois K' F →
      (∀ g : F ≃ₐ[K'] F, g ^ 2 = 1) → UnramifiedInCodimOne R F → F ≤ M)
    (Q : Pts A Kb) (hQ : 2 • Q ∈ FixedPoints.addSubgroup (Kb ≃ₐ[K] Kb) (Pts A Kb))
    (hunr : UnramifiedInCodimOne R (IntermediateField.fixedField (stabSub (A := A) Kb K' Q))) :
    ∀ n ∈ (M.restrictScalars K).fixingSubgroup, n • Q = Q := by
  classical
  haveI : IsGalois K Kb := IsAlgClosure.isGalois K Kb
  set H : Subgroup (Kb ≃ₐ[K'] Kb) := stabSub (A := A) Kb K' Q with hH
  let ρ : (Kb ≃ₐ[K'] Kb) →* (Kb ≃ₐ[K] Kb) := AlgEquiv.restrictScalarsHom K
  have hρ : ∀ (g : Kb ≃ₐ[K'] Kb) (x : Kb), ρ g x = g x := fun g x => rfl
  -- the cocycle `t g = gQ - Q`
  let t : (Kb ≃ₐ[K'] Kb) → Pts A Kb := fun g => ρ g • Q - Q
  have hQ' : ∀ g : Kb ≃ₐ[K] Kb, g • (2 • Q) = 2 • Q := fun g => hQ g
  have ht2 : ∀ g, 2 • t g = 0 := by
    intro g
    have h1 : ρ g • (2 • Q) = 2 • (ρ g • Q) := smul_comm _ _ _
    have := hQ' (ρ g)
    simp only [t, nsmul_sub]
    rw [← h1, this, sub_self]
  have htfix : ∀ g h : Kb ≃ₐ[K'] Kb, ρ h • t g = t g := by
    intro g h
    refine hK'tors (t g) (ht2 g) (ρ h) ?_
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact (h.commutes ⟨x, hx⟩)
  have htmul : ∀ g h, t (g * h) = t g + t h := by
    intro g h
    have h1 : ρ h • Q = t h + Q := by simp only [t, sub_add_cancel]
    have h2 : ρ g • t h = t h := htfix h g
    change ρ (g * h) • Q - Q = (ρ g • Q - Q) + t h
    rw [map_mul, mul_smul]
    conv_lhs => rw [h1, smul_add, h2]
    abel
  have ht1 : t 1 = 0 := by simp [t]
  have hmemH : ∀ g, g ∈ H ↔ t g = 0 := by
    intro g
    simp only [hH, stabSub, Subgroup.mem_comap, MulAction.mem_stabilizer_iff, t, sub_eq_zero]
    rfl
  have hnormal : H.Normal := ⟨fun n hn g => by
    rw [hmemH] at hn ⊢
    have e1 : t (g * n * g⁻¹) = t g + t n + t g⁻¹ := by rw [htmul, htmul]
    have e2 : t g + t g⁻¹ = 0 := by rw [← htmul, mul_inv_cancel, ht1]
    rw [e1, hn, add_zero, e2]⟩
  have hsq : ∀ g, g * g ∈ H := fun g => by
    rw [hmemH, htmul, ← two_nsmul]; exact ht2 g
  -- openness of the stabiliser
  obtain ⟨E, hE, hEfix⟩ := exists_finite_fixed A Kb Q
  let F : IntermediateField K Kb := K' ⊔ E
  haveI : FiniteDimensional K F := IntermediateField.finiteDimensional_sup K' E
  let L : IntermediateField K' Kb := IntermediateField.extendScalars (le_sup_left : K' ≤ F)
  haveI : FiniteDimensional K L := inferInstanceAs (FiniteDimensional K F)
  haveI : FiniteDimensional K' L := FiniteDimensional.right K K' L
  have hLH : L.fixingSubgroup ≤ H := by
    intro g hg
    rw [hmemH]
    show ρ g • Q - Q = 0
    rw [sub_eq_zero]
    apply hEfix
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact (IntermediateField.mem_fixingSubgroup_iff _ _ |>.mp hg) x ((le_sup_right : E ≤ K' ⊔ E) hx)
  have hopen : IsOpen (H : Set (Kb ≃ₐ[K'] Kb)) :=
    Subgroup.isOpen_mono hLH (IntermediateField.fixingSubgroup_isOpen L)
  let Hc : ClosedSubgroup (Kb ≃ₐ[K'] Kb) := ⟨H, Subgroup.isClosed_of_isOpen H hopen⟩
  set F0 : IntermediateField K' Kb := IntermediateField.fixedField H with hF0def
  have hF0 : F0.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField Hc
  have hOpenN : IsOpen F0.fixingSubgroup.carrier ∧ F0.fixingSubgroup.Normal := by
    rw [hF0]; exact ⟨hopen, hnormal⟩
  obtain ⟨hfin, hgal⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois F0).mp hOpenN
  have hexp : ∀ g : F0 ≃ₐ[K'] F0, g ^ 2 = 1 := by
    let res : (Kb ≃ₐ[K'] Kb) →* (F0 ≃ₐ[K'] F0) := AlgEquiv.restrictNormalHom F0
    have hker : res.ker = F0.fixingSubgroup := IntermediateField.restrictNormalHom_ker F0
    have hsurj : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective Kb
    intro g
    obtain ⟨g', rfl⟩ := hsurj g
    rw [pow_two, ← map_mul]
    have : g' * g' ∈ res.ker := by rw [hker, hF0]; exact hsq g'
    exact this
  have hF0M : F0 ≤ M := hM F0 hfin hgal hexp hunr
  intro n hn
  have hn' : ∀ x ∈ M, n x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hn
  let n' : Kb ≃ₐ[K'] Kb := AlgEquiv.ofRingEquiv (f := n.toRingEquiv) (fun x => hn' _ (M.algebraMap_mem x))
  have hnn' : ρ n' = n := AlgEquiv.ext fun _ => rfl
  have hn'H : n' ∈ H := by
    rw [← hF0, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact hn' x (hF0M hx)
  rw [← hnn']
  exact (MulAction.mem_stabilizer_iff.mp hn'H)

end KLOS.MordellWeil.Weak

end
