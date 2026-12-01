module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Second
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Birational
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Assemble

set_option maxSynthPendingDepth 3

/-!
# N2: the minimal family (dimension count)

From a `Family` on an infinite `J` with `D_i ∩ D_j ⊆ B` (`i ≠ j`, `B` of codimension two) to
`PencilData` on an infinite `J' ⊆ J`.  See `blueprint/B-chow.md` §N2 (sub-nodes N2.1–N2.8).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow

open TopologicalSpace in
/-- **N2.1 (minimal irreducible closed set).**  In a noetherian quasi-sober space, an infinite
family of points `t j`, `j ∈ J`, lies (for an infinite `J' ⊆ J`) in the closure of a point `ξ` such
that every closed set not containing `closure {ξ}` contains `t j` for only finitely many `j ∈ J'`. -/
theorem exists_minimal_irreducible {T : Type*} [TopologicalSpace T] [NoetherianSpace T]
    [QuasiSober T] {ι : Type*} (t : ι → T) {J : Set ι} (hJ : J.Infinite) :
    ∃ (ξ : T) (J' : Set ι), J' ⊆ J ∧ J'.Infinite ∧ (∀ j ∈ J', t j ∈ closure {ξ}) ∧
      ∀ A : Set T, IsClosed A → ¬ closure {ξ} ⊆ A → {j ∈ J' | t j ∈ A}.Finite := by
  classical
  let P : Set T → Prop := fun Y => IsClosed Y ∧ IsIrreducible Y ∧ {j ∈ J | t j ∈ Y}.Infinite
  have hex : ∃ Y, P Y := by
    by_contra hno
    push Not at hno
    have hfin := NoetherianSpace.finite_irreducibleComponents (α := T)
    have hsub : J ⊆ ⋃ Y ∈ irreducibleComponents T, {j ∈ J | t j ∈ Y} := by
      intro j hj
      have hmem : t j ∈ ⋃₀ irreducibleComponents T := by
        rw [sUnion_irreducibleComponents]; trivial
      obtain ⟨Y, hY, htY⟩ := hmem
      simp only [Set.mem_iUnion]
      exact ⟨Y, hY, hj, htY⟩
    apply hJ
    refine Set.Finite.subset (hfin.biUnion fun Y hY => ?_) hsub
    by_contra h
    exact hno Y ⟨isClosed_of_mem_irreducibleComponents Y hY, hY.1, h⟩
  obtain ⟨Y, hY, hmin⟩ := wellFounded_lt.has_min {A : Closeds T | P (A : Set T)}
    (by obtain ⟨Y, hY⟩ := hex; exact ⟨⟨Y, hY.1⟩, hY⟩)
  obtain ⟨hYc, hYirr, hYinf⟩ := hY
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hYirr hYc
  have hcl : closure {ξ} = (Y : Set T) := hξ.def
  refine ⟨ξ, {j ∈ J | t j ∈ (Y : Set T)}, fun j hj => hj.1, hYinf, ?_, ?_⟩
  · intro j hj; rw [hcl]; exact hj.2
  · intro A hA hnot
    rw [hcl] at hnot
    obtain ⟨S, hSfin, hSc, hSirr, hSeq⟩ :=
      NoetherianSpace.exists_finite_set_isClosed_irreducible (hA.inter Y.isClosed)
    refine Set.Finite.subset
      (hSfin.biUnion fun Y' hY' => ?_ : (⋃ Y' ∈ S, {j ∈ J | t j ∈ Y'}).Finite) ?_
    · by_contra hinf
      have hsub : Y' ⊆ A ∩ Y := hSeq ▸ Set.subset_sUnion_of_mem hY'
      have hlt : (⟨Y', hSc Y' hY'⟩ : Closeds T) < Y := by
        refine lt_of_le_of_ne (hsub.trans Set.inter_subset_right) ?_
        intro heq
        apply hnot
        have h1 : (Y : Set T) = Y' := congrArg (fun C : Closeds T => (C : Set T)) heq.symm
        rw [h1]
        exact hsub.trans Set.inter_subset_left
      exact hmin ⟨Y', hSc Y' hY'⟩ ⟨hSc Y' hY', hSirr Y' hY', hinf⟩ hlt
    · rintro j ⟨⟨hjJ, hjY⟩, hjA⟩
      have : t j ∈ ⋃₀ S := hSeq ▸ ⟨hjA, hjY⟩
      obtain ⟨Y', hY', hjY'⟩ := this
      simp only [Set.mem_iUnion]
      exact ⟨Y', hY', hjJ, hjY'⟩


variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- The fibre product `X ×_k Z` of a `Family` is a noetherian space (finite type over `k`). -/
theorem noetherianSpace_fprod (hX : NPVar X k f) [IsProper f] {d : ℕ} {J : Set (CodimOne X)}
    (fam : Family f d J) : TopologicalSpace.NoetherianSpace (fprod f fam.g) := by
  haveI := fam.isAffine
  haveI := fam.locallyOfFiniteType
  haveI : LocallyOfFiniteType (pullback.fst f fam.g ≫ f) := inferInstance
  haveI : QuasiCompact (pullback.snd f fam.g) := inferInstance
  haveI : CompactSpace fam.Z := inferInstance
  haveI : CompactSpace (fprod f fam.g) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd f fam.g)
  haveI : IsLocallyNoetherian (fprod f fam.g) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f fam.g ≫ f)
  haveI : IsNoetherian (fprod f fam.g) := ⟨⟩
  exact IsNoetherian.noetherianSpace

namespace MinimalFamily

variable {d : ℕ} (m : MinimalFamily f d)

/-- **N2.4.** `dim V = dim Z₂ + d` (the generic fibre of `V → Z₂` has dimension exactly `d`:
`≤ d` by `dim_fibre_le`, `≥ d` by upper semicontinuity of fibre dimension and minimality) and
`dim Z₂ ≥ 1`. -/
theorem dim_V (hX : NPVar X k f) [IsProper f] (hdX : topologicalKrullDim X = (d + 1 : ℕ)) :
    topologicalKrullDim m.V = topologicalKrullDim m.Z₂ + d ∧ 1 ≤ topologicalKrullDim m.Z₂ :=
  m.dim_V_eq hX hdX

/-- **N2.6 (`δ = 1`; the heart of the book's Step 2).** -/
theorem dim_Z₂_eq_one (hX : NPVar X k f) [IsProper f]
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) : topologicalKrullDim m.Z₂ = 1 :=
  m.dim_Z₂_eq_one' hX hdX

/-- **N2.5 (no second point).** The only point of `V` over the generic point `j` of `D_j`
(`j ∈ J'`) is `v j`. -/
theorem second_point (hX : NPVar X k f) [IsProper f] (hdX : topologicalKrullDim X = (d + 1 : ℕ)) :
    ∀ j ∈ m.J', ∀ x ∈ m.V, (pullback.fst f m.fam.g) x = j.1 → x = m.fam.v j :=
  m.second_point' hX hdX

/-- **N2.7 (`χ|V` is birational).** Generic étaleness of `V → X` (char 0) + `second_point` +
`residueField_iso`: the fibre over `η_j` is the single point `v j` with `κ(v j) = κ(η_j)`. -/
theorem chi_birational (hX : NPVar X k f) [IsProper f]
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) :
    IsBirational ((Stacks.Chow.integralComponentAt m.ξ).subschemeι ≫ pullback.fst f m.fam.g) :=
  m.chi_birational' hX hdX

/-- **N2.8 (assembly into `PencilData`).** `C = ` the integral closed subscheme `Z₂` of `Z`,
`V = ` the integral closed subscheme of `X ×_k Z` with generic point `ξ`, `π = p|V` (proper, since
`X` is proper), `c j = z j`, `w j = v j`; discard the finitely many `j` for which `z j` is not a regular
point of the curve `Z₂`. -/
theorem exists_pencilData_of_minimal (hX : NPVar X k f) [IsProper f]
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) :
    ∃ J'' : Set (CodimOne X), J'' ⊆ m.J' ∧ J''.Infinite ∧ Nonempty (PencilData f J'') :=
  m.exists_pencilData_of_minimal' hX hdX

end MinimalFamily

/-- **N2.** From a `Family` and the pairwise-intersection hypothesis to `PencilData`; proved from
N2.1 and the nodes above. -/
theorem exists_pencilData (hX : NPVar X k f) [IsProper f] (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) {B : Set X} (hB : IsCodimTwo B)
    {J : Set (CodimOne X)} (hJ : J.Infinite)
    (hpair : ∀ y ∈ J, ∀ y' ∈ J, y ≠ y' → closure {y.1} ∩ closure {y'.1} ⊆ B)
    (fam : Family f d J) :
    ∃ J' : Set (CodimOne X), J' ⊆ J ∧ J'.Infinite ∧ Nonempty (PencilData f J') := by
  haveI := noetherianSpace_fprod hX fam
  obtain ⟨ξ, J', hJ'J, hJ', hmem, hfin⟩ := exists_minimal_irreducible fam.v hJ
  let m : MinimalFamily f d :=
    { J := J, fam := fam, B := B, isCodimTwo := hB, pairwise := hpair, J' := J',
      subset := hJ'J, infinite := hJ', ξ := ξ, mem := hmem, finite_of_closed := hfin }
  obtain ⟨J'', h1, h2, h3⟩ := m.exists_pencilData_of_minimal hX hdX
  exact ⟨J'', h1.trans hJ'J, h2, h3⟩

end KLOS.Chow

end
