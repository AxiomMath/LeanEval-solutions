module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Reduction.VanishAt
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Pencil
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Geometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Ratio
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Dim3.ContractSch

set_option maxSynthPendingDepth 3

/-!
# No contracted divisors over a general point (dim3, step C)

Let `e₀,e₁,e₂` span a mobile net `V` on an integral `k`-scheme of finite type, with ratios
`x = e₁/e₀`, `y = e₂/e₀` algebraically independent.  A codimension-one point `z` lies in
`Z(e₁ - a e₀) ∩ Z(e₂ - b e₀)` iff `z` is a divisor contracted by `X ⇢ ℙ²` to `(a,b)`.
Such points occur only over a proper closed subset of the `(a,b)`-plane.

Proof (generic flatness): `k[x,y] → Γ(U_j)` for finitely many affine opens `U_j` covering
`X ∖ Z(e₀)`; by generic freeness there is `0 ≠ G ∈ k[x,y]` with `Γ(U_j)_G` free over `k[x,y]_G`.
If `G(a,b) ≠ 0` and `z ∈ U_j` is a codimension-one point as above, the prime of `z` contracts to
the maximal ideal `(x-a, y-b)` of height `2` (`G ∉ (x-a,y-b)`), and the local map
`k[x,y]_{(x-a,y-b)} → O_{X,z}` is flat local, so `dim O_{X,z} ≥ 2` (going down), contradicting
`dim O_{X,z} = 1`.  Points `z ∈ Z(e₀)` are excluded by mobility.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Dim3

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

/-- A quasi-compact open of a scheme is covered by finitely many affine opens contained in it. -/
theorem exists_finite_affine_cover [IsLocallyNoetherian X] [CompactSpace X] (W : X.Opens) :
    ∃ s : Finset {U : X.Opens // IsAffineOpen U ∧ U ≤ W}, ∀ z ∈ W, ∃ U ∈ s, z ∈ U.1 := by
  haveI : IsNoetherian X := (isNoetherian_iff X).2 ⟨inferInstance, inferInstance⟩
  have hW : IsCompact (W : Set X) := TopologicalSpace.NoetherianSpace.isCompact _
  obtain ⟨t, ht⟩ := hW.elim_finite_subcover
    (fun i : {U : X.Opens // IsAffineOpen U ∧ U ≤ W} => (i.1 : Set X)) (fun i => i.1.2) (by
      intro z hz
      obtain ⟨U, hU, hzU, hUW⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1
        (Scheme.isBasis_affineOpens X) hz
      exact Set.mem_iUnion.2 ⟨⟨U, hU, hUW⟩, hzU⟩)
  refine ⟨t, fun z hz => ?_⟩
  have := ht hz
  simp only [Set.mem_iUnion] at this
  obtain ⟨i, hi, hzi⟩ := this
  exact ⟨i, hi, hzi⟩

/-- If the sections `e₀, e₁ - a e₀, e₂ - b e₀` of a net spanning a mobile system all vanish at a
codimension-one point `z`, we get a contradiction when `e₀` vanishes at `z`. -/
theorem false_of_zero_mem_locus (V : LinSys f L) (hmob : IsMobile V) (e : Fin 3 → V)
    (hspan : Submodule.span k (Set.range e) = ⊤) (z : KLOS.CodimOne X) (a b : k)
    (h0 : z.1 ∈ locus (e 0)) (h1 : z.1 ∈ locus (e 1 - a • e 0))
    (h2 : z.1 ∈ locus (e 2 - b • e 0)) : False := by
  let S : Submodule k V := (Red.vanishAt f (L := L) z.1).comap V.subtype
  have hmem : ∀ v : V, v ∈ S ↔ z.1 ∈ locus v := fun v => Red.mem_vanishAt_iff f z.1 v.1
  have m0 : e 0 ∈ S := (hmem _).2 h0
  have m1 : e 1 ∈ S := by
    have := S.add_mem ((hmem _).2 h1) (S.smul_mem a m0)
    simpa using this
  have m2 : e 2 ∈ S := by
    have := S.add_mem ((hmem _).2 h2) (S.smul_mem b m0)
    simpa using this
  have hspan' : (⊤ : Submodule k V) ≤ S := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact m0
    · exact m1
    · exact m2
  obtain ⟨s, hs, hz⟩ := hmob z
  exact hz ((hmem ⟨s, hs⟩).1 (hspan' Submodule.mem_top))

/-- The image of a scalar in `Γ(X, ⊤)`. -/
def baseSec (f : X ⟶ Spec (.of k)) (c : k) : Γ(X, ⊤) := Stacks.Bertini.baseRingHom k f c

open Stacks.ProjectiveFromSections in
/-- The ratio `e_i / e₀`, a section of `𝒪_X` over the nonvanishing locus of `e₀`. -/
def rho (V : LinSys f L) (e : Fin 3 → V) (i : Fin 3) : Γ(X, nvOpen L (sec (e 0))) :=
  div (sec (e 0)) le_rfl (resT _ (sec (e i)))

open Stacks.ProjectiveFromSections in
/-- On the nonvanishing locus of `e₀`, a point of `Z(e_i - c e₀)` is a point where
`ρ_i - c` is not a unit. -/
theorem not_isUnit_of_mem_locus (V : LinSys f L) (e : Fin 3 → V) (i : Fin 3) (c : k)
    {U : X.Opens} (hU : U ≤ nvOpen L (sec (e 0))) {z : X} (hz : z ∈ U)
    (hloc : z ∈ locus (e i - c • e 0)) :
    letI := sectionsAlgebra f U
    ¬ IsUnit ((X.presheaf.germ U z hz).hom (resO hU (rho V e i) - algebraMap k Γ(X, U) c)) := by
  letI := sectionsAlgebra f U
  have hcl : Stacks.SectionExtension.resTop U (sec (e i - c • e 0)) =
      (resO hU (rho V e i) - algebraMap k Γ(X, U) c) • Stacks.SectionExtension.resTop U (sec (e 0)) := by
    have hs : sec (e i - c • e 0) = sec (e i) - (baseSec f c) • sec (e 0) := rfl
    have hr : ∀ s : Γ(L, ⊤), Stacks.SectionExtension.resTop U s = resT U s := fun s => rfl
    have hsub : ∀ s t : Γ(L, ⊤), resT U (s - t) = resT U s - resT U t := fun s t => map_sub _ _ _
    rw [hs, hr, hr, sub_smul, hsub]
    have h1 : resO hU (rho V e i) • resT U (sec (e 0)) = resT U (sec (e i)) := by
      have := congrArg (resM hU) (div_smul (sec (e 0)) (le_refl (nvOpen L (sec (e 0))))
        (resT (nvOpen L (sec (e 0))) (sec (e i))))
      rwa [resM_smul, resM_resT, resM_resT] at this
    have h2 : algebraMap k Γ(X, U) c • resT U (sec (e 0)) =
        resT U ((baseSec f c) • sec (e 0)) := by
      have := resM_smul (L := L) (le_top : U ≤ ⊤) (baseSec f c) (sec (e 0))
      exact this.symm
    rw [h1, h2]
  have := Stacks.AmpleAffineAvoidance.mem_nonvanishingLocus_iff_isUnit_of_smul
    (M := L) (a := sec (e 0)) (t := sec (e i - c • e 0)) (U := U) hU hcl hz
  rw [← this]
  have h := (Jouanolou.Ratio.mem_zeroLocus_iff (L := L) (sec (e i - c • e 0)) z).1 hloc
  exact h

open Stacks.ProjectiveFromSections in
/-- The germ at the generic point of `e_i / e₀` is the given ratio. -/
theorem germ_rho [IsIntegral X] (V : LinSys f L) (e : Fin 3 → V)
    (hη : genericPoint X ∉ zeroLocus L (sec (e 0))) (i : Fin 3) (x : X.functionField)
    (hx : Jouanolou.IsRatio (L := L) (sec (e 0)) (sec (e i)) x)
    (hW : genericPoint X ∈ nvOpen L (sec (e 0))) :
    (X.presheaf.germ (nvOpen L (sec (e 0))) (genericPoint X) hW).hom (rho V e i) = x := by
  have hrat : Jouanolou.IsRatio (L := L) (sec (e 0)) (sec (e i))
      ((X.presheaf.germ (nvOpen L (sec (e 0))) (genericPoint X) hW).hom (rho V e i)) :=
    ⟨_, hW, rho V e i, div_smul (sec (e 0)) le_rfl (resT _ (sec (e i))), rfl⟩
  exact Jouanolou.IsRatio.unique hη hrat hx

theorem exists_poly_no_contracted_divisor [IsIntegral X] [LocallyOfFiniteType f] [CompactSpace X]
    (V : LinSys f L) (hmob : IsMobile V) (e : Fin 3 → V)
    (hspan : Submodule.span k (Set.range e) = ⊤)
    (hη : genericPoint X ∉ zeroLocus L (sec (e 0)))
    (x y : X.functionField)
    (hx : letI := KLOS.functionFieldAlgebra f; Jouanolou.IsRatio (L := L) (sec (e 0)) (sec (e 1)) x)
    (hy : letI := KLOS.functionFieldAlgebra f; Jouanolou.IsRatio (L := L) (sec (e 0)) (sec (e 2)) y)
    (hxy : letI := KLOS.functionFieldAlgebra f; AlgebraicIndependent k ![x, y]) :
    ∃ G : MvPolynomial (Fin 2) k, G ≠ 0 ∧ ∀ a b : k, MvPolynomial.eval ![a, b] G ≠ 0 →
      ∀ z : KLOS.CodimOne X,
        ¬ (z.1 ∈ locus (e 1 - a • e 0) ∧ z.1 ∈ locus (e 2 - b • e 0)) := by
  classical
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI := KLOS.functionFieldAlgebra f
  set W := Stacks.ProjectiveFromSections.nvOpen L (sec (e 0)) with hWdef
  have hηW : genericPoint X ∈ W := by
    by_contra h
    exact hη ((Jouanolou.Ratio.mem_zeroLocus_iff _ _).2 h)
  obtain ⟨s, hs⟩ := exists_finite_affine_cover (X := X) W
  have key : ∀ U : {U : X.Opens // IsAffineOpen U ∧ U ≤ W}, ∃ G : MvPolynomial (Fin 2) k, G ≠ 0 ∧
      ∀ a b : k, MvPolynomial.eval (![a, b] : Fin 2 → k) G ≠ 0 →
      ∀ (z : X) (hz : z ∈ U.1), letI := sectionsAlgebra f U.1
        ¬ IsUnit ((X.presheaf.germ U.1 z hz).hom
          (Stacks.ProjectiveFromSections.resO U.2.2 (rho V e 1) - algebraMap k Γ(X, U.1) a)) →
        ¬ IsUnit ((X.presheaf.germ U.1 z hz).hom
          (Stacks.ProjectiveFromSections.resO U.2.2 (rho V e 2) - algebraMap k Γ(X, U.1) b)) →
        (2 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk z) := by
    intro U
    by_cases hηU : genericPoint X ∈ U.1
    · refine exists_poly_stalk_dim_ge_two f U.2.1 hηU _ _ ?_
      have h1 : (X.presheaf.germ U.1 (genericPoint X) hηU).hom
          (Stacks.ProjectiveFromSections.resO U.2.2 (rho V e 1)) = x := by
        rw [Jouanolou.Ratio.germ_resO U.2.2 _ hηU]
        exact germ_rho V e hη 1 x hx hηW
      have h2 : (X.presheaf.germ U.1 (genericPoint X) hηU).hom
          (Stacks.ProjectiveFromSections.resO U.2.2 (rho V e 2)) = y := by
        rw [Jouanolou.Ratio.germ_resO U.2.2 _ hηU]
        exact germ_rho V e hη 2 y hy hηW
      rw [h1, h2]
      exact hxy
    · refine ⟨1, one_ne_zero, fun a b _ z hz => ?_⟩
      exact absurd ((genericPoint_specializes z).mem_open U.1.2 hz) hηU
  choose G hG0 hG using key
  refine ⟨∏ U ∈ s, G U, Finset.prod_ne_zero_iff.2 fun U _ => hG0 U, fun a b hab z ⟨h1, h2⟩ => ?_⟩
  by_cases hzW : z.1 ∈ W
  · obtain ⟨U, hUs, hzU⟩ := hs z.1 hzW
    have hGU : MvPolynomial.eval (![a, b] : Fin 2 → k) (G U) ≠ 0 := by
      rw [map_prod] at hab
      exact (Finset.prod_ne_zero_iff.1 hab) U hUs
    have := hG U a b hGU z.1 hzU (not_isUnit_of_mem_locus V e 1 a U.2.2 hzU h1)
      (not_isUnit_of_mem_locus V e 2 b U.2.2 hzU h2)
    rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight, z.2] at this
    exact absurd this (by norm_num)
  · exact false_of_zero_mem_locus V hmob e hspan z a b
      ((Jouanolou.Ratio.mem_zeroLocus_iff _ _).2 hzW) h1 h2

end KLOS.Bertini.Dim3

end
