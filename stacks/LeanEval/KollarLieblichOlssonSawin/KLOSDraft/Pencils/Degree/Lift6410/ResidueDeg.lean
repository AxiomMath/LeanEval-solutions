module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Step.Curves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RDGeom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RDZero
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RDDominant

set_option maxSynthPendingDepth 3

/-!
# `exists_residueDeg` (book 6.4.2 / 6.2.6 / 6.2.4) from two geometric nodes

Let `C' ` be the parameter curve of the pencil (a normal projective curve with function field `F`),
`λ_D ∈ C'` the closed point below the member `D` and `e_D = [κ(λ_D) : k]`.  For a curve `C` missing
the base locus, `C → C'` is a finite morphism (or constant, if `C` lies in a fibre) and for almost
all `D` (unramified, `char 0`): `Σ_{w ∈ C ∩ D} [κ(w):k] = e_D · deg(C/C')` while
`tDeg C = deg(C/C')` by 6.2.4.  This is split into

* `exists_refCurve_residueDeg` (proved): `e_D` and ONE reference curve `c₀` with
  `0 < tDeg c₀ < ∞` and `Phi(D, c₀) = e_D · tDeg c₀` for almost all `D`; `e_D ≥ 1`, and `e_D ≤ E`
  for infinitely many `D` (a finite map `C' → ℙ¹` of degree `E` and the infinitely many `k`-points
  of `ℙ¹`, `k` infinite);
* `phi_ratio` (proved): for two curves `c, c'` missing `B` with `0 < tDeg < ∞`, the ratio
  `Phi(D, c) / tDeg c` is independent of the curve for almost all `D`;
* `phi_zero_of_tDeg_zero` (PROVED, topological): if `tDeg c = 0` then `Phi(D, c) = 0` for almost
  all `D`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410.RD

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- (proved) a residue-degree function `e` and a reference curve. -/
theorem exists_refCurve_residueDeg (hX : NPVar X k f) (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L)
    (𝒟 : Set (Set (CodimOne X))) (hQ : IsQCartierPencilCof f 𝒟) (B : Set X)
    (hB : IsTPencilWith 𝒟 B) :
    ∃ (e : 𝒟 → ℕ) (c₀ : X), (∀ D, 1 ≤ e D) ∧ (∃ E : ℕ, {D | e D ≤ E}.Infinite) ∧
      IsCurvePt c₀ ∧ Disjoint (closure {c₀}) B ∧ 0 < tDeg 𝒟 c₀ ∧ tDeg 𝒟 c₀ ≠ ⊤ ∧
      ∃ Ex : Set 𝒟, Ex.Finite ∧ ∀ D : 𝒟, D ∉ Ex →
        Phi k f L D.1 c₀ = (e D : ℝ) * ((tDeg 𝒟 c₀).toNat : ℝ) := by
  haveI := isNormal_of_isNormalScheme hX.normal
  obtain ⟨F, hFtr, hFc, h𝒟, -⟩ := id hQ
  have hF : PencilField.IsPencil f F := hFtr
  obtain ⟨P⟩ := P648.TDeg.exists_pencilCurve hX F hF
  have hBe := P648.TDeg.eq_pBase_of_isTPencilWith hX F hF hFc 𝒟 h𝒟 B hB
  subst hBe
  subst h𝒟
  haveI : CharZero k := hX.charZero
  haveI := P.isProper
  haveI := P.isIntegral
  haveI := P.isLocallyNoetherian
  obtain ⟨E, hE⟩ := RDG.exists_bounded_closed_points P.gΓ P.dim_eq
  have hinf : (Set.univ : Set (pTPencil f F)).Infinite :=
    (RDG.infinite_members_bounded hX hF P E hE).mono (Set.subset_univ _)
  obtain ⟨c₀, hc₀, hcB, hpos0⟩ := RDD.exists_posTDeg_curve hX d hdX L hL _ hQ _ hB hinf
  have htD := P648.TDeg.tDeg_eq_degC hX hF hFc P _ rfl c₀ hc₀ hcB
  have hpos : 0 < P.degC c₀ hc₀ hcB := by rw [htD] at hpos0; exact_mod_cast hpos0
  have hdom : IsDominant (P.curveMap c₀ hc₀ hcB) := by
    by_contra hnd
    rw [P.degC_of_not_dominant c₀ hc₀ hcB hnd] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨Ex, hEx, hphi⟩ := RDG.phi_eq_of_dominant hX hF hFc P L c₀ hc₀ hcB hdom
  refine ⟨RDG.eOf P, c₀, RDG.one_le_eOf P, ⟨E, RDG.infinite_members_bounded hX hF P E hE⟩, hc₀, hcB,
    ?_, ?_, Ex, hEx, fun D hD => ?_⟩
  · rw [htD]; exact_mod_cast hpos
  · rw [htD]; exact ENat.coe_ne_top _
  · rw [hphi D hD, htD]; simp

/-- (proved) `Phi(D, ·) / tDeg` is independent of the curve, for almost all `D`. -/
theorem phi_ratio (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L)
    (𝒟 : Set (Set (CodimOne X))) (hQ : IsQCartierPencilCof f 𝒟) (B : Set X)
    (hB : IsTPencilWith 𝒟 B) (c c' : X) (hc : IsCurvePt c) (hcB : Disjoint (closure {c}) B)
    (hc' : IsCurvePt c') (hcB' : Disjoint (closure {c'}) B)
    (h0 : 0 < tDeg 𝒟 c) (h0' : 0 < tDeg 𝒟 c') (ht : tDeg 𝒟 c ≠ ⊤) (ht' : tDeg 𝒟 c' ≠ ⊤) :
    ∃ Ex : Set 𝒟, Ex.Finite ∧ ∀ D : 𝒟, D ∉ Ex →
      Phi k f L D.1 c * ((tDeg 𝒟 c').toNat : ℝ) = Phi k f L D.1 c' * ((tDeg 𝒟 c).toNat : ℝ) := by
  haveI := isNormal_of_isNormalScheme hX.normal
  obtain ⟨F, hFtr, hFc, h𝒟, -⟩ := hQ
  have hF : PencilField.IsPencil f F := hFtr
  obtain ⟨P⟩ := P648.TDeg.exists_pencilCurve hX F hF
  have hBe := P648.TDeg.eq_pBase_of_isTPencilWith hX F hF hFc 𝒟 h𝒟 B hB
  subst hBe
  have htD := P648.TDeg.tDeg_eq_degC hX hF hFc P 𝒟 h𝒟 c hc hcB
  have htD' := P648.TDeg.tDeg_eq_degC hX hF hFc P 𝒟 h𝒟 c' hc' hcB'
  have hdom : ∀ (c : X) (hc : IsCurvePt c) (hcB : Disjoint (closure {c}) (pBase f F)),
      0 < P.degC c hc hcB → IsDominant (P.curveMap c hc hcB) := by
    intro c hc hcB h
    by_contra hnd
    rw [P.degC_of_not_dominant c hc hcB hnd] at h
    exact lt_irrefl _ h
  have hd := hdom c hc hcB (by rw [htD] at h0; exact_mod_cast h0)
  have hd' := hdom c' hc' hcB' (by rw [htD'] at h0'; exact_mod_cast h0')
  subst h𝒟
  obtain ⟨Ex, hEx, hphi⟩ := RDG.phi_eq_of_dominant hX hF hFc P L c hc hcB hd
  obtain ⟨Ex', hEx', hphi'⟩ := RDG.phi_eq_of_dominant hX hF hFc P L c' hc' hcB' hd'
  refine ⟨Ex ∪ Ex', hEx.union hEx', fun D hD => ?_⟩
  simp only [Set.mem_union, not_or] at hD
  rw [hphi D hD.1, hphi' D hD.2, htD, htD']
  simp only [ENat.toNat_coe]
  ring

/-- `exists_residueDeg` from the two nodes. -/
theorem exists_residueDeg_of_nodes (hX : NPVar X k f) (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L)
    (𝒟 : Set (Set (CodimOne X))) (hQ : IsQCartierPencilCof f 𝒟) (B : Set X)
    (hB : IsTPencilWith 𝒟 B) :
    ∃ e : 𝒟 → ℕ, (∀ D, 1 ≤ e D) ∧ (∃ E : ℕ, {D | e D ≤ E}.Infinite) ∧
      ∀ c : X, IsCurvePt c → Disjoint (closure {c}) B → tDeg 𝒟 c ≠ ⊤ →
        ∃ Ex : Set 𝒟, Ex.Finite ∧ ∀ D : 𝒟, D ∉ Ex →
          Phi k f L D.1 c = (e D : ℝ) * ((tDeg 𝒟 c).toNat : ℝ) := by
  obtain ⟨e, c₀, he1, hE, hc₀, hc₀B, h0pos, h0top, Ex0, hEx0, hphi0⟩ :=
    exists_refCurve_residueDeg hX d hdX L hL 𝒟 hQ B hB
  refine ⟨e, he1, hE, fun c hc hcB htop => ?_⟩
  rcases (bot_le : (0 : ℕ∞) ≤ tDeg 𝒟 c).eq_or_lt with h | hpos
  · obtain ⟨Ex, hEx, hz⟩ := phi_zero_of_tDeg_zero hX L 𝒟 B hB c hc hcB h.symm
    refine ⟨Ex, hEx, fun D hD => ?_⟩
    rw [hz D hD, ← h]; simp
  · obtain ⟨Ex1, hEx1, hr⟩ := phi_ratio hX d hdX L hL 𝒟 hQ B hB c c₀ hc hcB hc₀ hc₀B hpos
      h0pos htop h0top
    refine ⟨Ex0 ∪ Ex1, hEx0.union hEx1, fun D hD => ?_⟩
    simp only [Set.mem_union, not_or] at hD
    have h1 := hr D hD.2
    rw [hphi0 D hD.1] at h1
    have hT0 : (0 : ℝ) < ((tDeg 𝒟 c₀).toNat : ℝ) := by
      have : 0 < (tDeg 𝒟 c₀).toNat := ENat.toNat_pos h0pos.ne' h0top
      exact_mod_cast this
    apply mul_right_cancel₀ hT0.ne'
    rw [h1]; ring

end KLOS.Lift6410.RD

end
