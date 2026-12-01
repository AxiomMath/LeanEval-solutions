module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ConstantField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Gamma
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ProjIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingGeneration
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ClosedPoints
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Dimension
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Ample
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Transport

set_option maxSynthPendingDepth 3

/-!
# Reconstruction from the divisorial structure (KLOS Theorem 1.5.1, infinite fields)

Let `X`, `Y` be normal, irreducible, projective over fields `K`, `L` of characteristic zero, with
`dim X ≥ 2`. A homeomorphism `φ : |X| ≅ |Y|` preserving linear equivalence of Weil divisors is
the underlying map of an isomorphism of schemes. (Book: Chapters 2–4, via 3.1.14, 4.1.3, 4.2.5.)

Assembly (blueprint `A.md`, `book-notes/ch2-4.md` "Proof of Theorem A"):
1. constant fields `κX`, `κY` (`exists_constantField`), so `GoodVariety X κX`, `GoodVariety Y κY`
   (dimension of `Y` by `topologicalKrullDim_homeomorph`);
2. an ample `D₀` on `X` (`exists_isBasisAmple`); `Φ D₀` is ample (`isBasisAmple_map`);
3. a common multiple `d` of the `d₀`'s of `exists_package` (for `D₀` on `X` and `Φ D₀` on `Y`) and
   `exists_generatedInDegreeOne` (on `X` and on `Y`); `D := d • D₀`;
4. `exists_gamma` gives `σ`, `γ`; `exists_iso_of_gamma` gives `iso` matching supports;
5. for a closed point `z`, package (c) gives sections `f` in the sweep with `⋂ supp = {z}`; for them
   `supp (div γ f + m Φ D) = Φ '' supp (div f + m D)` (`exists_gamma`, `Div.supp_map`) and
   `= iso '' supp (div f + m D)`, so `iso z = Φ z`; conclude by `homeomorph_eq_of_closedPoints`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

/-- **Reconstruction from linear equivalence** (Kollár–Lieblich–Olsson–Sawin, *Topological reconstruction theorems for varieties*, Theorem 1.5.1).
For normal projective varieties `X`, `Y` of dimension `≥ 2` over fields of characteristic `0`, a
homeomorphism `φ : X ≃ₜ Y` preserving principal Weil divisors (i.e. linear equivalence) is induced
by an isomorphism of schemes `X ≅ Y`. -/
theorem exists_iso_of_preservesPrincipal (X Y : Scheme.{u}) (K L : Type u)
    [Field K] [Field L] [CharZero K] [CharZero L] [IrreducibleSpace X] [IrreducibleSpace Y]
    (norm_X : IsNormalScheme X) (f : X ⟶ Spec (.of K)) (proj_f : IsProjectiveHom f)
    (norm_Y : IsNormalScheme Y) (g : Y ⟶ Spec (.of L)) (proj_g : IsProjectiveHom g)
    (hdim : 2 ≤ topologicalKrullDim X) (φ : X ≃ₜ Y)
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (hφ : PreservesPrincipal φ) :
    ∃ iso : X ≅ Y, (iso.hom : X → Y) = φ := by
  have hdimY : 2 ≤ topologicalKrullDim Y := topologicalKrullDim_homeomorph φ ▸ hdim
  obtain ⟨κX, _, _, _, hκX⟩ := exists_constantField X norm_X f proj_f
  obtain ⟨κY, _, _, _, hκY⟩ := exists_constantField Y norm_Y g proj_g
  have hGX : GoodVariety X κX := ⟨norm_X, ⟨K, inferInstance, inferInstance, f, proj_f⟩, hκX, hdim⟩
  have hGY : GoodVariety Y κY := ⟨norm_Y, ⟨L, inferInstance, inferInstance, g, proj_g⟩, hκY, hdimY⟩
  obtain ⟨D₀, hD₀⟩ := exists_isAmpleDiv norm_X f proj_f
  have hD₀' : IsBasisAmple Y (D₀.map φ) := isAmpleDiv_map hφ hD₀
  obtain ⟨a, ha, hpX⟩ := exists_package κX hGX hD₀
  obtain ⟨b, hb, hpY⟩ := exists_package κY hGY hD₀'
  obtain ⟨c, hc, hgX⟩ := exists_generatedInDegreeOne κX hGX hD₀
  obtain ⟨c', hc', hgY⟩ := exists_generatedInDegreeOne κY hGY hD₀'
  have ha' : 0 < a := ha
  have hb' : 0 < b := hb
  have hc0 : 0 < c := hc
  have hc0' : 0 < c' := hc'
  obtain ⟨d, hd⟩ : ∃ d, d = a * b * c * c' := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := hd ▸ Nat.succ_le_of_lt (by positivity)
  have hDX : IsBasisAmple X (d • D₀) := hD₀.smul hd1
  have hDY : IsBasisAmple Y ((d • D₀).map φ) := isAmpleDiv_map hφ hDX
  have hPX : ∃ W, Package κX (d • D₀) W := by
    have := hpX (b * c * c') (Nat.succ_le_of_lt (by positivity))
    rwa [show b * c * c' * a = d by rw [hd]; ring] at this
  have hPY : ∃ W, Package κY ((d • D₀).map φ) W := by
    rw [Div.map_smul]
    have := hpY (a * c * c') (Nat.succ_le_of_lt (by positivity))
    rwa [show a * c * c' * b = d by rw [hd]; ring] at this
  have hGenX : GeneratedInDegreeOne κX (d • D₀) := by
    have := hgX (a * b * c') (Nat.succ_le_of_lt (by positivity))
    rwa [show a * b * c' * c = d by rw [hd]; ring] at this
  have hGenY : GeneratedInDegreeOne κY ((d • D₀).map φ) := by
    rw [Div.map_smul]
    have := hgY (a * b * c) (Nat.succ_le_of_lt (by positivity))
    rwa [show a * b * c * c' = d from hd.symm] at this
  obtain ⟨WX, hWX⟩ := hPX
  obtain ⟨WY, hWY⟩ := hPY
  obtain ⟨σ, γ, hγ, hmul, hdiv⟩ :=
    exists_gamma κX κY hGX hGY hφ hDX WX hWX WY hWY hGenX
  obtain ⟨iso, hiso⟩ := exists_iso_of_gamma κX κY hGX hGY hDX hDY hGenX hGenY σ γ hγ hmul
  refine ⟨iso, ?_⟩
  have := locallyOfFiniteType_of_isProjectiveHom proj_f
  have hJ : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hbij : Function.Bijective (iso.hom : X → Y) :=
    iso.hom.homeomorph.bijective
  have hH : (iso.hom.homeomorph : X ≃ₜ Y) = φ := by
    apply homeomorph_eq_of_closedPoints
    intro z hz
    obtain ⟨m₀, hm₀⟩ := hWX.closedPts z hz
    obtain ⟨s, hs, hint⟩ := hm₀ (max m₀ 1) (le_max_left _ _)
    have h1 : ∀ f ∈ s, (iso.hom : X → Y) '' (divisorOf (f : X.functionField) +
        (max m₀ 1) • (d • D₀)).supp
        = φ '' (divisorOf (f : X.functionField) + (max m₀ 1) • (d • D₀)).supp := by
      intro f hf
      rw [hiso _ f (hs f hf).1, ← Div.supp_map, ← hdiv _ (le_max_right _ _) f (hs f hf)]
    have hφb : Function.Bijective (φ : X → Y) := φ.bijective
    have h2 : (iso.hom : X → Y) '' {z} = φ '' {z} := by
      rw [← hint, Set.image_iInter hbij, Set.image_iInter hφb]
      refine Set.iInter_congr fun f => ?_
      rw [Set.image_iInter hbij, Set.image_iInter hφb]
      exact Set.iInter_congr fun hf => h1 f hf
    simpa using h2
  ext z
  simpa using congrArg (fun e : X ≃ₜ Y => e z) hH

end KLOS

end
