module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.LiftCurve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.CurveGenProofs.Geo
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.CurveGenProofs.Translate
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianMv

set_option maxSynthPendingDepth 3

/-!
# The curve lift for a finite scheme not contained in the curve (book 7.5.15, generalized)

`Lift.exists_lift_core_curve` requires the finite scheme `T` to map into the curve `C`.  Its proof
only uses `T` through the closed immersion `T → X`; the only place where `T ⊂ C` is used is the
Hilbert-irreducibility leaf `exists_hilbert_member` (H5).  We state its generalization to an
arbitrary finite closed subscheme `U ⊂ X` (the argument is unchanged: the traces on `C` of the
lifts of `τ` form the affine system `a₀ + (sections vanishing on U ∩ C)`) and rerun the assembly.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.SLE

open KLOS.Bertini KLOS.Link.Lift

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- **H5, general form** (SORRIED leaf: Hilbert irreducibility for the hyperplane sections of the
curve `C` embedded by the system of sections vanishing on `U`; same statement as
`Lift.exists_hilbert_member` with `T ⊂ C` replaced by an arbitrary closed subscheme `U ⊂ X`).

Proof plan (not yet formalized).  (1) Algebra: `k` Hilbertian ⇒ for `N ≥ 1` and a nonempty Zariski
open `D ⊂ kᴺ`, every thin set `Θ ⊂ kᴺ` leaves `D \ Θ` nonempty (Lang, *Fundamentals of Diophantine
geometry* Ch. 9 Prop. 3.3 / Fried–Jarden 13.4: Hilbertian is equivalent to the multivariable
statement with dense complement of thin sets; only the one-variable `IsHilbertian` is currently in
`KLOSDraft/Arithmetic`).  (2) Geometry: for `m ≫ 0`, `φ : C → ℙ(Vᵛ)`, `V = ker(resLin ι)|_C ⊕ k a₀`
(sections of `L^m|_C` vanishing on `U ∩ C`, which for `m ≫ 0` is base-point free off `U ∩ C`), is
generically finite onto a curve in `ℙᴺ`; the hyperplane sections `φ⁻¹(H)` for `H` in the generic
member form a family over `(ℙᴺ)ᵛ` whose generic fibre is geometrically irreducible of degree `d`, and
irreducibility of the fibre at a `k`-point outside a thin set follows from (1) applied to the
function field of a Galois closure (Fried–Jarden 13.1.x).  A single closed point `c` then occurs
because `C ∩ Z(s)` is irreducible and reduced for general `s`. -/
theorem exists_hilbert_member_gen [IsProper f] (hk : IsHilbertian k) (h : NPVar X k f)
    (L : X.Modules) [IsInvertibleModule X L] (hL : IsAmple X L) (C : Set X)
    (hC : IsClosed C ∧ IsIrreducible C) (hCdim : topologicalKrullDim C = 1)
    {U : Scheme.{u}} (ι : U ⟶ X) [IsClosedImmersion ι] [IsFinite (ι ≫ f)] :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ a₀ : Stacks.Bertini.globalSections k f (tensorPowModule X L m),
      (∀ y : U, ι y ∈ Stacks.Ample.nonvanishingLocus _ (secA a₀)) →
      ∀ P : Stacks.Bertini.globalSections k f (tensorPowModule X L m) → Prop,
        IsGeneral (k := k)
          (V := (LinearMap.ker (resLin (f := f) ι (tensorPowModule X L m)) ⊔
            Submodule.span k {a₀} : Submodule k _)) (fun v => P v) →
        (∀ c : k, c ≠ 0 → ∀ v, P v → P (c • v)) →
        ∃ w ∈ LinearMap.ker (resLin (f := f) ι (tensorPowModule X L m)),
          P (a₀ + w) ∧ ∃ c : X, C ∩ KLOS.Bertini.zeroLocus (tensorPowModule X L m)
            (secA (a₀ + w)) = {c} := by
  haveI := h.charZero
  obtain ⟨m₀, hm₀⟩ := Gen.exists_family_geo h L hL C hC hCdim ι
  refine ⟨m₀, fun m hm a₀ hnv P hgen hsc => ?_⟩
  obtain ⟨Φ, G, hΦ, hd, hG, hspec⟩ := hm₀ m hm a₀ hnv
  obtain ⟨G₁, hG₁, hP⟩ := Gen.exists_poly_of_isGeneral_translate
    (LinearMap.ker (resLin (f := f) ι (tensorPowModule X L m))) a₀
    (Module.finBasis k ↥(LinearMap.ker (resLin (f := f) ι (tensorPowModule X L m)))) P hgen hsc
  obtain ⟨a, ha, hirr⟩ := @hilbert_mv _ _ h.charZero hk _ Φ hΦ hd (G * G₁) (mul_ne_zero hG hG₁)
  rw [map_mul] at ha
  have hmem : ∑ i, a i • ((Module.finBasis k
      ↥(LinearMap.ker (resLin (f := f) ι (tensorPowModule X L m))) i :
        ↥(LinearMap.ker (resLin (f := f) ι (tensorPowModule X L m)))) :
          Stacks.Bertini.globalSections k f (tensorPowModule X L m)) ∈
      LinearMap.ker (resLin (f := f) ι (tensorPowModule X L m)) :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Module.finBasis k _ i).2)
  exact ⟨_, hmem, hP a (right_ne_zero_of_mul ha), hspec a (left_ne_zero_of_mul ha) hirr⟩

theorem exists_goodLift_curve_gen {n r : ℕ} [IsIntegral X] [IsLocallyNoetherian X]
    (h : Hr X k f n r)
    (hk : IsHilbertian k) (L : X.Modules) [IsInvertibleModule X L] (hL : IsAmple X L)
    (S : Set X) (hS : S.Finite) (C : Set X) (hC : IsClosed C ∧ IsIrreducible C)
    (hCdim : topologicalKrullDim C = 1) {U : Scheme.{u}} (ι : U ⟶ X) [IsClosedImmersion ι]
    [IsFinite (ι ≫ f)] (hdisj : Disjoint S (Set.range ι)) (Ws : Set (Set X)) (hWs : Ws.Finite)
    (hW : ∀ W ∈ Ws, IsClosed W ∧ IsIrreducible W ∧ (2 : WithBot ℕ∞) ≤ topologicalKrullDim W) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ τ : SecAlong ι L m,
      Stacks.Ample.nonvanishingLocus _ τ = Set.univ →
      ∃ (H : CodimOne X) (s : Γ(tensorPowModule X L m, ⊤)),
        IsGoodLift L ι m τ S Ws H s ∧ IsIrreducible (C ∩ PD H) := by
  haveI := h.np.isProper
  haveI := h.np.charZero
  obtain ⟨m₁, hm₁⟩ := serre_surjective h.np L hL ι
  obtain ⟨m₂, hm₂⟩ := serre_generated h.np L hL ι
  obtain ⟨m₃, hm₃⟩ := exists_hilbert_member_gen hk h.np L hL C hC hCdim ι
  refine ⟨max (max (max m₁ m₂) m₃) 1, fun m hm τ hτ => ?_⟩
  have hm1 : m₁ ≤ m := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hm
  have hm2 : m₂ ≤ m := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hm
  have hm4 : m₃ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm3 : 0 < m := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hm)
  obtain ⟨s₀, hs₀⟩ := hm₁ m hm1 τ
  have hMamp : Scheme.Modules.IsAmple X (tensorPowModule X L m) :=
    (Stacks.AmpleBridge.isAmple_iff_isAmple X _).1 (isAmple_tensorPowModule L hL hm3)
  have hnv : ∀ y : U, ι y ∈ Stacks.Ample.nonvanishingLocus (tensorPowModule X L m)
      (secA (k := k) (f := f) s₀) := by
    intro y
    have hy : y ∈ Stacks.Ample.nonvanishingLocus _ τ := by rw [hτ]; trivial
    rw [← hs₀, nonvanishingLocus_pullbackGlobalSections] at hy
    exact hy
  let a₀ : Stacks.Bertini.globalSections k f (tensorPowModule X L m) := s₀
  obtain ⟨s, hs, hs0, hirr, hdS, hWI, hc⟩ := exists_good_member h (tensorPowModule X L m) hMamp
    ι a₀ (hm₂ m hm2) hnv S hS Ws hWs hW
    (fun s => ∃ c : X, C ∩ KLOS.Bertini.zeroLocus (tensorPowModule X L m) s = {c})
    (fun P hP hsc => hm₃ m hm4 a₀ hnv P hP hsc)
  obtain ⟨H, hH⟩ := exists_codimOne_of_irreducible _ s hs0 hirr
  refine ⟨H, s, ⟨hs.trans hs₀, hH, ?_, ?_⟩, ?_⟩
  · rw [← hH]; exact hdS
  · intro W hWm; rw [← hH]; exact hWI W hWm
  · obtain ⟨c, hc⟩ := hc
    have : C ∩ PD H = {c} := by
      rw [← hH, compl_nonvanishingLocus_eq]
      exact hc
    rw [this]; exact isIrreducible_singleton

end KLOS.Link.SLE

end
