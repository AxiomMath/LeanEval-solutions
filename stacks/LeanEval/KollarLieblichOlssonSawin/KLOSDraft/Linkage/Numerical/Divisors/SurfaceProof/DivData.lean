module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.Data
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.CurveFacts

set_option maxSynthPendingDepth 3

/-!
# Divisor data on the complete-intersection surface

From the three Bertini/intersection-theory inputs of `Data.lean` we build `CISurfaceDivData`:
an ample prime `H_S` on `S` with `O_S(H_S) = (L|_S)^{⊗ a}` for large `a`, the degree comparison,
and the lifting of prime divisors `G ~sa H_S` of `S` to prime divisors `D' ~sa H` of `X`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- The part of a complete-intersection surface `ι : S ⟶ X` that speaks about divisors on `S`
(requires `S` to be integral, locally noetherian, proper over `k`, for `cycleDegree`, `LinEquiv`). -/
structure CISurfaceDivData (d : ℕ) (H : CodimOne X) (D : Fin 2 → CodimOne X)
    {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] (g : S ⟶ Spec (.of k)) [IsProper g]
    (ι : S ⟶ X) (c : Fin 2 → S) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] : Type (u + 1) where
  LS : S.Modules
  [invLS : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 LS]
  HS : CodimOne S
  ampleHS : IsAmpleDiv (primeDiv HS)
  classLS : HasDivClass LS (1 • primeDiv HS)
  /-- the degrees of the curves `C_i = D_i ∩ S` w.r.t. `L_S` are a positive multiple (independent
  of `i`) of the degrees `(L^d · D_i)` -/
  degree_eq : ∃ N : ℕ, 0 < N ∧ ∀ i,
    cycleDegree k g LS (c i) = N * degree k f d L (D i)
  /-- prime divisors `G ~sa H_S` of `S` lift to prime divisors `D' ~sa H` of `X` with `D' ∩ S = G` -/
  liftDiv : ∀ G : CodimOne S, LinSimilarAmple (primeDiv G) (primeDiv HS) →
    ∃ D' : CodimOne X, LinSimilarAmple (primeDiv D') (primeDiv H) ∧
      closure {D'.1} ∩ Set.range ι = ι '' closure {G.1}

variable {e : ℕ} {H : CodimOne X} {D : Fin 2 → CodimOne X} {B : Set X} {L : X.Modules}
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

theorem CISurface.exists_divData (hX : NPVar X k f) (hH : IsAmpleDiv (primeDiv H)) (m : ℕ)
    (hm : 1 ≤ m) (hL : HasDivClass L (m • primeDiv H)) (he : 1 ≤ e)
    (hdX : topologicalKrullDim X = ((e + 2 : ℕ) : WithBot ℕ∞)) (Δ : CISurface e H D B L k f) :
    letI : IsIntegral Δ.I.subscheme := Δ.npvar.isIntegral
    letI : IsLocallyNoetherian Δ.I.subscheme := Δ.npvar.isLocallyNoetherian
    letI : IsProper (Δ.I.subschemeι ≫ f) := Δ.npvar.isProper
    Nonempty (CISurfaceDivData (f := f) (e + 1) H D (Δ.I.subschemeι ≫ f) Δ.I.subschemeι Δ.c L) := by
  letI : IsIntegral Δ.I.subscheme := Δ.npvar.isIntegral
  letI : IsLocallyNoetherian Δ.I.subscheme := Δ.npvar.isLocallyNoetherian
  letI : IsProper (Δ.I.subschemeι ≫ f) := Δ.npvar.isProper
  set ι := Δ.I.subschemeι with hι
  haveI hLι : SheafOfModules.IsInvertible Δ.I.subscheme.presheaf Δ.I.subscheme.ringCatSheaf.2
      ((Scheme.Modules.pullback ι).obj L) :=
    Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback _ L
  obtain ⟨N₀, hN₀, hlift⟩ := Δ.exists_lift hX hH m hm hL he hdX
  have hLamp : Scheme.Modules.IsAmple X L := isAmple_of_hasDivClass hX hH L m hm hL
  have hLιamp := GProofs.isAmple_pullback ι L hLamp
  haveI hA := isInvertible_Nt ((Scheme.Modules.pullback ι).obj L) N₀
  have hAamp := isAmple_Nt _ hLιamp N₀ hN₀
  have hdimS : topologicalKrullDim Δ.I.subscheme = ((1 + 1 : ℕ) : WithBot ℕ∞) := Δ.dim_eq
  obtain ⟨n, HS, P, hP, hn1, hHS, hPeq, hPcls⟩ :=
    exists_prime_of_ample Δ.npvar 1 le_rfl hdimS _ hAamp
  subst hPeq
  refine ⟨{ LS := _
            invLS := hP
            HS := HS
            ampleHS := hHS
            classLS := hPcls
            degree_eq := ?_
            liftDiv := ?_ }⟩
  · refine ⟨n * N₀ * ∏ j, Δ.n j, ?_, fun i => ?_⟩
    · have : 0 < ∏ j, Δ.n j := Finset.prod_pos fun j _ => Δ.hn j
      positivity
    · have h1 := cycleDegree_Nt (k := k) (ι ≫ f) (Nt ((Scheme.Modules.pullback ι).obj L) N₀) n
        (Δ.c i) (Δ.height_c i)
      have h2 := cycleDegree_Nt (k := k) (ι ≫ f) ((Scheme.Modules.pullback ι).obj L) N₀
        (Δ.c i) (Δ.height_c i)
      have h3 := Δ.cycleDegree_restrict i
      refine h1.trans ?_
      rw [h2, h3]
      push_cast
      ring
  · intro G hG
    obtain ⟨e', M', hM'inv, t', he', ⟨iso⟩, hzero⟩ := exists_section_of_linSimilar Δ.npvar HS G hG
      (Nt (Nt ((Scheme.Modules.pullback ι).obj L) N₀) n) 1 le_rfl hPcls
    haveI := hA
    have iso2 := (Nt_Nt_iso (Nt ((Scheme.Modules.pullback ι).obj L) N₀) n e').some
    have iso3 := (Nt_Nt_iso ((Scheme.Modules.pullback ι).obj L) N₀ (n * e')).some
    exact hlift (N₀ * (n * e')) (Nat.le_mul_of_pos_right _ (Nat.mul_pos hn1 he')) G M'
      ⟨iso ≪≫ iso2 ≪≫ iso3⟩ t' hzero

end KLOS

end
