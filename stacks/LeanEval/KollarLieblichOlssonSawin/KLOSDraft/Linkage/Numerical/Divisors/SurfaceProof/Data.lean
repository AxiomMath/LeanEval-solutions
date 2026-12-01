module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.Helpers
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.TensorPow
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.Cut
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.Transfer
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.LiftAssembly

set_option maxSynthPendingDepth 3

/-!
# Bertini input for C-8.9.6 (1) ⇒ (2), case `d ≥ 2`: a general complete-intersection surface

`CISurface e H D B L k f` bundles the geometric output of Bertini (book 10.1.2, 10.1.15, 10.1.16):
a closed subscheme `S = I.subscheme = Z(t_1) ∩ ⋯ ∩ Z(t_e) ⊂ X` (`e = d - 1`, `t_j ∈ Γ(L^{n_j})`
with prime zero divisors `s_j ~sa H`; the scheme-theoretic intersection is reduced), which is an
`NPVar` surface, meets `B` in finitely many points, and meets the prime divisors `D_i` in
reduced irreducible curves `C_i = D_i ∩ S`.

Three further proved statements about such a surface (`exists_ciSurface`,
`CISurface.cycleDegree_restrict`, `CISurface.exists_lift`) are the external inputs; the rest is
assembled in `DivData.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- **Geometric data (book 10.1.2, 10.1.15, 10.1.16).** -/
structure CISurface (e : ℕ) (H : CodimOne X) (D : Fin 2 → CodimOne X) (B : Set X)
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) [IsProper f] : Type (u + 1) where
  /-- the ideal sheaf of `S` -/
  I : X.IdealSheafData
  npvar : NPVar I.subscheme k (I.subschemeι ≫ f)
  dim_eq : topologicalKrullDim I.subscheme = ((2 : ℕ) : WithBot ℕ∞)
  /-- the prime divisors `H_j = Z(t_j)`, `~sa H` -/
  s : Fin e → CodimOne X
  hs : ∀ j, LinSimilarAmple (primeDiv (s j)) (primeDiv H)
  range_eq : Set.range I.subschemeι = ⋂ j, closure {(s j).1}
  /-- `H_j = Z(t_j)` with `t_j ∈ Γ(X, L^{n_j})` -/
  n : Fin e → ℕ
  hn : ∀ j, 1 ≤ n j
  M : Fin e → X.Modules
  [invM : ∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M j)]
  hM : ∀ j, Nonempty (M j ≅ Nt L (n j))
  t : ∀ j, Γ(M j, ⊤)
  hz : ∀ j, zeroSupp (M j) (t j) = closure {(s j).1}
  /-- `S` is the (reduced) scheme-theoretic intersection of the `Z(t_j)` -/
  hI : I = KLOS.Bertini.cut ⊥ M t
  finite_B : (I.subschemeι ⁻¹' B).Finite
  c : Fin 2 → I.subscheme
  height_c : ∀ i, height (c i) = 1
  image_c : ∀ i, I.subschemeι '' closure {c i} = Set.range I.subschemeι ∩ closure {(D i).1}
  /-- `S ∩ D_i` is the reduced integral curve `C_i` (scheme-theoretically) -/
  inter_eq : ∀ i, (Stacks.Chow.integralComponentAt (D i).1).comap I.subschemeι =
    Stacks.Chow.integralComponentAt (c i)
  /-- the successive intersections `D_i ∩ Z(t_1) ∩ ⋯ ∩ Z(t_j)` are integral of dimension
  `e + 1 - j` (Bertini 10.1.16, irreducibility and reducedness) ... -/
  chain_integral : ∀ i (j : ℕ), j ≤ e →
    IsIntegral (cutUpTo (Stacks.Chow.integralComponentAt (D i).1) M t j).subscheme
  chain_dim : ∀ i (j : ℕ), j ≤ e →
    topologicalKrullDim (cutUpTo (Stacks.Chow.integralComponentAt (D i).1) M t j).subscheme =
      ((e + 1 - j : ℕ) : WithBot ℕ∞)
  /-- ... and the last one is the curve `C_i` -/
  chain_end : ∀ i, cutUpTo (Stacks.Chow.integralComponentAt (D i).1) M t e =
    Stacks.Chow.integralComponentAt (I.subschemeι (c i))

variable {e : ℕ} {H : CodimOne X} {D : Fin 2 → CodimOne X} {B : Set X} {L : X.Modules}
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

/-- **Restriction of intersection numbers.**  For the reduced proper intersection
`C_i = D_i ∩ Z(t_1) ∩ ⋯ ∩ Z(t_e)`: `(L|_S · C_i)_S = (M_1 ⋯ M_e · L · D_i)_X = ∏ n_j (L^{e+1} · D_i)`
(Stacks 0BEU iterated; reducedness gives all multiplicities `1`).  EXTERNAL (intersection theory). -/
theorem CISurface.cycleDegree_restrict (Δ : CISurface e H D B L k f)
    [SheafOfModules.IsInvertible Δ.I.subscheme.presheaf Δ.I.subscheme.ringCatSheaf.2
      ((Scheme.Modules.pullback Δ.I.subschemeι).obj L)] (i : Fin 2) :
    haveI : IsIntegral Δ.I.subscheme := Δ.npvar.isIntegral
    haveI : IsLocallyNoetherian Δ.I.subscheme := Δ.npvar.isLocallyNoetherian
    haveI : IsProper (Δ.I.subschemeι ≫ f) := Δ.npvar.isProper
    cycleDegree k (Δ.I.subschemeι ≫ f) ((Scheme.Modules.pullback Δ.I.subschemeι).obj L) (Δ.c i) =
      (∏ j, (Δ.n j : ℤ)) * degree k f (e + 1) L (D i) := by
  letI : IsIntegral Δ.I.subscheme := Δ.npvar.isIntegral
  letI : IsLocallyNoetherian Δ.I.subscheme := Δ.npvar.isLocallyNoetherian
  letI : IsProper (Δ.I.subschemeι ≫ f) := Δ.npvar.isProper
  haveI : IsReduced Δ.I.subscheme := inferInstance
  haveI := Δ.invM
  -- the family `(M_1, …, M_e, L)`
  let F : Fin (e + 1) → X.Modules := Fin.snoc (α := fun _ => X.Modules) Δ.M L
  haveI hF : ∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (F q) := by
    intro q
    refine Fin.lastCases ?_ (fun q => ?_) q
    · simpa [F] using ‹SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L›
    · simpa [F] using Δ.invM q
  have hFc : ∀ q : Fin e, F q.castSucc = Δ.M q := fun q => by simp [F]
  have hFl : F (Fin.last e) = L := by simp [F]
  have hdim0 : topologicalKrullDim (Stacks.Chow.integralComponentAt (D i).1).subscheme =
      ((e + 1 : ℕ) : WithBot ℕ∞) := by
    have := Δ.chain_dim i 0 (Nat.zero_le _)
    rwa [cutUpTo_zero] at this
  have hdime : topologicalKrullDim (cutUpTo (Stacks.Chow.integralComponentAt (D i).1) Δ.M Δ.t e).subscheme
      ≤ ((1 : ℕ) : WithBot ℕ∞) := by
    have := (Δ.chain_dim i e le_rfl).le
    simpa using this
  have hchain := cut_chain f e (Stacks.Chow.integralComponentAt (D i).1) Δ.M Δ.t L F hFc hFl
    (Δ.chain_integral i) (Δ.chain_dim i) hdim0.le hdime
  -- left side
  have hM' : ∀ j, Nonempty (F j ≅ Nt L ((Fin.snoc (α := fun _ => ℕ) Δ.n 1 : Fin (e + 1) → ℕ) j)) := by
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [F] using ⟨(Stacks.SheafOfModules.TensorPower.tensorPowerOneIso X.presheaf X.ringCatSheaf.2 L).symm⟩
    · simpa [F] using Δ.hM j
  have hdeg := degreeFam_eq_of_iso (k := k) (f := f) (e + 1) L _ F hM' (D i)
  have hlhs : intersectionNumber k f (Stacks.Chow.integralComponentAt (D i).1).subschemeι (e + 1)
      hdim0.le F = (∏ j, (Δ.n j : ℤ)) * degree k f (e + 1) L (D i) := by
    have h := hdeg
    unfold degreeFam at h
    rw [dif_pos (show topologicalKrullDim (primeDivisorOf (D i)).idealSheaf.subscheme ≤
      ((e + 1 : ℕ) : WithBot ℕ∞) from hdim0.le)] at h
    refine h.trans ?_
    rw [Fin.prod_univ_castSucc]
    simp
  -- right side
  have hrhs : intersectionNumber k f (cutUpTo (Stacks.Chow.integralComponentAt (D i).1) Δ.M Δ.t e).subschemeι
      1 hdime (fun _ => L) = cycleDegree k (Δ.I.subschemeι ≫ f)
        ((Scheme.Modules.pullback Δ.I.subschemeι).obj L) (Δ.c i) := by
    have hh : height (Δ.I.subschemeι (Δ.c i)) = 1 := by
      exact (height_map Δ.I.subschemeι (Δ.c i)).trans (Δ.height_c i)
    rw [GProofs.cycleDegree_pullback Δ.I L (Δ.c i) hh]
    have hd : (height (Δ.I.subschemeι (Δ.c i))).toNat = 1 := by rw [hh]; rfl
    have hde' : topologicalKrullDim (Stacks.Chow.integralComponentAt
        (Δ.I.subschemeι (Δ.c i))).subscheme ≤ ((1 : ℕ) : WithBot ℕ∞) := by
      rw [← Δ.chain_end i]; exact hdime
    rw [intersectionNumber_congr_ideal k f (Δ.chain_end i) 1 hdime hde' _]
    unfold cycleDegree
    rw [dif_pos (hd ▸ hde')]
    have key : ∀ (d : ℕ) (h : topologicalKrullDim (Stacks.Chow.integralComponentAt
        (Δ.I.subschemeι (Δ.c i))).subscheme ≤ d) (hd : d = 1),
        intersectionNumber k f (Stacks.Chow.integralComponentAt
          (Δ.I.subschemeι (Δ.c i))).subschemeι 1 hde' (fun _ => L) =
        intersectionNumber k f (Stacks.Chow.integralComponentAt
          (Δ.I.subschemeι (Δ.c i))).subschemeι d h (fun _ => L) := by
      rintro d h rfl; rfl
    exact key _ _ hd
  rw [← hrhs, ← hchain, hlhs]

/-- **Lifting (Serre vanishing + Bertini 10.1.15).**  There is `N₀` such that for `a ≥ N₀`, every
section `τ` of an invertible sheaf `P ≅ (L|_S)^{⊗ a}` on `S` whose zero locus is a prime divisor
`G` of `S` lifts (to a section of `L^{⊗ a}`, by Serre surjectivity; general member of the affine
space of lifts, irreducible by Bertini with base locus `G`) to a prime divisor `D'` of `X`,
`D' ~sa H`, with `D' ∩ S = G` set-theoretically. -/
theorem CISurface.exists_lift (hX : NPVar X k f) (hH : IsAmpleDiv (primeDiv H)) (m : ℕ)
    (hm : 1 ≤ m) (hL : HasDivClass L (m • primeDiv H)) (he : 1 ≤ e)
    (hdX : topologicalKrullDim X = ((e + 2 : ℕ) : WithBot ℕ∞)) (Δ : CISurface e H D B L k f)
    [SheafOfModules.IsInvertible Δ.I.subscheme.presheaf Δ.I.subscheme.ringCatSheaf.2
      ((Scheme.Modules.pullback Δ.I.subschemeι).obj L)] :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ a : ℕ, N₀ ≤ a → ∀ (G : CodimOne Δ.I.subscheme)
      (P : Δ.I.subscheme.Modules)
      [SheafOfModules.IsInvertible Δ.I.subscheme.presheaf Δ.I.subscheme.ringCatSheaf.2 P],
      Nonempty (P ≅ Nt ((Scheme.Modules.pullback Δ.I.subschemeι).obj L) a) →
      ∀ τ : Γ(P, ⊤), zeroSupp P τ = closure {G.1} →
      ∃ D' : CodimOne X, LinSimilarAmple (primeDiv D') (primeDiv H) ∧
        closure {D'.1} ∩ Set.range Δ.I.subschemeι = Δ.I.subschemeι '' closure {G.1} := by
  letI : IsIntegral Δ.I.subscheme := Δ.npvar.isIntegral
  letI : IsLocallyNoetherian Δ.I.subscheme := Δ.npvar.isLocallyNoetherian
  haveI : CharZero k := hX.charZero
  have hLa : Scheme.Modules.IsAmple X L := isAmple_of_hasDivClass hX hH L m hm hL
  obtain ⟨N₀, hN₀, h⟩ := exists_lift_aux H hH e he hdX L hLa m hm hL hX Δ.I Δ.npvar.isIntegral
    Δ.dim_eq
  refine ⟨N₀, hN₀, fun a ha G P _ ⟨iso⟩ τ hτ => ?_⟩
  obtain ⟨e2⟩ := GProofs.exists_powIso Δ.I.subschemeι L a
  let e3 : Nt ((Scheme.Modules.pullback Δ.I.subschemeι).obj L) a ≅
      Stacks.Ample.tensorPowModule Δ.I.subscheme ((Scheme.Modules.pullback Δ.I.subschemeι).obj L)
        (a : ℤ) :=
    Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso _ _ (a : ℤ)
  let θ : P ≅ (Scheme.Modules.pullback Δ.I.subschemeι).obj (Nt L a) := iso ≪≫ e3 ≪≫ e2
  refine h a ha G.1 G.2 (θ.hom.app ⊤ τ) ?_
  rw [GProofs.zeroSchemeOfSection_iso θ τ]
  exact hτ

end KLOS

end
