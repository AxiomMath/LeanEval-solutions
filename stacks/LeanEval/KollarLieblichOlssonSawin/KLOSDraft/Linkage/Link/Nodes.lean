module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SimBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.CondThree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.Wire
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.Lift
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Lift
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.LiftCurve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Glue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Trace

set_option maxSynthPendingDepth 3

/-!
# Linkage and residue fields: the nodes of Layer 4 (book 8.6.2, 7.5.15, 8.7.2–8.7.10, 10.2.9)

Each theorem is one node (docstring: book reference, difficulty, proof route).  Notation: `n = dim X`,
`r` admissible, `sa := saOf X`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS

namespace Link

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)}

/-! ### Layer 4a: Bertini–Hilbert (8.6.2, 7.5.15) -/

/-- `s ∈ Γ(X, L^m)` is a *good lift* of `τ ∈ Γ(T, L^m|_T)`: it restricts to `τ`, its zero set is the
prime divisor `H`, `H` avoids `S`, and `H ∩ W` is irreducible for the `W` in `Ws`. -/
def IsGoodLift (L : X.Modules) [IsInvertibleModule X L] {T : Scheme.{u}} (ι : T ⟶ X) (m : ℕ)
    (τ : SecAlong ι L m) (S : Set X) (Ws : Set (Set X)) (H : CodimOne X)
    (s : Γ(tensorPowModule X L m, ⊤)) : Prop :=
  (pullbackGlobalSections ι _) s = τ ∧ (Stacks.Ample.nonvanishingLocus _ s)ᶜ = PD H ∧
    Disjoint (PD H) S ∧ ∀ W ∈ Ws, IsIrreducible (W ∩ PD H)

/-- **L-8.6.2** (Bertini II with prescribed restriction; difficulty: medium, from Bertini 10.1.16
applied to the linear system of lifts, which is very ample off `T` for `m ≫ 0`, Serre vanishing).
`dim X ≥ 2`; `T ⊂ X` a finite closed subscheme disjoint from the finite set `S`; `Ws` finitely many
irreducible closed subsets of dimension `≥ 2`.  For `m ≫ 0` every nowhere-vanishing
`τ ∈ Γ(T, L^m|_T)` has a good lift. -/
theorem exists_goodLift {n r : ℕ} (h : Hr X k f n r) (L : X.Modules) [IsInvertibleModule X L]
    (hL : IsAmple X L) (S : Set X) (hS : S.Finite)
    {T : Scheme.{u}} (ι : T ⟶ X) [IsClosedImmersion ι] [IsFinite (ι ≫ f)]
    (hdisj : Disjoint S (Set.range ι)) (Ws : Set (Set X)) (hWs : Ws.Finite)
    (hW : ∀ W ∈ Ws, IsClosed W ∧ IsIrreducible W ∧ (2 : WithBot ℕ∞) ≤ topologicalKrullDim W) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ τ : SecAlong ι L m, Stacks.Ample.nonvanishingLocus _ τ = Set.univ →
      ∃ (H : CodimOne X) (s : Γ(tensorPowModule X L m, ⊤)), IsGoodLift L ι m τ S Ws H s := by
  obtain ⟨m₀, hm₀⟩ := Lift.exists_lift_core h L hL S hS ι hdisj Ws hWs hW
  refine ⟨m₀, fun m hm τ hτ => ?_⟩
  obtain ⟨H, s, h1, h2, h3, h4⟩ := hm₀ m hm τ hτ
  exact ⟨H, s, h1, h2, h3, h4⟩

/-- **L-7.5.15** (Hilbertian case, `r = 1`; difficulty: hard).  Same as `exists_goodLift` but for a
curve `C` (reduced, irreducible) through the finite scheme `T ⟶ C`: for `m ≫ 0` every nowhere
vanishing `τ` has a good lift with `C ∩ H` a single point.  Route: Hilbert irreducibility for the
base-point-free system of lifts on `C` (book 7.5.15, 7.5.7), then Bertini on the lifts to `X` so that
`H` and the `W ∈ Ws` meet in irreducible sets (`Hilbertian ⇒` complement of a thin set meets every
nonempty Zariski open). -/
theorem exists_goodLift_curve {n r : ℕ} (h : Hr X k f n r) (hk : IsHilbertian k)
    (L : X.Modules) [IsInvertibleModule X L] (hL : IsAmple X L) (S : Set X) (hS : S.Finite) (C : Set X) (hC : IsClosed C ∧ IsIrreducible C)
    (hCdim : topologicalKrullDim C = 1) {T : Scheme.{u}} (g : T ⟶ redSub C)
    [IsClosedImmersion g] [IsFinite (g ≫ redSubι C ≫ f)]
    (hdisj : Disjoint S (Set.range (g ≫ redSubι C))) (Ws : Set (Set X)) (hWs : Ws.Finite)
    (hW : ∀ W ∈ Ws, IsClosed W ∧ IsIrreducible W ∧ (2 : WithBot ℕ∞) ≤ topologicalKrullDim W) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ τ : SecAlong (g ≫ redSubι C) L m,
      Stacks.Ample.nonvanishingLocus _ τ = Set.univ →
      ∃ (H : CodimOne X) (s : Γ(tensorPowModule X L m, ⊤)),
        IsGoodLift L (g ≫ redSubι C) m τ S Ws H s ∧ ∃ c : X, C ∩ PD H = {c} := by
  haveI : IsClosedImmersion (g ≫ redSubι C) := inferInstance
  obtain ⟨m₀, hm₀⟩ := Lift.exists_lift_core_curve h hk L hL S hS C hC hCdim g Ws hWs hW
  refine ⟨m₀, fun m hm τ hτ => ?_⟩
  obtain ⟨H, s, h1, h2, h3, h4, h5⟩ := hm₀ m hm τ hτ
  exact ⟨H, s, ⟨h1, h2, h3, h4⟩, h5⟩

/-! ### Layer 4b: linkage via sections (8.7.2) -/

/-- Line bundle version of linking (book 8.7.1(2)): `∃ H ∈ |ℚL|_irr` with the right traces. -/
def IsLinkedL (L : X.Modules) [IsInvertibleModule X L] (Z W : Set X) (HZ HW : CodimOne X) :
    Prop :=
  ∃ H : CodimOne X, InQL L H ∧ PD H ∩ Z = PD HZ ∩ Z ∧ PD H ∩ W = PD HW ∩ W

/-- **P-8.7.2** (difficulty: medium–hard; needs gluing sections on the scheme-theoretic union
`Z ∪ W`, Serre vanishing, and Bertini for irreducibility of `H_X`).  `L`-linking is equivalent to
`R^Z_{Z∩W}(H_Z, L) ∩ R^W_{Z∩W}(H_W, L) ≠ ∅`. -/
theorem isLinkedL_iff_sections {n r : ℕ} (h : Hr X k f n r) (L : X.Modules)
    [IsInvertibleModule X L] (hL : IsAmple X L) (Z W : Set X) (hZ : IsClosed Z ∧ IsIrreducible Z)
    (hW : IsClosed W ∧ IsIrreducible W) (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ))
    (HZ HW : CodimOne X) (hHZ : InQL L HZ) (hHW : InQL L HW) (hdZ : Disjoint (PD HZ) (Z ∩ W))
    (hdW : Disjoint (PD HW) (Z ∩ W)) :
    IsLinkedL L Z W HZ HW ↔ (RZ L Z W HZ ∩ RW L Z W HW).Nonempty := by
  constructor
  · rintro ⟨H, ⟨a, ha, t, ht⟩, hHZ', hHW'⟩
    refine ⟨⟨a, pullbackGlobalSections (ιT Z W) _ t⟩, ⟨ha, pullbackGlobalSections (redSubι Z) _ t, ?_,
      Lift.resZ_pullbackGlobalSections L a Z W t⟩, ⟨ha, pullbackGlobalSections (redSubι W) _ t, ?_,
      Lift.resW_pullbackGlobalSections L a Z W t⟩⟩
    · rw [Lift.zeroAlong_pullbackGlobalSections, Lift.range_redSubι hZ.1, ht, Set.inter_comm]
      exact hHZ'
    · rw [Lift.zeroAlong_pullbackGlobalSections, Lift.range_redSubι hW.1, ht, Set.inter_comm]
      exact hHW'
  · rintro ⟨⟨m, σ⟩, ⟨hm, sZ, hzZ, hrZ⟩, ⟨-, sW, hzW, hrW⟩⟩
    obtain ⟨m', hm', t, htZ, htW⟩ := Lift.exists_glue h.np L hL Z W hZ.1 hW.1 hm sZ sW
      (hrZ.trans hrW.symm)
    rw [hzZ] at htZ
    rw [hzW] at htW
    exact Lift.exists_linked_of_section h L hL Z W hZ hW hdim HZ HW hHZ hHW hdZ hdW hm' t htZ htW

/-- **Bridge** between the `~sa`-language of `IsLinked` and the `|ℚL|`-language (difficulty: easy,
from `sa_iff_inQL`, `saOf_trans`, `saOf_symm`). -/
theorem isLinked_iff_isLinkedL (hX : NPVar X k f) (L : X.Modules) [IsInvertibleModule X L] (hL : IsAmple X L)
    {H₀ : CodimOne X} (h₀ : InQL L H₀) (Z W : Set X) (HZ HW : CodimOne X) (hZ : InQL L HZ)
    (hW : InQL L HW) : IsLinked (saOf X) Z W HZ HW ↔ IsLinkedL L Z W HZ HW := by
  have key : ∀ H, saOf X H HZ ↔ InQL L H := fun H =>
    ⟨fun hH => (sa_iff_inQL hX L hL h₀ H).1 (saOf_trans hH ((sa_iff_inQL hX L hL h₀ HZ).2 hZ)),
     fun hH => saOf_trans ((sa_iff_inQL hX L hL h₀ H).2 hH)
        (saOf_symm ((sa_iff_inQL hX L hL h₀ HZ).2 hZ))⟩
  unfold IsLinked IsLinkedL
  simp only [key]

/-! ### Layer 4c: units, free linking and the residue-field proposition (8.7.6, 8.7.7) -/

/-- **P-8.7.6, `(3) ⇒ (2)`** (difficulty: easy): if `Γ(Z) → Γ(Z∩W)` or `Γ(W) → Γ(Z∩W)` is
bijective, the cokernel of the units is trivial. -/
theorem unitsTorsionQuot_of_condThree (Z W : Set X) (h : CondThree Z W) : UnitsTorsionQuot Z W := by
  intro u
  refine ⟨1, one_pos, ?_⟩
  rw [pow_one]
  have key : ∀ {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B), Function.Bijective φ →
      ∀ u : Bˣ, u ∈ (Units.map φ.toMonoidHom).range := by
    intro A B _ _ φ hφ u
    let e := RingEquiv.ofBijective φ hφ
    refine ⟨Units.map e.symm.toMonoidHom u, ?_⟩
    ext
    exact e.apply_symm_apply (u : B)
  rcases h.2 with h1 | h2
  · exact Subgroup.mem_sup_left (key _ h1 u)
  · exact Subgroup.mem_sup_right (key _ h2 u)

/-- **P-8.7.6, `(2) ⇒ (1)`** (difficulty: hard; book: ratio of the restrictions of `s_Z`, `s_W` to the
finite scheme `Z ∩ W` lies in `k[Z∩W]^×`, a power lies in `k[Z]^× k[W]^×`, glue by 8.7.2).
Uses `isLinkedL_iff_sections`, `isLinked_iff_isLinkedL`, Serre vanishing, triviality of line bundles
on semilocal schemes. -/
theorem freeLinking_of_unitsTorsionQuot {n r : ℕ} (h : Hr X k f n r) {H₀ : CodimOne X}
    (h₀ : saOf X H₀ H₀) (Z W : Set X) (hZ : IsClosed Z ∧ IsIrreducible Z)
    (hW : IsClosed W ∧ IsIrreducible W) (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ))
    (hT : UnitsTorsionQuot Z W) : FreeLinking (saOf X) H₀ Z W := by
  haveI : IsProper f := h.np.isProper
  obtain ⟨L, hLi, hL, hH₀⟩ := exists_ample_inQL h.np h₀
  haveI := hLi
  refine ⟨Z ∩ W, LP.finite_inter (f := f) hZ.1 hW.1 hdim,
    LP.isClosed_singleton_inter (f := f) hZ.1 hW.1 hdim,
    fun HZ HW hsaZ hsaW hdZ hdW => ?_⟩
  have hHZ : InQL L HZ := (sa_iff_inQL h.np L hL hH₀ HZ).1 hsaZ
  have hHW : InQL L HW := (sa_iff_inQL h.np L hL hH₀ HW).1 hsaW
  rw [isLinked_iff_isLinkedL h.np L hL hH₀ Z W HZ HW hHZ hHW,
    isLinkedL_iff_sections h L hL Z W hZ hW hdim HZ HW hHZ hHW hdZ hdW]
  exact LP.nonempty_RZ_inter_RW L Z W hZ.1 hW.1 hT HZ HW hHZ hHW hdZ hdW

/-- **P-8.7.7, Steps 1–5** (difficulty: very hard; this is the core of linkage).  Free linking on
`Z ∪ W` (`W` geometrically connected of dimension `≥ r`) implies that `k[Z∩W]^×/k[Z]^×` has finite
`ℚ`-rank.  Route: `exists_goodLift` / `exists_goodLift_curve` give `H_Z, H_W`; free linking gives a
common section `s`; L-sim's 8.3.7 (`Γ_B(Y,L,m)` is one `k[Y]^×`-orbit if `B` irreducible; the
group `Γ_Z ⊂ k(Z)^×` is finitely generated) turn this into
`k[Z∩W]^× / (k[Z]^× · Γ_Z|_{Z∩W})` torsion. -/
theorem cokerQRankFinite_of_freeLinking {n r : ℕ} (h : Hr X k f n r) {H₀ : CodimOne X}
    (h₀ : saOf X H₀ H₀) (Z W : Set X) (hZ : IsClosed Z ∧ IsIrreducible Z)
    (hW : IsClosed W ∧ IsIrreducible W) (hZd : (1 : WithBot ℕ∞) ≤ topologicalKrullDim Z)
    (hWd : (r : WithBot ℕ∞) ≤ topologicalKrullDim W) (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ))
    (hWc : GeomConn f W) (hF : FreeLinking (saOf X) H₀ Z W) :
    CokerQRankFinite (Limits.pullback.fst (redSubι Z) (redSubι W)).appTop.hom :=
  LP.cokerQRankFinite_aux h h₀ Z W hZ hW hWd hdim hWc hF
    (fun L _ hL => LP.exists_lift_of_goodLift h L hL (exists_goodLift h L hL)
      (fun hk => exists_goodLift_curve h hk L hL))

/-- **P-8.7.7, Step 6 for number fields** (difficulty: hard).  If `[k:ℚ] < ∞` (so `k` is Hilbertian)
then `Z ∩ H_Z` can be chosen irreducible, `Γ_Z` is trivial, and the cokernel of `k[Z]^× → k[Z∩W]^×`
is torsion. -/
theorem cokerTorsion_of_freeLinking [CharZero k] {n r : ℕ} (h : Hr X k f n r)
    (hk : Module.Finite ℚ k)
    {H₀ : CodimOne X} (h₀ : saOf X H₀ H₀) (Z W : Set X) (hZ : IsClosed Z ∧ IsIrreducible Z)
    (hW : IsClosed W ∧ IsIrreducible W) (hZd : (1 : WithBot ℕ∞) ≤ topologicalKrullDim Z)
    (hWd : (r : WithBot ℕ∞) ≤ topologicalKrullDim W) (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ))
    (hWc : GeomConn f W) (hF : FreeLinking (saOf X) H₀ Z W) :
    CokerTorsion (Limits.pullback.fst (redSubι Z) (redSubι W)).appTop.hom :=
  LP.cokerTorsion_aux h hk h₀ Z W hZ hW hZd hWd hdim hWc hF
    (fun L _ hL => LP.exists_lift_of_goodLift h L hL (exists_goodLift h L hL)
      (fun hk => exists_goodLift_curve h hk L hL))

/-- **P-8.7.7, Step 6** (difficulty: medium; algebra + scheme theory).  From finiteness of the rank
(`10.4.9`, `finiteRank_coker_iff`) and, for number fields, torsion: `Γ(Z) → Γ(Z∩W)` is surjective
(`Γ(Z)` is a field since `Z` is integral and proper), so `Γ(Z∩W)` is a field, `Z ∩ W` (finite) is the
spectrum of a field, reduced, and `k[Z] ≅ k[Z∩W]`. -/
theorem condThree_of_coker [CharZero k] {n r : ℕ} (h : Hr X k f n r) (Z W : Set X)
    (hZ : IsClosed Z ∧ IsIrreducible Z) (hW : IsClosed W ∧ IsIrreducible W)
    (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ))
    (h1 : CokerQRankFinite (Limits.pullback.fst (redSubι Z) (redSubι W)).appTop.hom)
    (h2 : Module.Finite ℚ k →
      CokerTorsion (Limits.pullback.fst (redSubι Z) (redSubι W)).appTop.hom) :
    CondThree Z W := by
  haveI : IsProper f := h.np.isProper
  exact LP.condThree_of_coker_aux (f := f) Z W hZ hW hdim h1 h2

/-- **P-8.7.7** `(1) ⇒ (3)` assembled from the three nodes above. -/
theorem condThree_of_freeLinking [CharZero k] {n r : ℕ} (h : Hr X k f n r) {H₀ : CodimOne X}
    (h₀ : saOf X H₀ H₀) (Z W : Set X) (hZ : IsClosed Z ∧ IsIrreducible Z)
    (hW : IsClosed W ∧ IsIrreducible W) (hZd : (1 : WithBot ℕ∞) ≤ topologicalKrullDim Z)
    (hWd : (r : WithBot ℕ∞) ≤ topologicalKrullDim W) (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ))
    (hWc : GeomConn f W) (hF : FreeLinking (saOf X) H₀ Z W) : CondThree Z W :=
  condThree_of_coker h Z W hZ hW hdim
    (cokerQRankFinite_of_freeLinking h h₀ Z W hZ hW hZd hWd hdim hWc hF)
    (fun hk => cokerTorsion_of_freeLinking h hk h₀ Z W hZ hW hZd hWd hdim hWc hF)

/-- **P-8.7.7** `(1) ⇔ (2) ⇔ (3)`: all three conditions are equivalent. -/
theorem freeLinking_iff_condThree [CharZero k] {n r : ℕ} (h : Hr X k f n r) {H₀ : CodimOne X}
    (h₀ : saOf X H₀ H₀) (Z W : Set X) (hZ : IsClosed Z ∧ IsIrreducible Z)
    (hW : IsClosed W ∧ IsIrreducible W) (hZd : (1 : WithBot ℕ∞) ≤ topologicalKrullDim Z)
    (hWd : (r : WithBot ℕ∞) ≤ topologicalKrullDim W) (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ))
    (hWc : GeomConn f W) :
    FreeLinking (saOf X) H₀ Z W ↔ CondThree Z W :=
  ⟨fun hF => condThree_of_freeLinking h h₀ Z W hZ hW hZd hWd hdim hWc hF,
   fun h3 => freeLinking_of_unitsTorsionQuot h h₀ Z W hZ hW hdim
     (unitsTorsionQuot_of_condThree Z W h3)⟩

end Link

end KLOS

end
