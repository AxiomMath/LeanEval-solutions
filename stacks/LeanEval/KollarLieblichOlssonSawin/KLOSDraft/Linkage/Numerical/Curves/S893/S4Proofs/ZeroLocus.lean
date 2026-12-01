module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Proofs.Setup

set_option maxSynthPendingDepth 3

/-!
# S4 (4b): the support of `Z(s)` over `U` is the fibre of `g` over `V(q)`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} {k : Type u} [Field k] {fC : C ⟶ Spec (.of k)}
  {L : C.Modules} [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L] {m₁ : ℕ}

/-- `g y = V(q)` iff `q(f)` vanishes at `y`, i.e. `y ∉ D(q(f))`. -/
theorem g_eq_pt_iff (P : Pencil L m₁) {q : k[X]} (hq : Irreducible q) (y : P.U.toScheme) :
    P.g fC y = AffLine.pt q hq ↔ y ∉ P.U.toScheme.basicOpen (P.U.topIso.inv (qf fC P q)) := by
  have hmax : (Ideal.span {q}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq
  set ψ : k[X] →+* Γ(P.U.toScheme, ⊤) :=
    (P.U.topIso.inv.hom).comp (qfHom fC P) with hψ
  have e1 : y ∈ P.U.toScheme.basicOpen (P.U.topIso.inv (qf fC P q)) ↔
      P.U.toScheme.toSpecΓ y ∈ PrimeSpectrum.basicOpen (ψ q) := by
    have := P.U.toScheme.toSpecΓ_preimage_basicOpen (ψ q)
    exact (Set.ext_iff.1 (congrArg (fun U : P.U.toScheme.Opens => (U : Set _)) this) y).symm
  have e2 : P.g fC y = PrimeSpectrum.comap ψ (P.U.toScheme.toSpecΓ y) := rfl
  rw [e1]
  let x : PrimeSpectrum Γ(P.U.toScheme, ⊤) := P.U.toScheme.toSpecΓ y
  have e3 : (x ∈ PrimeSpectrum.basicOpen (ψ q)) ↔ ψ q ∉ x.asIdeal :=
    PrimeSpectrum.mem_basicOpen _ _
  constructor
  · intro h hmem
    apply (e3.1 hmem)
    have : q ∈ (PrimeSpectrum.comap ψ x).asIdeal := by
      rw [show PrimeSpectrum.comap ψ x = AffLine.pt q hq from h]
      exact Ideal.mem_span_singleton_self q
    exact this
  · intro h
    have h' : ψ q ∈ x.asIdeal := by
      by_contra hc
      exact h (e3.2 hc)
    show PrimeSpectrum.comap ψ x = AffLine.pt q hq
    apply PrimeSpectrum.ext
    symm
    exact hmax.eq_of_le (PrimeSpectrum.comap ψ x).isPrime.ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 h')

/-- (4b) A point `y` of `U` lies in `Z(s)` iff `g y = V(q)`. -/
theorem ZeroIdealChar.mem_support_iff {P : Pencil L m₁} {q : k[X]} {s} (hq : Irreducible q)
    (hs : ZeroIdealChar fC P q s) (y : P.U.toScheme) :
    P.U.ι y ∈ (Stacks.Chow.zeroSchemeOfSection C (pw L (m₁ * q.natDegree)) s).support ↔
      P.g fC y = AffLine.pt q hq := by
  rw [g_eq_pt_iff P hq y]
  have hxU : P.U.ι y ∈ P.U := by
    have : P.U.ι y ∈ Set.range P.U.ι := ⟨y, rfl⟩
    rwa [Scheme.Opens.range_ι] at this
  obtain ⟨-, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
    C.isBasis_affineOpens.exists_subset_of_mem_open hxU P.U.isOpen
  have hWU' : W ≤ P.U := hWU
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨W, hW⟩) hxW, hs.2 ⟨W, hW⟩ hWU',
    Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff]
  have hb : P.U.ι y ∈ P.U.ι ''ᵁ P.U.toScheme.basicOpen (P.U.topIso.inv (qf fC P q)) ↔
      y ∈ P.U.toScheme.basicOpen (P.U.topIso.inv (qf fC P q)) :=
    ⟨fun ⟨z, hz, hzy⟩ => (P.U.ι.isOpenEmbedding.injective hzy) ▸ hz, fun h => ⟨y, h, rfl⟩⟩
  rw [Scheme.Opens.ι_image_basicOpen_topIso_inv] at hb
  rw [← hb]
  constructor
  · intro h hmem
    exact h _ rfl (by rw [Scheme.basicOpen_res]; exact ⟨hxW, hmem⟩)
  · intro h f hf hmem
    subst hf
    rw [Scheme.basicOpen_res] at hmem
    exact h hmem.2

end KLOS.S893

end
