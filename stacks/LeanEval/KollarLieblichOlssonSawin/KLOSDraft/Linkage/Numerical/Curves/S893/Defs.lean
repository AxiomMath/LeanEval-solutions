module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Split
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic

set_option maxSynthPendingDepth 3

/-!
# T-8.9.3: definitions for the pencil `C ⊇ U → 𝔸¹` (book 8.9.3 via 6.2.1)

Let `M = L^{m₁}` and `s₀, s₁ ∈ Γ(C, M)` without common zero.  On `U = C ∖ Z(s₁)` the ratio
`f = s₀/s₁ ∈ Γ(U, 𝒪)` defines `g : U ⟶ 𝔸¹_k`.  For `q ∈ k[T]` monic irreducible of degree `d`
the homogenisation `s_q = Σ qᵢ s₀ⁱ s₁^{d-i} ∈ Γ(C, M^d)` has zero scheme `g⁻¹(V(q))`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

/-- The affine line `𝔸¹_k = Spec k[T]`. -/
abbrev AffLine (k : Type u) [Field k] : Scheme.{u} := Spec (.of k[X])

/-- The structure morphism `𝔸¹_k ⟶ Spec k`. -/
def AffLine.toSpec (k : Type u) [Field k] : AffLine k ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k k[X]))

/-- The closed point `V(q)` of `𝔸¹_k` for an irreducible polynomial `q`. -/
def AffLine.pt {k : Type u} [Field k] (q : k[X]) (hq : Irreducible q) : AffLine k :=
  (⟨Ideal.span {q}, (Ideal.span_singleton_prime hq.ne_zero).2 hq.prime⟩ : PrimeSpectrum k[X])

section

variable {C : Scheme.{u}} {k : Type u} [Field k] (fC : C ⟶ Spec (.of k))
  (L : C.Modules) [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L]

/-- The `m`-th tensor power of `L` (a global notation for the statement). -/
abbrev pw (m : ℕ) : C.Modules := Stacks.Ample.tensorPowModule C L m

/-- The open locus `C ∖ Z(s)` where the section `s` of an invertible module is nonvanishing. -/
def nvOpen (M : C.Modules) [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 M]
    (s : Γ(M, ⊤)) : C.Opens :=
  ⟨Stacks.Ample.nonvanishingLocus M s,
    Stacks.NonvanishingOpen.isOpen_nonvanishingLocus (X := C) (M := M) s⟩

/-- Restriction of a global section to an open. -/
def resU {M : C.Modules} (U : C.Opens) (s : Γ(M, ⊤)) : Γ(M, U) :=
  M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s

/-- The `k`-algebra structure on `Γ(C, U)`. -/
@[instance_reducible]
def algGamma (U : C.Opens) : Algebra k Γ(C, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ fC.appTop ≫ C.presheaf.map (homOfLE le_top).op).hom.toAlgebra

/-- A *pencil* of degree `m₁` on `C`: two sections `s₀, s₁` of `L^{m₁}` with no common zero and
the ratio `f = s₀/s₁ ∈ Γ(C, U)` on `U = C ∖ Z(s₁)` (i.e. `s₀|_U = f • s₁|_U`). -/
structure Pencil (m₁ : ℕ) where
  s0 : Γ(pw L m₁, ⊤)
  s1 : Γ(pw L m₁, ⊤)
  disj : Disjoint ((Stacks.Chow.zeroSchemeOfSection C (pw L m₁) s0).support : Set C)
    ((Stacks.Chow.zeroSchemeOfSection C (pw L m₁) s1).support : Set C)
  f : Γ(C, nvOpen (pw L m₁) s1)
  hf : resU (nvOpen (pw L m₁) s1) s0 = f • resU (nvOpen (pw L m₁) s1) s1

variable {L} {m₁ : ℕ}

/-- The open `U = C ∖ Z(s₁)`. -/
def Pencil.U (P : Pencil L m₁) : C.Opens := nvOpen (pw L m₁) P.s1

/-- The morphism `g : U ⟶ 𝔸¹_k`, `T ↦ f = s₀/s₁`. -/
def Pencil.g (fC : C ⟶ Spec (.of k)) (P : Pencil L m₁) : P.U.toScheme ⟶ AffLine k :=
  P.U.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    ((P.U.topIso.inv.hom).comp (Polynomial.eval₂RingHom (@algebraMap k _ _ _ (algGamma fC P.U)) P.f)))

/-- The open part `D_c ∩ U` of the integral component `D_c = closure {c}`. -/
def Pencil.Y (P : Pencil L m₁) (c : C) : Scheme.{u} :=
  ((Stacks.Chow.integralComponentAt c).subschemeι ⁻¹ᵁ P.U).toScheme

/-- `g` restricted to `D_c ∩ U`. -/
def Pencil.Yg (fC : C ⟶ Spec (.of k)) (P : Pencil L m₁) (c : C) : P.Y c ⟶ AffLine k :=
  morphismRestrict (Stacks.Chow.integralComponentAt c).subschemeι P.U ≫ P.g fC

/-- The structure morphism of `D_c ∩ U` over `Spec k`. -/
def Pencil.Yf (fC : C ⟶ Spec (.of k)) (P : Pencil L m₁) (c : C) : P.Y c ⟶ Spec (.of k) :=
  ((Stacks.Chow.integralComponentAt c).subschemeι ⁻¹ᵁ P.U).ι ≫
    (Stacks.Chow.integralComponentAt c).subschemeι ≫ fC

/-- A pencil is *good* if `s₁` does not vanish identically on any irreducible component `D_c` and
`g|_{D_c ∩ U} : D_c ∩ U ⟶ 𝔸¹` is dominant (equivalently `f` is transcendental over `k` in
`k(D_c)`). -/
def Pencil.Good (fC : C ⟶ Spec (.of k)) (P : Pencil L m₁) : Prop :=
  ∀ c : C, coheight c = 0 → c ∈ P.U ∧ IsDominant (P.Yg fC c)

end

end KLOS.S893

end
