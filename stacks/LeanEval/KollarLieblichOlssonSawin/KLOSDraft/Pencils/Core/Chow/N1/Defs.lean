module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.Defs

set_option maxSynthPendingDepth 3

/-!
# N1: base change `X_A`, geometric components, and the section calculus

Definitions used by the sub-nodes N1.1–N1.6 of `exists_family` (`blueprint/B-chow.md` §2).

* `XA f A = X ×_k Spec A` for a `k`-algebra `A`, `xmap φ : X_B → X_A` for `φ : A →ₐ[k] B`;
* `IsGeomComp F Γ` : `Γ` is an irreducible component of the set `F`;
* `SectionCalculus f` : the calculus of base loci of sections of `L^e` (rows of coefficients in the
  fixed basis of `H⁰(X, L^e)`) on all the base changes `X_A`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N1

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- The structure morphism `Spec A ⟶ Spec k` of a `k`-algebra. -/
abbrev specOver (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] :
    Spec (.of A) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k A))

/-- `X_A = X ×_k Spec A`. -/
abbrev XA (f : X ⟶ Spec (.of k)) (A : Type u) [CommRing A] [Algebra k A] : Scheme.{u} :=
  pullback f (specOver k A)

/-- The map `X_B ⟶ X_A` induced by a `k`-algebra map `A ⟶ B`. -/
def xmap (f : X ⟶ Spec (.of k)) {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (φ : A →ₐ[k] B) : XA f B ⟶ XA f A :=
  pullback.map f (specOver k B) f (specOver k A) (𝟙 X) (Spec.map (CommRingCat.ofHom φ.toRingHom))
    (𝟙 _) (by simp) (by
      have h : CommRingCat.ofHom (algebraMap k B) =
          CommRingCat.ofHom (algebraMap k A) ≫ CommRingCat.ofHom φ.toRingHom :=
        CommRingCat.hom_ext (RingHom.ext fun x => (φ.commutes x).symm)
      rw [Category.comp_id, ← Spec.map_comp, ← h])

/-- The preimage `D_y ⊗ A ⊆ X_A` of the prime divisor `D_y = closure {y}`. -/
def divA (f : X ⟶ Spec (.of k)) (A : Type u) [CommRing A] [Algebra k A] (y : X) :
    Set (XA f A) :=
  pullback.fst f (specOver k A) ⁻¹' closure {y}

/-- `Γ` is an irreducible component of the set `F` (a maximal irreducible subset of `F`). -/
def IsComp {T : Type*} [TopologicalSpace T] (F Γ : Set T) : Prop :=
  IsIrreducible Γ ∧ Γ ⊆ F ∧ ∀ S : Set T, IsIrreducible S → S ⊆ F → Γ ⊆ S → S = Γ

/-- Every irreducible subset of `F` lies in an irreducible component of `F`. -/
theorem IsComp.exists_superset {T : Type*} [TopologicalSpace T] {F Z : Set T}
    (hZ : IsIrreducible Z) (hZF : Z ⊆ F) : ∃ Γ, IsComp F Γ ∧ Z ⊆ Γ := by
  let Z' : Set F := Subtype.val ⁻¹' Z
  have hpreirr : ∀ S : Set T, IsPreirreducible S → S ⊆ F →
      IsPreirreducible (Subtype.val ⁻¹' S : Set F) := by
    intro S hS hSF a b ha hb ⟨y, hyS, hya⟩ ⟨z, hzS, hzb⟩
    obtain ⟨a₀, ha₀, rfl⟩ := isOpen_induced_iff.1 ha
    obtain ⟨b₀, hb₀, rfl⟩ := isOpen_induced_iff.1 hb
    obtain ⟨w, hwS, hwa, hwb⟩ := hS a₀ b₀ ha₀ hb₀ ⟨y.1, hyS, hya⟩ ⟨z.1, hzS, hzb⟩
    exact ⟨⟨w, hSF hwS⟩, hwS, hwa, hwb⟩
  have hZ'pre := hpreirr Z hZ.isPreirreducible hZF
  obtain ⟨t, htpre, hZ't, htmax⟩ := exists_preirreducible Z' hZ'pre
  obtain ⟨z0, hz0⟩ := hZ.nonempty
  have hz0t : (⟨z0, hZF hz0⟩ : F) ∈ t := hZ't hz0
  have htirr : IsIrreducible t := ⟨⟨_, hz0t⟩, htpre⟩
  refine ⟨Subtype.val '' t, ⟨htirr.image _ continuous_subtype_val.continuousOn,
    by rintro _ ⟨y, -, rfl⟩; exact y.2, ?_⟩, fun z hz => ⟨⟨z, hZF hz⟩, hZ't hz, rfl⟩⟩
  intro S hS hSF hΓS
  have hpre := hpreirr S hS.isPreirreducible hSF
  have hsub : t ⊆ Subtype.val ⁻¹' S := fun y hy => hΓS ⟨y, hy, rfl⟩
  have heq := htmax _ hpre hsub
  apply Set.Subset.antisymm
  · intro w hw
    have : (⟨w, hSF hw⟩ : F) ∈ Subtype.val ⁻¹' S := hw
    rw [heq] at this
    exact ⟨_, this, rfl⟩
  · exact hΓS

/-- Every point of `F` lies in an irreducible component of `F`. -/
theorem IsComp.exists_of_mem {T : Type*} [TopologicalSpace T] {F : Set T} {x : T} (hx : x ∈ F) :
    ∃ Γ, IsComp F Γ ∧ x ∈ Γ := by
  let u : Set F := irreducibleComponent (⟨x, hx⟩ : F)
  have hu : IsIrreducible u := isIrreducible_irreducibleComponent
  refine ⟨Subtype.val '' u, ⟨hu.image _ continuous_subtype_val.continuousOn,
    by rintro _ ⟨y, -, rfl⟩; exact y.2, ?_⟩,
    ⟨⟨x, hx⟩, mem_irreducibleComponent, rfl⟩⟩
  intro S hS hSF hΓS
  -- the preimage of `S` in `F` is preirreducible and contains `u`
  have hpre : IsPreirreducible (Subtype.val ⁻¹' S : Set F) := by
    intro a b ha hb ⟨y, hyS, hya⟩ ⟨z, hzS, hzb⟩
    obtain ⟨a₀, ha₀, rfl⟩ := isOpen_induced_iff.1 ha
    obtain ⟨b₀, hb₀, rfl⟩ := isOpen_induced_iff.1 hb
    obtain ⟨w, hwS, hwa, hwb⟩ := hS.2 a₀ b₀ ha₀ hb₀ ⟨y.1, hyS, hya⟩ ⟨z.1, hzS, hzb⟩
    exact ⟨⟨w, hSF hwS⟩, hwS, hwa, hwb⟩
  have hsub : u ⊆ Subtype.val ⁻¹' S := fun y hy => hΓS ⟨y, hy, rfl⟩
  have heq := eq_irreducibleComponent hpre hsub
  apply Set.Subset.antisymm
  · intro w hw
    have : (⟨w, hSF hw⟩ : F) ∈ Subtype.val ⁻¹' S := hw
    rw [heq] at this
    exact ⟨_, this, rfl⟩
  · exact hΓS

theorem IsComp.isClosed {T : Type*} [TopologicalSpace T] {F Γ : Set T} (hF : IsClosed F)
    (hΓ : IsComp F Γ) : IsClosed Γ := by
  have h1 : IsIrreducible (closure Γ) := hΓ.1.closure
  have h2 : closure Γ ⊆ F := closure_minimal hΓ.2.1 hF
  have h3 := hΓ.2.2 _ h1 h2 subset_closure
  rw [← h3]; exact isClosed_closure

theorem IsComp.exists_generic {T : Type*} [TopologicalSpace T] [QuasiSober T] {F Γ : Set T}
    (hF : IsClosed F) (hΓ : IsComp F Γ) : ∃ γ, closure {γ} = Γ := by
  obtain ⟨γ, hγ⟩ := QuasiSober.sober hΓ.1 (hΓ.isClosed hF)
  exact ⟨γ, hγ.def⟩

/-- **The section calculus.**  `M = h⁰(X, L^e)`; a *row* is a vector `c ∈ A^M` of coefficients in a
fixed `k`-basis `e_1, …, e_M` of `H⁰(X, L^e)`, i.e. the section `Σ c_i e_i` of `L^e ⊗ A` on `X_A`;
`Bs A c ⊆ X_A` is its vanishing locus.  The fields are the elementary properties of vanishing loci
of sections of a line bundle. -/
structure SectionCalculus (f : X ⟶ Spec (.of k)) where
  M : ℕ
  Bs : ∀ (A : Type u) [CommRing A] [Algebra k A], (Fin M → A) → Set (XA f A)
  isClosed_Bs : ∀ (A : Type u) [CommRing A] [Algebra k A] (c : Fin M → A), IsClosed (Bs A c)
  bs_zero : ∀ (A : Type u) [CommRing A] [Algebra k A], Bs A 0 = Set.univ
  bs_add : ∀ (A : Type u) [CommRing A] [Algebra k A] (c c' : Fin M → A),
    Bs A c ∩ Bs A c' ⊆ Bs A (c + c')
  bs_smul : ∀ (A : Type u) [CommRing A] [Algebra k A] (a : A) (c : Fin M → A),
    Bs A c ⊆ Bs A (a • c)
  bs_map : ∀ {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (φ : A →ₐ[k] B)
    (c : Fin M → A) (w : XA f B), w ∈ Bs B (fun i => φ (c i)) ↔ xmap f φ w ∈ Bs A c
  bs_ne_univ : ∀ (K : Type u) [Field K] [Algebra k K] (c : Fin M → K), c ≠ 0 → Bs K c ≠ Set.univ

namespace SectionCalculus

variable {f : X ⟶ Spec (.of k)} (sc : SectionCalculus f)

/-- The subspace `I_Γ(Ω) = {c ∈ Ω^M | Γ ⊆ Bs(c)}` of sections vanishing on `Γ`. -/
def ideal (Ω : Type u) [Field Ω] [Algebra k Ω] (Γ : Set (XA f Ω)) : Submodule Ω (Fin sc.M → Ω) where
  carrier := {c | Γ ⊆ sc.Bs Ω c}
  zero_mem' := by simp [sc.bs_zero]
  add_mem' := fun {c c'} hc hc' x hx => sc.bs_add Ω c c' ⟨hc hx, hc' hx⟩
  smul_mem' := fun a c hc => (sc.bs_smul Ω a c).trans' hc

theorem mem_ideal {Ω : Type u} [Field Ω] [Algebra k Ω] {Γ : Set (XA f Ω)} {c : Fin sc.M → Ω} :
    c ∈ sc.ideal Ω Γ ↔ Γ ⊆ sc.Bs Ω c := Iff.rfl

/-- **Uniform cut-out** (N1.2): every geometric component of `D_y ⊗ Ω`, `y ∈ J`, `Ω` algebraically
closed, is the common vanishing locus of the sections vanishing on it. -/
def Cutout (J : Set (CodimOne X)) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : CodimOne X), y ∈ J →
    ∀ Γ : Set (XA f Ω), IsComp (divA f Ω y.1) Γ → Γ = ⋂ c ∈ sc.ideal Ω Γ, sc.Bs Ω c

/-- **Base change of the ideal of a geometric component** (N1.3/N1.4): if `Γ'` over `Ω'` lies over
`Γ` over `Ω` (`τ : Ω → Ω'`) then `I_{Γ'}(Ω')` is the `Ω'`-span of `τ(I_Γ(Ω))`. -/
def IdealBaseChange (J : Set (CodimOne X)) : Prop :=
  ∀ (Ω Ω' : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra k Ω']
    [IsAlgClosed Ω'] (τ : Ω →ₐ[k] Ω') (y : CodimOne X), y ∈ J →
    ∀ Γ : Set (XA f Ω), IsComp (divA f Ω y.1) Γ →
    ∀ Γ' : Set (XA f Ω'), IsComp (divA f Ω' y.1) Γ' → xmap f τ '' Γ' ⊆ Γ →
      sc.ideal Ω' Γ' = Submodule.span Ω' ((fun c : Fin sc.M → Ω => fun i => τ (c i)) '' sc.ideal Ω Γ)

theorem Cutout.mono {sc : SectionCalculus f} {J J' : Set (CodimOne X)} (h : sc.Cutout J)
    (hJ : J' ⊆ J) : sc.Cutout J' :=
  fun Ω _ _ _ y hy Γ hΓ => h Ω y (hJ hy) Γ hΓ

theorem IdealBaseChange.mono {sc : SectionCalculus f} {J J' : Set (CodimOne X)}
    (h : sc.IdealBaseChange J) (hJ : J' ⊆ J) : sc.IdealBaseChange J' :=
  fun Ω Ω' _ _ _ _ _ _ τ y hy Γ hΓ Γ' hΓ' hsub => h Ω Ω' τ y (hJ hy) Γ hΓ Γ' hΓ' hsub

end SectionCalculus

end KLOS.Chow.N1

end
