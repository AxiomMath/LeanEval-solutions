module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.SimpleFiltration
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MethodeDeLa.ConstantModuleFiltrationUnconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.RegularDescentSheafRestrictScalars
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.RegularDescentSheaf
import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Descent of simple steps (for `descentSheaf_simple_filtration`)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
  Stacks.EtaleCohomology

universe u v w

namespace DirichletWeylBound.CharSum

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

section Step

variable {Λ : Type v} [CommRing Λ] {Y : Scheme.{u}} {H : Type w} [Group H]
  (G : EtaleGaloisCovering Y H) {N : Type (max (u + 1) v)} [AddCommGroup N] [Module Λ N]
  (ρ : Representation Λ H N) {B : Sheaf (smallEtaleTopology Y) (ModuleCat.{max (u + 1) v} Λ)}
  (Ψ : G.descentSheaf Λ N ρ ≅ B)

/-- The subsheaf of `B ≅ D(N)` attached to a subrepresentation `K` of `N`: the image of `D(K)`
(copy of `Stacks.EtaleCohomology.descentSubobject` for a group in an arbitrary universe). -/
noncomputable def descentSubobject' (K : Subrepresentation ρ) : Subobject B :=
  haveI := G.mono_descentSheafMap (ρ₁ := K.toRepresentation) (ρ₂ := ρ) K.toSubmodule.subtype
    (fun _ _ ↦ rfl) K.toSubmodule.injective_subtype
  Subobject.mk (G.descentSheafMap (ρ₁ := K.toRepresentation) (ρ₂ := ρ) K.toSubmodule.subtype
    (fun _ _ ↦ rfl) ≫ Ψ.hom)

/-- A step of a filtration of `A` whose quotient is the constant sheaf `const(Q)`. -/
noncomputable def ConstantStepWith (A : Sheaf (smallEtaleTopology Y) (ModuleCat.{max (u + 1) v} Λ))
    (Q : ModuleCat.{max (u + 1) v} Λ) : SetRel (Subobject A) (Subobject A) :=
  {p | ∃ h : p.1 ≤ p.2, Nonempty (cokernel (p.1.ofLE p.2 h) ≅
    (constantSheaf (smallEtaleTopology Y) (ModuleCat.{max (u + 1) v} Λ)).obj Q)}

/-- A step `K₁ ⊆ K₂` of subrepresentations with trivial action on `K₂/K₁`, and
`K₂/K₁ ≅ Q` as `Λ`-modules, gives a step of the filtration of `D(N)` with quotient `const(Q)`. -/
theorem descentSubobject_step_of_linearEquiv [ConnectedSpace G.cover.left]
    (K₁ K₂ : Subrepresentation ρ) (hle : K₁.toSubmodule ≤ K₂.toSubmodule)
    (htriv : ∀ (g : H) (x : N), x ∈ K₂.toSubmodule → ρ g x - x ∈ K₁.toSubmodule)
    (Q : Type (max (u + 1) v)) [AddCommGroup Q] [Module Λ Q]
    (e : (K₂.toSubmodule ⧸ K₁.toSubmodule.comap K₂.toSubmodule.subtype) ≃ₗ[Λ] Q) :
    (descentSubobject' G ρ Ψ K₁, descentSubobject' G ρ Ψ K₂) ∈
      ConstantStepWith B (ModuleCat.of Λ Q) := by
  let L := K₁.toSubmodule.comap K₂.toSubmodule.subtype
  have hL : ∀ g, L ≤ L.comap (K₂.toRepresentation g) := fun g x hx ↦
    K₁.apply_mem_toSubmodule g hx
  let ρQ := K₂.toRepresentation.quotient L hL
  let φ := Submodule.inclusion hle
  have hφ : ∀ (h : H) (x : K₁.toSubmodule),
      φ (K₁.toRepresentation h x) = K₂.toRepresentation h (φ x) := fun _ _ ↦ rfl
  let ψ := L.mkQ
  have hψ : ∀ (h : H) (x : K₂.toSubmodule), ψ (K₂.toRepresentation h x) = ρQ h (ψ x) :=
    fun _ _ ↦ rfl
  have := G.mono_descentSheafMap (ρ₁ := K₁.toRepresentation) (ρ₂ := ρ) K₁.toSubmodule.subtype
    (fun _ _ ↦ rfl) K₁.toSubmodule.injective_subtype
  have := G.mono_descentSheafMap (ρ₁ := K₂.toRepresentation) (ρ₂ := ρ) K₂.toSubmodule.subtype
    (fun _ _ ↦ rfl) K₂.toSubmodule.injective_subtype
  obtain ⟨hmk, ⟨iso⟩⟩ := exists_cokernel_ofLE_iso_of_comm
    (u := G.descentSheafMap (ρ₁ := K₁.toRepresentation) (ρ₂ := ρ) K₁.toSubmodule.subtype
      (fun _ _ ↦ rfl) ≫ Ψ.hom)
    (v := G.descentSheafMap (ρ₁ := K₂.toRepresentation) (ρ₂ := ρ) K₂.toSubmodule.subtype
      (fun _ _ ↦ rfl) ≫ Ψ.hom)
    (G.descentSheafMap φ hφ) (by rfl)
  have hQtriv : ∀ g : H, ρQ g = 1 := fun g ↦ by
    refine LinearMap.ext fun y ↦ ?_
    induction y using Submodule.Quotient.induction_on with
    | H x =>
      change Submodule.Quotient.mk (K₂.toRepresentation g x) = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq]
      exact htriv g x x.2
  obtain ⟨isoQ⟩ := G.nonempty_descentSheaf_iso_constantSheaf (K₂.toSubmodule ⧸ L) ρQ hQtriv
  refine ⟨hmk, ⟨iso ≪≫ G.cokernelDescentSheafMapIso φ hφ ψ hψ (Submodule.inclusion_injective hle)
      L.mkQ_surjective (fun y hy ↦ ?_) (fun x ↦ ?_) ≪≫ isoQ ≪≫
      (constantSheaf (smallEtaleTopology Y) (ModuleCat.{max (u + 1) v} Λ)).mapIso
        (LinearEquiv.toModuleIso e)⟩⟩
  · exact ⟨⟨y, (Submodule.Quotient.mk_eq_zero L).1 hy⟩, rfl⟩
  · exact (Submodule.Quotient.mk_eq_zero L).2 x.2

/-- The subsheaf attached to the zero subrepresentation is zero. -/
theorem isZero_descentSubobject' (K : Subrepresentation ρ)
    (hK : ∀ x ∈ K.toSubmodule, x = 0) :
    IsZero (Subobject.underlying.obj (descentSubobject' G ρ Ψ K)) := by
  have : Subsingleton K.toSubmodule :=
    ⟨fun a b ↦ Subtype.ext ((hK a a.2).trans (hK b b.2).symm)⟩
  have := G.mono_descentSheafMap (ρ₁ := K.toRepresentation) (ρ₂ := ρ) K.toSubmodule.subtype
    (fun _ _ ↦ rfl) K.toSubmodule.injective_subtype
  exact (G.isZero_descentSheaf (ρ₁ := K.toRepresentation)).of_iso (Subobject.underlyingIso _)

/-- The subsheaf attached to the whole representation is the whole sheaf. -/
theorem isIso_descentSubobject'_arrow (K : Subrepresentation ρ) (hK : ∀ x, x ∈ K.toSubmodule) :
    IsIso (descentSubobject' G ρ Ψ K).arrow := by
  have := G.isIso_descentSheafMap (ρ₁ := K.toRepresentation) (ρ₂ := ρ) K.toSubmodule.subtype
    (fun _ _ ↦ rfl) ⟨K.toSubmodule.injective_subtype, fun x ↦ ⟨⟨x, hK x⟩, rfl⟩⟩
  have := G.mono_descentSheafMap (ρ₁ := K.toRepresentation) (ρ₂ := ρ) K.toSubmodule.subtype
    (fun _ _ ↦ rfl) K.toSubmodule.injective_subtype
  change IsIso (Subobject.mk _).arrow
  rw [← Subobject.underlyingIso_hom_comp_eq_mk]
  infer_instance

end Step

section Assembly

variable (ℓ n : ℕ) [Fact ℓ.Prime] {Y : Scheme.{u}} {H : Type w} [Group H] [Finite H]
  (G : EtaleGaloisCovering Y H) {N : Type (u + 1)} [AddCommGroup N]
  [Module (ZMod (ℓ ^ (n + 1))) N] [Finite N] (ρ : Representation (ZMod (ℓ ^ (n + 1))) H N)
  {B : Sheaf (smallEtaleTopology Y) (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))}
  (Ψ : G.descentSheaf.{u, 0, w, u + 1} (ZMod (ℓ ^ (n + 1))) N ρ ≅ B)

include ρ Ψ in
/-- **A simple filtration of a descent sheaf.**  If `H` is an `ℓ`-group and `N` a finite
`ℤ/ℓⁿ⁺¹`-module with an action of `H`, then `D(N) ≅ B` has a filtration by subobjects from `0`
to `B` of length `m` (where `#N = ℓ^m`) whose successive quotients are all
`const(ℤ/ℓⁿ⁺¹ ⧸ (ℓ))`. -/
theorem exists_relSeries_constantStepWith_descent [ConnectedSpace G.cover.left]
    (hH : IsPGroup ℓ H) :
    ∃ Xs : RelSeries (ConstantStepWith B (ModuleCat.of (ZMod (ℓ ^ (n + 1)))
        (ULift.{u + 1} (ZMod (ℓ ^ (n + 1)) ⧸ Ideal.span {((ℓ : ℕ) : ZMod (ℓ ^ (n + 1)))})))),
      Nat.card N = ℓ ^ Xs.length ∧
        IsZero (Subobject.underlying.obj Xs.head) ∧ IsIso Xs.last.arrow := by
  obtain ⟨s, hhead, hlast, hcard⟩ :=
    exists_simpleChain_bot_top.{u + 1, u + 1, w} ℓ n ρ hH
  have hstab : ∀ i, Stab ℓ n ρ (s i) := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      have : s (Fin.last s.length) = ⊤ := hlast
      rw [this]; intro g x _; trivial
    | cast j => exact (s.step j).1
  let K : Fin (s.length + 1) → Subrepresentation ρ := fun i => ⟨s i, hstab i⟩
  refine ⟨⟨s.length, fun i => descentSubobject' G ρ Ψ (K i), fun j => ?_⟩, hcard, ?_, ?_⟩
  · obtain ⟨-, hle, htr, ⟨e⟩⟩ := s.step j
    exact descentSubobject_step_of_linearEquiv G ρ Ψ (K j.castSucc) (K j.succ) hle htr _ e
  · refine isZero_descentSubobject' G ρ Ψ _ fun x hx => ?_
    have : x ∈ s.head := hx
    rw [hhead] at this
    exact (Submodule.mem_bot _).1 this
  · refine isIso_descentSubobject'_arrow G ρ Ψ _ fun x => ?_
    have : x ∈ s.last := by rw [hlast]; trivial
    exact this

end Assembly

section Regular

open AlgebraicGeometry.EtaleGaloisCovering

variable (A : Type) [CommRing A] (H : Type) [Group H]

/-- The right regular representation of `H` on `A[H]` (lifted to `Type (u+1)`), as a
representation over `A`. -/
noncomputable def regularRepresentation :
    Representation A H (ULift.{u + 1} (MonoidAlgebra A H)) where
  toFun h := (rightRegularRepULift.{u} A H h).restrictScalars A
  map_one' := by
    ext y
    simp [map_one]
  map_mul' h h' := by
    ext y
    simp [map_mul]

variable {A H}
variable {Y : Scheme.{u}} (G : EtaleGaloisCovering Y H)

/-- Sectionwise identification of the two descent presheaves. -/
noncomputable def regularSectionsEquiv (W : Y.Etaleᵒᵖ) :
    ((G.descentSheaf.{u, 0, 0, u + 1} A (ULift.{u + 1} (MonoidAlgebra A H))
        (regularRepresentation.{u} A H)).obj.obj W : ModuleCat A) ≃ₗ[A]
      ((G.regularDescentRestrictScalars (A := A)).obj.obj W : ModuleCat A) where
  toFun f := ⟨f.1, f.2⟩
  invFun f := ⟨f.1, f.2⟩
  map_add' _ _ := rfl
  map_smul' c f := by
    refine Subtype.ext (LocallyConstant.ext fun z => ULift.ext ?_)
    change c • (f.1 z).down = MonoidAlgebra.single 1 c * (f.1 z).down
    have h : (MonoidAlgebra.single (1 : H) c : MonoidAlgebra A H) =
        algebraMap A (MonoidAlgebra A H) c := by
      rw [MonoidAlgebra.coe_algebraMap]
      rfl
    rw [h, ← Algebra.smul_def]
  left_inv _ := rfl
  right_inv _ := rfl

/-- The restriction of scalars to `A` of the descent sheaf of the
`A`-module `A[H]` with the right regular representation. -/
noncomputable def regularDescentRestrictScalarsIso' :
    G.descentSheaf.{u, 0, 0, u + 1} A (ULift.{u + 1} (MonoidAlgebra A H))
        (regularRepresentation.{u} A H) ≅
      G.regularDescentRestrictScalars (A := A) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun W => (regularSectionsEquiv G W).toModuleIso)
      (fun f => by
        ext z
        exact Subtype.ext (LocallyConstant.ext fun w => rfl)))

end Regular

section Final

variable (ℓ n : ℕ) [Fact ℓ.Prime] (H : Type) [Group H] [Fintype H]

omit [Group H] in
theorem natCard_regular :
    Nat.card (ULift.{u + 1} (MonoidAlgebra (ZMod (ℓ ^ (n + 1))) H)) =
      ℓ ^ ((n + 1) * Fintype.card H) := by
  have : NeZero (ℓ ^ (n + 1)) := ⟨pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)⟩
  rw [Nat.card_ulift, Nat.card_congr (MonoidAlgebra.coeffEquiv.trans
    (Finsupp.equivFunOnFinite : (H →₀ ZMod (ℓ ^ (n + 1))) ≃
      (H → ZMod (ℓ ^ (n + 1))))), Nat.card_fun,
    Nat.card_zmod, Nat.card_eq_fintype_card, ← pow_mul]

/-- **(L2)** The descent sheaf `D(Λₙ[H])|_{Λₙ}` of a Galois covering with `ℓ`-group `H` has a
filtration of length `(n+1)·#H` whose successive quotients are all `const(𝔽_ℓ)`
(in the form of `ConstantStepWith`). -/
theorem exists_relSeries_constantStepWith_regular {Y : Scheme.{u}}
    (G : EtaleGaloisCovering Y H) [ConnectedSpace G.cover.left] (hH : IsPGroup ℓ H) :
    ∃ Xs : RelSeries (ConstantStepWith
        (G.regularDescentRestrictScalars (A := ZMod (ℓ ^ (n + 1))))
        (ModuleCat.of (ZMod (ℓ ^ (n + 1)))
          (ULift.{u + 1} (ZMod (ℓ ^ (n + 1)) ⧸ Ideal.span {((ℓ : ℕ) : ZMod (ℓ ^ (n + 1)))})))),
      Xs.length = (n + 1) * Fintype.card H ∧
        IsZero (Subobject.underlying.obj Xs.head) ∧ IsIso Xs.last.arrow := by
  have : NeZero (ℓ ^ (n + 1)) := ⟨pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)⟩
  have : Finite (MonoidAlgebra (ZMod (ℓ ^ (n + 1))) H) :=
    Finite.of_equiv (H → ZMod (ℓ ^ (n + 1))) (MonoidAlgebra.coeffEquiv.trans
      (Finsupp.equivFunOnFinite : (H →₀ ZMod (ℓ ^ (n + 1))) ≃ (H → ZMod (ℓ ^ (n + 1))))).symm
  have : Finite (ULift.{u + 1} (MonoidAlgebra (ZMod (ℓ ^ (n + 1))) H)) :=
    Finite.of_equiv _ Equiv.ulift.symm
  obtain ⟨Xs, hc, h0, h1⟩ := exists_relSeries_constantStepWith_descent ℓ n G
    (regularRepresentation.{u} (ZMod (ℓ ^ (n + 1))) H)
    (regularDescentRestrictScalarsIso' G) hH
  refine ⟨Xs, ?_, h0, h1⟩
  rw [natCard_regular] at hc
  exact (Nat.pow_right_injective (Fact.out : ℓ.Prime).two_le hc).symm

end Final

end DirichletWeylBound.CharSum
