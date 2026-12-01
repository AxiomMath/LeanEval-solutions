module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import Mathlib.RepresentationTheory.Maschke
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.fpp.Basic

/-! # Clifford theory for finite modules (adapted from `CFSG.FeitThompson.Representations.CliffordIsotypicDecomposition`)

Isotypic components of the restriction of an irreducible `k[G]`-module to a normal subgroup `N`,
without any hypothesis on the characteristic: semisimplicity of the restriction is a hypothesis
(`hss`) and is proved separately. -/

@[expose] public section

set_option autoImplicit true
set_option maxSynthPendingDepth 3

namespace NikolovSegal.RelComm.Clifford

open MonoidAlgebra Representation

section Semilinear

variable {R M M' : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {ε ε' : R →+* R} [RingHomInvPair ε ε'] [RingHomInvPair ε' ε]

def semilinearConjEnd (ψ : M ≃ₛₗ[ε] M') (f : Module.End R M') : Module.End R M where
  toFun x := ψ.symm (f (ψ x))
  map_add' x y := by simp
  map_smul' a x := by
    simp only [RingHom.id_apply, map_smulₛₗ]
    rw [RingHomInvPair.comp_apply_eq₂]

lemma apply_semilinearConjEnd (ψ : M ≃ₛₗ[ε] M') (f : Module.End R M') (x : M) :
    ψ (semilinearConjEnd ψ f x) = f (ψ x) := by simp [semilinearConjEnd]

lemma isFullyInvariant_map_of_semilinearEquiv (ψ : M ≃ₛₗ[ε] M') {p : Submodule R M}
    (hp : p.IsFullyInvariant) : (p.map (ψ : M →ₛₗ[ε] M')).IsFullyInvariant := fun f x hx => by
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
  exact Submodule.mem_comap.2 (Submodule.mem_map.2
    ⟨semilinearConjEnd ψ f y, hp _ hy, apply_semilinearConjEnd ψ f y⟩)

lemma isSemisimpleModule_of_semilinearEquiv (ψ : M ≃ₛₗ[ε] M') [IsSemisimpleModule R M] :
    IsSemisimpleModule R M' :=
  { (Submodule.orderIsoMapComap ψ).complementedLattice with }

lemma isIsotypic_of_semilinearEquiv (ψ : M ≃ₛₗ[ε] M') [IsSemisimpleModule R M]
    (h : IsIsotypic R M) : IsIsotypic R M' := by
  have := isSemisimpleModule_of_semilinearEquiv ψ
  rw [isIsotypic_iff_isFullyInvariant_imp_bot_or_top] at h ⊢
  intro q hq
  rcases h _ (isFullyInvariant_map_of_semilinearEquiv ψ.symm hq) with h1 | h1
  · exact Or.inl ((Submodule.map_eq_bot_iff (e := ψ.symm)).1 h1)
  · refine Or.inr ?_
    have h2 : (q.map (ψ.symm : M' →ₛₗ[ε'] M)).map (ψ : M →ₛₗ[ε] M') = q :=
      (Submodule.map_symm_eq_iff ψ).mp rfl
    rw [h1] at h2
    simpa using h2.symm

lemma map_mem_isotypicComponents [IsSemisimpleModule R M] (ψ : M ≃ₛₗ[ε] M')
    {c : Submodule R M} (hc : c ∈ isotypicComponents R M) :
    c.map (ψ : M →ₛₗ[ε] M') ∈ isotypicComponents R M' := by
  have := isSemisimpleModule_of_semilinearEquiv ψ (R := R) (M := M) (M' := M')
  rw [mem_isotypicComponents_iff] at hc ⊢
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨isIsotypic_of_semilinearEquiv (ψ.submoduleMap c) h1,
    isFullyInvariant_map_of_semilinearEquiv ψ h2, ?_⟩
  simpa [Submodule.map_eq_bot_iff] using h3

end Semilinear

section Comparable

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

lemma eq_of_mem_isotypicComponents_of_le {c d : Submodule R M}
    (hc : c ∈ isotypicComponents R M) (hd : d ∈ isotypicComponents R M) (hcd : c ≤ d) : c = d := by
  by_contra hne
  have hdisj : Disjoint c (sSup (isotypicComponents R M \ {c})) :=
    sSupIndep_isotypicComponents R M hc
  have hle : d ≤ sSup (isotypicComponents R M \ {c}) :=
    le_sSup ⟨hd, by simpa using Ne.symm hne⟩
  have hbot : c = ⊥ := by simpa using (hdisj.mono_right hle).eq_bot_of_le hcd
  obtain ⟨S, hS, rfl⟩ := hc
  exact absurd hbot (bot_lt_isotypicComponent S).ne'

end Comparable

section MapsSup

variable {R M M₂ : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M₂] [Module R M₂]

lemma Submodule.map_sSup (f : M →ₗ[R] M₂) (s : Set (Submodule R M)) :
    (sSup s).map f = sSup (Submodule.map f '' s) := by
  rw [sSup_eq_iSup', Submodule.map_iSup, sSup_image']

end MapsSup

attribute [local instance] RingHomInvPair.of_ringEquiv

local instance ringHomInvPairSymmSelf {R : Type*} [Semiring R] (e : R ≃+* R) :
    RingHomInvPair (e.symm : R →+* R) (e : R →+* R) :=
  RingHomInvPair.symm (e : R →+* R) (e.symm : R →+* R)

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

@[expose] noncomputable def resSubgroup (ρ : Representation k G V) (N : Subgroup G) :
    Representation k N V := ρ.comp N.subtype

@[simp] lemma resSubgroup_apply (ρ : Representation k G V) (N : Subgroup G) (n : N) :
    resSubgroup ρ N n = ρ (n : G) := rfl

noncomputable def conjAlg (k : Type*) [Field k] {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (g : G) : MonoidAlgebra k N ≃+* MonoidAlgebra k N :=
  (MonoidAlgebra.domCongr k k (MulAut.conjNormal g)).toRingEquiv

@[simp] lemma conjAlg_of (N : Subgroup G) [N.Normal] (g : G) (n : N) :
    conjAlg k N g (MonoidAlgebra.of k N n) = MonoidAlgebra.of k N (MulAut.conjNormal g n) := by
  simp [conjAlg, MonoidAlgebra.of_apply]

@[simp] lemma conjAlg_smul (N : Subgroup G) [N.Normal] (g : G) (c : k) (r : MonoidAlgebra k N) :
    conjAlg k N g (c • r) = c • conjAlg k N g r := by simp [conjAlg]

variable (ρ : Representation k G V) (N : Subgroup G)

lemma rho_asAlgebraHom_conjAlg [N.Normal] (g : G) (r : MonoidAlgebra k N) (x : V) :
    ρ g ((resSubgroup ρ N).asAlgebraHom r x)
      = (resSubgroup ρ N).asAlgebraHom (conjAlg k N g r) (ρ g x) := by
  induction r using MonoidAlgebra.induction_on with
  | of n =>
      rw [conjAlg_of, Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]
      change ρ g (ρ (n : G) x) = ρ ((MulAut.conjNormal g n : N) : G) (ρ g x)
      rw [MulAut.conjNormal_apply, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul,
        ← map_mul]
      congr 2
      rw [mul_assoc (g * (n : G)), inv_mul_cancel, mul_one]
  | add r s hr hs => simp [hr, hs]
  | smul c r hr => simp [hr]

variable [N.Normal]

noncomputable def conjEquiv (g : G) :
    (resSubgroup ρ N).asModule
      ≃ₛₗ[(conjAlg k N g : MonoidAlgebra k N →+* MonoidAlgebra k N)]
      (resSubgroup ρ N).asModule where
  toFun x := (resSubgroup ρ N).asModuleEquiv.symm (ρ g ((resSubgroup ρ N).asModuleEquiv x))
  map_add' x y := by simp
  map_smul' r x := by
    apply (resSubgroup ρ N).asModuleEquiv.injective
    rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
      Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
      rho_asAlgebraHom_conjAlg]
    rfl
  invFun x := (resSubgroup ρ N).asModuleEquiv.symm (ρ g⁻¹ ((resSubgroup ρ N).asModuleEquiv x))
  left_inv x := by
    simp only [LinearEquiv.apply_symm_apply, ← Module.End.mul_apply, ← map_mul]; simp
  right_inv x := by
    simp only [LinearEquiv.apply_symm_apply, ← Module.End.mul_apply, ← map_mul]; simp

@[simp] lemma asModuleEquiv_conjEquiv (g : G) (x : (resSubgroup ρ N).asModule) :
    (resSubgroup ρ N).asModuleEquiv (conjEquiv ρ N g x)
      = ρ g ((resSubgroup ρ N).asModuleEquiv x) := by simp [conjEquiv]

noncomputable def toSubspace : Submodule k (resSubgroup ρ N).asModule ≃o Submodule k V :=
  Submodule.orderIsoMapComap (resSubgroup ρ N).asModuleEquiv

noncomputable def compAsSubspace
    (c : Submodule (MonoidAlgebra k N) (resSubgroup ρ N).asModule) : Submodule k V :=
  toSubspace ρ N (Submodule.restrictScalars k c)

@[simp] lemma mem_compAsSubspace
    (c : Submodule (MonoidAlgebra k N) (resSubgroup ρ N).asModule) (v : V) :
    v ∈ compAsSubspace ρ N c ↔ (resSubgroup ρ N).asModuleEquiv.symm v ∈ c := by
  simp [compAsSubspace, toSubspace, Submodule.mem_map_equiv]

lemma compAsSubspace_injective : Function.Injective (compAsSubspace ρ N) := fun _ _ h =>
  Submodule.restrictScalars_injective k _ _ ((toSubspace ρ N).injective h)

@[simp] lemma compAsSubspace_bot : compAsSubspace ρ N ⊥ = ⊥ := by
  simp [compAsSubspace, toSubspace]

lemma sSup_image_compAsSubspace
    (s : Set (Submodule (MonoidAlgebra k N) (resSubgroup ρ N).asModule)) :
    sSup (compAsSubspace ρ N '' s) = compAsSubspace ρ N (sSup s) := by
  have h : compAsSubspace ρ N = (toSubspace ρ N) ∘ (Submodule.restrictScalars k) := rfl
  rw [h, Set.image_comp, ← FrameHomClass.map_sSup (toSubspace ρ N),
    ← Submodule.restrictScalars_sSup]
  rfl

lemma compAsSubspace_inf (c d : Submodule (MonoidAlgebra k N) (resSubgroup ρ N).asModule) :
    compAsSubspace ρ N c ⊓ compAsSubspace ρ N d = compAsSubspace ρ N (c ⊓ d) := by
  rw [compAsSubspace, compAsSubspace, compAsSubspace, ← map_inf, ← Submodule.restrictScalars_inf]

noncomputable def comps : Set (Submodule k V) :=
  compAsSubspace ρ N '' isotypicComponents (MonoidAlgebra k N) (resSubgroup ρ N).asModule

lemma compAsSubspace_mem_comps
    {c : Submodule (MonoidAlgebra k N) (resSubgroup ρ N).asModule}
    (hc : c ∈ isotypicComponents (MonoidAlgebra k N) (resSubgroup ρ N).asModule) :
    compAsSubspace ρ N c ∈ comps ρ N := ⟨c, hc, rfl⟩

lemma mem_comps_iff {W : Submodule k V} :
    W ∈ comps ρ N ↔ ∃ c ∈ isotypicComponents (MonoidAlgebra k N) (resSubgroup ρ N).asModule,
      compAsSubspace ρ N c = W := Iff.rfl

lemma ne_bot_of_mem_comps {W : Submodule k V} (hW : W ∈ comps ρ N) : W ≠ ⊥ := by
  obtain ⟨c, ⟨S, hS, rfl⟩, rfl⟩ := hW
  intro hcon
  rw [← compAsSubspace_bot ρ N] at hcon
  exact (bot_lt_isotypicComponent S).ne' (compAsSubspace_injective ρ N hcon)

lemma smul_mem_of_mem_comps {W : Submodule k V} (hW : W ∈ comps ρ N) (n : N) {v : V}
    (hv : v ∈ W) : ρ (n : G) v ∈ W := by
  obtain ⟨c, hc, rfl⟩ := hW
  rw [mem_compAsSubspace] at hv ⊢
  have h : MonoidAlgebra.of k N n • (resSubgroup ρ N).asModuleEquiv.symm v ∈ c := c.smul_mem _ hv
  have h2 := Representation.asModuleEquiv_map_smul (resSubgroup ρ N) (MonoidAlgebra.of k N n)
    ((resSubgroup ρ N).asModuleEquiv.symm v)
  rw [Representation.asAlgebraHom_of, LinearEquiv.apply_symm_apply] at h2
  have h3 : (resSubgroup ρ N).asModuleEquiv.symm (ρ (n : G) v) =
      MonoidAlgebra.of k N n • (resSubgroup ρ N).asModuleEquiv.symm v := by
    apply (resSubgroup ρ N).asModuleEquiv.injective
    rw [LinearEquiv.apply_symm_apply, h2]; rfl
  exact h3 ▸ h

theorem sSupIndep_comps : sSupIndep (comps ρ N) := by
  have key := sSupIndep_isotypicComponents (MonoidAlgebra k N) (resSubgroup ρ N).asModule
  intro W hW
  obtain ⟨c, hc, rfl⟩ := hW
  have himg : comps ρ N \ {compAsSubspace ρ N c} = compAsSubspace ρ N ''
      (isotypicComponents (MonoidAlgebra k N) (resSubgroup ρ N).asModule \ {c}) := by
    rw [comps, Set.image_sdiff (compAsSubspace_injective ρ N), Set.image_singleton]
  rw [himg, disjoint_iff, sSup_image_compAsSubspace, compAsSubspace_inf,
    (disjoint_iff).1 (key hc), compAsSubspace_bot]

theorem sSup_comps [hss : IsSemisimpleModule (MonoidAlgebra k N) (resSubgroup ρ N).asModule] :
    sSup (comps ρ N) = ⊤ := by
  rw [comps, sSup_image_compAsSubspace,
    sSup_isotypicComponents (MonoidAlgebra k N) (resSubgroup ρ N).asModule]
  simp [compAsSubspace, toSubspace]

theorem directSum_comps
    [IsSemisimpleModule (MonoidAlgebra k N) (resSubgroup ρ N).asModule] :
    DirectSum.IsInternal (fun W : comps ρ N => (W : Submodule k V)) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((sSupIndep_iff _).1 (sSupIndep_comps ρ N)) ?_
  rw [← sSup_eq_iSup', sSup_comps ρ N]

theorem map_mem_comps [IsSemisimpleModule (MonoidAlgebra k N) (resSubgroup ρ N).asModule] (g : G)
    {W : Submodule k V}
    (hW : W ∈ comps ρ N) : W.map (ρ g) ∈ comps ρ N := by
  obtain ⟨c, hc, rfl⟩ := hW
  refine ⟨c.map (conjEquiv ρ N g : (resSubgroup ρ N).asModule
    →ₛₗ[(conjAlg k N g : MonoidAlgebra k N →+* MonoidAlgebra k N)] (resSubgroup ρ N).asModule),
    map_mem_isotypicComponents _ hc, ?_⟩
  ext v
  simp only [mem_compAsSubspace, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨y, hy, hyv⟩
    refine ⟨(resSubgroup ρ N).asModuleEquiv y, by simpa using hy, ?_⟩
    have h := congrArg (resSubgroup ρ N).asModuleEquiv hyv
    rw [LinearEquiv.apply_symm_apply] at h
    rw [← asModuleEquiv_conjEquiv]
    exact h
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(resSubgroup ρ N).asModuleEquiv.symm w, hw, ?_⟩
    apply (resSubgroup ρ N).asModuleEquiv.injective
    rw [LinearEquiv.apply_symm_apply, asModuleEquiv_conjEquiv, LinearEquiv.apply_symm_apply]

@[simp] lemma compAsSubspace_top : compAsSubspace ρ N ⊤ = ⊤ := by
  simp [compAsSubspace, toSubspace]

theorem isAtom_map_conjEquiv (g : G)
    {S : Submodule (MonoidAlgebra k N) (resSubgroup ρ N).asModule} (hS : IsAtom S) :
    IsAtom (S.map (conjEquiv ρ N g : (resSubgroup ρ N).asModule →ₛₗ[(conjAlg k N g :
      MonoidAlgebra k N →+* MonoidAlgebra k N)] (resSubgroup ρ N).asModule)) :=
  (OrderIso.isAtom_iff (Submodule.orderIsoMapComap (conjEquiv ρ N g)) S).2 hS

lemma conjEquiv_mem_sSup_simples (g : G)
    {x : (resSubgroup ρ N).asModule}
    (hx : x ∈ sSup {m : Submodule (MonoidAlgebra k N) (resSubgroup ρ N).asModule |
      IsSimpleModule (MonoidAlgebra k N) m}) :
    conjEquiv ρ N g x ∈ sSup {m : Submodule (MonoidAlgebra k N) (resSubgroup ρ N).asModule |
      IsSimpleModule (MonoidAlgebra k N) m} := by
  set T := sSup {m : Submodule (MonoidAlgebra k N) (resSubgroup ρ N).asModule |
      IsSimpleModule (MonoidAlgebra k N) m} with hT
  have hle : T ≤ T.comap (conjEquiv ρ N g : (resSubgroup ρ N).asModule →ₛₗ[(conjAlg k N g :
      MonoidAlgebra k N →+* MonoidAlgebra k N)] (resSubgroup ρ N).asModule) := by
    refine sSup_le fun S hS => ?_
    rw [← Submodule.map_le_iff_le_comap]
    refine le_sSup ?_
    have hS' : IsAtom S := isSimpleModule_iff_isAtom.1 hS
    exact isSimpleModule_iff_isAtom.2 (isAtom_map_conjEquiv ρ N g hS')
  exact hle hx

/-- The restriction of a finite irreducible representation to a normal subgroup is a semisimple
module over the group algebra of the subgroup (Clifford), in every characteristic. -/
theorem isSemisimpleModule_of_irreducible [Finite V] [Nontrivial V] (hirr : ρ.IsIrreducible) :
    IsSemisimpleModule (MonoidAlgebra k N) (resSubgroup ρ N).asModule := by
  classical
  set R := MonoidAlgebra k N
  set X := (resSubgroup ρ N).asModule
  haveI : Finite X := inferInstanceAs (Finite V)
  haveI : Nontrivial X := inferInstanceAs (Nontrivial V)
  haveI : Finite (Submodule R X) :=
    Finite.of_injective (fun p : Submodule R X => (p : Set X)) SetLike.coe_injective
  haveI : IsAtomic (Submodule R X) := inferInstance
  set T := sSup {m : Submodule R X | IsSimpleModule R m} with hT
  apply IsSemisimpleModule.of_sSup_simples_eq_top
  obtain ⟨W, hW⟩ : ∃ m : Submodule R X, IsSimpleModule R m := by
    simpa only [isSimpleModule_iff_isAtom] using IsAtomic.exists_atom (Submodule R X)
  have hWT : W ≤ T := le_sSup hW
  have hWne : W ≠ ⊥ := fun h => by
    have := (IsSimpleModule.nontrivial R W)
    rw [h] at this
    exact not_nontrivial _ this
  let Tk : Subrepresentation ρ :=
    ⟨compAsSubspace ρ N T, fun g v hv => by
      rw [mem_compAsSubspace] at hv ⊢
      have h1 := conjEquiv_mem_sSup_simples ρ N g hv
      have h2 : (resSubgroup ρ N).asModuleEquiv.symm (ρ g v) =
          conjEquiv ρ N g ((resSubgroup ρ N).asModuleEquiv.symm v) := by
        apply (resSubgroup ρ N).asModuleEquiv.injective
        rw [asModuleEquiv_conjEquiv, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      rw [h2]; exact h1⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top Tk with h | h
  · exfalso
    have h' := congrArg Subrepresentation.toSubmodule h
    have h'' : compAsSubspace ρ N T = compAsSubspace ρ N ⊥ := by
      rw [compAsSubspace_bot]; exact h'
    exact hWne (le_bot_iff.1 ((compAsSubspace_injective ρ N h'') ▸ hWT))
  · have h' := congrArg Subrepresentation.toSubmodule h
    exact compAsSubspace_injective ρ N (by rw [compAsSubspace_top]; exact h')

lemma asModuleEquiv_of_smul (n : N) (x : (resSubgroup ρ N).asModule) :
    (resSubgroup ρ N).asModuleEquiv (MonoidAlgebra.of k N n • x) =
      ρ (n : G) ((resSubgroup ρ N).asModuleEquiv x) := by
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]; rfl

/-- The `S`-fixed vectors, for `S ⊴ N`, form a `k[N]`-submodule. -/
def fixedSub (S : Subgroup N) (hS : S.Normal) :
    Submodule (MonoidAlgebra k N) (resSubgroup ρ N).asModule where
  carrier := {x | ∀ s ∈ S, MonoidAlgebra.of k N s • x = x}
  zero_mem' := fun s _ => smul_zero _
  add_mem' := fun {x y} hx hy s hs => by rw [smul_add, hx s hs, hy s hs]
  smul_mem' := fun r x hx => by
    induction r using MonoidAlgebra.induction_on with
    | of n =>
        intro s hs
        have h1 : MonoidAlgebra.of k N s • (MonoidAlgebra.of k N n • x) =
            MonoidAlgebra.of k N n • (MonoidAlgebra.of k N (n⁻¹ * s * n) • x) := by
          rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, mul_assoc, ← mul_assoc n,
            mul_inv_cancel, one_mul]
        rw [h1, hx _ (by simpa [mul_assoc] using hS.conj_mem s hs n⁻¹)]
    | add r r' hr hr' =>
        intro s hs
        rw [add_smul, smul_add, hr s hs, hr' s hs] 
    | smul c r hr =>
        intro s hs
        rw [smul_assoc, smul_comm, hr s hs]

lemma mem_fixedSub (S : Subgroup N) (hS : S.Normal) (x : (resSubgroup ρ N).asModule) :
    x ∈ fixedSub ρ N S hS ↔ ∀ s ∈ S, ρ ((s : N) : G) ((resSubgroup ρ N).asModuleEquiv x) =
      (resSubgroup ρ N).asModuleEquiv x := by
  refine forall₂_congr fun s _ => ?_
  rw [← asModuleEquiv_of_smul]
  exact (resSubgroup ρ N).asModuleEquiv.injective.eq_iff

lemma isotypicComponent_le_fixedSub (S : Subgroup N) (hS : S.Normal)
    (W : Submodule (MonoidAlgebra k N) (resSubgroup ρ N).asModule) [IsSimpleModule (MonoidAlgebra k N) W]
    (hW : W ≤ fixedSub ρ N S hS) :
    isotypicComponent (MonoidAlgebra k N) (resSubgroup ρ N).asModule W ≤ fixedSub ρ N S hS := by
  refine sSup_le fun m ⟨e⟩ x hx s hs => ?_
  have hxe : (⟨x, hx⟩ : m) = e.symm (e ⟨x, hx⟩) := (e.symm_apply_apply _).symm
  have h1 : MonoidAlgebra.of k N s • e ⟨x, hx⟩ = e ⟨x, hx⟩ := Subtype.ext (hW (e ⟨x, hx⟩).2 s hs)
  have h2 : MonoidAlgebra.of k N s • (⟨x, hx⟩ : m) = ⟨x, hx⟩ := by
    rw [hxe, ← map_smul, h1]
  exact congrArg Subtype.val h2

/-- **Clifford, homogeneous case.**  If the irreducible `ρ` restricted to the normal subgroup `N`
is homogeneous (at most one isotypic component) and `S ⊴ N` has a nonzero fixed vector, then `S`
acts trivially. -/
theorem trivial_of_comps_subsingleton [Finite V] [Nontrivial V] (hirr : ρ.IsIrreducible)
    (hsub : ∀ c ∈ comps ρ N, ∀ d ∈ comps ρ N, c = d) (S : Subgroup N) (hS : S.Normal)
    (v : V) (hv0 : v ≠ 0) (hv : ∀ s ∈ S, ρ ((s : N) : G) v = v) :
    ∀ s ∈ S, ∀ w, ρ ((s : N) : G) w = w := by
  haveI hss := isSemisimpleModule_of_irreducible ρ N hirr
  set F := fixedSub ρ N S hS with hF
  have hvF : (resSubgroup ρ N).asModuleEquiv.symm v ∈ F := by
    rw [hF, mem_fixedSub]; simpa using hv
  have hFne : F ≠ ⊥ := by
    intro h
    rw [h, Submodule.mem_bot] at hvF
    exact hv0 (by simpa using hvF)
  obtain ⟨W, hWF, hWs⟩ := (IsSemisimpleModule.eq_bot_or_exists_simple_le F).resolve_left hFne
  have hc : isotypicComponent (MonoidAlgebra k N) (resSubgroup ρ N).asModule W ∈
      isotypicComponents (MonoidAlgebra k N) (resSubgroup ρ N).asModule := ⟨W, hWs, rfl⟩
  have hcF := isotypicComponent_le_fixedSub ρ N S hS W hWF
  have hck := compAsSubspace_mem_comps ρ N hc
  have htop : compAsSubspace ρ N (isotypicComponent (MonoidAlgebra k N)
      (resSubgroup ρ N).asModule W) = ⊤ := by
    rw [eq_top_iff, ← sSup_comps ρ N]
    exact sSup_le fun d hd => (hsub d hd _ hck).le
  have hcall : isotypicComponent (MonoidAlgebra k N) (resSubgroup ρ N).asModule W = ⊤ :=
    compAsSubspace_injective ρ N (by rw [htop, compAsSubspace_top])
  intro s hs w
  have : (resSubgroup ρ N).asModuleEquiv.symm w ∈ F := hcF (hcall ▸ Submodule.mem_top)
  rw [hF, mem_fixedSub] at this
  simpa using this s hs

theorem card_eq_prod_comps [Finite V] [IsSemisimpleModule (MonoidAlgebra k N) (resSubgroup ρ N).asModule]
    [Fintype (comps ρ N)] :
    Nat.card V = ∏ W : comps ρ N, Nat.card (W : Submodule k V) := by
  classical
  have h := directSum_comps ρ N
  let e : (DirectSum (comps ρ N) fun W : comps ρ N => (W : Submodule k V)) ≃ₗ[k] V :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap fun W : comps ρ N => (W : Submodule k V)) h
  rw [← Nat.card_congr e.toEquiv,
    Nat.card_congr (DirectSum.linearEquivFunOnFintype k (comps ρ N)
      fun W : comps ρ N => (W : Submodule k V)).toEquiv, Nat.card_pi]

/-- If the restriction has two distinct isotypic components, `V` is a direct sum of `n ≥ 2` nonzero
subspaces permuted by `G`. -/
theorem exists_decomp [Finite V] [IsSemisimpleModule (MonoidAlgebra k N) (resSubgroup ρ N).asModule]
    (hne : ∃ c ∈ comps ρ N, ∃ d ∈ comps ρ N, c ≠ d) :
    ∃ (n : ℕ) (W : Fin n → Submodule k V), 2 ≤ n ∧ (∀ i, W i ≠ ⊥) ∧ (⨆ i, W i) = ⊤ ∧
      Nat.card V = ∏ i, Nat.card (W i) ∧ ∀ (g : G) (i : Fin n), ∃ j, (W i).map (ρ g) = W j := by
  classical
  haveI : Finite (Submodule k V) :=
    Finite.of_injective (fun p : Submodule k V => (p : Set V)) SetLike.coe_injective
  haveI : Finite (comps ρ N) := Finite.of_injective (fun c : comps ρ N => c.1) Subtype.val_injective
  haveI : Fintype (comps ρ N) := Fintype.ofFinite _
  let e : comps ρ N ≃ Fin (Fintype.card (comps ρ N)) := Fintype.equivFin _
  refine ⟨Fintype.card (comps ρ N), fun i => (e.symm i).1, ?_, fun i => ne_bot_of_mem_comps ρ N
    (e.symm i).2, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, d, hd, hcd⟩ := hne
    have : Nontrivial (comps ρ N) := ⟨⟨⟨c, hc⟩, ⟨d, hd⟩, fun h => hcd (congrArg Subtype.val h)⟩⟩
    exact Fintype.one_lt_card_iff_nontrivial.2 this
  · rw [← sSup_range, ← sSup_comps ρ N]
    congr 1
    ext W
    constructor
    · rintro ⟨i, rfl⟩; exact (e.symm i).2
    · intro hW; exact ⟨e ⟨W, hW⟩, by simp⟩
  · rw [card_eq_prod_comps ρ N]
    exact Fintype.prod_equiv e _ _ fun W => by simp
  · intro g i
    refine ⟨e ⟨_, map_mem_comps ρ N g (e.symm i).2⟩, ?_⟩
    simp

end NikolovSegal.RelComm.Clifford
