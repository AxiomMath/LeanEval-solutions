module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Glue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Fg

set_option maxSynthPendingDepth 3

/-!
# `horizontal_dense` (cluster P-core)

Choose an affine open `U ∋ y` inside a given open set, apply `finite_exceptional_places` to
`ι : Γ(X, U) ↪ K(X)` and the prime of `y`; all but finitely many places of `F` (among them the
pairwise distinct places of the vertical divisors in `S`) have a point of `closure {y} ∩ U` in
their fibre.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.FibresB

variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k] (f : X ⟶ Spec (.of k))

/-- The `k`-structure on `Γ(X, U)` induced by `f`. -/
@[instance_reducible]
def sectionsAlgebra (U : X.Opens) : Algebra k Γ(X, U) :=
  ((f.appLE ⊤ U (fun _ _ => trivial)).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom).toAlgebra

theorem finiteType_sections [LocallyOfFiniteType f] {U : X.Opens} (hU : IsAffineOpen U) :
    letI := sectionsAlgebra f U
    Algebra.FiniteType k Γ(X, U) := by
  letI := sectionsAlgebra f U
  have hs : Function.Surjective (Scheme.ΓSpecIso (.of k)).inv.hom := fun x =>
    ⟨(Scheme.ΓSpecIso (.of k)).hom x, by simp⟩
  exact (f.finiteType_appLE (isAffineOpen_top _) hU _).comp
    (RingHom.FiniteType.of_surjective _ hs)

/-- `germToFunctionField` as a `k`-algebra map. -/
def germAlgHom (U : X.Opens) [Nonempty U] :
    letI := sectionsAlgebra f U
    letI := functionFieldAlgebra f
    Γ(X, U) →ₐ[k] X.functionField :=
  letI := sectionsAlgebra f U
  letI := functionFieldAlgebra f
  { (X.germToFunctionField U).hom with
    commutes' := fun c => by
      simp only [Scheme.Hom.appLE, Scheme.germToFunctionField, functionFieldAlgebra,
        RingHom.algebraMap_toAlgebra, RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe,
        MonoidHom.toOneHom_coe, MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply]
      rw [CommRingCat.comp_apply, X.presheaf.germ_res_apply]
      rfl }

theorem germAlgHom_apply (U : X.Opens) [Nonempty U] (a : Γ(X, U)) :
    germAlgHom f U a = X.germToFunctionField U a :=
  rfl

variable {f}

theorem horizontal_dense_aux [IsLocallyNoetherian X] [IsNormal X] (hX : NPVar X k f)
    [IsProper f] (F : PencilField f) (hF : F.IsPencil f)
    {y : CodimOne X} (hy : ¬ pVertical f F y) {S : Set (CodimOne X)} (hS : S.Infinite)
    (hSv : ∀ s ∈ S, pVertical f F s) (hSi : S.InjOn fun s => pRing f F s.1) :
    y.1 ∈ closure (⋃ s ∈ S, closure {y.1} ∩ pFibre f F s) := by
  letI := functionFieldAlgebra f
  haveI : CharZero k := hX.charZero
  haveI : Algebra.EssFiniteType k F := essFiniteType_pencilField hX F hF
  rw [mem_closure_iff]
  intro o ho hyo
  obtain ⟨U, hU, hyU, hUo⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (U := ⟨o, ho⟩) (x := y.1) hyo
  haveI : Nonempty U := ⟨⟨y.1, hyU⟩⟩
  letI := sectionsAlgebra f U
  haveI := finiteType_sections f hU
  let ι := germAlgHom f U
  have hι : Function.Injective ι := X.germToFunctionField_injective U
  have hloc : ∀ (x : X) (hx : x ∈ U) (a : X.functionField), a ∈ locRing x ↔
      ∃ s t : Γ(X, U), t ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ∧ a * ι t = ι s :=
    fun x hx a => mem_range_stalk_iff hU x hx a
  have hFA : ∀ a ∈ F, ∃ s t : Γ(X, U), t ∉ (hU.primeIdealOf ⟨y.1, hyU⟩).asIdeal ∧
      a * ι t = ι s := by
    intro a ha
    have hy' : pencilRing F y.1 = F.toSubalgebra.toSubring := not_not.mp hy
    have : a ∈ pencilRing F y.1 := by rw [hy']; exact ha
    exact (hloc y.1 hyU a).1 this.2
  have hfin := finite_exceptional_places ι hι F hF _ hFA
  have hinj : S.InjOn fun s : CodimOne X => pVal F s.2 := by
    intro s hs s' hs' h
    exact hSi hs hs' ((pencilRing_eq_iff F s'.2 s.2).2 h)
  obtain ⟨_, ⟨s, hs, rfl⟩, hsE⟩ := ((hS.image hinj).diff hfin).nonempty
  have h1 : ∀ c : k, algebraMap k F c ∈ pVal F s.2 := fun c => algebraMap_mem_locRing f c s.1
  have h2 : pVal F s.2 ≠ ⊤ := (isVertical_iff F s.2).1 (hSv s hs)
  obtain ⟨𝔭, h𝔭, hq𝔭, hall⟩ : ∃ 𝔭 : Ideal Γ(X, U), 𝔭.IsPrime ∧
      (hU.primeIdealOf ⟨y.1, hyU⟩).asIdeal ≤ 𝔭 ∧ ∀ a : F,
        (∃ s t : Γ(X, U), t ∉ 𝔭 ∧ (a : X.functionField) * ι t = ι s) → a ∈ pVal F s.2 := by
    by_contra hcon
    apply hsE
    refine ⟨h1, h2, fun 𝔭 hp hq => ?_⟩
    by_contra hc
    push Not at hc
    exact hcon ⟨𝔭, hp, hq, hc⟩
  let p : PrimeSpectrum Γ(X, U) := ⟨𝔭, h𝔭⟩
  have hzU := fromSpec_mem hU p
  refine ⟨hU.fromSpec p, hUo hzU, ?_⟩
  simp only [Set.mem_iUnion]
  refine ⟨s, hs, specializes_iff_mem_closure.1 (specializes_fromSpec hU hyU p hq𝔭), ?_⟩
  intro b hb
  refine ⟨hb.1, ?_⟩
  obtain ⟨s', t', ht', he⟩ := (hloc _ hzU b).1 hb.2
  rw [primeIdealOf_fromSpec] at ht'
  exact hall ⟨b, hb.1⟩ ⟨s', t', ht', he⟩

end KLOS.FibresB

end
