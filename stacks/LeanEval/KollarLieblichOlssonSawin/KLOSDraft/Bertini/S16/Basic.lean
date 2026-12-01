module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.GeneralBasis
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.ZariskiBasic

set_option maxSynthPendingDepth 3

/-!
# Generality lemmas for Bertini 10.1.16
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.S16

open KLOS.Bertini

/-- Avoiding a proper subspace is a general condition. -/
theorem isGeneral_notMem_of_ne_top {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (K : Submodule k V) (hK : K ≠ ⊤) :
    IsGeneral (k := k) (V := V) (fun s => s ∉ K) := by
  obtain ⟨φ, hφ0, hker⟩ := Submodule.exists_le_ker_of_lt_top K (lt_top_iff_ne_top.2 hK)
  let b := Module.finBasis k V
  let F : MvPolynomial (Fin (Module.finrank k V)) k :=
    ∑ i, MvPolynomial.C (φ (b i)) * MvPolynomial.X i
  have hF : ∀ s : V, MvPolynomial.eval (coords s) F = φ s := by
    intro s
    calc MvPolynomial.eval (coords s) F = ∑ i, b.repr s i * φ (b i) := by
          simp [F, coords, map_sum, mul_comm, b]
      _ = φ (∑ i, b.repr s i • b i) := by simp only [map_sum, map_smul, smul_eq_mul]
      _ = φ s := by rw [b.sum_repr s]
  refine ⟨F, ?_, fun s hs hsK => hs ?_⟩
  · intro h0
    apply hφ0
    ext s
    have := hF s
    rw [h0, map_zero] at this
    simpa using this.symm
  · rw [hF]
    exact hker hsK

open TopologicalSpace in
/-- In a Noetherian sober `T0` space, a closed subset has only finitely many points maximal for
specialization inside it (the generic points of its irreducible components). -/
theorem finite_maximal_points {X : Type*} [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X]
    [T0Space X] (T : Set X) (hT : IsClosed T) :
    {w : X | w ∈ T ∧ ∀ w' ∈ T, w ∈ closure {w'} → w' = w}.Finite := by
  classical
  set S := {w : X | w ∈ T ∧ ∀ w' ∈ T, w ∈ closure {w'} → w' = w} with hS
  haveI : NoetherianSpace T := inferInstance
  have hfin : (irreducibleComponents T).Finite := NoetherianSpace.finite_irreducibleComponents
  have hmem : ∀ w : S, closure ({(⟨w.1, w.2.1⟩ : T)} : Set T) ∈ irreducibleComponents T := by
    intro w
    refine ⟨isIrreducible_singleton.closure, fun C hC hle => ?_⟩
    intro c hc
    have hC' : IsIrreducible (Subtype.val '' C) := hC.image _ continuous_subtype_val.continuousOn
    obtain ⟨x, hx⟩ := QuasiSober.sober hC'.closure isClosed_closure
    have hCT : Subtype.val '' C ⊆ T := fun a ⟨b, _, hb⟩ => hb ▸ b.2
    have hxT : x ∈ T := by
      have : x ∈ closure (Subtype.val '' C) := hx.mem
      exact closure_minimal hCT hT this
    have hwC : w.1 ∈ Subtype.val '' C :=
      ⟨⟨w.1, w.2.1⟩, hle (subset_closure rfl), rfl⟩
    have hwx : w.1 ∈ closure {x} := by
      rw [hx.def]; exact subset_closure hwC
    have hxw : x = w.1 := w.2.2 x hxT hwx
    have hcx : c.1 ∈ closure {w.1} := by
      rw [← hxw, hx.def]; exact subset_closure ⟨c, hc, rfl⟩
    rw [closure_subtype]
    simpa using hcx
  haveI : Finite (irreducibleComponents T) := hfin.to_subtype
  refine Set.finite_coe_iff.1 (Finite.of_injective
    (fun w : S => (⟨_, hmem w⟩ : irreducibleComponents T)) fun w w' h => ?_)
  have h1 : closure ({(⟨w.1, w.2.1⟩ : T)} : Set T) = closure ({(⟨w'.1, w'.2.1⟩ : T)} : Set T) :=
    congrArg Subtype.val h
  have h2 : Inseparable (⟨w.1, w.2.1⟩ : T) ⟨w'.1, w'.2.1⟩ := (inseparable_iff_closure_eq).2 h1
  have h3 : w.1 = w'.1 := congrArg (fun t : T => t.1) h2.eq
  exact Subtype.ext h3

/-- A nonempty Zariski open subset of a coordinate space, pulled back along a linear equivalence,
is a general condition. -/
theorem isGeneral_of_zariskiOpen_equiv {k : Type*} [Field k] [Infinite k] {V W : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W]
    (e : V ≃ₗ[k] W) {U : Set W} (hU : KLOS.IsZariskiOpen (k := k) U) (hne : U.Nonempty) :
    IsGeneral (k := k) (V := V) (fun s => e s ∈ U) := by
  obtain ⟨n, b, T, hT⟩ := hU
  obtain ⟨w, hw⟩ := hne
  have hmem : ∀ v, v ∈ Uᶜ ↔ ∀ p ∈ T, MvPolynomial.eval (fun i => b.repr v i) p = 0 := fun v => by
    rw [hT]; rfl
  have hw' : ¬ ∀ p ∈ T, MvPolynomial.eval (fun i => b.repr w i) p = 0 := fun h => (hmem w).2 h hw
  simp only [not_forall] at hw'
  obtain ⟨p, hpT, hp⟩ := hw'
  have hp0 : p ≠ 0 := fun h => hp (by simp [h])
  refine isGeneral_of_basis (b.map e.symm) _ p hp0 fun s hs => ?_
  by_contra hsU
  have := (hmem (e s)).1 hsU p hpT
  simp [Module.Basis.map_repr] at hs
  exact hs this

/-- A general condition on the target of a surjective linear map pulls back to a general condition
on the source. -/
theorem isGeneral_comap_surjective {k : Type*} [Field k] [Infinite k] {V V' : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']
    (φ : V →ₗ[k] V') (hφ : Function.Surjective φ) {P : V' → Prop}
    (h : IsGeneral (k := k) (V := V') P) : IsGeneral (k := k) (V := V) (fun s => P (φ s)) := by
  classical
  obtain ⟨F', hF', hP⟩ := h
  let b := Module.finBasis k V
  let b' := Module.finBasis k V'
  let G : MvPolynomial (Fin (Module.finrank k V)) k :=
    MvPolynomial.aeval (fun i : Fin (Module.finrank k V') =>
      ∑ j, MvPolynomial.C (b'.repr (φ (b j)) i) * MvPolynomial.X j) F'
  have hG : ∀ s : V, MvPolynomial.eval (coords s) G = MvPolynomial.eval (coords (φ s)) F' := by
    intro s
    rw [eval_aeval_aux]
    have hfun : (fun i => MvPolynomial.eval (coords s)
        (∑ j, MvPolynomial.C (b'.repr (φ (b j)) i) * MvPolynomial.X j)) = coords (φ s) := by
      funext i
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      have : b'.repr (φ s) i = ∑ j, coords s j * b'.repr (φ (b j)) i := by
        calc b'.repr (φ s) i = b'.repr (φ (∑ j, b.repr s j • b j)) i := by rw [b.sum_repr]
          _ = _ := by
            simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
              Finsupp.smul_apply, smul_eq_mul, coords]
            rfl
      simpa [mul_comm, coords] using this.symm
    rw [hfun]
  refine ⟨G, ?_, fun s hs => hP _ (by rwa [← hG])⟩
  intro hG0
  have : ∃ c : Fin (Module.finrank k V') → k, MvPolynomial.eval c F' ≠ 0 := by
    by_contra hcon
    exact hF' (MvPolynomial.funext fun c => by simpa using not_not.mp (not_exists.mp hcon c))
  obtain ⟨c, hc⟩ := this
  obtain ⟨s, hs⟩ := hφ (b'.equivFun.symm c)
  have hco : coords (φ s) = c := by
    funext i
    rw [show coords (φ s) i = (Module.finBasis k V').repr (φ s) i from rfl, hs]
    simp [Finsupp.single_apply, b']
  have := hG s
  rw [hG0, hco] at this
  simp at this
  exact hc this.symm

open TopologicalSpace in
/-- Every point of a closed subset of a sober `T0` Noetherian space specializes from a point maximal
for specialization inside the subset (a generic point of an irreducible component). -/
theorem exists_maximal_generization {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    [QuasiSober X] [T0Space X] (T : Set X) (hT : IsClosed T) {y : X} (hy : y ∈ T) :
    ∃ b ∈ T, (∀ b' ∈ T, b ∈ closure {b'} → b' = b) ∧ y ∈ closure {b} := by
  classical
  let x₀ : T := ⟨y, hy⟩
  set C : Set T := irreducibleComponent x₀ with hC
  have hCirr : IsIrreducible C := isIrreducible_irreducibleComponent
  have hCmax : C ∈ irreducibleComponents T := irreducibleComponent_mem_irreducibleComponents x₀
  have hx₀C : x₀ ∈ C := mem_irreducibleComponent
  have hC' : IsIrreducible (Subtype.val '' C) :=
    hCirr.image _ continuous_subtype_val.continuousOn
  obtain ⟨b, hb⟩ := QuasiSober.sober hC'.closure isClosed_closure
  have hCT : Subtype.val '' C ⊆ T := fun a ⟨c, _, hc⟩ => hc ▸ c.2
  have hclT : closure (Subtype.val '' C) ⊆ T := closure_minimal hCT hT
  have hbT : b ∈ T := hclT hb.mem
  refine ⟨b, hbT, fun b' hb'T hbb' => ?_, ?_⟩
  · -- maximality
    have hD : IsIrreducible (closure ({(⟨b', hb'T⟩ : T)} : Set T)) :=
      isIrreducible_singleton.closure
    have hsub : C ⊆ closure ({(⟨b', hb'T⟩ : T)} : Set T) := by
      intro c hc
      rw [closure_subtype]
      have h1 : c.1 ∈ closure (Subtype.val '' C) := subset_closure ⟨c, hc, rfl⟩
      rw [← hb.def] at h1
      have h2 : closure ({b} : Set X) ⊆ closure ({b'} : Set X) :=
        closure_minimal (by simpa using hbb') isClosed_closure
      simpa using h2 h1
    have hle := hCmax.2 hD hsub
    have h3 : (⟨b', hb'T⟩ : T) ∈ C := hle (subset_closure rfl)
    have h4 : b' ∈ closure ({b} : Set X) := by
      rw [hb.def]; exact subset_closure ⟨_, h3, rfl⟩
    exact ((specializes_iff_mem_closure.2 hbb').antisymm
      (specializes_iff_mem_closure.2 h4)).eq
  · rw [hb.def]
    exact subset_closure ⟨x₀, hx₀C, rfl⟩

end KLOS.Bertini.S16

end
