module

public import LeanEval.AbsoluteProfiniteRigidity.NikolovSegalStatement
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

/-!
# Profinite completions of finitely generated groups (nodes P1–P3)

P1: profinite completions of f.g. groups are topologically f.g.; P2: with the Nikolov–Segal
statement (NS) as hypothesis, an abstract isomorphism of completions is continuous; P3: for f.g.
residually finite `Δ`, a surjection `Δ ↠ G` with `Δ̂ ≃ₜ* Ĝ` is injective. Reference: Bridson–McReynolds–Reid–Spitler, Ann. of Math. 192 (2020).
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission

open Group

/-- P1: the profinite completion of a finitely generated group is topologically finitely
generated. -/
theorem topFG_profiniteCompletion (G : Type) [Group G] [FG G] :
    IsTopologicallyFinitelyGenerated (profiniteCompletion G) := by
  classical
  obtain ⟨T, hS, hT⟩ := Group.fg_iff.mp ‹FG G›
  let S := hT.toFinset
  have hS : Subgroup.closure (S : Set G) = ⊤ := by simpa [S] using hS
  let f : G →* profiniteCompletion G := (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  refine ⟨S.image f, ?_⟩
  have hrange : Subgroup.closure ((S.image f : Finset _) : Set (profiniteCompletion G)) =
      f.range := by
    rw [Finset.coe_image, ← MonoidHom.map_closure, hS, MonoidHom.range_eq_map]
  rw [hrange, eq_top_iff]
  intro x _
  have hd : Dense (Set.range f) := ProfiniteGrp.ProfiniteCompletion.denseRange (.mk G)
  have : x ∈ closure (Set.range f) := hd x
  exact this

/-- P2: (uses NS) any abstract isomorphism between profinite completions of finitely generated
groups is continuous. -/
theorem continuous_of_mulEquiv (hNS : NikolovSegalStatement)
    (G H : Type) [Group G] [Group H] [FG G] [FG H]
    (e : profiniteCompletion G ≃* profiniteCompletion H) : Continuous e := by
  refine continuous_of_continuousAt_one e.toMonoidHom ?_
  intro s hs
  have hs' : s ∈ nhds (1 : profiniteCompletion H) := by
    simpa using hs
  obtain ⟨V, hVs, hVo, hV1⟩ := mem_nhds_iff.mp hs'
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hVo hV1
  have hfin : Finite (profiniteCompletion H ⧸ N.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have hfi : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hfi' : (N.toSubgroup.comap e.toMonoidHom).FiniteIndex := inferInstance
  have hopen := hNS (profiniteCompletion G) (topFG_profiniteCompletion G)
    (N.toSubgroup.comap e.toMonoidHom)
  have hmem : (N.toSubgroup.comap e.toMonoidHom : Set (profiniteCompletion G)) ∈
      nhds (1 : profiniteCompletion G) :=
    hopen.mem_nhds (one_mem _)
  refine Filter.mem_of_superset hmem ?_
  intro x hx
  exact hVs (hN hx)

/-- P2': the abstract isomorphism upgraded to a topological one. -/
def toContinuousMulEquiv (hNS : NikolovSegalStatement)
    (G H : Type) [Group G] [Group H] [FG G] [FG H]
    (e : profiniteCompletion G ≃* profiniteCompletion H) :
    profiniteCompletion G ≃ₜ* profiniteCompletion H :=
  { e with
    continuous_toFun := continuous_of_mulEquiv hNS G H e
    continuous_invFun := continuous_of_mulEquiv hNS H G e.symm }

open AbsoluteProfiniteRigidity in
/-- The canonical map from a group to its profinite completion. -/
noncomputable def ι (X : Type) [Group X] : X →* profiniteCompletion X :=
  (ProfiniteGrp.ProfiniteCompletion.eta (.of X)).hom

/-- Homomorphisms to finite discrete groups extend continuously to the profinite completion. -/
theorem lift_exists' (X : Type) [Group X] (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (ψ : X →* Q) :
    ∃ ψ' : profiniteCompletion X →* Q, Continuous ψ' ∧ ∀ x, ψ' (ι X x) = ψ x := by
  let P : ProfiniteGrp := ProfiniteGrp.of Q
  let f : GrpCat.of X ⟶ ↧↑P.toProfinite.toTop := GrpCat.ofHom ψ
  have h := ProfiniteGrp.ProfiniteCompletion.lift_eta f
  refine ⟨(ProfiniteGrp.ProfiniteCompletion.lift f).hom.toMonoidHom, (ProfiniteGrp.ProfiniteCompletion.lift f).hom.continuous, fun x => ?_⟩
  have := congrArg (fun k => k.hom x) h
  exact this

/-- The image of `ι X` is dense in the profinite completion. -/
theorem dense_ι (X : Type) [Group X] : DenseRange (ι X) :=
  ProfiniteGrp.ProfiniteCompletion.denseRange (.of X)

/-- A finitely generated group has finitely many homomorphisms to a finite group. -/
theorem finite_hom (Δ Q : Type) [Group Δ] [Group Q] [Group.FG Δ] [Finite Q] : Finite (Δ →* Q) := by
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.1 ‹Group.FG Δ›
  haveI : Finite S := hSf.to_subtype
  refine Finite.of_injective (fun (f : Δ →* Q) (s : S) => f s) fun f g h => ?_
  exact MonoidHom.eq_of_eqOn_dense hS (fun s hs => congrFun h ⟨s, hs⟩)

/-- Continuous homomorphisms to a discrete group agreeing on `ι X` are equal. -/
theorem ι_ext (X : Type) [Group X] (Q : Type) [Group Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (f g : profiniteCompletion X →* Q) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f (ι X x) = g (ι X x)) : f = g := by
  ext y
  exact congrFun (Continuous.ext_on (dense_ι X) hf hg (by rintro _ ⟨x, rfl⟩; exact h x)) y

/-- P3 (Hopfian argument, no CFSG): a surjection from a finitely generated residually finite
group onto a finitely generated group with (topologically) isomorphic profinite completion is
injective. -/
theorem injective_of_surjective (Δ G : Type) [Group Δ] [Group G] [FG Δ] [FG G]
    [ResiduallyFinite Δ] (e : profiniteCompletion Δ ≃ₜ* profiniteCompletion G)
    (ρ : Δ →* G) (hρ : Function.Surjective ρ) : Function.Injective ρ := by
  -- every hom from Δ to a finite discrete group factors through ρ
  have key : ∀ (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
      (ψ : Δ →* Q), ∃ φ : G →* Q, φ.comp ρ = ψ := by
    intro Q _ _ _ _
    haveI := finite_hom Δ Q
    choose L hLc hL using fun ψ : Δ →* Q => lift_exists' Δ Q ψ
    let Φ : (Δ →* Q) → (G →* Q) := fun ψ =>
      ((L ψ).comp e.symm.toMulEquiv.toMonoidHom).comp (ι G)
    have hΦ : Function.Injective (fun ψ => (Φ ψ).comp ρ) := by
      intro ψ₁ ψ₂ h
      have h1 : Φ ψ₁ = Φ ψ₂ := by
        ext g
        obtain ⟨d, rfl⟩ := hρ g
        exact DFunLike.congr_fun h d
      have h2 : (L ψ₁).comp e.symm.toMulEquiv.toMonoidHom
          = (L ψ₂).comp e.symm.toMulEquiv.toMonoidHom :=
        ι_ext G Q _ _ ((hLc ψ₁).comp e.symm.continuous) ((hLc ψ₂).comp e.symm.continuous)
          (fun x => DFunLike.congr_fun h1 x)
      have h3 : L ψ₁ = L ψ₂ := by
        ext y
        have := DFunLike.congr_fun h2 (e y)
        simp only [MonoidHom.comp_apply] at this
        rwa [show (e.symm.toMulEquiv.toMonoidHom) (e y) = y from e.symm_apply_apply y] at this
      ext x
      rw [← hL ψ₁, ← hL ψ₂, h3]
    intro ψ
    obtain ⟨ψ₀, h⟩ := Finite.surjective_of_injective hΦ ψ
    exact ⟨Φ ψ₀, h⟩
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hne
  have hmem : g ∈ ⨅ H : FiniteIndexNormalSubgroup Δ, H.toSubgroup := by
    rw [Subgroup.mem_iInf]
    intro H
    letI : TopologicalSpace (Δ ⧸ H.toSubgroup) := ⊥
    haveI : DiscreteTopology (Δ ⧸ H.toSubgroup) := ⟨rfl⟩
    haveI := H.isNormal'
    haveI := H.isFiniteIndex'
    haveI : Finite (Δ ⧸ H.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
    obtain ⟨φ, hφ⟩ := key (Δ ⧸ H.toSubgroup) (QuotientGroup.mk' H.toSubgroup)
    have := DFunLike.congr_fun hφ g
    simp only [MonoidHom.comp_apply, hg, map_one, QuotientGroup.mk'_apply] at this
    exact (QuotientGroup.eq_one_iff g).1 this.symm
  rw [ResiduallyFinite.iInf_eq_bot] at hmem
  exact hne (Subgroup.mem_bot.1 hmem)

end AbsoluteProfiniteRigidity.Submission
