module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.G0
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.fpp.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import CFSG.Adapters.WholeGroupLayer
public import CFSG.GroupTheory.LocalCores.Layer
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Fitting.Core

/-! # The layer of a group `Γ` with `Fit(Γ)` centralized by `Y` (NS12, "Case 1 / Case 2")

`Γ = G / C_G(N)`.  Using the generalized Fitting subgroup `F*(Γ) = Fit(Γ) E(Γ)` of the CFSG
corpus: if every `y i` centralizes `Fit(Γ)` then (`FppHyp`) `Fit(Γ) = Z(Γ)`.  Either some `y i`
moves a component `S` (then `S`, `S^{y i}` commute), or all components are normal, in which case
`G₀` centralizes `E(Γ)` and hence `G₀ ≤ C(F*) ≤ Fit(Γ) = Z(Γ)`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

variable {Γ : Type u} [Group Γ]

/-- The centralizer of a normal subgroup is normal. -/
theorem centralizer_normal' (N : Subgroup Γ) [N.Normal] :
    (Subgroup.centralizer (N : Set Γ)).Normal :=
  ⟨fun a ha g n hn => by
    have h1 : g⁻¹ * n * g ∈ N := by
      simpa using Subgroup.Normal.conj_mem ‹N.Normal› _ hn g⁻¹
    have h2 := Subgroup.mem_centralizer_iff.1 ha _ h1
    calc n * (g * a * g⁻¹) = g * ((g⁻¹ * n * g) * a) * g⁻¹ := by group
      _ = g * (a * (g⁻¹ * n * g)) * g⁻¹ := by rw [h2]
      _ = _ := by group⟩

/-- `CFSG.IsQuasisimple` implies the `KeyThm` version. -/
theorem keyThm_isQuasisimple_of {S : Type u} [Group S] (h : CFSG.IsQuasisimple S) :
    KeyThm.IsQuasisimple S :=
  ⟨Group.isPerfect_def.1 h.1, h.2.1⟩

variable [Finite Γ]

/-- If every `y i` centralizes `Fit(Γ)` and `FppHyp y`, then `Fit(Γ)` is central. -/
theorem fitting_le_center {r : ℕ} (y : Fin r → Γ) (hy : FppHyp y)
    (hfit : ∀ i, ∀ f ∈ CFSG.fittingSubgroup Γ, y i * f = f * y i) :
    CFSG.fittingSubgroup Γ ≤ Subgroup.center Γ := by
  haveI : (CFSG.fittingSubgroup Γ).Normal := CFSG.fittingSubgroup_normal
  haveI := centralizer_normal' (CFSG.fittingSubgroup Γ)
  have htop := hy.eq_top_of_le_normal (Subgroup.centralizer ((CFSG.fittingSubgroup Γ : Subgroup Γ) : Set Γ))
    (fun i => Subgroup.mem_centralizer_iff.2 fun f hf => (hfit i f hf).symm)
  intro f hf
  rw [Subgroup.mem_center_iff]
  intro g
  have : g ∈ Subgroup.centralizer ((CFSG.fittingSubgroup Γ : Subgroup Γ) : Set Γ) :=
    htop ▸ Subgroup.mem_top g
  exact (Subgroup.mem_centralizer_iff.1 this f hf).symm

theorem isComponent_conj {S : Subgroup Γ} (hS : CFSG.IsComponent S) (g : Γ) :
    CFSG.IsComponent (S.map (MulAut.conj g).toMonoidHom) :=
  CFSG.LocalCores.isComponent_map_mulEquiv (MulAut.conj g) hS

theorem mem_map_conj {S : Subgroup Γ} {g x : Γ} :
    x ∈ S.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ S := by
  rw [Subgroup.mem_map_equiv]
  simp [MulAut.conj_symm_apply]

theorem not_comm_of_quasisimple {S : Subgroup Γ} (h : CFSG.IsQuasisimple S) :
    ¬ ∀ a ∈ S, ∀ b ∈ S, a * b = b * a := by
  obtain ⟨-, -, a, b, hab⟩ := h
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  intro hc
  apply hab
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1
  exact Subtype.ext (hc a.1 a.2 b.1 b.2)

/-- `G₀` centralizes every normal component. -/
theorem finG0_le_centralizer_of_normal_component [Finite Γ] {S : Subgroup Γ}
    (hS : CFSG.IsComponent S) [S.Normal] : finG0 Γ ≤ Subgroup.centralizer (S : Set Γ) := by
  haveI := centralizer_normal' S
  set B : Subgroup Γ := S ⊓ Subgroup.centralizer (S : Set Γ) with hB
  haveI hBn : B.Normal := inferInstance
  have hq := hS.1
  have hnc := not_comm_of_quasisimple hq
  have hBA : B < S := lt_of_le_of_ne inf_le_left fun h => hnc fun a ha b hb => by
    have : a ∈ B := h ▸ ha
    exact (Subgroup.mem_centralizer_iff.1 this.2 b hb).symm
  have hsimple : ∀ M : Subgroup Γ, B ≤ M → M ≤ S → (∀ a ∈ S, ∀ m ∈ M, a * m * a⁻¹ ∈ M) →
      M = B ∨ M = S := by
    intro M hBM hMS hinv
    haveI : (M.subgroupOf S).Normal := ⟨fun n hn g => by
      have := hinv g.1 g.2 n.1 hn
      exact this⟩
    rcases CFSG.LocalCores.quasisimple_normal_subgroups hq this with h | h
    · right
      refine le_antisymm hMS fun a ha => ?_
      have : (⟨a, ha⟩ : S) ∈ M.subgroupOf S := h ▸ Subgroup.mem_top _
      exact this
    · left
      refine le_antisymm (fun m hm => ?_) hBM
      have h1 : (⟨m, hMS hm⟩ : S) ∈ Subgroup.center S := h hm
      refine ⟨hMS hm, Subgroup.mem_centralizer_iff.2 fun b hb => ?_⟩
      exact congrArg Subtype.val (Subgroup.mem_center_iff.1 h1 ⟨b, hb⟩)
  have hperf : ⁅S, S⁆ = S := Subgroup.isPerfect_iff.1 hq.1
  have hnab : ¬ ⁅S, S⁆ ≤ B := fun h => hnc fun a ha b hb => by
    have : a ∈ B := h (by rw [hperf]; exact ha)
    exact (Subgroup.mem_centralizer_iff.1 this.2 b hb).symm
  have hCG := isAlmostSimpleQuot_secCentralizer ‹S.Normal› hBn hBA hsimple hnab
  have hle : finG0 Γ ≤ secCentralizer S B hBn := iInf₂_le _ hCG
  refine hle.trans ?_
  set X := secCentralizer S B hBn with hX
  have h1 : ⁅S, X⁆ ≤ B := by
    rw [Subgroup.commutator_le]
    intro s hs x hx
    have := (mem_secCentralizer.1 hx) s hs
    rw [commutatorElement_def]
    have e : s * x * s⁻¹ * x⁻¹ = (x * s * x⁻¹ * s⁻¹)⁻¹ := by group
    rw [e]; exact B.inv_mem this
  have hBS : ⁅B, S⁆ = ⊥ :=
    Subgroup.commutator_eq_bot_iff_le_centralizer.2 inf_le_right
  have h2 : ⁅⁅S, X⁆, S⁆ = ⊥ := by
    rw [eq_bot_iff, ← hBS]; exact Subgroup.commutator_mono h1 le_rfl
  have h3 := CFSG.LocalCores.perfect_double_commutator hq.1 h2
  rw [Subgroup.commutator_comm] at h3
  exact Subgroup.commutator_eq_bot_iff_le_centralizer.1 h3

/-- **Layer lemma in `Γ`.** -/
theorem gamma_layer {r : ℕ} (y : Fin r → Γ) (hy : FppHyp y)
    (hfit : ∀ i, ∀ f ∈ CFSG.fittingSubgroup Γ, y i * f = f * y i) :
    finG0 Γ ≤ Subgroup.center Γ ∨
    ∃ (A S : Subgroup Γ) (_ : A.Normal), S ≤ A ∧ (S.subgroupOf A).Normal ∧
      KeyThm.IsQuasisimple S ∧
      ∃ i, ∀ s ∈ S, ∀ t ∈ S, s * (y i * t * (y i)⁻¹) = (y i * t * (y i)⁻¹) * s := by
  classical
  have hlayerN : (CFSG.layer Γ).Normal := by
    haveI := CFSG.LocalCores.layer_characteristic (G := Γ)
    infer_instance
  by_cases hmv : ∃ S, CFSG.IsComponent S ∧ ∃ i, S.map (MulAut.conj (y i)).toMonoidHom ≠ S
  · right
    obtain ⟨S, hS, i, hne⟩ := hmv
    have hS' := isComponent_conj hS (y i)
    obtain ⟨hSle, hSn⟩ := CFSG.LocalCores.components_normal_in_layer hS
    refine ⟨CFSG.layer Γ, S, hlayerN, hSle, hSn, keyThm_isQuasisimple_of hS.1, i, ?_⟩
    rcases CFSG.LocalCores.distinct_components_commute hS hS' with h | h
    · exact absurd h.symm hne
    · intro s hs t ht
      have hle := Subgroup.commutator_eq_bot_iff_le_centralizer.1 h
      have hmem : y i * t * (y i)⁻¹ ∈ S.map (MulAut.conj (y i)).toMonoidHom :=
        ⟨t, ht, by simp [MulAut.conj_apply]⟩
      exact (Subgroup.mem_centralizer_iff.1 (hle hs) _ hmem).symm
  · left
    push Not at hmv
    let Kc : Subgroup Γ := ⨅ (S : Subgroup Γ) (_ : CFSG.IsComponent S),
      Subgroup.normalizer (S : Set Γ)
    have hKc : ∀ g, g ∈ Kc ↔ ∀ S : Subgroup Γ, CFSG.IsComponent S → g ∈ Subgroup.normalizer (S : Set Γ) := by
      intro g; simp [Kc, Subgroup.mem_iInf]
    haveI hKcn : Kc.Normal := ⟨fun g hg h => by
      rw [hKc] at hg ⊢
      intro S hS
      have hg' := hg _ (isComponent_conj hS h⁻¹)
      rw [Subgroup.mem_normalizer_iff] at hg' ⊢
      intro x
      have := hg' (h⁻¹ * x * h)
      simp only [mem_map_conj, inv_inv] at this
      have e1 : h * (h⁻¹ * x * h) * h⁻¹ = x := by group
      have e2 : h * (g * (h⁻¹ * x * h) * g⁻¹) * h⁻¹ = h * g * h⁻¹ * x * (h * g * h⁻¹)⁻¹ := by group
      rw [e1, e2] at this
      exact this⟩
    have hyK : ∀ i, y i ∈ Kc := fun i => by
      rw [hKc]
      intro S hS
      rw [Subgroup.mem_normalizer_iff]
      intro x
      have h1 := hmv S hS i
      have h2 : ∀ z, z ∈ S ↔ (y i)⁻¹ * z * y i ∈ S := fun z => by
        rw [← mem_map_conj, h1]
      have := h2 (y i * x * (y i)⁻¹)
      rw [show (y i)⁻¹ * (y i * x * (y i)⁻¹) * y i = x by group] at this
      exact this.symm
    have htop := hy.eq_top_of_le_normal Kc hyK
    have hnorm : ∀ S, CFSG.IsComponent S → S.Normal := fun S hS => by
      have hh : Subgroup.normalizer (S : Set Γ) = ⊤ := eq_top_iff.2 fun g _ => by
        have hg : g ∈ Kc := by rw [htop]; exact Subgroup.mem_top g
        exact (hKc g).1 hg S hS
      exact Subgroup.normalizer_eq_top_iff.1 hh
    have hlay : CFSG.layer Γ ≤ Subgroup.centralizer (finG0 Γ : Set Γ) := by
      rw [CFSG.layer.eq_sSup]
      refine sSup_le fun S hS => ?_
      haveI := hnorm S hS
      exact Subgroup.le_centralizer_iff.1 (finG0_le_centralizer_of_normal_component hS)
    have hfitc : CFSG.fittingSubgroup Γ ≤ Subgroup.centralizer (finG0 Γ : Set Γ) :=
      (fitting_le_center y hy hfit).trans (Subgroup.center_le_centralizer _)
    have hF : finG0 Γ ≤ Subgroup.centralizer (CFSG.generalizedFitting Γ : Set Γ) := by
      refine Subgroup.le_centralizer_iff.2 ?_
      rw [CFSG.generalizedFitting.eq_sup]
      exact sup_le hfitc hlay
    exact hF.trans ((CFSG.Adapters.centralizer_generalizedFitting_le_fittingSubgroup Γ).trans
      (fitting_le_center y hy hfit))

end NikolovSegal.RelComm
