module

public import LeanEval.Ore.Lie.TwistedE6.G.FourFpfDefs2
public import LeanEval.Ore.Lie.TwistedE6.G.Z0Layer
public import LeanEval.Ore.Lie.TwistedE6.G.Z0Torus
public import CFSG.LieType.Chevalley.LangRootArithmeticDet

/-!
# ²E₆(4) node 0: the level-1 block of `E y − 1` for `y` in a radical

For `σ = ±1` and `y ∈ RFil (levelWs0 σ) m`, `E y − 1` shifts `Gs σ` by at least `3 m`
(`sh_of_rfil`); for `m = 1` it is `v + (shift ≥ 6)` with `v ∈ Lsp σ` (`rad_C`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Universal
  CFSG.LeanEval.Ore.TwistedE6G CFSG.LeanEval.Ore.TrialityD4Core

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

theorem ex_rootOp_gs (σ : ℤ) {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) :
    Ex (Gs σ) (3 * σ * γ (nd 1)) (e6Data.rootOp k γ) := by
  intro a b h
  have hp := signed_entry (e6Data_valid.isSignedMap_rootOp (R := k) hγ) h
  have h2 := e6Data.isGrading_fgrade w2 a b γ hp
  have hd : (Tag.cartan .E6).det = 3 := CFSG.LieType.Chevalley.det_cartan_E6
  rw [hd] at h2
  change σ * G2 b = σ * G2 a + 3 * σ * γ (nd 1)
  unfold G2
  rw [h2]
  change σ * (e6Data.fgrade w2 a + 3 * γ (nd 1)) = _
  ring

theorem lsp_ex {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {X : Module.End k (Fin e6Data.d →₀ k)} (hX : X ∈ Lsp k σ) :
    Ex (Gs σ) 3 X := by
  refine Submodule.span_induction ?_ (Ex.zero _ _) (fun _ _ _ _ => Ex.add) (fun c _ _ h => h.smul c) hX
  rintro _ ⟨γ, hγ, hs, rfl⟩
  have := ex_rootOp_gs (k := k) σ (mem_rootFinset.1 hγ)
  rw [hs] at this
  have e : 3 * σ * σ = 3 := by rcases hσ with rfl | rfl <;> norm_num
  rwa [e] at this

theorem sh_rootOp_gs (σ : ℤ) {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) :
    Sh (Gs σ) (3 * σ * γ (nd 1)) (e6Data.rootOp k γ) :=
  fun a b h => le_of_eq (ex_rootOp_gs σ hγ a b h).symm

/-- the predicate: `E y − 1` has shift `≥ 3` and is `v + (shift ≥ 6)` with `v` in `Lsp σ` -/
@[expose] def CP (σ : ℤ) (y : e6Data_valid.minGroup k) : Prop :=
  Sh (Gs σ) 3 (e6Data_valid.endo k y - 1) ∧
    ∃ v ∈ Lsp k σ, Sh (Gs σ) 6 (e6Data_valid.endo k y - 1 - v)

theorem endo_mul_sub (y y' : e6Data_valid.minGroup k) :
    e6Data_valid.endo k (y * y') - 1 = (e6Data_valid.endo k y - 1) + (e6Data_valid.endo k y' - 1)
      + (e6Data_valid.endo k y - 1) * (e6Data_valid.endo k y' - 1) := by
  rw [e6Data_valid.endo_mul]; noncomm_ring

theorem CP_one (σ : ℤ) : CP σ (1 : e6Data_valid.minGroup k) := by
  refine ⟨?_, 0, Submodule.zero_mem _, ?_⟩ <;>
    simp [e6Data_valid.endo_one, Sh.zero]

theorem CP_mul (σ : ℤ) {y y' : e6Data_valid.minGroup k} (h : CP σ y) (h' : CP σ y') :
    CP σ (y * y') := by
  obtain ⟨h3, v, hv, h6⟩ := h
  obtain ⟨h3', v', hv', h6'⟩ := h'
  have hp : Sh (Gs σ) (3 + 3) ((e6Data_valid.endo k y - 1) * (e6Data_valid.endo k y' - 1)) :=
    Sh.mul h3' h3
  unfold CP
  rw [endo_mul_sub]
  refine ⟨(h3.add h3').add (hp.mono (by norm_num)), v + v', Submodule.add_mem _ hv hv', ?_⟩
  have e : (e6Data_valid.endo k y - 1) + (e6Data_valid.endo k y' - 1) +
      (e6Data_valid.endo k y - 1) * (e6Data_valid.endo k y' - 1) - (v + v') =
      (e6Data_valid.endo k y - 1 - v) + (e6Data_valid.endo k y' - 1 - v') +
      (e6Data_valid.endo k y - 1) * (e6Data_valid.endo k y' - 1) := by abel
  rw [e]
  exact (h6.add h6').add hp

theorem CP_xm {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ)
    (hl : 1 ≤ σ * γ (nd 1)) (c : k) : CP σ (e6Data_valid.xm k γ c) := by
  have e : e6Data_valid.endo k (e6Data_valid.xm k γ c) - 1 = c • e6Data.rootOp k γ := by
    rw [e6Data_valid.endo_xm]; abel
  have hs : Sh (Gs σ) (3 * σ * γ (nd 1)) (c • e6Data.rootOp k γ) := (sh_rootOp_gs σ hγ).smul c
  have h3 : Sh (Gs σ) 3 (c • e6Data.rootOp k γ) := hs.mono (by nlinarith)
  rw [CP, e]
  refine ⟨h3, ?_⟩
  by_cases h1 : σ * γ (nd 1) = 1
  · refine ⟨c • e6Data.rootOp k γ, Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨γ, mem_rootFinset.2 hγ, ?_, rfl⟩), by simpa using Sh.zero (Gs σ) 6⟩
    rcases hσ with rfl | rfl <;> omega
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [sub_zero]
    exact hs.mono (by nlinarith [show 2 ≤ σ * γ (nd 1) by omega])

theorem lvl_of_proj {β : Fin (Tag.rank .F4) → ℤ} {α : Fin (Tag.rank .E6) → ℤ} (hp : proj α = β) :
    α (nd 1) = β (nf 0) := by
  rw [← hp, proj_nf0]

theorem CP_twisted {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hθ : ∀ c, θ (θ c) = c)
    {β : Fin (Tag.rank .F4) → ℤ} (hβ : IsRoot .F4 β) (hl : 1 ≤ σ * β (nf 0))
    {g : fixedGroup k θ} (hg : g ∈ twistedRootGroup k θ β) : CP σ (g : e6Data_valid.minGroup k) := by
  obtain ⟨hα, hp⟩ := liftRoot_spec hβ
  have hlev : liftRoot β (nd 1) = β (nf 0) := lvl_of_proj hp
  by_cases hfix : CFSG.LieType.Steinberg.TwistedE6.rho (liftRoot β) = liftRoot β
  · obtain ⟨c, -, hc⟩ := (mem_twistedRootGroup_iff_of_fixed θ hα hp hfix g).1 hg
    rw [hc]
    exact CP_xm hσ hα (by rw [hlev]; exact hl) c
  · obtain ⟨c, hc⟩ := (mem_twistedRootGroup_iff_of_pair θ hα hp hfix g).1 hg
    rw [hc]
    refine CP_mul σ (CP_xm hσ hα (by rw [hlev]; exact hl) c)
      (CP_xm hσ (isRoot_rho hα) ?_ _)
    rw [lvl_of_proj (α := CFSG.LieType.Steinberg.TwistedE6.rho (liftRoot β)) (β := β) (by rw [proj_rho]; exact hp)]
    exact hl

/-- shift of `E y − 1` for `y` in a radical layer -/
theorem sh_of_rfil {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hθ : ∀ c, θ (θ c) = c) {m : ℤ} (hm : 1 ≤ m)
    {y : fixedGroup k θ} (hy : y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ σ) m) :
    Sh (Gs σ) (3 * m) (e6Data_valid.endo k (y : e6Data_valid.minGroup k) - 1) := by
  have key : ∀ {y : e6Data_valid.minGroup k}, Sh (Gs σ) (3 * m) (e6Data_valid.endo k y - 1) →
      ∀ {y' : e6Data_valid.minGroup k}, Sh (Gs σ) (3 * m) (e6Data_valid.endo k y' - 1) →
      Sh (Gs σ) (3 * m) (e6Data_valid.endo k (y * y') - 1) := by
    intro y h y' h'
    rw [endo_mul_sub]
    have hp : Sh (Gs σ) (3 * m + 3 * m) ((e6Data_valid.endo k y - 1) * (e6Data_valid.endo k y' - 1)) :=
      Sh.mul h' h
    exact (h.add h').add (hp.mono (by omega))
  unfold Datum.RFil Layer.Fil at hy
  refine Subgroup.iSup_induction _ (C := fun g : fixedGroup k θ =>
    Sh (Gs σ) (3 * m) (e6Data_valid.endo k (g : e6Data_valid.minGroup k) - 1)) hy
    (fun β x hx => ?_) (by simpa [e6Data_valid.endo_one] using Sh.zero (Gs σ) (3 * m))
    (fun x y hx hy => key hx hy)
  refine Subgroup.iSup_induction _ (C := fun g : fixedGroup k θ =>
    Sh (Gs σ) (3 * m) (e6Data_valid.endo k (g : e6Data_valid.minGroup k) - 1)) hx
    (fun hβ y hy => ?_) (by simpa [e6Data_valid.endo_one] using Sh.zero (Gs σ) (3 * m))
    (fun x y hx hy => key hx hy)
  have hβr : IsRoot .F4 β := (mem_roots_iff k θ).1 hβ.1
  have hl : m ≤ σ * β (nf 0) := hβ.2
  obtain ⟨hα, hp⟩ := liftRoot_spec hβr
  have hlev : liftRoot β (nd 1) = β (nf 0) := lvl_of_proj hp
  have gen : ∀ {γ : Fin (Tag.rank .E6) → ℤ}, IsRoot .E6 γ → m ≤ σ * γ (nd 1) → ∀ c : k,
      Sh (Gs σ) (3 * m) (e6Data_valid.endo k (e6Data_valid.xm k γ c) - 1) := by
    intro γ hγ hl c
    rw [e6Data_valid.endo_xm, add_sub_cancel_left]
    exact ((sh_rootOp_gs σ hγ).smul c).mono (by nlinarith)
  by_cases hfix : CFSG.LieType.Steinberg.TwistedE6.rho (liftRoot β) = liftRoot β
  · obtain ⟨c, -, hc⟩ := (mem_twistedRootGroup_iff_of_fixed θ hα hp hfix y).1 hy
    rw [hc]
    exact gen hα (by rw [hlev]; exact hl) c
  · obtain ⟨c, hc⟩ := (mem_twistedRootGroup_iff_of_pair θ hα hp hfix y).1 hy
    rw [hc]
    refine key (gen hα (by rw [hlev]; exact hl) c) (gen (isRoot_rho hα) ?_ _)
    rw [lvl_of_proj (α := CFSG.LieType.Steinberg.TwistedE6.rho (liftRoot β)) (β := β)
      (by rw [proj_rho]; exact hp)]
    exact hl

/-- the level-1 block lies in `Lsp σ` modulo shift `≥ 6` -/
theorem rad_C {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hθ : ∀ c, θ (θ c) = c)
    {y : fixedGroup k θ} (hy : y ∈ Datum.RFil (twistedDatum k θ) (levelWs0 k θ σ) 1) :
    CP σ (y : e6Data_valid.minGroup k) := by
  unfold Datum.RFil Layer.Fil at hy
  refine Subgroup.iSup_induction _ (C := fun g : fixedGroup k θ => CP σ (g : e6Data_valid.minGroup k))
    hy (fun β x hx => ?_) (CP_one σ) (fun x y hx hy => CP_mul σ hx hy)
  refine Subgroup.iSup_induction _ (C := fun g : fixedGroup k θ => CP σ (g : e6Data_valid.minGroup k))
    hx (fun hβ y hy => ?_) (CP_one σ) (fun x y hx hy => CP_mul σ hx hy)
  exact CP_twisted hσ hθ ((mem_roots_iff k θ).1 hβ.1) hβ.2 hy

end CFSG.LeanEval.Ore.TwistedE6Core
