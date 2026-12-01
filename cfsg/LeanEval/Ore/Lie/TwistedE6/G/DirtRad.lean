module

public import LeanEval.Ore.Lie.TwistedE6.G.DirtGrade

/-!
# ²E₆ item I2: elements of `Rad j` are unitriangular and `ψ_i`-monotone for `i` in the orbit of `j`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Universal

/-- the `E₆` nodes of the orbit of the relative simple root `j` (index order of `Core.lean`) -/
@[expose] def orbNodes (j : Fin (Tag.rank .F4)) : List (Fin (Tag.rank .E6)) :=
  match j with
  | ⟨0, _⟩ => [nd 0, nd 5]
  | ⟨1, _⟩ => [nd 2, nd 4]
  | ⟨2, _⟩ => [nd 3]
  | ⟨3, _⟩ => [nd 1]

theorem orbNodes_map : ∀ j : Fin (Tag.rank .F4), ∀ i ∈ orbNodes j, orbitMap i = fnode j := by
  decide +kernel

/-- roots which are positive and `ψ_i`-monotone for all `i` in the orbit of `j` -/
@[expose] def PsiSet (j : Fin (Tag.rank .F4)) : Set E6V :=
  {α | IsRoot .E6 α ∧ 0 < ht α ∧ ∀ i ∈ orbNodes j, 0 ≤ wpsi i α}

variable {k : Type} [Field k] {θ : k →+* k}

theorem fibre_psi (j : Fin (Tag.rank .F4)) {β : F4V} (hβ1 : 0 < ht β)
    (hβ2 : β ≠ Pi.single (fnode j) 1) {α : E6V} (hα : IsRoot .E6 α) {c : ℕ} (hc : 0 < c)
    (he : orbitSum orbitMap α = c • β) : α ∈ PsiSet j := by
  have hp : proj α = c • β := he
  have hht : 0 < ht α := by
    rw [← ht_proj, hp]
    have : ht (c • β) = (c : ℤ) * ht β := by
      simp only [ht, Pi.smul_apply, nsmul_eq_mul, ← Finset.mul_sum]
    rw [this]; positivity
  refine ⟨hα, hht, fun i hi => wpsi_nonneg α (mem_e6L_iff.2 hα) hht i fun hs => ?_⟩
  have h1 : proj (Pi.single i 1) = c • β := by rw [← hs]; exact hp
  rw [proj_single, orbNodes_map j i hi] at h1
  have h2 := congrFun h1 (fnode j)
  simp only [Pi.single_eq_same, Pi.smul_apply, nsmul_eq_mul] at h2
  have hc1 : (c : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) h2.symm
  have hc1' : c = 1 := by exact_mod_cast hc1
  subst hc1'
  exact hβ2 (by rw [one_smul] at h1; exact h1.symm)

theorem rad_le_psi (j : Fin (Tag.rank .F4)) {z : fixedGroup k θ} (hz : z ∈ Rad (θ := θ) j) :
    (z : e6Data_valid.minGroup k) ∈ ⨆ α ∈ PsiSet j, e6Data_valid.rootGroup k α := by
  have h := (mem_iSup_twistedRootGroup_iff (θ := θ)).1 hz
  refine (iSup₂_le (fun β hβ => ?_) : (⨆ β ∈ {β : F4V | IsRoot .F4 β ∧ 0 < ht β ∧
    β ≠ Pi.single (fnode j) 1}, twistedRootSubgroupE6 θ β) ≤ _) h
  intro x hx
  have hx' := (Subgroup.mem_inf.1 hx).1
  refine (iSup₂_le (fun α hα => iSup_le fun hc => ?_) : (⨆ α ∈ {α : E6V | IsRoot .E6 α},
    ⨆ (_ : ∃ c : ℕ, 0 < c ∧ orbitSum orbitMap α = c • β), e6Data_valid.rootGroup k α) ≤ _) hx'
  obtain ⟨c, hc0, he⟩ := hc
  exact le_iSup₂_of_le (f := fun α (_ : α ∈ PsiSet j) => e6Data_valid.rootGroup k α) α
    (fibre_psi j hβ.2.1 hβ.2.2 hα hc0 he) le_rfl

theorem isUni_of_psiSet (j : Fin (Tag.rank .F4)) {x : e6Data_valid.minGroup k}
    (hx : x ∈ ⨆ α ∈ PsiSet j, e6Data_valid.rootGroup k α) :
    IsUni (e6Data.sdeg 1) (e6Data_valid.endo k x) :=
  e6Data_valid.isUni_of_mem k (η := 1) (by
    refine (iSup₂_mono' fun α hα => ⟨α, ⟨hα.1, by simpa using hα.2.1⟩, le_rfl⟩ :
      (⨆ α ∈ PsiSet j, e6Data_valid.rootGroup k α) ≤ _) hx)

theorem sh_of_psiSet (j : Fin (Tag.rank .F4)) {x : e6Data_valid.minGroup k}
    (hx : x ∈ ⨆ α ∈ PsiSet j, e6Data_valid.rootGroup k α) {i : Fin (Tag.rank .E6)}
    (hi : i ∈ orbNodes j) : Sh (Gr i) 0 (e6Data_valid.endo k x) := by
  refine Subgroup.iSup_induction _ (C := fun x => Sh (Gr i) 0 (e6Data_valid.endo k x)) hx
    (fun α y hy => ?_) (Sh.one _) (fun x y hx hy => ?_)
  · refine Subgroup.iSup_induction _ (C := fun x => Sh (Gr i) 0 (e6Data_valid.endo k x)) hy
      (fun hα y hy => ?_) (Sh.one _) (fun x y hx hy => ?_)
    · obtain ⟨c, rfl⟩ := (e6Data_valid.mem_rootGroup k).1 hy
      exact sh_xu hα.1 i (hα.2.2 i hi) c
    · rw [e6Data_valid.endo_mul]; exact (hy.mul hx).mono (by norm_num)
  · rw [e6Data_valid.endo_mul]; exact (hy.mul hx).mono (by norm_num)

end CFSG.LeanEval.Ore.TwistedE6Core
