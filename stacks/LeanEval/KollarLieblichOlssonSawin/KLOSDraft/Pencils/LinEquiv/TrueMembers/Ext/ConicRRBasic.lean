module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Ext.ConicDiv

set_option maxSynthPendingDepth 3

/-!
# Riemann–Roch spaces: the evaluation lemma

`Lsub k D` is `L(D)` as a `k`-subspace of `F`; `HasIndep k D m` says `ℓ(D) ≥ m` (there are `m`
linearly independent elements of `L(D)`). `hasIndep_sub_single`: imposing one more zero at a place
`P` costs at most `deg P` dimensions.
-/

@[expose] public noncomputable section

open KLOS.TrueMembers

namespace KLOS.ConicExt

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

/-- `L(D)` as a `k`-subspace of `F`. -/
def Lsub (k : Type u) {F : Type v} [Field k] [Field F] [Algebra k F] (D : Dv F) :
    Submodule k F where
  carrier := Lset k D
  add_mem' := by
    intro g h hg hh
    by_cases hgh : g + h = 0
    · exact Or.inl hgh
    right
    intro w hw
    by_cases hg0 : g = 0
    · subst hg0
      rw [zero_add] at hgh ⊢
      exact (hh.resolve_left hgh) w hw
    by_cases hh0 : h = 0
    · subst hh0
      rw [add_zero] at hgh ⊢
      exact (hg.resolve_left hgh) w hw
    have h1 := (hg.resolve_left hg0) w hw
    have h2 := (hh.resolve_left hh0) w hw
    have := hw.1.add hg0 hh0 hgh
    omega
  zero_mem' := Or.inl rfl
  smul_mem' := by
    intro c g hg
    by_cases hc : c = 0
    · subst hc
      left; simp
    by_cases hg0 : g = 0
    · subst hg0
      left; simp
    right
    intro w hw
    have hc' : algebraMap k F c ≠ 0 := by simpa using hc
    have hcg : c • g ≠ 0 := by
      rw [Algebra.smul_def]; exact mul_ne_zero hc' hg0
    have h1 := (hg.resolve_left hg0) w hw
    rw [Algebra.smul_def, hw.1.mul hc' hg0, hw.1.const c hc]
    omega

theorem mem_Lsub {D : Dv F} {g : F} : g ∈ Lsub k D ↔ g ∈ Lset k D := Iff.rfl

/-- `ℓ(D) ≥ m`: there are `m` linearly independent elements of `L(D)`. -/
def HasIndep (k : Type u) {F : Type v} [Field k] [Field F] [Algebra k F] (D : Dv F) (m : ℕ) :
    Prop :=
  ∃ s : Finset F, s.card = m ∧ LinearIndepOn k id (s : Set F) ∧ ∀ g ∈ s, g ∈ Lset k D

theorem HasIndep.mono_dim {D : Dv F} {m m' : ℕ} (h : HasIndep k D m) (hm : m' ≤ m) :
    HasIndep k D m' := by
  classical
  obtain ⟨s, hcard, hli, hs⟩ := h
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (hm.trans hcard.ge)
  exact ⟨t, htc, hli.mono (by exact_mod_cast hts), fun g hg => hs g (hts hg)⟩

theorem Lset_mono {D D' : Dv F} (h : ∀ w : F → ℤ, NPlace k w → D w ≤ D' w) :
    Lset k D ⊆ Lset k D' := by
  intro g hg
  rcases hg with hg | hg
  · exact Or.inl hg
  · right
    intro w hw
    have := hg w hw
    have := h w hw
    omega

theorem HasIndep.mono_div {D D' : Dv F} {m : ℕ} (h : HasIndep k D m)
    (hDD : ∀ w : F → ℤ, NPlace k w → D w ≤ D' w) : HasIndep k D' m := by
  obtain ⟨s, hcard, hli, hs⟩ := h
  exact ⟨s, hcard, hli, fun g hg => Lset_mono hDD (hs g hg)⟩


section Eval

theorem mul_mem_rsub {P : F → ℤ} (hP : NPlace k P) {π : F} (hπ0 : π ≠ 0) (hπ : P π = 1)
    {E : Dv F} (g : Lsub k E) : π ^ (E P) * (g : F) ∈ rsub hP.1 := by
  show π ^ (E P) * (g : F) ∈ rset P
  rcases (g.2 : (g : F) ∈ Lset k E) with h0 | h
  · left; rw [h0, mul_zero]
  · by_cases hg0 : (g : F) = 0
    · left; rw [hg0, mul_zero]
    · right
      have := h P hP
      rw [hP.1.mul (zpow_ne_zero _ hπ0) hg0, ord_zpow hP.1 hπ0, hπ]
      omega

/-- `g ↦ π^{E P} g`, `L(E) → R_P`. -/
def evalRho {P : F → ℤ} (hP : NPlace k P) {π : F} (hπ0 : π ≠ 0) (hπ : P π = 1) (E : Dv F) :
    Lsub k E →ₗ[k] rsub hP.1 where
  toFun g := ⟨π ^ (E P) * (g : F), mul_mem_rsub hP hπ0 hπ g⟩
  map_add' g h := Subtype.ext (by simp [mul_add])
  map_smul' c g := Subtype.ext (by simp [mul_smul_comm])

/-- The evaluation map at a place `P` with uniformizer `π`: `L(E) → R_P / 𝔪_P`. -/
def evalMap {P : F → ℤ} (hP : NPlace k P) {π : F} (hπ0 : π ≠ 0) (hπ : P π = 1) (E : Dv F) :
    Lsub k E →ₗ[k] (rsub hP.1 ⧸ msub hP.1) :=
  (Ideal.Quotient.mkₐ k (msub hP.1)).toLinearMap ∘ₗ evalRho hP hπ0 hπ E

theorem evalMap_eq_zero {P : F → ℤ} (hP : NPlace k P) {π : F} (hπ0 : π ≠ 0) (hπ : P π = 1)
    {E : Dv F} {g : Lsub k E} (hg : evalMap hP hπ0 hπ E g = 0) (hg0 : (g : F) ≠ 0) :
    1 ≤ P (g : F) + E P := by
  have hmem : evalRho hP hπ0 hπ E g ∈ msub hP.1 := by
    have : Ideal.Quotient.mk (msub hP.1) (evalRho hP hπ0 hπ E g) = 0 := hg
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  have h2 : ((evalRho hP hπ0 hπ E g : rsub hP.1) : F) = 0 ∨
      0 < P ((evalRho hP hπ0 hπ E g : rsub hP.1) : F) := hmem
  have hne : π ^ (E P) * (g : F) ≠ 0 := mul_ne_zero (zpow_ne_zero _ hπ0) hg0
  have h3 : ((evalRho hP hπ0 hπ E g : rsub hP.1) : F) = π ^ (E P) * (g : F) := rfl
  rw [h3] at h2
  have h4 := h2.resolve_left hne
  rw [hP.1.mul (zpow_ne_zero _ hπ0) hg0, ord_zpow hP.1 hπ0, hπ] at h4
  omega


/-- Imposing a zero at a place `P` costs at most `deg P` dimensions. -/
theorem hasIndep_sub_single {P : F → ℤ} (hP : NPlace k P) (hpos : 0 < resDeg k P) {E : Dv F}
    {m : ℕ} (h : HasIndep k E m) : HasIndep k (E - Finsupp.single P 1) (m - resDeg k P) := by
  classical
  obtain ⟨s, hcard, hli, hsL⟩ := h
  obtain ⟨π, hπ0, hπ⟩ := hP.2.2
  set W : Submodule k F := Submodule.span k (s : Set F) with hW
  have hWle : W ≤ Lsub k E := Submodule.span_le.2 fun g hg => hsL g hg
  set Q := rsub hP.1 ⧸ msub hP.1 with hQ
  have hdimQ : Module.finrank k Q = resDeg k P := by
    unfold resDeg; rw [dif_pos hP.1]
  haveI : FiniteDimensional k Q := FiniteDimensional.of_finrank_pos (by rw [hdimQ]; exact hpos)
  haveI : Module.Finite k W := inferInstance
  let ψ : W →ₗ[k] Q := evalMap hP hπ0 hπ E ∘ₗ Submodule.inclusion hWle
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hr : Module.finrank k (LinearMap.range ψ) ≤ resDeg k P :=
    (Submodule.finrank_le _).trans hdimQ.le
  have hWdim : Module.finrank k W = m := by rw [hW, finrank_span_finset_eq_card hli, hcard]
  have hker : m - resDeg k P ≤ Module.finrank k (LinearMap.ker ψ) := by omega
  haveI : Module.Finite k (LinearMap.ker ψ) := inferInstance
  have hrank : ((m - resDeg k P : ℕ) : Cardinal) ≤ Module.rank k (LinearMap.ker ψ) := by
    rw [← Module.finrank_eq_rank]; exact_mod_cast hker
  obtain ⟨t, htcard, htli⟩ := exists_finset_linearIndependent_of_le_rank hrank
  let f : LinearMap.ker ψ →ₗ[k] F := W.subtype ∘ₗ (LinearMap.ker ψ).subtype
  have hfinj : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
  refine ⟨t.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hfinj, htcard]
  · rw [Finset.coe_image]
    exact htli.image (by rw [LinearMap.ker_eq_bot.2 hfinj]; exact disjoint_bot_right)
  · intro g hg
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hg
    have hu : ψ (u : W) = 0 := u.2
    have huL : ((u : W) : F) ∈ Lset k E := hWle (u : W).2
    by_cases hu0 : ((u : W) : F) = 0
    · left; exact hu0
    right
    intro w hw
    have hu1 : evalMap hP hπ0 hπ E ⟨((u : W) : F), hWle (u : W).2⟩ = 0 := hu
    have key0 := evalMap_eq_zero hP hπ0 hπ hu1 hu0
    have key : 1 ≤ P ((u : W) : F) + E P := key0
    have h0 := (huL.resolve_left hu0) w hw
    show 0 ≤ w ((u : W) : F) + (E - Finsupp.single P (1 : ℤ) : Dv F) w
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    by_cases hwP : P = w
    · subst hwP; simp; omega
    · simp [hwP]; omega


theorem hasIndep_sub_single_nat {P : F → ℤ} (hP : NPlace k P) (hpos : 0 < resDeg k P) {E : Dv F}
    {m : ℕ} (h : HasIndep k E m) (b : ℕ) :
    HasIndep k (E - Finsupp.single P (b : ℤ)) (m - b * resDeg k P) := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    have := hasIndep_sub_single hP hpos ih
    have e : E - Finsupp.single P ((b + 1 : ℕ) : ℤ) = E - Finsupp.single P (b : ℤ) -
        Finsupp.single P 1 := by
      rw [sub_sub, ← Finsupp.single_add]; push_cast; rfl
    rw [e]
    have e2 : m - (b + 1) * resDeg k P = m - b * resDeg k P - resDeg k P := by
      rw [Nat.add_mul, one_mul, Nat.sub_sub]
    rw [e2]
    exact this

theorem Dv.deg_nonneg {B : Dv F} (hB : ∀ w ∈ B.support, 0 < B w) : 0 ≤ Dv.deg k B := by
  unfold Dv.deg
  rw [Finsupp.sum]
  exact Finset.sum_nonneg fun w hw => mul_nonneg (hB w hw).le (by positivity)

/-- Imposing the zeros of an effective divisor `B` costs at most `deg B` dimensions. -/
theorem hasIndep_sub_eff [CharZero k] (hconic : IsConicField k F) (h1 : Algebra.trdeg k F = 1)
    (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F)) (B : Dv F)
    (hB : ∀ w ∈ B.support, NPlace k w ∧ 0 < B w) :
    ∀ {E : Dv F} {m : ℕ}, HasIndep k E m → HasIndep k (E - B) (m - (Dv.deg k B).toNat) := by
  classical
  induction B using Finsupp.induction with
  | zero =>
    intro E m h
    simpa [Dv.deg] using h
  | single_add a b f ha hb ih =>
    intro E m h
    have hsupp : a ∈ (Finsupp.single a b + f).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.1 ha, add_zero]
      exact hb
    obtain ⟨haP, hapos⟩ := hB a hsupp
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.1 ha, add_zero]
      at hapos
    have hf : ∀ w ∈ f.support, NPlace k w ∧ 0 < f w := by
      intro w hw
      have hwa : w ≠ a := fun h => ha (h ▸ hw)
      have := hB w (by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hwa, zero_add]
        exact Finsupp.mem_support_iff.1 hw)
      rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hwa, zero_add] at this
    have hdega : 0 < resDeg k a := resDeg_pos hconic h1 hk haP
    obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le hapos.le
    have h' := hasIndep_sub_single_nat haP hdega h b'
    have h'' := ih hf h'
    have hdf := Dv.deg_nonneg (k := k) (fun w hw => (hf w hw).2)
    have hdeg : Dv.deg k (Finsupp.single a (b' : ℤ) + f) = b' * resDeg k a + Dv.deg k f := by
      rw [Dv.deg_add, Dv.deg_single]
    have e : E - (Finsupp.single a (b' : ℤ) + f) = E - Finsupp.single a (b' : ℤ) - f := by
      rw [sub_add_eq_sub_sub]
    rw [e]
    have e2 : m - (Dv.deg k (Finsupp.single a (b' : ℤ) + f)).toNat =
        m - b' * resDeg k a - (Dv.deg k f).toNat := by
      rw [hdeg, Nat.sub_sub]
      congr 1
      have : (0 : ℤ) ≤ (b' : ℤ) * resDeg k a := by positivity
      omega
    rw [e2]
    exact h''

end Eval

end KLOS.ConicExt

end
