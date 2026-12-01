module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.Count

/-! # Perfect case: the quotient `N / Z` as a `NonabSetup`

For `PerfSetup N Z`, the image of `N` in `G ⧸ Z` is a minimal normal subgroup which is the direct
product of the simple groups `T i = ⁅Mᵢ, Mᵢ⁆ Z / Z`, `Mᵢ` the components (`QSS.Comp.IsMinS N Z`).
This lets us apply the counting lemmas of `LiftNonab` in `G ⧸ Z`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

open KeyThm Subgroup
open scoped commutatorElement

section

variable {G : Type u} [Group G] [Finite G] {N Z : Subgroup G} [N.Normal] [Z.Normal]

theorem PerfSetup.hZc (hS : PerfSetup N Z) : Z ≤ Subgroup.center G := by
  have := Subgroup.commutator_eq_bot_iff_le_centralizer.1 hS.central
  simpa [Subgroup.centralizer_univ] using this

theorem PerfSetup.hmin (hS : PerfSetup N Z) :
    ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N := by
  intro M hM hZM hMN
  by_cases hlt : M < N
  · exact Or.inl (le_antisymm (hS.zof.2.2 M hM hlt) hZM)
  · exact Or.inr (eq_of_le_of_not_lt hMN hlt)

/-- The center of a component's commutator subgroup lies in `Z`. -/
theorem PerfSetup.center_le {M : Subgroup G} (hS : PerfSetup N Z) (hM : QSS.Comp.IsMinS N Z M) :
    (Subgroup.center ↥⁅M, M⁆).map ⁅M, M⁆.subtype ≤ Z := by
  have hZc := hS.hZc
  have hZN := hS.zof.2.1
  have hsup := hM.sup_eq hZN hS.hZc hS.perf hS.hmin
  set Q := ⁅M, M⁆ with hQ
  set H' := (Subgroup.center ↥Q).map Q.subtype with hH'
  have hH'Q : H' ≤ Q := Subgroup.map_subtype_le _
  have hQM : Q ≤ M := Subgroup.commutator_le_self M
  have hcommH : ∀ x ∈ H', ∀ y ∈ Q, x * y = y * x := by
    rintro _ ⟨a, ha, rfl⟩ y hy
    exact congrArg Subtype.val ((Subgroup.mem_center_iff.mp ha) ⟨y, hy⟩).symm
  have hQn : Q ≤ normalizer (H' : Set G) := by
    refine QSS.Comp.le_normalizer_of_conj fun y hy k hk => ?_
    have : y * k * y⁻¹ = k := by rw [← hcommH k hk y hy]; group
    rw [this]; exact hk
  set K := H' ⊔ Z with hK
  have hKM : K ≤ M := sup_le (hH'Q.trans hQM) hM.1.le
  have hKn : N ≤ normalizer (K : Set G) := by
    rw [← QSS.Comp.iSup_minS hZN hZc hS.perf hS.hmin]
    refine iSup_le fun M' => ?_
    by_cases hMM : (M' : Subgroup G) = M
    · rw [hMM, ← hsup]
      refine sup_le (fun q hq => ?_) (fun z hz => ?_)
      · rw [← QSS.Comp.cj_eq_iff, hK, QSS.Comp.cj_sup, QSS.Comp.cj_eq_iff.mpr (hQn hq),
          QSS.Comp.cj_normal]
      · rw [← QSS.Comp.cj_eq_iff]
        ext k
        rw [QSS.Comp.mem_cj]
        have := Subgroup.mem_center_iff.mp (hZc hz) k
        rw [show z⁻¹ * k * z = k by rw [mul_assoc, this]; simp]
    · refine QSS.Comp.le_normalizer_of_conj fun y hy k hk => ?_
      have e : y * k * y⁻¹ = ⁅y, k⁆ * k := by simp only [commutatorElement_def]; group
      rw [e]
      exact K.mul_mem (le_sup_right (a := H')
        ((M'.2.comm_le hM hMM) (commutator_mem_commutator hy (hKM hk)))) hk
  rcases hM.2.2.2 K le_sup_right hKM hKn with h | h
  · exact le_sup_left.trans h.le
  · exfalso
    apply hM.not_comm hZN hZc hS.perf hS.hmin
    calc ⁅M, M⁆ = ⁅K, K⁆ := by rw [h]
      _ ≤ ⁅H', H'⁆ := QSS.Comp.commutator_sup_le hZc _ _
      _ ≤ Z := by
        rw [Subgroup.commutator_le]
        intro x hx y hy
        rw [commutatorElement_eq_one_iff_mul_comm.mpr (hcommH x hx y (hH'Q hy))]
        exact Z.one_mem

/-- The image of a component's commutator subgroup in `G ⧸ Z` is non-abelian. -/
theorem PerfSetup.not_comm_image {M : Subgroup G} (hS : PerfSetup N Z)
    (hM : QSS.Comp.IsMinS N Z M) :
    ¬ IsMulCommutative ↥(⁅M, M⁆.map (QuotientGroup.mk' Z)) := by
  intro hc
  rw [isMulCommutative_iff] at hc
  apply hM.not_comm hS.zof.2.1 hS.hZc hS.perf hS.hmin
  have hP := hM.perfect hS.zof.2.1 hS.hZc hS.perf hS.hmin
  rw [← hP, Subgroup.commutator_le]
  intro a ha b hb
  have := hc ⟨_, Subgroup.mem_map_of_mem _ ha⟩ ⟨_, Subgroup.mem_map_of_mem _ hb⟩
  have h2 : QuotientGroup.mk' Z ⁅a, b⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact congrArg Subtype.val this
  exact (QuotientGroup.eq_one_iff _).1 h2

/-- The image of a component's commutator subgroup in `G ⧸ Z` is simple. -/
theorem PerfSetup.simple_image {M : Subgroup G} (hS : PerfSetup N Z)
    (hM : QSS.Comp.IsMinS N Z M) :
    IsSimpleGroup ↥(⁅M, M⁆.map (QuotientGroup.mk' Z)) := by
  have hq := hM.isQuasisimple hS.zof.2.1 hS.hZc hS.perf hS.hmin
  haveI : IsSimpleGroup (↥⁅M, M⁆ ⧸ Subgroup.center ↥⁅M, M⁆) := hq.2
  have hker : Subgroup.center ↥⁅M, M⁆ ≤ ((QuotientGroup.mk' Z).subgroupMap ⁅M, M⁆).ker := by
    intro x hx
    rw [MonoidHom.mem_ker]
    have : (x : G) ∈ Z := hS.center_le hM ⟨x, hx, rfl⟩
    apply Subtype.ext
    simpa using (QuotientGroup.eq_one_iff _).2 this
  let F := QuotientGroup.lift (Subgroup.center ↥⁅M, M⁆)
    ((QuotientGroup.mk' Z).subgroupMap ⁅M, M⁆) hker
  have hF : Function.Surjective F := by
    have : Function.Surjective (F ∘ QuotientGroup.mk' (Subgroup.center ↥⁅M, M⁆)) :=
      (MonoidHom.subgroupMap_surjective _ _)
    exact Function.Surjective.of_comp this
  haveI : Nontrivial ↥(⁅M, M⁆.map (QuotientGroup.mk' Z)) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hS.not_comm_image hM ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
  exact IsSimpleGroup.isSimpleGroup_of_surjective F hF

/-- Commuting simple non-abelian subgroups are independent. -/
theorem iSupIndep_of_simple {H : Type*} [Group H] {ι : Type*} (T : ι → Subgroup H)
    (hs : ∀ i, IsSimpleGroup (T i)) (hn : ∀ i, ¬ IsMulCommutative (T i))
    (hc : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a) : iSupIndep T := by
  intro i
  rw [disjoint_iff, eq_bot_iff]
  intro a ⟨ha, ha'⟩
  have hle : (⨆ (j) (_ : j ≠ i), T j) ≤ Subgroup.centralizer (T i : Set H) := by
    refine iSup_le fun j => iSup_le fun hj => fun b hb => ?_
    rw [Subgroup.mem_centralizer_iff]
    intro c hc'
    exact (hc i j (Ne.symm hj) c hc' b hb)
  have hcen : (⟨a, ha⟩ : T i) ∈ Subgroup.center (T i) := by
    rw [Subgroup.mem_center_iff]
    intro b
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp (hle ha') b b.2)
  haveI := hs i
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center (T i)) with h | h
  · rw [h, Subgroup.mem_bot] at hcen
    have : a = 1 := congrArg Subtype.val hcen
    simp [this]
  · exfalso
    apply hn i
    rw [isMulCommutative_iff]
    intro x y
    have : y ∈ Subgroup.center (T i) := h ▸ Subgroup.mem_top y
    exact (Subgroup.mem_center_iff.mp this x)

/-- **Quotient structure.**  For `PerfSetup N Z`, the image of `N` in `G ⧸ Z` is the internal direct
product of the simple non-abelian groups `T i` (images of the commutator subgroups of the
components), permuted by conjugation. -/
theorem PerfSetup.exists_nonabSetup (hS : PerfSetup N Z) :
    ∃ (n : ℕ) (T : Fin n → Subgroup (G ⧸ Z)) (e : Fin n ≃ Comps N Z),
      NonabSetup (N.map (QuotientGroup.mk' Z)) T ∧
      ∀ (x : G) (i : Fin n), (T i).map (MulAut.conj (QuotientGroup.mk' Z x)).toMonoidHom =
        T (e.symm (compCj N Z x (e i))) := by
  classical
  haveI : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  let I := {M : Subgroup G // QSS.Comp.IsMinS N Z M}
  letI : Fintype I := Fintype.ofFinite I
  let π := QuotientGroup.mk' Z
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective Z
  have hZN := hS.zof.2.1
  have hZc := hS.hZc
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let T : Fin (Fintype.card I) → Subgroup (G ⧸ Z) := fun i => ⁅(e i).1, (e i).1⁆.map π
  have hTm : ∀ m : I, (⁅m.1, m.1⁆.map π) = m.1.map π := by
    intro m
    conv_rhs => rw [← m.2.sup_eq hZN hZc hS.perf hS.hmin]
    rw [Subgroup.map_sup]
    have : Z.map π = ⊥ := by
      rw [Subgroup.map_eq_bot_iff]; simp [π]
    rw [this, sup_bot_eq]
  have hsimple : ∀ i, IsSimpleGroup (T i) := fun i => hS.simple_image (e i).2
  have hnab : ∀ i, ¬ IsMulCommutative (T i) := fun i => hS.not_comm_image (e i).2
  have hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a := by
    intro i j hij a ha b hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    have hne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
    have := (e i).2.commute_comm (e j).2 hne hZc hx (Subgroup.commutator_le_self _ hy)
    show π x * π y = π y * π x
    rw [← map_mul, ← map_mul]
    exact congrArg π this.eq
  have hind : iSupIndep T := iSupIndep_of_simple T hsimple hnab hcomm
  have hsup : ⨆ i, T i = N.map π := by
    calc ⨆ i, T i = ⨆ m : I, m.1.map π :=
          Equiv.iSup_congr e (fun i => (hTm (e i)).symm)
      _ = (⨆ m : I, m.1).map π := (Subgroup.map_iSup _ _).symm
      _ = N.map π := by rw [QSS.Comp.iSup_minS hZN hZc hS.perf hS.hmin]
  have hnorm : (N.map π).Normal := Subgroup.Normal.map inferInstance π hπ
  have hne : N.map π ≠ ⊥ := by
    intro h
    rw [Subgroup.map_eq_bot_iff] at h
    exact hZN.not_ge (by simpa [π] using h)
  have hperm : ∀ (x : G) (i : Fin (Fintype.card I)),
      (T i).map (MulAut.conj (π x)).toMonoidHom = T (e.symm (compCj N Z x (e i))) := by
    intro x i
    simp only [T, Equiv.apply_symm_apply]
    show _ = ⁅QSS.Comp.cj x (e i).1, QSS.Comp.cj x (e i).1⁆.map π
    rw [← QSS.Comp.cj_commutator]
    ext y
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨x * q * x⁻¹, QSS.Comp.mem_cj.2 (by simpa [mul_assoc] using hq),
        by simp [π, MulAut.conj_apply]⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨π (x⁻¹ * z * x), ⟨_, QSS.Comp.mem_cj.1 hz, rfl⟩,
        by simp [π, MulAut.conj_apply, mul_assoc]⟩
  refine ⟨Fintype.card I, T, e, ⟨hnorm, hne, ?_, ?_, ?_, ?_, hsimple, hnab, hcomm, hsup, ?_, ?_⟩, hperm⟩
  · intro M hM hMN
    have hc : (M.comap π).Normal := hM.comap π
    have hZM : Z ≤ M.comap π := fun z hz => by
      rw [Subgroup.mem_comap]; simp [π, (QuotientGroup.eq_one_iff z).2 hz]
    have hMN' : M.comap π ≤ N := by
      intro x hx
      have : π x ∈ N.map π := hMN hx
      obtain ⟨y, hy, hyx⟩ := this
      have : y⁻¹ * x ∈ Z := by
        rw [← QuotientGroup.eq]; exact hyx
      have := mul_mem hy (hS.zof.2.1.le this)
      simpa using this
    rcases hS.hmin _ hc hZM hMN' with h | h
    · left; rw [← Subgroup.map_comap_eq_self_of_surjective hπ M, h]
      rw [Subgroup.map_eq_bot_iff]; simp [π]
    · right; rw [← Subgroup.map_comap_eq_self_of_surjective hπ M, h]
  · intro hc
    rw [isMulCommutative_iff] at hc
    apply hne
    have h1 : ⁅N.map π, N.map π⁆ = N.map π := by rw [← Subgroup.map_commutator, hS.perf]
    have h2 : ⁅N.map π, N.map π⁆ ≤ ⊥ := by
      rw [Subgroup.commutator_le]
      intro x hx y hy
      rw [commutatorElement_eq_one_iff_mul_comm.mpr (congrArg Subtype.val (hc ⟨x, hx⟩ ⟨y, hy⟩))]
      exact Subgroup.one_mem _
    exact le_bot_iff.1 (h1 ▸ h2)
  · have := hS.three
    unfold ncomp at this
    rwa [Nat.card_eq_fintype_card] at this
  · intro i
    exact Subgroup.map_mono (le_trans (Subgroup.commutator_le_self _) (e i).2.2.1)
  · have hcomm' : Pairwise fun i j : Fin (Fintype.card I) =>
        ∀ x y : G ⧸ Z, x ∈ T i → y ∈ T j → Commute x y :=
      fun i j hij x y hx hy => (hcomm i j hij x hx y hy)
    have hinjc := Subgroup.injective_noncommPiCoprod_of_iSupIndep (hcomm := hcomm') hind
    have hr := Subgroup.noncommPiCoprod_range (hcomm := hcomm')
    rw [← hsup, ← hr]
    rw [← Nat.card_congr (MonoidHom.ofInjective hinjc).toEquiv, Nat.card_pi]
  · intro x i
    obtain ⟨x, rfl⟩ := hπ x
    exact ⟨e.symm (compCj N Z x (e i)), hperm x i⟩

/-- Maximal supplements of `N` containing `Z` map to maximal supplements of `N Z / Z`, with the same
index. -/
theorem quot_map_basic {M : Subgroup G} (hZM : Z ≤ M) (hM : IsCoatom M)
    (hMN : M ⊔ N = ⊤) :
    IsCoatom (M.map (QuotientGroup.mk' Z)) ∧
      M.map (QuotientGroup.mk' Z) ⊔ N.map (QuotientGroup.mk' Z) = ⊤ ∧
      (M.map (QuotientGroup.mk' Z)).index = M.index := by
  set π := QuotientGroup.mk' Z with hπdef
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective Z
  have hker : π.ker ≤ M := by simpa [hπdef] using hZM
  have hcm : (M.map π).comap π = M := Subgroup.comap_map_eq_self hker
  refine ⟨⟨?_, fun K hK => ?_⟩, ?_, ?_⟩
  · intro h
    apply hM.1
    rw [← hcm, h, Subgroup.comap_top]
  · have h1 : M < K.comap π := by
      refine lt_of_le_of_ne (hcm ▸ Subgroup.comap_mono hK.le) fun h => ?_
      have := congrArg (Subgroup.map π) h
      rw [Subgroup.map_comap_eq_self_of_surjective hπ] at this
      exact hK.ne this
    have h2 := hM.2 _ h1
    rw [← Subgroup.map_comap_eq_self_of_surjective hπ K, h2, Subgroup.map_top_of_surjective _ hπ]
  · rw [← Subgroup.map_sup, hMN, Subgroup.map_top_of_surjective _ hπ]
  · rw [← Subgroup.index_comap_of_surjective _ hπ, hcm]

/-- Maximal supplements of `N` with `M ⊓ N ≠ Z` map to maximal supplements of `N Z / Z` which meet
it non-trivially, with the same index. -/
theorem quot_map_props (hZN : Z ≤ N) {M : Subgroup G} (hZM : Z ≤ M) (hM : IsCoatom M)
    (hMN : M ⊔ N = ⊤) (hne : M ⊓ N ≠ Z) :
    IsCoatom (M.map (QuotientGroup.mk' Z)) ∧
      M.map (QuotientGroup.mk' Z) ⊔ N.map (QuotientGroup.mk' Z) = ⊤ ∧
      M.map (QuotientGroup.mk' Z) ⊓ N.map (QuotientGroup.mk' Z) ≠ ⊥ ∧
      (M.map (QuotientGroup.mk' Z)).index = M.index := by
  set π := QuotientGroup.mk' Z with hπdef
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective Z
  have hker : π.ker ≤ M := by simpa [hπdef] using hZM
  have hcm : (M.map π).comap π = M := Subgroup.comap_map_eq_self hker
  refine ⟨⟨?_, fun K hK => ?_⟩, ?_, ?_, ?_⟩
  · intro h
    apply hM.1
    rw [← hcm, h, Subgroup.comap_top]
  · have h1 : M < K.comap π := by
      refine lt_of_le_of_ne (hcm ▸ Subgroup.comap_mono hK.le) fun h => ?_
      have := congrArg (Subgroup.map π) h
      rw [Subgroup.map_comap_eq_self_of_surjective hπ] at this
      exact hK.ne this
    have h2 := hM.2 _ h1
    rw [← Subgroup.map_comap_eq_self_of_surjective hπ K, h2, Subgroup.map_top_of_surjective _ hπ]
  · rw [← Subgroup.map_sup, hMN, Subgroup.map_top_of_surjective _ hπ]
  · intro h
    apply hne
    refine le_antisymm (fun x hx => ?_) (le_inf hZM hZN)
    have : π x ∈ M.map π ⊓ N.map π := ⟨Subgroup.mem_map_of_mem _ hx.1, Subgroup.mem_map_of_mem _ hx.2⟩
    rw [h, Subgroup.mem_bot] at this
    exact (QuotientGroup.eq_one_iff x).1 this
  · rw [← Subgroup.index_comap_of_surjective _ hπ, hcm]

end

end NikolovSegal.RelComm
