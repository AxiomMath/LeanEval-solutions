module

public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.PosForm

/-!
# Negative side of the Levi translation (q = 2)

`v = y_j(c) * n` with `n ∈ NegRad j` factors as `x * vl`, `vl = π L * y_j(c)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.Q2Bit

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall CFSG.LeanEval.Ore.Chev

variable {τ : Tag} {K : Type} [Field K] {m₁ : ℕ} {n₁ : Fin m₁ → Fin τ.rank}
  {n₂ : Fin 1 → Fin τ.rank}

theorem rootSpan_le_NegRad (j : Fin τ.rank) {S : Set (Fin τ.rank → ℤ)}
    (hS : ∀ β ∈ S, IsRoot τ β ∧ height β < 0 ∧ β ≠ -Pi.single j 1) :
    rootSpan τ K S ≤ NegRad τ K j := by
  intro g hg
  have hmem : (MulAut.conj (n0 τ K)).toMonoidHom g ∈
      (rootSpan τ K S).map (MulAut.conj (n0 τ K)).toMonoidHom := Subgroup.mem_map_of_mem _ hg
  rw [n0_eq, (canonical_weyl_root_transport τ K).1 (w0 τ) S (fun β hβ => (hS β hβ).1)] at hmem
  have hsub : (fun α => w0 τ • α) '' S ⊆ parabolicRadicalRoots τ {dlt τ j} := by
    rintro _ ⟨β, hβ, rfl⟩
    obtain ⟨hr, hneg, hne⟩ := hS β hβ
    have hrr : IsRoot τ (w0 τ • β) := IsRoot.smul hr _
    have hpos : 0 < height (w0 τ • β) := (w0_rev (τ := τ)).height_smul_pos hr hneg
    refine mem_parabolicRadicalRoots_iff.2 ⟨hrr, hpos, ?_⟩
    by_contra hcon
    push Not at hcon
    have hP : w0 τ • β ∈ parabolicPosRoots τ {dlt τ j} :=
      ⟨⟨hrr, fun i hi => hcon i hi⟩, hrr, hpos⟩
    have h1 := parabolicPosRoots_sub_single (τ := τ) (dlt τ j) hP
    rw [Set.mem_singleton_iff] at h1
    apply hne
    have h2 : β = w0 τ • (w0 τ • β) := by rw [smul_smul, w0_mul_self, one_smul]
    rw [h2, h1, w0_smul_single_dlt]
  have hq := rootSpan_mono hsub hmem
  refine ⟨_, hq, ?_⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, n0_eq]
  group


theorem opp_le_NegRad {J : Set (Fin τ.rank)} {j : Fin τ.rank} (hj : j ∈ J) :
    oppRadical τ K J ≤ NegRad τ K j := by
  refine rootSpan_le_NegRad j fun β hβ => ?_
  obtain ⟨hr, hpos, i, hi, hne⟩ := mem_parabolicRadicalRoots_iff.1 hβ.2
  refine ⟨hβ.1, ?_, ?_⟩
  · simpa using hpos
  · intro e
    apply hne
    have : -β = Pi.single j 1 := by rw [e]; simp
    rw [this]
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [Pi.single_apply, hij]

theorem negA_le_NegRad (horth : ∀ a b, τ.cartan (n₁ a) (n₂ b) = 0) :
    negLeviUnipotent τ K (pathSet n₁) ≤ NegRad τ K (n₂ 0) := by
  refine rootSpan_le_NegRad _ fun β hβ => ?_
  obtain ⟨hr, ⟨hr', hsupp⟩, -, hpos⟩ := hβ
  refine ⟨hr, by simpa using hpos, ?_⟩
  intro e
  have hj : (n₂ 0) ∉ pathSet n₁ := fun h => pathSet_disjoint n₁ n₂ horth h ⟨0, rfl⟩
  have := hsupp _ hj
  rw [e] at this
  simp at this

theorem yUnit_NegRad_zero (j : Fin τ.rank) {d : K} (h : yUnit τ K j d ∈ NegRad τ K j) : d = 0 := by
  obtain ⟨r, hr, hry⟩ := h
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at hry
  have hry' : r = n0 τ K * yUnit τ K j d * (n0 τ K)⁻¹ := by rw [← hry]; group
  have hT := (canonical_weyl_root_transport τ K).2.1 (w0 τ) (-Pi.single j 1) (isRoot_neg_single τ j)
  rw [smul_neg, w0_smul_single, neg_neg] at hT
  have hmem : r ∈ rootSubgroup τ K (Pi.single (dlt τ j) 1) := by
    rw [← hT]
    refine ⟨yUnit τ K j d, ?_, ?_⟩
    · rw [← pinnedX_neg_single]; exact Subgroup.subset_closure ⟨d, rfl⟩
    · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hry', n0_eq]
  obtain ⟨e, he⟩ := mem_rootSubgroup.1 hmem
  rw [pinnedX_single] at he
  have hE : Ecoord τ K (dlt τ j) r = e := by
    rw [← he]; simpa using Ecoord_decomp (dlt τ j) (one_mem _) e
  have hE0 : Ecoord τ K (dlt τ j) r = 0 := by
    have := Ecoord_decomp (dlt τ j) hr (0 : K)
    rwa [xUnit_zero, mul_one] at this
  have he0 : e = 0 := hE.symm.trans hE0
  subst he0
  rw [xUnit_zero] at he
  have h1 : yUnit τ K j d = yUnit τ K j 0 := by
    rw [yUnit_zero, ← hry, ← he]; group
  rw [← pinnedX_neg_single, ← pinnedX_neg_single] at h1
  exact pinnedX_injective τ K _ h1


theorem negLevi_le_sup (hp₁ : IsPath τ m₁ n₁) (hp₂ : IsPath τ 1 n₂)
    (hR : PathRoots2OK τ n₁ n₂) :
    negLeviUnipotent τ K (pathSet n₁ ∪ pathSet n₂) ≤
      negLeviUnipotent τ K (pathSet n₁) ⊔ rootSubgroup τ K (-Pi.single (n₂ 0) 1) := by
  unfold negLeviUnipotent
  refine iSup₂_le fun α hα => ?_
  obtain ⟨hr, hpos⟩ := hα
  obtain ⟨⟨hr', hsupp⟩, -, hh⟩ := hpos
  rcases hR (-α) hr' (fun j hj => hsupp j hj) with ⟨i, k, hik, hik'⟩ | ⟨i, k, hik, hik'⟩
  · refine le_sup_of_le_left ?_
    have hsupp1 : ∀ j, j ∉ pathSet n₁ → (-α) j = 0 := by
      intro j hj
      rw [hik']
      exact pathRoot_apply_of_notMem n₁ i k hj
    exact le_iSup₂_of_le α ⟨hr, ⟨⟨hr', hsupp1⟩, hr', hh⟩⟩ le_rfl
  · refine le_sup_of_le_right ?_
    have hlt : i < k := (height_pathRoot_pos n₂).1 (hik' ▸ hh)
    have hik2 : i = 0 ∧ k = 1 := by
      revert hlt; fin_cases i <;> fin_cases k <;> simp
    obtain ⟨rfl, rfl⟩ := hik2
    rw [pathRoot_one_one] at hik'
    have : α = -Pi.single (n₂ 0) 1 := by
      have := congrArg Neg.neg hik'
      simpa using this
    rw [this]

theorem negA_comm_Y (hp₁ : IsPath τ m₁ n₁) (hp₂ : IsPath τ 1 n₂)
    (horth : ∀ a b, τ.cartan (n₁ a) (n₂ b) = 0) (horth' : ∀ a b, τ.cartan (n₂ b) (n₁ a) = 0)
    (hR1 : PathRootsOK τ n₁) (hR : PathRoots2OK τ n₁ n₂) {h x : ModGL τ K}
    (hh : h ∈ negLeviUnipotent τ K (pathSet n₁))
    (hx : x ∈ rootSubgroup τ K (-Pi.single (n₂ 0) 1)) : h * x = x * h := by
  have key : negLeviUnipotent τ K (pathSet n₁) ≤
      Subgroup.centralizer (rootSubgroup τ K (-Pi.single (n₂ 0) 1) : Set (ModGL τ K)) := by
    unfold negLeviUnipotent
    refine iSup₂_le fun α hα => ?_
    obtain ⟨hr, hpos⟩ := hα
    obtain ⟨⟨hr', hsupp⟩, -, hpos⟩ := hpos
    obtain ⟨i, k, hik, hik'⟩ := hR1 (-α) hr' hsupp
    have hα : α = pathRoot n₁ k i := by rw [pathRoot_neg n₁ hik, ← hik']; simp
    unfold rootSubgroup
    rw [Subgroup.closure_le]
    rintro _ ⟨c, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro x hx
    refine (closure_commute_of_gens (S := Set.range (pinnedX τ K (-Pi.single (n₂ 0) 1)))
      (T := {pinnedX τ K α c}) ?_ hx (Subgroup.subset_closure rfl))
    rintro _ ⟨d, rfl⟩ y rfl
    have := pathGens_commute hp₁ hp₂ horth horth' hR (K := K)
      (x := pinnedX τ K α c) (y := pinnedX τ K (-Pi.single (n₂ 0) 1) d)
      ⟨k, i, hik.symm, c, by rw [hα]⟩
      ⟨1, 0, by decide, d, by
        rw [pathRoot_neg n₂ (by decide : (0 : Fin 2) ≠ 1), pathRoot_one_one]⟩
    exact this.symm
  exact (Subgroup.mem_centralizer_iff.1 (key hh) x hx).symm


theorem neg_form_gen (hp₁ : IsPath τ m₁ n₁) (hp₂ : IsPath τ 1 n₂)
    (horth : ∀ a b, τ.cartan (n₁ a) (n₂ b) = 0) (horth' : ∀ a b, τ.cartan (n₂ b) (n₁ a) = 0)
    (hR1 : PathRootsOK τ n₁) (hR : PathRoots2OK τ n₁ n₂)
    {ε₁ : Fin (m₁ + 1) → Fin (m₁ + 1) → ℤ}
    {π₁ : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K →* ModGL τ K} (h₁ : PathHomSpec n₁ ε₁ π₁)
    {v n : ModGL τ K} {c : K} (hn : n ∈ NegRad τ K (n₂ 0)) (hv : v = yUnit τ K (n₂ 0) c * n) :
    ∃ x ∈ oppRadical τ K (pathSet n₁ ∪ pathSet n₂),
      ∃ L₁ : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K,
        LowerUni (L₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) K) ∧
        ∃ vl ∈ negLeviUnipotent τ K (pathSet n₁ ∪ pathSet n₂),
          vl = π₁ L₁ * yUnit τ K (n₂ 0) c ∧ v = x * vl := by
  have hyneg : yUnit τ K (n₂ 0) c ∈ negUnipotent τ K := by
    rw [← pinnedX_neg_single]
    exact pinnedX_mem_rootSpan (show (-Pi.single (n₂ 0) 1 : Fin τ.rank → ℤ) ∈
      {α | IsRoot τ α ∧ height α < 0} from ⟨isRoot_neg_single τ _, by rw [height_neg, height_single]; norm_num⟩) c
  have hvneg : v ∈ negUnipotent τ K := by
    rw [hv]; exact mul_mem hyneg (NegRad_le_neg _ hn)
  obtain ⟨x, hx, vl, hvl, hv2⟩ := negUnipotent_split (pathSet n₁ ∪ pathSet n₂) hvneg
  obtain ⟨a, ha, y, hy, hay⟩ := sup_eq_mul_of_comm
    (fun a ha x hx => negA_comm_Y hp₁ hp₂ horth horth' hR1 hR ha hx)
    (negLevi_le_sup hp₁ hp₂ hR hvl)
  obtain ⟨t, rfl⟩ := mem_rootSubgroup.1 hy
  rw [pinnedX_neg_single] at hay
  have hj : (n₂ 0) ∈ pathSet n₁ ∪ pathSet n₂ := Or.inr ⟨0, rfl⟩
  have hr : x * a ∈ NegRad τ K (n₂ 0) := mul_mem (opp_le_NegRad hj hx) (negA_le_NegRad horth ha)
  have hr2 : yUnit τ K (n₂ 0) c * n * (yUnit τ K (n₂ 0) c)⁻¹ ∈ NegRad τ K (n₂ 0) :=
    conj_mem_NegRad (yUnit_mem_levi _ c) hn
  have e : (x * a) * yUnit τ K (n₂ 0) t =
      (yUnit τ K (n₂ 0) c * n * (yUnit τ K (n₂ 0) c)⁻¹) * yUnit τ K (n₂ 0) c := by
    rw [mul_assoc, ← hay, ← hv2, hv]; group
  have hq : yUnit τ K (n₂ 0) (c + -t) ∈ NegRad τ K (n₂ 0) := by
    have : yUnit τ K (n₂ 0) (c + -t) =
        (yUnit τ K (n₂ 0) c * n * (yUnit τ K (n₂ 0) c)⁻¹)⁻¹ * (x * a) := by
      rw [yUnit_add, yUnit_neg]
      calc yUnit τ K (n₂ 0) c * (yUnit τ K (n₂ 0) t)⁻¹
          = (yUnit τ K (n₂ 0) c * n * (yUnit τ K (n₂ 0) c)⁻¹)⁻¹ *
            ((yUnit τ K (n₂ 0) c * n * (yUnit τ K (n₂ 0) c)⁻¹) * yUnit τ K (n₂ 0) c) *
              (yUnit τ K (n₂ 0) t)⁻¹ := by group
        _ = _ := by rw [← e]; group
    rw [this]; exact mul_mem (inv_mem hr2) hr
  have hct : c + -t = 0 := yUnit_NegRad_zero _ hq
  have htc : t = c := by
    have := add_neg_eq_zero.1 hct
    exact this.symm
  subst htc
  obtain ⟨L₁, hL₁, hπ⟩ := path_cover_lower hR1 h₁ ha
  exact ⟨x, hx, L₁, hL₁, vl, hvl, by rw [hπ, hay], hv2⟩

end CFSG.LeanEval.Ore.ExcResidue.Q2Bit
