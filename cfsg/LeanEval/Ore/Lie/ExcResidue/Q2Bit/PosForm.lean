module

public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.TwoHom
public import LeanEval.Ore.Lie.ExcResidue.WeylFlip
public import LeanEval.Ore.Lie.ExcSmall.RouteP
public import LeanEval.Ore.Lie.F4.GaussCoord

/-!
# Positive side of the Levi translation (q = 2)

`u = q * x_j(b)` with `q ∈ Rad j`, where `j` is the `A₁` node, factors as `ul * y` with
`ul = π U`, `U` upper unitriangular and the `A₁`-entry of `U` equal to `b`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.Q2Bit

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall CFSG.LeanEval.Ore.Chev

variable {τ : Tag} {K : Type} [Field K] {m₁ : ℕ} {n₁ : Fin m₁ → Fin τ.rank}
  {n₂ : Fin 1 → Fin τ.rank}

theorem pathRoot_one_one (n₂ : Fin 1 → Fin τ.rank) :
    pathRoot n₂ (0 : Fin 2) 1 = Pi.single (n₂ 0) 1 := by
  classical
  simp [pathRoot]

theorem radJ_le_Rad {J : Set (Fin τ.rank)} {j : Fin τ.rank} (hj : j ∈ J) :
    parabolicRadical τ K J ≤ Rad τ K j := by
  refine rootSpan_mono fun α hα => ?_
  obtain ⟨h1, h2, i, hi, hne⟩ := mem_parabolicRadicalRoots_iff.1 hα
  exact mem_parabolicRadicalRoots_iff.2 ⟨h1, h2, i, fun e => hi (by rw [Set.mem_singleton_iff.1 e]; exact hj), hne⟩

theorem posA_le_Rad (horth : ∀ a b, τ.cartan (n₁ a) (n₂ b) = 0) :
    parabolicLeviUnipotent τ K (pathSet n₁) ≤ Rad τ K (n₂ 0) := by
  refine rootSpan_mono fun α hα => ?_
  obtain ⟨⟨hr, hsupp⟩, -, hpos⟩ := hα
  obtain ⟨a, ha⟩ := pathRoot_ne_zero_of_root hr hsupp
  refine mem_parabolicRadicalRoots_iff.2 ⟨hr, hpos, n₁ a, ?_, ha⟩
  intro e
  rw [Set.mem_singleton_iff] at e
  exact pathSet_disjoint n₁ n₂ horth ⟨a, rfl⟩ ⟨0, e.symm⟩


/-- the root subgroup of the `A₁` simple root -/
theorem leviUnip_le_sup (hp₁ : IsPath τ m₁ n₁) (hp₂ : IsPath τ 1 n₂)
    (hR1 : PathRootsOK τ n₁) (hR : PathRoots2OK τ n₁ n₂) :
    parabolicLeviUnipotent τ K (pathSet n₁ ∪ pathSet n₂) ≤
      parabolicLeviUnipotent τ K (pathSet n₁) ⊔ rootSubgroup τ K (Pi.single (n₂ 0) 1) := by
  refine iSup₂_le fun α hα => ?_
  obtain ⟨⟨hr', hsupp⟩, -, hh⟩ := hα
  rcases hR α hr' (fun j hj => hsupp j hj) with ⟨i, k, hik, hik'⟩ | ⟨i, k, hik, hik'⟩
  · refine le_sup_of_le_left ?_
    have hsupp1 : ∀ j, j ∉ pathSet n₁ → α j = 0 := by
      intro j hj
      rw [hik']
      exact pathRoot_apply_of_notMem n₁ i k hj
    exact le_iSup₂_of_le α ⟨⟨hr', hsupp1⟩, hr', hh⟩ le_rfl
  · refine le_sup_of_le_right ?_
    have hlt : i < k := (height_pathRoot_pos n₂).1 (hik' ▸ hh)
    have hik2 : i = 0 ∧ k = 1 := by
      revert hlt; fin_cases i <;> fin_cases k <;> simp
    obtain ⟨rfl, rfl⟩ := hik2
    rw [hik', pathRoot_one_one]


theorem posA_comm_X (hp₁ : IsPath τ m₁ n₁) (hp₂ : IsPath τ 1 n₂)
    (horth : ∀ a b, τ.cartan (n₁ a) (n₂ b) = 0) (horth' : ∀ a b, τ.cartan (n₂ b) (n₁ a) = 0)
    (hR1 : PathRootsOK τ n₁) (hR : PathRoots2OK τ n₁ n₂) {h x : ModGL τ K}
    (hh : h ∈ parabolicLeviUnipotent τ K (pathSet n₁))
    (hx : x ∈ rootSubgroup τ K (Pi.single (n₂ 0) 1)) : h * x = x * h := by
  have key : parabolicLeviUnipotent τ K (pathSet n₁) ≤
      Subgroup.centralizer (rootSubgroup τ K (Pi.single (n₂ 0) 1) : Set (ModGL τ K)) := by
    refine iSup₂_le fun α hα => ?_
    obtain ⟨⟨hr, hsupp⟩, -, hpos⟩ := hα
    obtain ⟨i, k, hik, rfl⟩ := hR1 α hr hsupp
    unfold rootSubgroup
    rw [Subgroup.closure_le]
    rintro _ ⟨c, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro x hx
    refine (closure_commute_of_gens (S := Set.range (pinnedX τ K (Pi.single (n₂ 0) 1)))
      (T := {pinnedX τ K (pathRoot n₁ i k) c}) ?_ hx (Subgroup.subset_closure rfl))
    rintro _ ⟨d, rfl⟩ y rfl
    have := pathGens_commute hp₁ hp₂ horth horth' hR (K := K)
      (x := pinnedX τ K (pathRoot n₁ i k) c) (y := pinnedX τ K (Pi.single (n₂ 0) 1) d)
      ⟨i, k, hik, c, rfl⟩ ⟨0, 1, by decide, d, by rw [pathRoot_one_one]⟩
    exact this.symm
  exact (Subgroup.mem_centralizer_iff.1 (key hh) x hx).symm


theorem sup_eq_mul_of_comm {G : Type*} [Group G] {A B : Subgroup G}
    (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) {z : G} (hz : z ∈ A ⊔ B) :
    ∃ a ∈ A, ∃ b ∈ B, z = a * b := by
  let S : Subgroup G :=
    { carrier := {z | ∃ a ∈ A, ∃ b ∈ B, z = a * b}
      one_mem' := ⟨1, one_mem _, 1, one_mem _, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
        refine ⟨a * a', mul_mem ha ha', b * b', mul_mem hb hb', ?_⟩
        have := hc a' ha' b hb
        calc a * b * (a' * b') = a * (b * a') * b' := by group
          _ = a * (a' * b) * b' := by rw [← this]
          _ = _ := by group
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, inv_mem ha, b⁻¹, inv_mem hb, ?_⟩
        have := hc a⁻¹ (inv_mem ha) b hb
        calc (a * b)⁻¹ = b⁻¹ * a⁻¹ := by group
          _ = b⁻¹ * (a⁻¹ * b) * b⁻¹ := by group
          _ = b⁻¹ * (b * a⁻¹) * b⁻¹ := by rw [this]
          _ = a⁻¹ * b⁻¹ := by group }
  have : A ⊔ B ≤ S := sup_le (fun x hx => ⟨x, hx, 1, one_mem _, by simp⟩)
    (fun x hx => ⟨1, one_mem _, x, hx, by simp⟩)
  exact this hz

theorem pos_form_gen [CharP K 2] (hp₁ : IsPath τ m₁ n₁) (hp₂ : IsPath τ 1 n₂)
    (horth : ∀ a b, τ.cartan (n₁ a) (n₂ b) = 0) (horth' : ∀ a b, τ.cartan (n₂ b) (n₁ a) = 0)
    (hR1 : PathRootsOK τ n₁) (hR : PathRoots2OK τ n₁ n₂)
    {ε₁ : Fin (m₁ + 1) → Fin (m₁ + 1) → ℤ}
    {π₁ : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K →* ModGL τ K} (h₁ : PathHomSpec n₁ ε₁ π₁)
    {u q : ModGL τ K} {b : K} (hq : q ∈ Rad τ K (n₂ 0)) (hu : u = q * xUnit τ K (n₂ 0) b) :
    ∃ y ∈ parabolicRadical τ K (pathSet n₁ ∪ pathSet n₂),
      ∃ U₁ : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K,
        UpperUni (U₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) K) ∧
        ∃ ul ∈ parabolicLeviUnipotent τ K (pathSet n₁ ∪ pathSet n₂),
          ul = π₁ U₁ * xUnit τ K (n₂ 0) b ∧ u = ul * y := by
  have hxpos : xUnit τ K (n₂ 0) b ∈ posUnipotent τ K := by
    rw [← pinnedX_single]
    exact pinnedX_mem_rootSpan (show (Pi.single (n₂ 0) 1 : Fin τ.rank → ℤ) ∈
      {α | IsRoot τ α ∧ 0 < height α} from ⟨isRoot_single τ _, by rw [height_single]; exact one_pos⟩) b
  have hupos : u ∈ posUnipotent τ K := by rw [hu]; exact mul_mem (Rad_le_pos _ hq) hxpos
  obtain ⟨ul, hul, y, hy, hu2⟩ := posUnipotent_split (pathSet n₁ ∪ pathSet n₂) hupos
  obtain ⟨a, ha, x, hx, hax⟩ := sup_eq_mul_of_comm
    (fun a ha x hx => posA_comm_X hp₁ hp₂ horth horth' hR1 hR ha hx)
    (leviUnip_le_sup hp₁ hp₂ hR1 hR hul)
  obtain ⟨t, rfl⟩ := mem_rootSubgroup.1 hx
  rw [pinnedX_single] at hax
  have hyR : y ∈ Rad τ K (n₂ 0) :=
    radJ_le_Rad (Or.inr ⟨0, rfl⟩ : (n₂ 0) ∈ pathSet n₁ ∪ pathSet n₂) hy
  have hC1 : Coord τ K (n₂ 0) u t := by
    refine ⟨a * (xUnit τ K (n₂ 0) t * y * (xUnit τ K (n₂ 0) t)⁻¹),
      mul_mem (posA_le_Rad horth ha) (conj_mem_Rad (xUnit_mem_levi _ t) hyR), ?_⟩
    rw [hu2, hax]; group
  have hC2 : Coord τ K (n₂ 0) u b := ⟨q, hq, hu⟩
  have htb : t = b := by rw [← hC1.E, hC2.E]
  subst htb
  obtain ⟨U₁, hU₁, hπ⟩ := path_cover_upper hR1 h₁ ha
  exact ⟨y, hy, U₁, hU₁, ul, hul, by rw [hπ, hax], hu2⟩

end CFSG.LeanEval.Ore.ExcResidue.Q2Bit
