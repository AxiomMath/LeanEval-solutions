module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.Perfect
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.Soluble
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.LiftQuot

/-! # The fixed-generator Key Theorem (NS12 Theorem `KT`)

For `G = ⟨g₁,…,g_m⟩` finite and `H ⊴ G` acceptable, every `h ∈ H` is the value of a datum
`∏_{b<B} c(v b, rep g k)` with all entries in `H` whose directions generate `G` in every block.
Induction on `|H|` as in `KeyThm.ktStar`: a QMN `N ≤ H`, `Z = Z_N`; cases `fcase_easy`
(`K = [Z,G]`), `fcase_abelian` (`K = N`), `fcase_soluble` (`K = N'`), `fcase_perfect` (`K = N`);
solve in `G ⧸ K` (acceptable by `Acceptable.map`), lift with `FDatum.lift_of_quotient`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

open KeyThm

/-- The fixed-generator Key Theorem with `B` blocks of `k` periods. -/
def FKT (m B k : ℕ) : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (g : Fin m → G), Subgroup.closure (Set.range g) = ⊤ →
    ∀ (H : Subgroup G) [H.Normal], Acceptable H → ∀ h ∈ H,
      ∃ v : FDatum G B k m, v.InH H ∧ v.GenMod g ⊥ ∧ v.val g = h

theorem prodFin_one_aux {G : Type u} [Group G] {n : ℕ} : prodFin (fun _ : Fin n => (1 : G)) = 1 := by
  simp [prodFin, List.ofFn_const]

theorem tc_one_right {G : Type u} [Group G] (a : G) : tc a 1 = 1 := by simp [tc]

theorem tailComm_one {G : Type u} [Group G] {m : ℕ} (g : Fin m → G) (j : Fin m) :
    tailComm g (fun _ => (1 : G)) j = 1 := by
  simp [tailComm, tc_one_right, List.ofFn_const]

theorem tau_one {G : Type u} [Group G] {m : ℕ} (g : Fin m → G) (j : Fin m) :
    tau g (fun _ => (1 : G)) j = 1 := by
  simp [tau, tailComm_one]

theorem cProd_one {G : Type u} [Group G] {m : ℕ} (g : Fin m → G) :
    cProd (fun _ => (1 : G)) g = 1 := by
  simp [cProd, tc, prodFin_one_aux]

/-- Base case of `fkt`: the trivial datum. -/
theorem fkt_base {G : Type u} [Group G] {m B k : ℕ} (hk : 0 < k) (g : Fin m → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (H : Subgroup G) :
    ∃ v : FDatum G B k m, v.InH H ∧ v.GenMod g ⊥ ∧ v.val g = 1 := by
  refine ⟨fun _ _ => 1, fun _ _ => H.one_mem, ?_, ?_⟩
  · intro b
    rw [sup_bot_eq, eq_top_iff, ← hg, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    refine Subgroup.subset_closure ⟨finProdFinEquiv (⟨0, hk⟩, i), ?_⟩
    simp [FDatum.dir, cj, tau_one, rep]
  · simp [FDatum.val, cProd_one, prodFin_one_aux]

theorem fkt (hM : MaxSubgroupGrowthASWeak.{u}) (hB : NikolovSegal.BoundedGenSimple.{u}) (hT1 : KeyThm.TwistedQuasisimple.{u}) (m : ℕ) :
    ∃ B k : ℕ, FKT.{u} m B k := by
  obtain ⟨k₁, hk₁⟩ := fcase_abelian.{u} m
  obtain ⟨B₀, k₀, hP⟩ := fcase_perfect.{u} hM hB hT1 m
  refine ⟨max 3 B₀, max (max k₀ k₁) (2 * m + 3), ?_⟩
  set B := max 3 B₀ with hB
  set k := max (max k₀ k₁) (2 * m + 3) with hk
  have hB3 : 3 ≤ B := le_max_left _ _
  have hBB : B₀ ≤ B := le_max_right _ _
  have hk0 : k₀ ≤ k := by omega
  have hk1 : k₁ ≤ k := by omega
  have hk2 : 2 * m + 2 < k := by omega
  suffices key : ∀ n : ℕ, ∀ (G : Type u) [Group G] [Finite G] (g : Fin m → G),
      Subgroup.closure (Set.range g) = ⊤ → ∀ (H : Subgroup G) [H.Normal], Acceptable H →
      Nat.card H = n → ∀ h ∈ H,
      ∃ v : FDatum G B k m, v.InH H ∧ v.GenMod g ⊥ ∧ v.val g = h by
    intro G _ _ g hg H _ hA h hh
    exact key _ G g hg H hA rfl h hh
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ g hg H _ hA hn
  have hH := hA.1
  have step : ∀ (K : Subgroup G) [K.Normal], K ≤ H → K ≠ ⊥ →
      (∀ h ∈ H, ∀ v : FDatum G B k m, v.InH H → v.GenMod g K → (v.val g)⁻¹ * h ∈ K →
        ∃ w : FDatum G B k m, w.InH H ∧ w.GenMod g ⊥ ∧ w.val g = h) →
      ∀ h ∈ H, ∃ v : FDatum G B k m, v.InH H ∧ v.GenMod g ⊥ ∧ v.val g = h := by
    intro K _ hKH hK hfin h hh
    let f : G →* G ⧸ K := QuotientGroup.mk' K
    have hf : Function.Surjective f := QuotientGroup.mk'_surjective K
    haveI : (H.map f).Normal := Subgroup.Normal.map inferInstance f hf
    have hgq : Subgroup.closure (Set.range (f ∘ g)) = ⊤ := by
      rw [Set.range_comp, ← MonoidHom.map_closure, hg, Subgroup.map_top_of_surjective f hf]
    have hlt : Nat.card (H.map f) < n := by
      rw [← hn]
      obtain ⟨k, hk1⟩ := (Subgroup.ne_bot_iff_exists_ne_one (H := K)).mp hK
      classical
      letI : Fintype H := Fintype.ofFinite H
      letI : Fintype (H.map f) := Fintype.ofFinite _
      have hsurj : Function.Surjective (f.subgroupMap H) := f.subgroupMap_surjective H
      have hninj : ¬ Function.Injective (f.subgroupMap H) := by
        intro hinj
        apply hk1
        have h1 : f.subgroupMap H ⟨(k : G), hKH k.2⟩ = f.subgroupMap H 1 := by
          apply Subtype.ext
          show f (k : G) = f 1
          rw [map_one]; exact (QuotientGroup.eq_one_iff _).mpr k.2
        have := hinj h1
        exact Subtype.ext (by simpa using congrArg Subtype.val this)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_surjective_not_injective _ hsurj hninj
    obtain ⟨t, htH, htg, htv⟩ := ih _ hlt (G ⧸ K) (f ∘ g) hgq (H.map f)
      (Acceptable.map K hKH hA) rfl (f h) (Subgroup.mem_map_of_mem f hh)
    obtain ⟨s, hsH, hsg, hsv⟩ := FDatum.lift_of_quotient g K H hKH h t htH htg htv
    exact hfin h hh s hsH hsg hsv
  by_cases hbot : H = ⊥
  · intro h hh
    have h1' : h = 1 := by rw [hbot] at hh; simpa using hh
    subst h1'
    exact fkt_base (by omega) g hg H
  obtain ⟨N, hNH, hQ⟩ := exists_isQMN H hH hbot
  obtain ⟨Z, hZ⟩ := hQ.exists_isZOf
  haveI : N.Normal := hQ.1
  haveI : Z.Normal := hZ.1
  by_cases hZG : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥
  · by_cases hNN : ⁅N, N⁆ = ⊥
    · exact step N hNH hQ.2.2.1 (fun h hh v hvH hvg hvh =>
        hk₁ G B k (by omega) hk1 g hg H N Z hH hNH hQ hZ hZG hNN h v hvH hvg hvh)
    · by_cases hNN' : ⁅N, N⁆ = N
      · exact step N hNH hQ.2.2.1 (fun h hh v hvH hvg hvh =>
          hP G B k hBB hk0 g hg H N Z hH hNH hQ hZ hZG hNN'
            (hA.three_components N Z hNH hQ hZ hZG hNN') h v hvH hvg hvh)
      · have hle := (IsZOf.perfect_or_le hQ hZ).resolve_left hNN'
        haveI : ⁅N, N⁆.Normal := Subgroup.commutator_normal N N
        exact step ⁅N, N⁆ ((Subgroup.commutator_le_left N N).trans hNH) hNN
          (fun h hh v hvH hvg hvh =>
            fcase_soluble hB3 hk2 g hg H N Z hH hNH hQ hZ hZG hNN hle h v hvH hvg hvh)
  · haveI : ⁅Z, (⊤ : Subgroup G)⁆.Normal := Subgroup.commutator_normal Z ⊤
    refine step ⁅Z, (⊤ : Subgroup G)⁆ ?_ hZG (fun h hh v hvH hvg hvh =>
      fcase_easy (by omega) (by omega) g hg H N Z hH hNH hQ hZ hZG h v hvH hvg hvh)
    exact (Subgroup.commutator_le_left Z ⊤).trans (hZ.2.1.le.trans hNH)

end NikolovSegal.RelComm
