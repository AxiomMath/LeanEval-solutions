module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Cases

/-! # KT*: the Key Theorem in NS 2007 variant-(B) shape — node `kt-assembly` -/

public section

namespace NikolovSegal.KeyThm

universe u

/-- **KT\***: for `G = ⟨g₁,…,g_d⟩` finite and `H ⊴ G` with `[H,G] = H`, every `h ∈ H` is the value
of a KT datum with `H`-variables in `H` whose main tuples generate `G`. -/
@[expose] def KTStar (d D L : ℕ) : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (g : Fin d → G), Subgroup.closure (Set.range g) = ⊤ →
    ∀ (H : Subgroup G) [H.Normal], ⁅H, (⊤ : Subgroup G)⁆ = H → ∀ h ∈ H,
      ∃ t : KTDatum G D L, t.InH H ∧ t.GenMod ⊥ ∧ t.val = h

theorem prodFin_one' {G : Type u} [Group G] {n : ℕ} : prodFin (fun _ : Fin n => (1 : G)) = 1 := by
  simp [prodFin, List.ofFn_const]

theorem mainProd_one {G : Type u} [Group G] {L : ℕ} (z : Fin L → G) :
    mainProd (fun _ => (1 : G)) z = 1 := by
  simp [mainProd, pcomm, prodFin_one']

theorem dirElt_one {G : Type u} [Group G] {L : ℕ} (z : Fin L → G) (j : Fin L) :
    dirElt (fun _ => (1 : G)) z j = z j := by
  simp [dirElt, tau, pconj, pcomm]

/-- Induction on `|H|` through quotients (`KTDatum.lift_of_quotient`) and the four cases. -/
theorem ktStar (hTC : TwistedCoverQS.{u}) (d : ℕ) : ∃ D L : ℕ, KTStar.{u} d D L := by
  obtain ⟨c1, hc1⟩ := case_easy.{u} d
  obtain ⟨c2, hc2⟩ := case_abelian.{u} d
  obtain ⟨c3, hc3⟩ := case_soluble.{u} d
  obtain ⟨D₀, hD₀⟩ := case_perfect.{u} hTC d
  set L : ℕ := max (max d c1) (max c2 c3) with hL
  have hdL : d ≤ L := by omega
  have h1 : c1 ≤ L := by omega
  have h2 : c2 ≤ L := by omega
  have h3 : c3 ≤ L := by omega
  refine ⟨D₀, L, ?_⟩
  suffices key : ∀ n : ℕ, ∀ (G : Type u) [Group G] [Finite G] (g : Fin d → G),
      Subgroup.closure (Set.range g) = ⊤ → ∀ (H : Subgroup G) [H.Normal],
      ⁅H, (⊤ : Subgroup G)⁆ = H → Nat.card H = n → ∀ h ∈ H,
      ∃ t : KTDatum G D₀ L, t.InH H ∧ t.GenMod ⊥ ∧ t.val = h by
    intro G _ _ g hg H _ hH h hh
    exact key _ G g hg H hH rfl h hh
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ g hg H _ hH hn
  -- reduction modulo a nontrivial normal `K ≤ H`
  have step : ∀ (K : Subgroup G) [K.Normal], K ≤ H → K ≠ ⊥ →
      (∀ h ∈ H, ∀ t : KTDatum G D₀ L, t.InH H → t.GenMod K → t.val⁻¹ * h ∈ K →
        ∃ s : KTDatum G D₀ L, s.InH H ∧ s.GenMod ⊥ ∧ s.val = h) →
      ∀ h ∈ H, ∃ t : KTDatum G D₀ L, t.InH H ∧ t.GenMod ⊥ ∧ t.val = h := by
    intro K _ hKH hK hfin h hh
    let f : G →* G ⧸ K := QuotientGroup.mk' K
    have hf : Function.Surjective f := QuotientGroup.mk'_surjective K
    haveI : (H.map f).Normal := Subgroup.Normal.map inferInstance f hf
    have hcomm : ⁅H.map f, (⊤ : Subgroup (G ⧸ K))⁆ = H.map f := by
      rw [← Subgroup.map_top_of_surjective f hf, ← Subgroup.map_commutator, hH]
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
    obtain ⟨t, htH, htg, htv⟩ := ih _ hlt (G ⧸ K) (f ∘ g) hgq (H.map f) hcomm rfl
      (f h) (Subgroup.mem_map_of_mem f hh)
    obtain ⟨s, hsH, hsg, hsv⟩ := KTDatum.lift_of_quotient K H hKH h t htH htg htv
    exact hfin h hh s hsH hsg hsv
  by_cases hbot : H = ⊥
  · -- base case
    intro h hh
    have h1' : h = 1 := by rw [hbot] at hh; simpa using hh
    subst h1'
    let z : Fin L → G := fun j => if hd : 0 < d then g ⟨j % d, Nat.mod_lt _ hd⟩ else 1
    refine ⟨⟨1, 1, 1, fun _ => z⟩, ?_, ?_, ?_⟩
    · refine ⟨fun _ => ?_, fun _ => ?_, fun _ _ => ?_⟩ <;> simp [hbot]
    · intro i
      have hr : Set.range (dirElt (fun _ : Fin L => (1 : G)) z) = Set.range z := by
        rw [show dirElt (fun _ : Fin L => (1 : G)) z = z from funext (dirElt_one z)]
      show Subgroup.closure (Set.range (dirElt (fun _ : Fin L => (1 : G)) z)) ⊔ ⊥ = ⊤
      rw [sup_bot_eq, hr]
      rcases Nat.eq_zero_or_pos d with hd0 | hd
      · subst hd0
        have : Set.range g = ∅ := Set.range_eq_empty g
        rw [this, Subgroup.closure_empty] at hg
        rw [eq_top_iff, ← hg]; exact bot_le
      · rw [eq_top_iff, ← hg, Subgroup.closure_le]
        rintro _ ⟨k, rfl⟩
        refine Subgroup.subset_closure ⟨⟨k, by omega⟩, ?_⟩
        simp [z, hd, Nat.mod_eq_of_lt k.2]
    · have hm : mainProd (1 : Fin L → G) z = 1 := mainProd_one z
      simp [KTDatum.val, prodFin_one', hm, pcomm]
  have hN := exists_isQMN H hH hbot
  obtain ⟨N, hNH, hQ⟩ := hN
  obtain ⟨Z, hZ⟩ := hQ.exists_isZOf
  haveI : N.Normal := hQ.1
  haveI : Z.Normal := hZ.1
  by_cases hZG : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥
  · by_cases hNN : ⁅N, N⁆ = ⊥
    · exact step N hNH hQ.2.2.1 (fun h hh t htH htg htv =>
        hc2 D₀ L h2 G g hg H N Z hH hNH hQ hZ hZG hNN N rfl h hh t htH htg htv)
    · by_cases hNN' : ⁅N, N⁆ = N
      · exact step N hNH hQ.2.2.1 (fun h hh t htH htg htv =>
          hD₀ D₀ L le_rfl hdL G g hg H N Z hH hNH hQ hZ hZG hNN' N rfl h hh t htH htg htv)
      · have hle := (IsZOf.perfect_or_le hQ hZ).resolve_left hNN'
        haveI : ⁅N, N⁆.Normal := Subgroup.commutator_normal N N
        exact step ⁅N, N⁆ (((Subgroup.commutator_le_left N N).trans hNH) ) hNN
          (fun h hh t htH htg htv =>
            hc3 D₀ L h3 G g hg H N Z hH hNH hQ hZ hZG hNN hle _ rfl h hh t htH htg htv)
  · haveI : ⁅Z, (⊤ : Subgroup G)⁆.Normal := Subgroup.commutator_normal Z ⊤
    refine step ⁅Z, (⊤ : Subgroup G)⁆ ?_ hZG (fun h hh t htH htg htv =>
      hc1 D₀ L h1 G g hg H N Z hH hNH hQ hZ hZG _ rfl h hh t htH htg htv)
    exact (Subgroup.commutator_le_left Z ⊤).trans (hZ.2.1.le.trans hNH)
end NikolovSegal.KeyThm
