module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.Datum
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.qss.Components

/-! # Acceptable normal subgroups (NS12 §3.1)

`H ⊴ G` is *acceptable* if `[H,G] = H` and no chief factor of `G` below `H` is bad (simple or a
product of two simple groups).  The fixed-generator Key Theorem is proved for acceptable `H`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

variable {G : Type u} [Group G]

open KeyThm

/-- `H` is acceptable (NS12 §3.1): `[H,G] = H`, and no chief factor `B/A` of `G` with
`A < B ≤ H` is *bad*: every non-abelian such chief factor has at least three components
(minimal subgroups `A < M ≤ B` normalised by `B`, `QSS.Comp.IsMinS B A M`), i.e. it is not simple
or a product of two simple groups. -/
def Acceptable (H : Subgroup G) : Prop :=
  ⁅H, (⊤ : Subgroup G)⁆ = H ∧ ∀ A B : Subgroup G, A.Normal → B.Normal → B ≤ H → A < B →
    (∀ M : Subgroup G, M.Normal → A ≤ M → M ≤ B → M = A ∨ M = B) → ¬ ⁅B, B⁆ ≤ A →
    3 ≤ Nat.card {M : Subgroup G // QSS.Comp.IsMinS B A M}

/-- The form used by the Key Theorem: a perfect QMN `N ≤ H` with `Z = Z_N` gives a non-bad chief
factor `N/Z`. -/
theorem Acceptable.three_components {H : Subgroup G} (hA : Acceptable H) (N Z : Subgroup G)
    (hNH : N ≤ H) (hN : IsQMN N) (hZ : IsZOf N Z) (_hZc : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥)
    (hNN : ⁅N, N⁆ = N) : 3 ≤ Nat.card {M : Subgroup G // QSS.Comp.IsMinS N Z M} := by
  refine hA.2 Z N hZ.1 hN.1 hNH hZ.2.1 (fun M hM hZM hMN => ?_) ?_
  · rcases hMN.lt_or_eq with h | h
    · exact Or.inl (le_antisymm (hZ.2.2 M hM h) hZM)
    · exact Or.inr h
  · rw [hNN]; exact not_le_of_gt hZ.2.1

section Map

variable {K : Subgroup G} [K.Normal]

/-- Components map injectively to components in the quotient (for `K ≤ Z`). -/
theorem isMinS_map {N Z M : Subgroup G} (hKZ : K ≤ Z) (hM : QSS.Comp.IsMinS N Z M) :
    QSS.Comp.IsMinS (N.map (QuotientGroup.mk' K)) (Z.map (QuotientGroup.mk' K))
      (M.map (QuotientGroup.mk' K)) := by
  have hc : ∀ P : Subgroup G, K ≤ P → (P.map (QuotientGroup.mk' K)).comap (QuotientGroup.mk' K)
      = P := fun P hP => by
    rw [QuotientGroup.comap_map_mk' ]; exact sup_eq_right.mpr hP
  obtain ⟨hZM, hMN, hNn, hmin⟩ := hM
  have hKM : K ≤ M := hKZ.trans hZM.le
  refine ⟨?_, Subgroup.map_mono hMN, ?_, ?_⟩
  · refine lt_of_le_of_ne (Subgroup.map_mono hZM.le) fun h => hZM.ne ?_
    rw [← hc Z hKZ, ← hc M hKM, h]
  · rw [Subgroup.le_normalizer_iff]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine ⟨x * y * x⁻¹, Subgroup.le_normalizer_iff.mp hNn x hx y hy, by simp⟩
  · intro J hZJ hJM hJn
    have hKJ : K ≤ J.comap (QuotientGroup.mk' K) := fun k hk => by
      simpa using hZJ (Subgroup.mem_map.mpr ⟨k, hKZ hk, by simp⟩)
    have hJc := hc _ hKM
    set J' := J.comap (QuotientGroup.mk' K) with hJ'
    have hZJ' : Z ≤ J' := Subgroup.map_le_iff_le_comap.mp hZJ
    have hJ'M : J' ≤ M := by
      rw [← hc M hKM]; exact Subgroup.comap_mono hJM
    have hn : N ≤ Subgroup.normalizer (J' : Set G) := by
      rw [Subgroup.le_normalizer_iff]
      intro x hx y hy
      have := Subgroup.le_normalizer_iff.mp hJn (QuotientGroup.mk' K x) ⟨x, hx, rfl⟩
        (QuotientGroup.mk' K y) hy
      show QuotientGroup.mk' K (x * y * x⁻¹) ∈ J
      simpa using this
    have hsurj : Function.Surjective (QuotientGroup.mk' K) := QuotientGroup.mk'_surjective K
    have hJe : J'.map (QuotientGroup.mk' K) = J := Subgroup.map_comap_eq_self_of_surjective hsurj J
    rcases hmin J' hZJ' hJ'M hn with h | h
    · left; rw [← hJe, h]
    · right; rw [← hJe, h]

end Map

/-- Acceptability passes to quotients by normal subgroups `K ≤ H`. -/
theorem Acceptable.map [Finite G] {H : Subgroup G} (K : Subgroup G) [K.Normal] (hKH : K ≤ H)
    (hH : Acceptable H) : Acceptable (H.map (QuotientGroup.mk' K)) := by
  set f := QuotientGroup.mk' K with hf
  have hsurj : Function.Surjective f := QuotientGroup.mk'_surjective K
  have hc : ∀ P : Subgroup G, K ≤ P → (P.map f).comap f = P := fun P hP => by
    rw [hf, QuotientGroup.comap_map_mk']; exact sup_eq_right.mpr hP
  have hKker : K ≤ f.ker := by simp [hf]
  refine ⟨?_, ?_⟩
  · have := Subgroup.map_commutator H ⊤ f
    rw [hH.1, Subgroup.map_top, f.range_eq_top_of_surjective hsurj] at this
    exact this.symm
  · intro Abar Bbar hAbar hBbar hBH hAB hmin hnc
    set A := Abar.comap f
    set B := Bbar.comap f
    have hKA : K ≤ A := fun k hk => by
      show f k ∈ Abar
      have : f k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
      rw [this]; exact Abar.one_mem
    have hKB : K ≤ B := hKA.trans (Subgroup.comap_mono hAB.le)
    have hAe : A.map f = Abar := Subgroup.map_comap_eq_self_of_surjective hsurj Abar
    have hBe : B.map f = Bbar := Subgroup.map_comap_eq_self_of_surjective hsurj Bbar
    have hBH' : B ≤ H := by
      intro x hx
      have : f x ∈ H.map f := hBH hx
      obtain ⟨y, hy, hxy⟩ := this
      have : y⁻¹ * x ∈ K := (QuotientGroup.eq).mp hxy
      have := H.mul_mem hy (hKH this)
      simpa using this
    have h3 := hH.2 A B (hAbar.comap f) (hBbar.comap f) hBH'
      (lt_of_le_of_ne (Subgroup.comap_mono hAB.le) fun h => hAB.ne (by
        rw [← hAe, ← hBe]; exact congrArg (Subgroup.map f) h)) ?_ ?_
    · have hinj : Function.Injective (fun M : {M : Subgroup G // QSS.Comp.IsMinS B A M} =>
          (⟨M.1.map f, hAe ▸ hBe ▸ isMinS_map hKA M.2⟩ :
            {M : Subgroup (G ⧸ K) // QSS.Comp.IsMinS Bbar Abar M})) := by
        intro M₁ M₂ h
        have h' : M₁.1.map f = M₂.1.map f := congrArg Subtype.val h
        apply Subtype.ext
        have k1 : K ≤ M₁.1 := hKA.trans M₁.2.1.le
        have k2 : K ≤ M₂.1 := hKA.trans M₂.2.1.le
        rw [← hc _ k1, ← hc _ k2, h']
      haveI : Finite {M : Subgroup (G ⧸ K) // QSS.Comp.IsMinS Bbar Abar M} := by
        haveI : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
        infer_instance
      exact h3.trans (Nat.card_le_card_of_injective _ hinj)
    · intro M hM hAM hMB
      have hMn : (M.map f).Normal := hM.map f hsurj
      have := hmin (M.map f) hMn (hAe ▸ Subgroup.map_mono hAM) (hBe ▸ Subgroup.map_mono hMB)
      have hKM : K ≤ M := hKA.trans hAM
      rcases this with h | h
      · left; rw [← hc M hKM, h]
      · right; rw [← hc M hKM, h]
    · intro hle
      apply hnc
      have := Subgroup.map_mono (f := f) hle
      rw [Subgroup.map_commutator, hAe, hBe] at this
      exact this

end NikolovSegal.RelComm
