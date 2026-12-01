module

public import LeanEval.FiveTransitive.LieBAbs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.ZMod

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.BV

open QuadraticMap Matrix

variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]
variable (QW : QuadraticForm K W) (hK : (2 : K) ≠ 0)

/-- `u`-component of an element of `E`. -/
@[expose] noncomputable def uOf (g : Eg QW hK) : Fin 2 → W := Classical.choose g.2

theorem uOf_spec (g : Eg QW hK) : ∃ s, (g : V2 K W ≃ₗ[K] V2 K W) = gEquiv QW hK (uOf QW hK g) s :=
  Classical.choose_spec g.2

theorem uOf_eq (g : Eg QW hK) {u : Fin 2 → W} {s : K} (h : (g : V2 K W ≃ₗ[K] V2 K W) = gEquiv QW hK u s) :
    uOf QW hK g = u := by
  obtain ⟨s', hs'⟩ := uOf_spec QW hK g
  exact (gEquiv_injective QW hK (hs'.symm.trans h)).1

/-- The projection `E → (Fin 2 → W)`, `g_{u,s} ↦ u`. -/
@[expose] noncomputable def thetaHom : Eg QW hK →* Multiplicative (Fin 2 → W) where
  toFun g := Multiplicative.ofAdd (uOf QW hK g)
  map_one' := by
    show Multiplicative.ofAdd (uOf QW hK 1) = 1
    rw [uOf_eq QW hK 1 (u := 0) (s := 0) (by simp [gEquiv_zero])]
    rfl
  map_mul' a b := by
    obtain ⟨s, hs⟩ := uOf_spec QW hK a
    obtain ⟨t, ht⟩ := uOf_spec QW hK b
    show Multiplicative.ofAdd (uOf QW hK (a * b)) = Multiplicative.ofAdd (uOf QW hK a) * Multiplicative.ofAdd (uOf QW hK b)
    rw [uOf_eq QW hK (a * b) (u := uOf QW hK a + uOf QW hK b)
      (s := s + t + (2 : K)⁻¹ * kap QW (uOf QW hK a) (uOf QW hK b))
      (by show (a : V2 K W ≃ₗ[K] V2 K W) * (b : V2 K W ≃ₗ[K] V2 K W) = _; rw [hs, ht, gEquiv_mul])]
    rfl

theorem thetaHom_gEquiv (u : Fin 2 → W) (s : K) :
    thetaHom QW hK ⟨gEquiv QW hK u s, ⟨u, s, rfl⟩⟩ = Multiplicative.ofAdd u := by
  show Multiplicative.ofAdd (uOf QW hK ⟨gEquiv QW hK u s, ⟨u, s, rfl⟩⟩) = _
  rw [uOf_eq QW hK _ (u := u) (s := s) rfl]

theorem exists_functional_K {p : ℕ} [Fact p.Prime] [CharP K p] [Finite K] (Z0 : AddSubgroup K)
    (h : Z0 ≠ ⊤) : ∃ f : K →+ ZMod p, (∃ c, f c ≠ 0) ∧ ∀ c ∈ Z0, f c = 0 := by
  haveI hM : Module (ZMod p) K := AddCommGroup.zmodModule (n := p) (G := K) (fun x => by
    rw [← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul])
  have hlt : AddSubgroup.toZModSubmodule p Z0 < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply h
    have := (AddSubgroup.toZModSubmodule p).injective (htop.trans (AddSubgroup.toZModSubmodule p).map_top.symm)
    exact this
  obtain ⟨f, hf0, hfk⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  refine ⟨f.toAddMonoidHom, ?_, fun c hc => ?_⟩
  · by_contra hall
    push Not at hall
    apply hf0
    ext c
    exact hall c
  · exact hfk hc

theorem exists_partner_kap (hnd : ∀ w : W, w ≠ 0 → ∃ w', polar QW w w' ≠ 0) (x : Fin 2 → W)
    (hx : x ≠ 0) : ∃ y : Fin 2 → W, kap QW x y ≠ 0 := by
  by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := by
      intro h0; apply hx; funext i; fin_cases i <;> simp [h0, h1]
    obtain ⟨w', hw'⟩ := hnd (x 0) h0
    refine ⟨![0, w'], ?_⟩
    simp [kap, h1, QuadraticMap.polar_comm QW w' (x 0)]
    intro h; exact hw' (by simpa [QuadraticMap.polar_comm QW (x 0) w'] using h)
  · obtain ⟨w', hw'⟩ := hnd (x 1) h1
    refine ⟨![w', 0], ?_⟩
    simpa [kap] using hw'

theorem hiso_abs {p : ℕ} [Fact p.Prime] [CharP K p] [Finite K] [Finite W]
    (hnd : ∀ w : W, w ≠ 0 → ∃ w', polar QW w w' ≠ 0)
    {Z0 A : Subgroup (V2 K W ≃ₗ[K] V2 K W)} (hZ0 : Z0 ≤ Zg QW hK) (hne : Z0 ≠ Zg QW hK)
    (hA : A ≤ Eg QW hK) (hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ Z0) :
    Nat.card A ≤ Nat.card W * Nat.card ↥(A ⊓ Zg QW hK) := by
  classical
  haveI : Finite (V2 K W ≃ₗ[K] V2 K W) :=
    Finite.of_injective (fun f : V2 K W ≃ₗ[K] V2 K W => (f : V2 K W → V2 K W)) DFunLike.coe_injective
  -- the additive subgroup of `K` corresponding to `Z0`
  let Z0' : AddSubgroup K :=
    { carrier := {c | gEquiv QW hK 0 c ∈ Z0}
      zero_mem' := by
        show gEquiv QW hK 0 0 ∈ Z0
        rw [gEquiv_zero]; exact Z0.one_mem
      add_mem' := fun {a b} ha hb => by
        show gEquiv QW hK 0 (a + b) ∈ Z0
        have := Z0.mul_mem (show gEquiv QW hK 0 a ∈ Z0 from ha) (show gEquiv QW hK 0 b ∈ Z0 from hb)
        rwa [gEquiv_mul, add_zero, kap_zero_left, mul_zero, add_zero] at this
      neg_mem' := fun {a} ha => by
        show gEquiv QW hK 0 (-a) ∈ Z0
        have := Z0.inv_mem (show gEquiv QW hK 0 a ∈ Z0 from ha)
        rwa [gEquiv_inv, neg_zero] at this }
  have hZ0'top : Z0' ≠ ⊤ := by
    intro htop
    apply hne
    apply le_antisymm hZ0
    rintro _ ⟨c, rfl⟩
    have : c ∈ Z0' := by rw [htop]; trivial
    exact this
  obtain ⟨f, ⟨c0, hc0⟩, hfZ0⟩ := exists_functional_K (p := p) Z0' hZ0'top
  haveI hMW : Module (ZMod p) W := AddCommGroup.zmodModule (n := p) (G := W) (fun x => by
    rw [← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul])
  let β : (Fin 2 → W) →+ (Fin 2 → W) →+ ZMod p :=
    { toFun := fun x => AddMonoidHom.mk' (fun y => f (kap QW x y)) (fun a b => by
        simp only [kap_add_right, map_add])
      map_zero' := by
        refine AddMonoidHom.ext fun y => ?_
        simp [kap]
      map_add' := fun a b => by
        refine AddMonoidHom.ext fun y => ?_
        simp only [AddMonoidHom.add_apply, AddMonoidHom.mk'_apply, kap_add_left, map_add] }
  have hβ : ∀ x y, β x y = f (kap QW x y) := fun x y => rfl
  have hnd' : ∀ x : Fin 2 → W, (∀ y, β x y = 0) → x = 0 := by
    intro x hxy
    by_contra hx
    obtain ⟨y, hy⟩ := exists_partner_kap QW hnd x hx
    have := hxy ((c0 / kap QW x y) • y)
    rw [hβ, kap_smul_right, div_mul_cancel₀ _ hy] at this
    exact hc0 this
  have hrefl : ∀ x y : Fin 2 → W, β x y = 0 → β y x = 0 := by
    intro x y h
    rw [hβ] at h ⊢
    rw [kap_antisymm QW x y, map_neg, h]; exact neg_zero
  let φ : A →* Multiplicative (Fin 2 → W) := (thetaHom QW hK).comp (Subgroup.inclusion hA)
  have hφ : ∀ (g : A) (u : Fin 2 → W) (t : K), (g : V2 K W ≃ₗ[K] V2 K W) = gEquiv QW hK u t →
      φ g = Multiplicative.ofAdd u := by
    intro g u t hg
    show Multiplicative.ofAdd (uOf QW hK (Subgroup.inclusion hA g)) = _
    rw [uOf_eq QW hK _ (u := u) (s := t) hg]
  let R : Subgroup (Multiplicative (Fin 2 → W)) := φ.range
  let Kr : Subgroup A := φ.ker
  let S : AddSubgroup (Fin 2 → W) :=
    { carrier := {u | Multiplicative.ofAdd u ∈ R}
      zero_mem' := R.one_mem
      add_mem' := fun {a b} ha hb => R.mul_mem ha hb
      neg_mem' := fun {a} ha => R.inv_mem ha }
  have hS : ∀ s ∈ S, ∀ s' ∈ S, β s s' = 0 := by
    intro s hs s' hs'
    obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp hs
    obtain ⟨h, hh⟩ := MonoidHom.mem_range.mp hs'
    obtain ⟨u, t, hug⟩ := g.2 |> fun h => hA h
    obtain ⟨u', t', hug'⟩ := h.2 |> fun h => hA h
    have e1 := hφ g u t hug
    have e2 := hφ h u' t' hug'
    rw [e1] at hg; rw [e2] at hh
    have hs1 : s = u := (Multiplicative.ofAdd.injective hg).symm
    have hs2 : s' = u' := (Multiplicative.ofAdd.injective hh).symm
    subst hs1 hs2
    have hc := hcomm g.1 g.2 h.1 h.2
    rw [hug, hug', gEquiv_comm] at hc
    rw [hβ]
    exact hfZ0 _ hc
  have hbound : Nat.card S * Nat.card S ≤ Nat.card (Fin 2 → W) := iso_card_bound β hnd' hrefl S hS
  have hVW : Nat.card (Fin 2 → W) = Nat.card W * Nat.card W := by
    rw [Nat.card_fun]; simp [pow_two]
  have hSW : Nat.card S ≤ Nat.card W := by
    rw [hVW] at hbound
    exact Nat.mul_self_le_mul_self_iff.mp hbound
  have hrange : Nat.card S = Nat.card R :=
    Nat.card_congr (Equiv.subtypeEquiv Multiplicative.ofAdd (fun _ => Iff.rfl))
  have hker : Nat.card Kr ≤ Nat.card ↥(A ⊓ Zg QW hK) := by
    refine Nat.card_le_card_of_injective
      (fun g : Kr => (⟨g.1.1, g.1.2, ?_⟩ : ↥(A ⊓ Zg QW hK))) ?_
    · obtain ⟨u, t, hug⟩ := hA g.1.2
      have h1 : φ g.1 = 1 := g.2
      rw [hφ g.1 u t hug] at h1
      have hu : u = 0 := Multiplicative.ofAdd.injective h1
      subst hu
      exact ⟨t, hug⟩
    · intro g g' h
      have := congrArg (fun x : ↥(A ⊓ Zg QW hK) => (x : V2 K W ≃ₗ[K] V2 K W)) h
      exact Subtype.ext (Subtype.ext this)
  have hcard : Nat.card A = Nat.card R * Nat.card Kr := by
    have h := Subgroup.card_mul_index (G := A) φ.ker
    have h2 := Subgroup.index_ker (G := A) (G' := Multiplicative (Fin 2 → W)) φ
    rw [h2] at h
    exact (h.symm.trans (mul_comm _ _))
  rw [hcard]
  calc Nat.card R * Nat.card Kr ≤ Nat.card W * Nat.card ↥(A ⊓ Zg QW hK) :=
        Nat.mul_le_mul (hrange ▸ hSW) hker

section Irr

open CFSG.Applications.LeanEval.FiveTransitive.SL2

variable {QW}

theorem uLevi_tU_one (c : K) (u : Fin 2 → W) :
    uLevi (tU c) (1 : W ≃ₗ[K] W) u = ![u 0 + c • u 1, u 1] := by
  funext b; fin_cases b <;> simp [uLevi, tU]

theorem uLevi_tL_one (c : K) (u : Fin 2 → W) :
    uLevi (tL c) (1 : W ≃ₗ[K] W) u = ![u 0, c • u 0 + u 1] := by
  funext b; fin_cases b <;> simp [uLevi, tL]

theorem uLevi_dA_one (μ : Kˣ) (u : Fin 2 → W) :
    uLevi (dA μ) (1 : W ≃ₗ[K] W) u = ![(μ : K) • u 0, ((μ⁻¹ : Kˣ) : K) • u 1] := by
  funext b; fin_cases b <;> simp [uLevi, dA]

theorem uLevi_wS_one (u : Fin 2 → W) :
    uLevi (wS : Matrix.SpecialLinearGroup (Fin 2) K) (1 : W ≃ₗ[K] W) u = ![u 1, -u 0] := by
  funext b; fin_cases b <;> simp [uLevi, wS]

theorem uLevi_one_ℓ (ℓ : W ≃ₗ[K] W) (u : Fin 2 → W) :
    uLevi (1 : Matrix.SpecialLinearGroup (Fin 2) K) ℓ u = ![ℓ (u 0), ℓ (u 1)] := by
  funext b; fin_cases b <;> simp [uLevi, Matrix.one_apply]

theorem irr_core {m : ℕ} (LD : LeviData QW m) (N : AddSubgroup (Fin 2 → W))
    (hmix : ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) K) (u : Fin 2 → W), u ∈ N →
      uLevi γ (1 : W ≃ₗ[K] W) u ∈ N)
    (hψ : ∀ (j : Fin m) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (u : Fin 2 → W), u ∈ N →
      uLevi 1 (LD.ψ j γ) u ∈ N) : N = ⊥ ∨ N = ⊤ := by
  by_cases hN : N = ⊥
  · exact Or.inl hN
  right
  obtain ⟨u, huN, hu0⟩ : ∃ u ∈ N, u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hN
    rw [eq_bot_iff]
    intro u hu
    exact hcon u hu
  -- Step 1: a vector `![0, w]` with `w ≠ 0`
  obtain ⟨w, hwN, hw0⟩ : ∃ w : W, ![0, w] ∈ N ∧ w ≠ 0 := by
    by_cases h1 : u 1 = 0
    · have h0 : u 0 ≠ 0 := by
        intro h0; apply hu0; funext i; fin_cases i <;> simp [h0, h1]
      have := N.sub_mem (hmix (tL 1) u huN) huN
      rw [uLevi_tL_one] at this
      refine ⟨u 0, ?_, h0⟩
      convert this using 1
      funext i; fin_cases i <;> simp [h1]
    · have h2 := N.sub_mem (hmix (tU 1) u huN) huN
      rw [uLevi_tU_one] at h2
      have h3 : (![u 1, 0] : Fin 2 → W) ∈ N := by
        convert h2 using 1
        funext i; fin_cases i <;> simp
      have h4 := hmix wS _ h3
      rw [uLevi_wS_one] at h4
      refine ⟨-u 1, ?_, neg_ne_zero.mpr h1⟩
      convert h4 using 1
      funext i; fin_cases i <;> simp
  -- Step 2: the submodule `S`
  let S : Submodule K W :=
    { carrier := {w | ![0, w] ∈ N}
      zero_mem' := by
        show ![0, (0 : W)] ∈ N
        have : (![0, (0 : W)] : Fin 2 → W) = 0 := by funext i; fin_cases i <;> simp
        rw [this]; exact N.zero_mem
      add_mem' := fun {a b} ha hb => by
        have := N.add_mem ha hb
        show ![0, a + b] ∈ N
        convert this using 1
        funext i; fin_cases i <;> simp
      smul_mem' := fun c w hw => by
        by_cases hc : c = 0
        · subst hc
          show ![0, (0 : K) • w] ∈ N
          have : (![0, (0 : K) • w] : Fin 2 → W) = 0 := by funext i; fin_cases i <;> simp
          rw [this]; exact N.zero_mem
        · have := hmix (dA (Units.mk0 c⁻¹ (inv_ne_zero hc))) _ hw
          rw [uLevi_dA_one] at this
          show ![0, c • w] ∈ N
          convert this using 1
          funext i; fin_cases i
          · simp
          · simp [hc] }
  have hS : S = ⊥ ∨ S = ⊤ := by
    apply LD.irr
    intro j γ w hw
    have := hψ j γ _ hw
    rw [uLevi_one_ℓ] at this
    show ![0, LD.ψ j γ w] ∈ N
    convert this using 1
    funext i; fin_cases i <;> simp
  have hStop : S = ⊤ := by
    rcases hS with h | h
    · exfalso
      have : w ∈ S := hwN
      rw [h] at this
      exact hw0 (by simpa using this)
    · exact h
  have hall : ∀ w : W, ![0, w] ∈ N := fun w => by
    have : w ∈ S := by rw [hStop]; trivial
    exact this
  rw [eq_top_iff]
  intro v _
  have h1 := hall (v 1)
  have h2 := hmix wS _ (hall (v 0))
  rw [uLevi_wS_one] at h2
  have h3 : (![v 0, 0] : Fin 2 → W) ∈ N := by
    convert h2 using 1
    funext i; fin_cases i <;> simp
  have := N.add_mem h3 h1
  convert this using 1
  funext i; fin_cases i <;> simp

theorem hirr_abs {m : ℕ} (hK : (2 : K) ≠ 0) (LD : LeviData QW m)
    {A : Subgroup (V2 K W ≃ₗ[K] V2 K W)} (hZA : Zg QW hK ≤ A) (hAE : A ≤ Eg QW hK)
    (hA : ∀ k ∈ Kgrp hK LD, ∀ a ∈ A, k * a * k⁻¹ ∈ A) : A = Zg QW hK ∨ A = Eg QW hK := by
  let N : AddSubgroup (Fin 2 → W) :=
    { carrier := {u | ∃ s, gEquiv QW hK u s ∈ A}
      zero_mem' := ⟨0, by rw [gEquiv_zero]; exact A.one_mem⟩
      add_mem' := by
        rintro a b ⟨s, hs⟩ ⟨t, ht⟩
        exact ⟨_, by rw [← gEquiv_mul]; exact A.mul_mem hs ht⟩
      neg_mem' := by
        rintro a ⟨s, hs⟩
        exact ⟨-s, by rw [← gEquiv_inv]; exact A.inv_mem hs⟩ }
  have hall : ∀ u ∈ N, ∀ s, gEquiv QW hK u s ∈ A := by
    rintro u ⟨s0, hs0⟩ s
    have hz : gEquiv QW hK 0 (s - s0) ∈ A := hZA ⟨s - s0, rfl⟩
    have := A.mul_mem hs0 hz
    rwa [gEquiv_mul, add_zero, kap_zero_right, mul_zero, add_zero, add_sub_cancel] at this
  have hmix : ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) K) (u : Fin 2 → W), u ∈ N →
      uLevi γ (1 : W ≃ₗ[K] W) u ∈ N := by
    intro γ u hu
    obtain ⟨s, hs⟩ := hu
    have := hA (phiT γ) (phiT_mem_Kgrp hK LD γ) _ hs
    refine ⟨s, ?_⟩
    have e := Lequiv_conj QW hK γ (1 : W ≃ₗ[K] W) (fun w => rfl) u s
    exact e ▸ this
  have hψ : ∀ (j : Fin m) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (u : Fin 2 → W), u ∈ N →
      uLevi 1 (LD.ψ j γ) u ∈ N := by
    intro j γ u hu
    obtain ⟨s, hs⟩ := hu
    have := hA (liftψ LD j γ) (liftψ_mem_Kgrp hK LD j γ) _ hs
    refine ⟨s, ?_⟩
    have e := Lequiv_conj QW hK 1 (LD.ψ j γ) (LD.ψ_iso j γ) u s
    exact e ▸ this
  rcases irr_core LD N hmix hψ with h | h
  · left
    apply le_antisymm
    · intro g hg
      obtain ⟨u, s, rfl⟩ := hAE hg
      have hu : u ∈ N := ⟨s, hg⟩
      rw [h] at hu
      have hu0 : u = 0 := by simpa using hu
      subst hu0
      exact ⟨s, rfl⟩
    · exact hZA
  · right
    apply le_antisymm hAE
    intro g hg
    obtain ⟨u, s, rfl⟩ := hg
    have hu : u ∈ N := by rw [h]; trivial
    exact hall u hu s
end Irr

section Ovr

open CFSG.Applications.LeanEval.FiveTransitive.SL2

theorem index_comap_le_aux {G' G : Type} [Group G'] [Group G] [Finite G] (f : G' →* G) (H : Subgroup G) :
    (H.comap f).index ≤ H.index := by
  let g : G' ⧸ H.comap f → G ⧸ H :=
    Quotient.map' f (fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      simpa using hab)
  have hinj : Function.Injective g := by
    intro x y
    induction x using QuotientGroup.induction_on
    induction y using QuotientGroup.induction_on
    intro h
    have h' : (QuotientGroup.mk (f _) : G ⧸ H) = QuotientGroup.mk (f _) := h
    rw [QuotientGroup.eq] at h'
    rw [QuotientGroup.eq]
    simpa using h'
  exact Nat.card_le_card_of_injective g hinj

theorem hovr_abs {m : ℕ} [Fintype K] [Finite W] (hK : (2 : K) ≠ 0) (LD : LeviData QW m)
    {K' : Subgroup (V2 K W ≃ₗ[K] V2 K W)} (hEK : Eg QW hK ≤ K') (hKg : K' ≤ Kgrp hK LD)
    (hne : K' ≠ Kgrp hK LD) : Fintype.card K + 1 ≤ 2 * K'.relIndex (Kgrp hK LD) := by
  haveI : Finite (V2 K W ≃ₗ[K] V2 K W) :=
    Finite.of_injective (fun f : V2 K W ≃ₗ[K] V2 K W => (f : V2 K W → V2 K W)) DFunLike.coe_injective
  by_contra hlt
  push Not at hlt
  apply hne
  apply le_antisymm hKg
  -- every `SL₂`-image lies in `K'`
  have key : ∀ (Θ : Matrix.SpecialLinearGroup (Fin 2) K →* (V2 K W ≃ₗ[K] V2 K W)),
      (∀ γ, Θ γ ∈ Kgrp hK LD) → ∀ γ, Θ γ ∈ K' := by
    intro Θ hΘ
    let Θ' : Matrix.SpecialLinearGroup (Fin 2) K →* Kgrp hK LD := Θ.codRestrict _ hΘ
    let H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K) := (K'.subgroupOf (Kgrp hK LD)).comap Θ'
    have hle : H.index ≤ K'.relIndex (Kgrp hK LD) := index_comap_le_aux Θ' _
    have hH : H = ⊤ := by
      by_contra hH
      have := sl2_index_ge hK H hH
      omega
    intro γ
    have : γ ∈ H := by rw [hH]; trivial
    exact this
  rw [Kgrp, Subgroup.closure_le]
  rintro _ ((h | ⟨γ, rfl⟩) | h)
  · exact hEK h
  · exact key phiT (phiT_mem_Kgrp hK LD) γ
  · obtain ⟨j, γ, rfl⟩ := Set.mem_iUnion.mp h
    exact key (liftψ LD j) (liftψ_mem_Kgrp hK LD j) γ

end Ovr

end CFSG.Applications.LeanEval.FiveTransitive.BV
