module

public import LeanEval.FiveTransitive.PattonV
public import LeanEval.FiveTransitive.PattonOrb
public import LeanEval.FiveTransitive.PattonC
public import LeanEval.FiveTransitive.PattonRT
public import LeanEval.FiveTransitive.PattonSR
public import Mathlib.GroupTheory.Index
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Patton

open Module

variable {F : Type} [Field F] [Fintype F] {r : ℕ}

theorem finrank_Vz : finrank F (Vz r F) = r + 1 := by
  have hs : Function.Surjective (LinearMap.proj (R := F) (φ := fun _ : Fin (r + 2) => F) 0) := by
    intro c; exact ⟨Pi.single 0 c, by simp⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.proj (R := F) (φ := fun _ : Fin (r + 2) => F) 0)
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h1
  have h2 : Vz r F = LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : Fin (r + 2) => F) 0) := by
    ext φ; simp [mem_Vz]
  simp only [finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  rw [h2]; omega

/-- `tau` as an additive homomorphism into `Additive SL`. -/
def tauAddHom (r : ℕ) (F : Type) [Field F] : Vz r F →+ Additive (SL r F) where
  toFun φ := Additive.ofMul (tau φ)
  map_zero' := tau_zero
  map_add' a b := tau_add a b

/-- `V` acts on `G / H` through `tau`. -/
instance instAddActionQuot (H : Subgroup (SL r F)) : AddAction (Vz r F) (SL r F ⧸ H) :=
  AddAction.compHom _ (tauAddHom r F)

/-- The stabiliser in `V` of the point `gH`. -/
def stabV (H : Subgroup (SL r F)) (g : SL r F) : AddSubgroup (Vz r F) :=
  AddAction.stabilizer (Vz r F) (g : SL r F ⧸ H)

theorem mem_stabV {H : Subgroup (SL r F)} {g : SL r F} {φ : Vz r F} :
    φ ∈ stabV H g ↔ g⁻¹ * tau φ * g ∈ H := by
  unfold stabV
  rw [AddAction.mem_stabilizer_iff]
  have : φ +ᵥ (g : SL r F ⧸ H) = ((tau φ * g : SL r F) : SL r F ⧸ H) := rfl
  rw [this, QuotientGroup.eq, ← inv_mem_iff]
  simp [mul_assoc]

theorem stabV_mul (H : Subgroup (SL r F)) (g0 g : SL r F) (ℓ : Vz r F ≃ₗ[F] Vz r F)
    (hg : ∀ φ : Vz r F, g * tau φ * g⁻¹ = tau (ℓ φ)) :
    stabV H (g * g0) = (stabV H g0).map ℓ.toLinearMap.toAddMonoidHom := by
  have key : ∀ φ : Vz r F, (g * g0)⁻¹ * tau (ℓ φ) * (g * g0) = g0⁻¹ * tau φ * g0 := by
    intro φ
    rw [← hg φ]; group
  ext ψ
  rw [AddSubgroup.mem_map, mem_stabV]
  constructor
  · intro h
    refine ⟨ℓ.symm ψ, ?_, by simp⟩
    rw [mem_stabV, ← key]; simpa using h
  · rintro ⟨φ, hφ, rfl⟩
    show (g * g0)⁻¹ * tau (ℓ φ) * (g * g0) ∈ H
    rw [key]; exact mem_stabV.mp hφ

theorem orbit_bound [Finite (SL r F)] (H : Subgroup (SL r F)) (g0 : SL r F)
    (hex : ∀ ℓ : Vz r F ≃ₗ[F] Vz r F, LinearEquiv.det ℓ = 1 →
      ∃ g : SL r F, ∀ φ : Vz r F, g * tau φ * g⁻¹ = tau (ℓ φ)) :
    (slOrbit F (stabV H g0)).ncard * (stabV H g0).index ≤ H.index := by
  classical
  haveI : Fintype (SL r F ⧸ H) := Fintype.ofFinite _
  haveI : Nonempty (SL r F ⧸ H) := ⟨((1 : SL r F) : SL r F ⧸ H)⟩
  haveI : Finite (Vz r F) := inferInstance
  haveI : Finite (AddSubgroup (Vz r F)) :=
    Finite.of_injective (fun B : AddSubgroup (Vz r F) => (B : Set (Vz r F))) SetLike.coe_injective
  have hfin : (slOrbit F (stabV H g0)).Finite := Set.toFinite _
  have h := sum_index_le_card (K := Vz r F) (Ω := SL r F ⧸ H) hfin.toFinset (by
    intro B hB
    rw [Set.Finite.mem_toFinset] at hB
    obtain ⟨ℓ, hℓ, rfl⟩ := hB
    obtain ⟨g, hg⟩ := hex ℓ hℓ
    refine ⟨((g * g0 : SL r F) : SL r F ⧸ H), ?_⟩
    exact stabV_mul H g0 g ℓ hg)
  have hsum : ∑ B ∈ hfin.toFinset, B.index = (slOrbit F (stabV H g0)).ncard * (stabV H g0).index := by
    rw [Finset.sum_congr rfl (g := fun _ => (stabV H g0).index), Finset.sum_const, smul_eq_mul,
      Set.ncard_eq_toFinset_card _ hfin]
    intro B hB
    rw [Set.Finite.mem_toFinset] at hB
    obtain ⟨ℓ, hℓ, rfl⟩ := hB
    exact AddSubgroup.index_map_of_bijective ℓ.bijective _
  rw [hsum] at h
  simpa [Subgroup.index, Nat.card_eq_fintype_card] using h

/-- No conjugate of `H` contains a nonidentity element of `V`. -/
def SemiregularV (H : Subgroup (SL r F)) : Prop :=
  ∀ (g : SL r F) (φ : Vz r F), g⁻¹ * tau φ * g ∈ H → φ = 0

/-- **Assembly.** Either the weak Patton bound holds, or `V` is semiregular on `G/H`. -/
theorem sl_index_ge_or_semiregular (hr : 1 ≤ r) (H : Subgroup (SL r F)) (hH : H ≠ ⊤) :
    Fintype.card F ^ (r + 2) - Fintype.card F ≤ H.index * (Fintype.card F - 1) ∨
      SemiregularV H := by
  classical
  haveI : Finite (SL r F) := inferInstance
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  by_cases hb : ∃ g, stabV H g ≠ ⊥ ∧ stabV H g ≠ ⊤
  · left
    obtain ⟨g0, h0, h1⟩ := hb
    have hc := count_orbit (F := F) (V := Vz r F) (by rw [finrank_Vz]; omega) (stabV H g0) h0 h1
    rw [finrank_Vz] at hc
    have ho := orbit_bound H g0 (fun ℓ hℓ => exists_conj_eq ℓ hℓ)
    have h2 : (Fintype.card F - 1) * ((slOrbit F (stabV H g0)).ncard * (stabV H g0).index) ≤
        (Fintype.card F - 1) * H.index := Nat.mul_le_mul_left _ ho
    have h3 : Fintype.card F ^ (r + 2) - Fintype.card F =
        Fintype.card F * (Fintype.card F ^ (r + 1) - 1) := by
      rw [Nat.mul_sub, pow_succ', mul_one]
    rw [h3]
    calc _ ≤ _ := hc
      _ ≤ _ := h2
      _ = _ := Nat.mul_comm _ _
  · push Not at hb
    by_cases ht : ∃ g, stabV H g = ⊤
    · left
      obtain ⟨g, hg⟩ := ht
      have := index_ge_of_V_le hr H hH g (fun φ => mem_stabV.mp (by rw [hg]; trivial))
      have h4 : Fintype.card F ^ (r + 2) - Fintype.card F ≤ Fintype.card F ^ (r + 2) - 1 :=
        Nat.sub_le_sub_left (by omega) _
      omega
    · right
      push Not at ht
      intro g φ hφ
      have h5 : stabV H g = ⊥ := by
        by_contra hne
        exact ht g (hb g hne)
      have : φ ∈ stabV H g := mem_stabV.mpr hφ
      rw [h5] at this
      simpa using this

/-- A proper subgroup of `SL(s+3, F)` has index `> q + 1` (from the assembly one degree lower). -/
theorem index_gt_small (s : ℕ) (K : Subgroup (SL (s + 1) F)) (hK : K ≠ ⊤) :
    Fintype.card F + 1 < K.index := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, Fintype.card F = a + 2 := ⟨Fintype.card F - 2, by
    have := Fintype.one_lt_card (α := F); omega⟩
  rcases sl_index_ge_or_semiregular (by omega) K hK with h | h
  · by_contra hle
    push Not at hle
    have h3 : Fintype.card F ^ 3 ≤ Fintype.card F ^ (s + 1 + 2) :=
      pow_le_pow_right₀ (by omega) (by omega)
    have h4 : K.index * (Fintype.card F - 1) ≤ (Fintype.card F + 1) * (Fintype.card F - 1) :=
      Nat.mul_le_mul_right _ hle
    rw [ha] at h3 h4 h
    have h5 : (a + 2) ^ 3 = (a + 2) * (a + 2) * (a + 2) := by ring
    have h6 : a + 2 - 1 = a + 1 := by omega
    rw [h6] at h4 h
    have h7 : (a + 2 + 1) * (a + 1) < (a + 2) ^ 3 - (a + 2) := by
      rw [h5]; zify [show a + 2 ≤ (a + 2) * (a + 2) * (a + 2) by nlinarith]; nlinarith
    have h8 : (a + 2) ^ 3 - (a + 2) ≤ (a + 2) ^ (s + 1 + 2) - (a + 2) := Nat.sub_le_sub_right h3 _
    omega
  · have hinj : Function.Injective
        (fun φ : Vz (s + 1) F => φ +ᵥ ((1 : SL (s + 1) F) : SL (s + 1) F ⧸ K)) := by
      intro φ ψ hφψ
      have hmem : φ - ψ ∈ stabV K 1 := by
        unfold stabV
        rw [AddAction.mem_stabilizer_iff]
        have e : (φ - ψ) +ᵥ ((1 : SL (s + 1) F) : SL (s + 1) F ⧸ K) =
            (-ψ) +ᵥ (φ +ᵥ ((1 : SL (s + 1) F) : SL (s + 1) F ⧸ K)) := by
          rw [vadd_vadd, sub_eq_neg_add]
        rw [e]
        have h1 : φ +ᵥ ((1 : SL (s + 1) F) : SL (s + 1) F ⧸ K) =
            ψ +ᵥ ((1 : SL (s + 1) F) : SL (s + 1) F ⧸ K) := hφψ
        rw [h1, vadd_vadd, neg_add_cancel, zero_vadd]
      exact sub_eq_zero.mp (h 1 (φ - ψ) (mem_stabV.mp hmem))
    have h1 := Nat.card_le_card_of_injective _ hinj
    rw [Module.natCard_eq_pow_finrank (K := F), finrank_Vz, Nat.card_eq_fintype_card] at h1
    have h2 : Fintype.card F ^ 2 ≤ Fintype.card F ^ (s + 1 + 1) :=
      pow_le_pow_right₀ (by omega) (by omega)
    have h3 : K.index = Nat.card (SL (s + 1) F ⧸ K) := rfl
    rw [h3]
    nlinarith

/-- **Weak Patton bound** for `d = r + 2 ≥ 5`. -/
theorem sl_index_ge_weak (hr : 3 ≤ r) (H : Subgroup (SL r F)) (hH : H ≠ ⊤) :
    Fintype.card F ^ (r + 2) - Fintype.card F ≤ H.index * (Fintype.card F - 1) := by
  rcases sl_index_ge_or_semiregular (by omega) H hH with h | h
  · exact h
  · by_contra hlt
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 3 := ⟨r - 3, by omega⟩
    exact semiregular_false hr H h (fun K hK => index_gt_small s K hK) (Nat.lt_of_not_le hlt)

/-- If `V` is semiregular on `G/H` then `|V| = q^(r+1)` divides `[G:H]`. -/
theorem card_dvd_index_of_semiregular [Finite (SL r F)] {H : Subgroup (SL r F)}
    (hsr : SemiregularV H) : Fintype.card F ^ (r + 1) ∣ H.index := by
  classical
  haveI : Fintype (SL r F ⧸ H) := Fintype.ofFinite _
  have hVcard : Fintype.card (Vz r F) = Fintype.card F ^ (r + 1) := by
    have := Module.card_eq_pow_finrank (K := F) (V := Vz r F)
    rwa [finrank_Vz] at this
  have hfree : ∀ x : SL r F ⧸ H, AddAction.stabilizer (Vz r F) x = ⊥ := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    ext φ
    constructor
    · intro h
      have : φ ∈ stabV H g := h
      rw [mem_stabV] at this
      have := hsr g φ this
      simp [this]
    · intro h
      rw [AddSubgroup.mem_bot] at h
      simp [h]
  have horb : ∀ x : SL r F ⧸ H, Nat.card (AddAction.orbit (Vz r F) x) = Fintype.card F ^ (r + 1) := by
    intro x
    have h := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup (Vz r F) x
    have h0 : ∀ a : AddAction.stabilizer (Vz r F) x, (a : Vz r F) = 0 := fun a => by
      have e := congrArg (fun B : AddSubgroup (Vz r F) => (a : Vz r F) ∈ B) (hfree x)
      have h2 : (a : Vz r F) ∈ (⊥ : AddSubgroup (Vz r F)) := Eq.mp e a.2
      simpa using h2
    have h1 : Fintype.card (AddAction.stabilizer (Vz r F) x) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨0, fun a => Subtype.ext (h0 a)⟩
    rw [h1, mul_one, hVcard] at h
    rw [Nat.card_eq_fintype_card]; exact h
  have : Nat.card (SL r F ⧸ H) = ∑ ω : Quotient (AddAction.orbitRel (Vz r F) (SL r F ⧸ H)),
      Nat.card (AddAction.orbit (Vz r F) ω.out) := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (AddAction.selfEquivSigmaOrbits (Vz r F) (SL r F ⧸ H))
  rw [Subgroup.index, this]
  exact Finset.dvd_sum fun ω _ => by rw [horb]

/-- In the semiregular case with `m (q-1) < q^d - q` we have `m = q^(r+1)`. -/
theorem index_eq_of_semiregular [Finite (SL r F)] {H : Subgroup (SL r F)} (hsr : SemiregularV H)
    (hlt : H.index * (Fintype.card F - 1) < Fintype.card F ^ (r + 2) - Fintype.card F) :
    H.index = Fintype.card F ^ (r + 1) := by
  obtain ⟨k, hk⟩ := card_dvd_index_of_semiregular hsr
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  by_contra hne
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      · rw [hk] at hpos; simp at hpos
      · rw [hk] at hne; simp at hne
    · exact h
  set q := Fintype.card F
  have h1 : q ^ (r + 1) * 2 ≤ H.index := by rw [hk]; exact Nat.mul_le_mul_left _ hk2
  have h2 : q ^ (r + 2) = q ^ (r + 1) * q := pow_succ _ _
  have h3 : H.index * (q - 1) ≥ q ^ (r + 1) * 2 * (q - 1) := Nat.mul_le_mul_right _ h1
  obtain ⟨u, hu⟩ : ∃ u, q = u + 2 := ⟨q - 2, by omega⟩
  have h4 : q ^ (r + 1) ≥ 1 := Nat.one_le_pow _ _ (by omega)
  rw [h2] at hlt
  have h5 : q - 1 = u + 1 := by omega
  have : q ^ (r + 1) * 2 * (q - 1) + q ≥ q ^ (r + 1) * q := by
    generalize q ^ (r + 1) = P at h4 ⊢
    rw [h5, hu]; nlinarith
  omega

end CFSG.Applications.LeanEval.FiveTransitive.Patton
