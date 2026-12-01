module

public import LeanEval.Ore.Lie.TrialityD4.RegTw
public import LeanEval.Ore.Lie.TrialityD4.Centr

/-!
# ³D₄: regular torus element for all `|F_q| ≥ 5` (item I4, sharp version)

`h = h_{α₂}(g^{2(q²+q+1)}) · h_short(g)` for a generator `g` of `K^×`, `|K| = q³`.  Its character on a
root `α = ∑ n_i α_i` is `g^E`, `E = c₀ + c₁ q + c₂ q²` with `|cᵢ| ≤ 3` not all zero, so `E ≠ 0` and
`|E| < q³ - 1` for `q ≥ 5`; hence `h` acts without fixed points on every root group.  The trivial
centraliser in `Pos`/`Neg` then follows from `Centr.centralizer_eq_one`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.Steinberg.Adjoint CFSG.LeanEval.Ore.Chev

variable {K : Type} [Field K]

@[expose] def eS (q : ℕ) : ℕ := 2 * (q ^ 2 + q + 1)

/-- the torus parameters as a list -/
@[expose] def lstG (g : Kˣ) (q : ℕ) : List (Fin d4.rank × Kˣ) :=
  [(nd 0, g), (nd 1, g ^ q), (nd 2, g ^ eS q), (nd 3, g ^ (q ^ 2))]

/-- general two-parameter torus list: `t` on the short orbit, `s` on the long root -/
@[expose] def lstT (t s : Kˣ) (q : ℕ) : List (Fin d4.rank × Kˣ) :=
  [(nd 0, t), (nd 1, t ^ q), (nd 2, s), (nd 3, t ^ (q ^ 2))]

theorem lstG_eq (g : Kˣ) (q : ℕ) : lstG g q = lstT g (g ^ eS q) q := rfl

theorem torusChar_lstT (t s : Kˣ) (q : ℕ) (w : Fin d4.rank → ℤ) :
    torusChar d4 K (lstT t s q) w =
      ((t ^ (∑ j, d4.cartan (nd 0) j * w j) * ((t ^ q) ^ (∑ j, d4.cartan (nd 1) j * w j) *
        (s ^ (∑ j, d4.cartan (nd 2) j * w j) *
          (t ^ (q ^ 2)) ^ (∑ j, d4.cartan (nd 3) j * w j))) : Kˣ) : K) := by
  simp only [torusChar, lstT, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul]

theorem torusChar_lstG (g : Kˣ) (q : ℕ) (w : Fin d4.rank → ℤ) :
    torusChar d4 K (lstG g q) w =
      ((g ^ ((∑ j, d4.cartan (nd 0) j * w j) + q * (∑ j, d4.cartan (nd 1) j * w j) +
        eS q * (∑ j, d4.cartan (nd 2) j * w j) + (q : ℤ) ^ 2 * (∑ j, d4.cartan (nd 3) j * w j)) :
        Kˣ) : K) := by
  simp only [torusChar, lstG, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
  congr 1
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 1
  push_cast
  ring

/-- coefficients of the character exponent on the roots of `D₄` (`y = 2`) -/
theorem root_coeffs : ∀ w ∈ rootFinset Tag.D4,
    ((∑ j, d4.cartan (nd 0) j * w j) + 2 * (∑ j, d4.cartan (nd 2) j * w j) ≠ 0 ∨
      (∑ j, d4.cartan (nd 1) j * w j) + 2 * (∑ j, d4.cartan (nd 2) j * w j) ≠ 0 ∨
      (∑ j, d4.cartan (nd 3) j * w j) + 2 * (∑ j, d4.cartan (nd 2) j * w j) ≠ 0) ∧
    |(∑ j, d4.cartan (nd 0) j * w j) + 2 * (∑ j, d4.cartan (nd 2) j * w j)| ≤ 3 ∧
    |(∑ j, d4.cartan (nd 1) j * w j) + 2 * (∑ j, d4.cartan (nd 2) j * w j)| ≤ 3 ∧
    |(∑ j, d4.cartan (nd 3) j * w j) + 2 * (∑ j, d4.cartan (nd 2) j * w j)| ≤ 3 := by
  decide +kernel

theorem exponent_ne_dvd {q : ℕ} (hq : 5 ≤ q) {c0 c1 c2 : ℤ}
    (hne : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) (h0 : |c0| ≤ 3) (h1 : |c1| ≤ 3) (h2 : |c2| ≤ 3) :
    ¬ (((q ^ 3 - 1 : ℕ) : ℤ) ∣ c0 + c1 * q + c2 * (q : ℤ) ^ 2) := by
  have hq' : (5 : ℤ) ≤ q := by exact_mod_cast hq
  have hN : ((q ^ 3 - 1 : ℕ) : ℤ) = (q : ℤ) ^ 3 - 1 := by
    have : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ (by omega)
    push_cast [Nat.cast_sub this]; ring
  rw [hN]
  intro hd
  have hE : |c0 + c1 * q + c2 * (q : ℤ) ^ 2| < (q : ℤ) ^ 3 - 1 := by
    rw [abs_lt]
    obtain ⟨a0, a0'⟩ := abs_le.1 h0
    obtain ⟨a1, a1'⟩ := abs_le.1 h1
    obtain ⟨a2, a2'⟩ := abs_le.1 h2
    constructor <;> nlinarith [mul_pos (by linarith : (0 : ℤ) < q) (by linarith : (0 : ℤ) < q)]
  have hE0 := Int.eq_zero_of_abs_lt_dvd hd hE
  -- E = 0 forces all coefficients 0
  have hqd0 : (q : ℤ) ∣ c0 := by
    have : c0 = -(q : ℤ) * (c1 + c2 * q) := by linarith
    exact ⟨-(c1 + c2 * q), by rw [this]; ring⟩
  have hc0 : c0 = 0 := Int.eq_zero_of_abs_lt_dvd hqd0 (by omega)
  have hqd1 : (q : ℤ) ∣ c1 := by
    have : c1 = -(q : ℤ) * c2 := by
      have : (q : ℤ) * (c1 + c2 * q) = 0 := by rw [hc0] at hE0; linarith
      have h' := (mul_eq_zero.1 this).resolve_left (by linarith)
      linarith
    exact ⟨-c2, by rw [this]; ring⟩
  have hc1 : c1 = 0 := Int.eq_zero_of_abs_lt_dvd hqd1 (by omega)
  have hc2 : c2 = 0 := by
    have : (q : ℤ) ^ 2 * c2 = 0 := by rw [hc0, hc1] at hE0; linarith
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  rcases hne with h | h | h <;> contradiction

theorem charG_ne_one {g : Kˣ} {q : ℕ} (hq : 5 ≤ q) (hord : orderOf g = q ^ 3 - 1)
    {w : Fin d4.rank → ℤ} (hw : IsRoot d4 w) : torusChar d4 K (lstG g q) w ≠ 1 := by
  rw [torusChar_lstG]
  intro h
  have h1 : g ^ (_ : ℤ) = 1 := Units.ext h
  rw [← orderOf_dvd_iff_zpow_eq_one, hord] at h1
  obtain ⟨hne, h0, h1', h2⟩ := root_coeffs w (mem_rootFinset.2 hw)
  refine exponent_ne_dvd hq hne h0 h1' h2 ?_
  convert h1 using 1
  simp only [eS]; push_cast; ring

theorem coe_four (t0 t1 t2 t3 : Kˣ) :
    ((torusElement d4 K (nd 2) t2 * (torusElement d4 K (nd 0) t0 * torusElement d4 K (nd 1) t1 *
      torusElement d4 K (nd 3) t3) : adjointGroup d4 K) : ModGL d4 K) =
      torusProd d4 K [(nd 0, t0), (nd 1, t1), (nd 2, t2), (nd 3, t3)] := by
  have hc : ∀ (a b : Fin d4.rank) (t u : Kˣ),
      torusElt d4 K a t * torusElt d4 K b u = torusElt d4 K b u * torusElt d4 K a t :=
    fun a b t u => congrArg Subtype.val (torusElement_commute (τ := d4) (K := K) a b t u).eq
  simp only [torusProd_cons, torusProd_nil, mul_one]
  change torusElt d4 K (nd 2) t2 *
    (torusElt d4 K (nd 0) t0 * torusElt d4 K (nd 1) t1 * torusElt d4 K (nd 3) t3) = _
  have e02 := hc (nd 2) (nd 0) t2 t0
  have e12 := hc (nd 2) (nd 1) t2 t1
  calc _ = (torusElt d4 K (nd 2) t2 * torusElt d4 K (nd 0) t0) *
        torusElt d4 K (nd 1) t1 * torusElt d4 K (nd 3) t3 := by group
    _ = torusElt d4 K (nd 0) t0 * (torusElt d4 K (nd 2) t2 *
        torusElt d4 K (nd 1) t1) * torusElt d4 K (nd 3) t3 := by rw [e02]; group
    _ = _ := by rw [e12]; group

section Elt

variable [Finite K] {σ : K →+* K} {q : ℕ}

theorem map_sigma_pow' (hσq : ∀ c, σ c = c ^ q) (g : Kˣ) :
    Units.map σ.toMonoidHom g = g ^ q :=
  Units.ext (by simp [hσq])

theorem gS_mem_fixedUnits (hσq : ∀ c, σ c = c ^ q) (hq : 1 ≤ q) {g : Kˣ}
    (hord : orderOf g = q ^ 3 - 1) : g ^ eS q ∈ fixedUnits σ := by
  rw [mem_fixedUnits]
  suffices hs : Units.map σ.toMonoidHom (g ^ eS q) = g ^ eS q from congrArg Units.val hs
  rw [map_pow, map_sigma_pow' hσq, ← pow_mul]
  have h1 : eS q * q = eS q + 2 * (q ^ 3 - 1) := by
    have : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ (by omega)
    unfold eS
    zify [this]
    ring
  have hg1 : g ^ (q ^ 3 - 1) = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
  rw [mul_comm q, h1, pow_add, mul_comm 2, pow_mul, hg1, one_pow, mul_one]

end Elt

section Elt2

variable [Finite K] {σ : K →+* K} {q : ℕ}

/-- parameters of the regular torus element: `t` on the short orbit, `s ∈ F_q^×` on the long root -/
structure RegPar (σ : K →+* K) (q : ℕ) (t s : Kˣ) : Prop where
  hσ : ∀ c, σ (σ (σ c)) = c
  hσq : ∀ c, σ c = c ^ q
  hs : s ^ q = s
  hχ : ∀ α, IsRoot d4 α → torusChar d4 K (lstT t s q) α ≠ 1

variable {t s : Kˣ}

theorem RegPar.s_mem (P : RegPar σ q t s) : s ∈ fixedUnits σ := by
  rw [mem_fixedUnits]
  have h1 := congrArg Units.val P.hs
  rw [Units.val_pow_eq_pow_val] at h1
  rw [P.hσq]; exact h1

@[expose] def aG (P : RegPar σ q t s) : twistedGroup σ :=
  ⟨hLongHom σ ⟨s, P.s_mem⟩,
    hHatE_le_twistedGroup P.hσ ⟨0, by decide⟩ (show _ ∈ (hLongHom σ).range from ⟨_, rfl⟩)⟩

@[expose] def bG (P : RegPar σ q t s) : twistedGroup σ :=
  ⟨hShortHom σ t,
    hHatE_le_twistedGroup P.hσ ⟨1, by decide⟩ (show _ ∈ (hShortHom σ).range from ⟨_, rfl⟩)⟩

theorem aG_mem (P : RegPar σ q t s) : aG P ∈ hHat σ ⟨0, by decide⟩ :=
  (Subgroup.mem_subgroupOf).2 (show _ ∈ (hLongHom σ).range from ⟨_, rfl⟩)

theorem bG_mem (P : RegPar σ q t s) : bG P ∈ hHat σ ⟨1, by decide⟩ :=
  (Subgroup.mem_subgroupOf).2 (show _ ∈ (hShortHom σ).range from ⟨_, rfl⟩)

/-- the regular element -/
@[expose] def hG (P : RegPar σ q t s) : twistedGroup σ := aG P * bG P

theorem coe_hG (P : RegPar σ q t s) :
    (((hG P : twistedGroup σ) : adjointGroup d4 K) : ModGL d4 K) =
      torusProd d4 K (lstT t s q) := by
  have e : ((hG P : twistedGroup σ) : adjointGroup d4 K) =
      torusElement d4 K (nd 2) s * (torusElement d4 K (nd 0) t *
        torusElement d4 K (nd 1) (t ^ q) * torusElement d4 K (nd 3) (t ^ (q ^ 2))) := by
    change hLongHom σ ⟨s, _⟩ * hShortHom σ t = _
    rw [hShortHom_apply, map_sigma_pow' P.hσq, map_sigma_pow' P.hσq, ← pow_mul, ← sq]
    rfl
  rw [e, coe_four]
  rfl

theorem hG_tor (P : RegPar σ q t s) :
    (((hG P : twistedGroup σ) : adjointGroup d4 K)) ∈ ⨆ a, Adjoint.torus (τ := d4) K a := by
  refine mul_mem (hHatE_le_iSup_torus σ ⟨0, by decide⟩ (Subgroup.mem_subgroupOf.1 (aG_mem P)))
    (hHatE_le_iSup_torus σ ⟨1, by decide⟩ (Subgroup.mem_subgroupOf.1 (bG_mem P)))

theorem hG_norm_X (P : RegPar σ q t s) {β : Fin (Tag.rank .G2) → ℤ} (hβ : IsRoot .G2 β)
    {x : twistedGroup σ} (hx : x ∈ twistedRootGroup σ β) :
    hG P * x * (hG P)⁻¹ ∈ twistedRootGroup σ β := by
  have h1 := hHat_conj_mem σ ⟨1, by decide⟩ hβ (bG_mem P) hx
  have h2 := hHat_conj_mem σ ⟨0, by decide⟩ hβ (aG_mem P) h1
  simpa [hG, mul_assoc] using h2

end Elt2

section Fixed

variable [Finite K] {σ : K →+* K}

/-- A torus element with nontrivial character on every root fixes no nontrivial element of a
twisted root group. -/
theorem root_fixed_trivial {lst : List (Fin d4.rank × Kˣ)} (h : twistedGroup σ)
    (hT : ((h : adjointGroup d4 K) : ModGL d4 K) = torusProd d4 K lst)
    (hTor : (h : adjointGroup d4 K) ∈ ⨆ a, Adjoint.torus (τ := d4) K a)
    (hchar : ∀ α, IsRoot d4 α → torusChar d4 K lst α ≠ 1) {η : ℤ}
    {β : Fin (Tag.rank .G2) → ℤ} (hβ : IsRoot .G2 β) (hη : 0 < η * ht β)
    {x : twistedGroup σ} (hx : x ∈ twistedRootGroup σ β) (hc : h * x = x * h) : x = 1 := by
  have hy : (x : adjointGroup d4 K) ∈ twistedRootSubgroupD4 σ β := Subgroup.mem_subgroupOf.1 hx
  obtain ⟨φ, hφ, hyeq⟩ := exists_decomp_fibreList σ hβ hy
  set hA : adjointGroup d4 K := (h : adjointGroup d4 K) with hAdef
  set y : adjointGroup d4 K := (x : adjointGroup d4 K) with hydef
  have hcA : hA * y = y * hA := congrArg Subtype.val hc
  have hφ' : ∀ α ∈ fibreList β, hA * φ α * hA⁻¹ ∈ rootGroup (rootOperatorFamily d4) K α :=
    fun α hα => conj_mem_rootGroup_of_mem_iSup_torus hTor (mem_fibreList hβ hα).1 (hφ α hα)
  have hprod : ((fibreList β).map fun α => hA * φ α * hA⁻¹).prod = hA * y * hA⁻¹ := by
    have := map_list_prod (MulAut.conj hA).toMonoidHom ((fibreList β).map φ)
    rw [hyeq]
    simpa [List.map_map, Function.comp_def] using this.symm
  have hyy : hA * y * hA⁻¹ = y := by rw [hcA]; group
  set ψ : (Fin d4.rank → ℤ) →+ ℤ := η • htHom with hψ
  have hψv : ∀ v, ψ v = η * ht v := fun v => by
    rw [hψ, AddMonoidHom.smul_apply, htHom_apply, smul_eq_mul]
  have hht : ∀ α ∈ fibreList β, ht α = ht β := fun α hα => by
    rw [← ht_proj, (mem_fibreList hβ hα).2]
  have hL : ∀ α ∈ fibreList β, IsRoot d4 α ∧ 0 < ψ α := fun α hα =>
    ⟨(mem_fibreList hβ hα).1, by rw [hψv, hht α hα]; exact hη⟩
  have hsort : (fibreList β).Pairwise fun α δ => ψ α ≤ ψ δ :=
    (nodup_fibreList β).imp_of_mem fun {α δ} hα hδ _ => by
      rw [hψv, hψv, hht α hα, hht δ hδ]
  have hinj := prodInjective (F := rootOperatorFamily d4) (K := K) ψ (fibreList β)
    (nodup_fibreList β) hL hsort
  have hall := hinj φ (fun α => hA * φ α * hA⁻¹) hφ hφ' (by rw [hprod, hyy, hyeq])
  have hone : ∀ α ∈ fibreList β, φ α = 1 := by
    intro α hα
    have hαr := (mem_fibreList hβ hα).1
    obtain ⟨c, hcα⟩ := coe_mem_of_mem_rootGroup hαr (hφ α hα)
    have e1 := hall α hα
    have e2 : ((hA * φ α * hA⁻¹ : adjointGroup d4 K) : ModGL d4 K) =
        pinnedX d4 K α (torusChar d4 K lst α * c) := by
      have : ((hA * φ α * hA⁻¹ : adjointGroup d4 K) : ModGL d4 K) =
          (hA : ModGL d4 K) * (φ α : ModGL d4 K) * (hA : ModGL d4 K)⁻¹ := by simp
      rw [this, hT, hcα]
      exact torusProd_conj lst hαr c
    have e3 : pinnedX d4 K α (torusChar d4 K lst α * c) = pinnedX d4 K α c := by
      rw [← e2, ← hcα]; exact congrArg (fun z : adjointGroup d4 K => (z : ModGL d4 K)) e1.symm
    have e4 := pinnedX_injective d4 K α e3
    have e5 : (torusChar d4 K lst α - 1) * c = 0 := by linear_combination e4
    have hc0 : c = 0 := (mul_eq_zero.1 e5).resolve_left (sub_ne_zero.2 (hchar α hαr))
    apply Subtype.ext
    apply Units.ext
    rw [hcα, hc0, pinnedX_zero]
    rfl
  have : y = 1 := by
    rw [hyeq]
    exact List.prod_eq_one (by simpa using fun α hα => hone α hα)
  exact Subtype.ext this

end Fixed

section Final

variable [Finite K] {σ : K →+* K} {q : ℕ}

theorem exists_generator_ord (hK : Nat.card K = q ^ 3) (hq : 1 ≤ q) :
    ∃ g : Kˣ, orderOf g = q ^ 3 - 1 := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨g, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hK]

theorem exists_regular_of_par {t s : Kˣ} (P : RegPar σ q t s) :
    ∃ h : twistedGroup σ,
      (∀ p ∈ Pos (σ := σ), h * p * h⁻¹ ∈ Pos (σ := σ)) ∧
      (∀ p ∈ Pos (σ := σ), h * p = p * h → p = 1) ∧
      (∀ p ∈ Neg (σ := σ), h * p * h⁻¹ ∈ Neg (σ := σ)) ∧
      (∀ p ∈ Neg (σ := σ), h * p = p * h → p = 1) := by
  have hn : ∀ β, IsRoot .G2 β → ∀ x ∈ twistedRootGroup σ β,
      hG P * x * (hG P)⁻¹ ∈ twistedRootGroup σ β := fun β hβ x hx => hG_norm_X P hβ hx
  have hf : ∀ (η : ℤ) β, IsRoot .G2 β → 0 < η * ht β → ∀ x ∈ twistedRootGroup σ β,
      hG P * x = x * hG P → x = 1 := fun η β hβ hη x hx hc =>
    root_fixed_trivial (hG P) (coe_hG P) (hG_tor P) P.hχ hβ hη hx hc
  refine ⟨hG P, fun p hp => ?_, fun p hp hc => ?_, fun p hp => ?_, fun p hp hc => ?_⟩
  · have := hHat_conj_pos P.hσ _ (aG_mem P) (hHat_conj_pos P.hσ _ (bG_mem P) hp)
    simpa [hG, mul_assoc] using this
  · refine centralizer_eq_one σ (η := 1) (hG P) hn (hf 1) ?_ hc
    have hp' : p ∈ CFSG.LieType.Steinberg.posUnipotent (twistedDatum σ) := hp
    unfold CFSG.LieType.Steinberg.posUnipotent at hp'
    rw [twisted_setOf_pos_eq] at hp'
    simp only [one_mul]
    exact hp'
  · have := hHat_conj_neg P.hσ _ (aG_mem P) (hHat_conj_neg P.hσ _ (bG_mem P) hp)
    simpa [hG, mul_assoc] using this
  · refine centralizer_eq_one σ (η := -1) (hG P) hn (hf (-1)) ?_ hc
    have hp' : p ∈ CFSG.LieType.Steinberg.negUnipotent (twistedDatum σ) := hp
    unfold CFSG.LieType.Steinberg.negUnipotent at hp'
    rw [twisted_setOf_neg_eq] at hp'
    have hset : {γ : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 γ ∧ ht γ < 0} =
        {β : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 β ∧ 0 < -1 * ht β} := by
      ext γ; simp only [Set.mem_setOf_eq]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    rw [hset] at hp'
    exact hp'


/-- **I4 (sharp).**  For `q ≥ 5` and `|K| = q³`, `σ = Frob_q`, there is `h ∈ twistedGroup σ`
normalising `Pos`, `Neg`, with trivial centraliser in each. -/
theorem exists_regular_tw' (hσq : ∀ c, σ c = c ^ q) (hK : Nat.card K = q ^ 3) (hq : 5 ≤ q) :
    ∃ h : twistedGroup σ,
      (∀ p ∈ Pos (σ := σ), h * p * h⁻¹ ∈ Pos (σ := σ)) ∧
      (∀ p ∈ Pos (σ := σ), h * p = p * h → p = 1) ∧
      (∀ p ∈ Neg (σ := σ), h * p * h⁻¹ ∈ Neg (σ := σ)) ∧
      (∀ p ∈ Neg (σ := σ), h * p = p * h → p = 1) := by
  obtain ⟨g, hg⟩ := exists_generator_ord hK (by omega)
  have hs : (g ^ eS q) ^ q = g ^ eS q := by
    have h1 : eS q * q = eS q + 2 * (q ^ 3 - 1) := by
      have : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ (by omega)
      unfold eS
      zify [this]
      ring
    have hg1 : g ^ (q ^ 3 - 1) = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
    rw [← pow_mul, h1, pow_add, mul_comm 2, pow_mul, hg1, one_pow, mul_one]
  exact exists_regular_of_par (t := g) (s := g ^ eS q)
    ⟨sigma_three_of_card hK hσq, hσq, hs, fun α hα => charG_ne_one hq hg hα⟩

/-- exponent of the `q = 4` torus: `t = g^3`, `s = g^21` -/
theorem q4_roots : ∀ w ∈ rootFinset Tag.D4,
    ¬ ((63 : ℤ) ∣ 3 * (∑ j, d4.cartan (nd 0) j * w j) + 12 * (∑ j, d4.cartan (nd 1) j * w j) +
      21 * (∑ j, d4.cartan (nd 2) j * w j) + 48 * (∑ j, d4.cartan (nd 3) j * w j)) := by
  decide +kernel

/-- **I4 for `q = 4`.** -/
theorem exists_regular_tw4 (hσq : ∀ c, σ c = c ^ 4) (hK : Nat.card K = 4 ^ 3) :
    ∃ h : twistedGroup σ,
      (∀ p ∈ Pos (σ := σ), h * p * h⁻¹ ∈ Pos (σ := σ)) ∧
      (∀ p ∈ Pos (σ := σ), h * p = p * h → p = 1) ∧
      (∀ p ∈ Neg (σ := σ), h * p * h⁻¹ ∈ Neg (σ := σ)) ∧
      (∀ p ∈ Neg (σ := σ), h * p = p * h → p = 1) := by
  obtain ⟨g, hg⟩ := exists_generator_ord hK (q := 4) (by omega)
  have hg1 : g ^ 63 = 1 := by
    have : (4 : ℕ) ^ 3 - 1 = 63 := by norm_num
    rw [this] at hg; rw [← hg]; exact pow_orderOf_eq_one g
  refine exists_regular_of_par (q := 4) (t := g ^ 3) (s := g ^ 21)
    ⟨sigma_three_of_card hK hσq, hσq, ?_, fun α hα => ?_⟩
  · rw [← pow_mul, show 21 * 4 = 21 + 63 by norm_num, pow_add, hg1, mul_one]
  · rw [torusChar_lstT]
    intro h
    have h1 : g ^ (3 * (∑ j, d4.cartan (nd 0) j * α j) + 12 * (∑ j, d4.cartan (nd 1) j * α j) +
        21 * (∑ j, d4.cartan (nd 2) j * α j) + 48 * (∑ j, d4.cartan (nd 3) j * α j) : ℤ) = 1 := by
      refine Eq.trans ?_ (Units.ext h)
      simp only [← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    rw [← orderOf_dvd_iff_zpow_eq_one] at h1
    have h63 : orderOf g = 63 := by
      have : (4 : ℕ) ^ 3 - 1 = 63 := by norm_num
      rwa [this] at hg
    rw [h63] at h1
    exact q4_roots α (mem_rootFinset.2 hα) (by exact_mod_cast h1)

end Final

/-- No torus element of the symmetric 2-parameter family (`t = g^x`, `s = g^{y(q²+q+1)}`) is regular
for `q = 2`: some root has trivial character. -/
theorem no_regular_q2 : ∀ x ∈ Finset.range 7, ∀ y ∈ Finset.range 1, ∃ w ∈ rootFinset Tag.D4,
    ((x : ℤ) * ((∑ j, d4.cartan (nd 0) j * w j) + 2 * (∑ j, d4.cartan (nd 1) j * w j) +
      4 * (∑ j, d4.cartan (nd 3) j * w j)) +
      (y : ℤ) * 7 * (∑ j, d4.cartan (nd 2) j * w j)) % 7 = 0 := by
  decide +kernel

/-- same for `q = 3` -/
theorem no_regular_q3 : ∀ x ∈ Finset.range 26, ∀ y ∈ Finset.range 2, ∃ w ∈ rootFinset Tag.D4,
    ((x : ℤ) * ((∑ j, d4.cartan (nd 0) j * w j) + 3 * (∑ j, d4.cartan (nd 1) j * w j) +
      9 * (∑ j, d4.cartan (nd 3) j * w j)) +
      (y : ℤ) * 13 * (∑ j, d4.cartan (nd 2) j * w j)) % 26 = 0 := by
  decide +kernel

end CFSG.LeanEval.Ore.TrialityD4Core
