module

public import LeanEval.Ore.Sporadic.Fi24Big.Tables
public import LeanEval.Ore.Sporadic.Fi24Big.Orb1

/-!
# Fi24' × CertKitBig: the computable label

In relabelled coordinates `labR p q = labS (π⁻¹ p) (π⁻¹ q)` is `GpR`-invariant, and equals
`labC p q = lab0 (τ_p⁻¹ q)` with `lab0 r = [r = 0] + [D₀ r = r]`, `τ_p = τ_{0, pos₀ p}`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- the label in relabelled coordinates -/
@[expose] noncomputable def labR (π : Perm (Fin 306936)) (p q : ℕ) : ℕ :=
  labS (app π⁻¹ p) (app π⁻¹ q)

theorem labR_inv (π : Perm (Fin 306936)) : ∀ σ ∈ GpR π, ∀ p q : ℕ, p < 306936 → q < 306936 →
    labR π (app σ p) (app σ q) = labR π p q := by
  intro σ hσ p q hp hq
  obtain ⟨g, rfl⟩ := (mem_GpR_iff π σ).1 hσ
  unfold labR
  have e : ∀ x, x < 306936 → app π⁻¹ (app (π * ρ g * π⁻¹) x) = idx 306936 g (app π⁻¹ x) := by
    intro x hx
    rw [app_mul, app_mul, app_inv_app, app_ρ g (app_lt _ hx)]
  rw [e p hp, e q hq]
  exact labS_idx g (app_lt _ hp) (app_lt _ hq)

theorem comm_tR_iff (k : Fin 306936) : cls k * tR = tR * cls k ↔ tPerm k = k := by
  have h := cls_tPerm k
  constructor
  · intro hc
    apply cls_injective
    rw [h, ← hc, mul_assoc, tR_mul_tR, mul_one]
  · intro hk
    rw [hk] at h
    calc cls k * tR = (tR * cls k * tR) * tR := by rw [← h]
      _ = tR * cls k := by rw [mul_assoc, tR_mul_tR, mul_one]

theorem cl_zero : cl 0 = tR := by
  unfold cl
  rw [dif_pos (by norm_num)]
  exact cls_root

namespace Fi24Tables

variable {T : Fi24Tables}

/-- the computable label -/
@[expose] def labC (T : Fi24Tables) (p q : ℕ) : ℕ :=
  (if T.tree.tinv 0 (T.pos 0 p) q = 0 then 1 else 0) +
    (if T.D0 (T.tree.tinv 0 (T.pos 0 p) q) = T.tree.tinv 0 (T.pos 0 p) q then 1 else 0)

theorem tNat_iff {R0 : ℕ} (hR : R0 < 306936) :
    cl R0 * tR = tR * cl R0 ↔ tNat R0 = R0 := by
  have : cl R0 = cls ⟨R0, hR⟩ := by unfold cl; rw [dif_pos hR]
  rw [this, comm_tR_iff]
  unfold tNat
  rw [dif_pos hR]
  constructor
  · intro h; exact congrArg Fin.val h
  · intro h; exact Fin.ext h

/-- every point lies in tree `0` -/
theorem tev_surj (C : T.Checks) : ∀ p < 306936, ∃ k < T.cnt 0, T.tree.tev 0 k 0 = p := by
  have F := treeFacts C
  have hc : T.cnt 0 = 306936 := by simpa using T.hcnt 0 (by norm_num)
  have hlt : ∀ k : Fin 306936, T.tree.tev 0 k 0 < 306936 := by
    intro k
    have hk : (k : ℕ) < T.cnt 0 := by rw [hc]; exact k.2
    have := (T.tree.tauF_mem F (i := 0) (by norm_num) k k hk le_rfl).2.1 0 (by norm_num)
    change T.tree.tevF 0 k k 0 < 306936
    rw [this]; exact app_lt _ (by norm_num)
  let f : Fin 306936 → Fin 306936 := fun k => ⟨T.tree.tev 0 k 0, hlt k⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 : T.tree.tev 0 a 0 = T.tree.tev 0 b 0 := congrArg Fin.val hab
    have ha := C.posC 0 (by norm_num) a (by rw [hc]; exact a.2)
    have hb := C.posC 0 (by norm_num) b (by rw [hc]; exact b.2)
    apply Fin.ext
    rw [← ha, ← hb, h1]
  intro p hp
  obtain ⟨k, hk⟩ := Finite.surjective_of_injective hinj ⟨p, hp⟩
  exact ⟨k, by rw [hc]; exact k.2, congrArg Fin.val hk⟩

theorem labC_eq (C : T.Checks) {p q : ℕ} (hp : p < 306936) (hq : q < 306936) :
    T.labC p q = labR T.π p q := by
  have F := treeFacts C
  obtain ⟨k0, hk0, hpk⟩ := tev_surj C p hp
  have hpos : T.pos 0 p = k0 := by rw [← hpk]; exact C.posC 0 (by norm_num) k0 hk0
  obtain ⟨hτG, hτev, hτinv⟩ := T.tree.tauF_mem F (i := 0) (by norm_num) k0 k0 hk0 le_rfl
  set τ := T.tree.tauF (GpR T.π) 0 k0 k0 with hτdef
  obtain ⟨h, hh⟩ := (mem_GpR_iff T.π τ).1 hτG
  have hτ0 : app τ 0 = p := by rw [← hτev 0 (by norm_num)]; exact hpk
  have hr : T.tree.tinv 0 k0 q = app τ⁻¹ q := hτinv q hq
  set r := app τ⁻¹ q with hrdef
  have hr_lt : r < 306936 := app_lt _ hq
  have hq' : app τ r = q := app_app_inv τ q
  have hτapp : ∀ x, x < 306936 → app τ x = app T.π (idx 306936 h (app T.π⁻¹ x)) := by
    intro x hx
    rw [← hh, app_mul, app_mul, app_ρ h (app_lt _ hx)]
  have hP : app T.π⁻¹ p = idx 306936 h 0 := by
    have := hτapp 0 (by norm_num)
    rw [piinv_zero, hτ0] at this
    rw [this, app_inv_app]
  have hQ : app T.π⁻¹ q = idx 306936 h (app T.π⁻¹ r) := by
    have := hτapp r hr_lt
    rw [hq'] at this
    rw [this, app_inv_app]
  unfold labC labR labS
  rw [hpos, hr, hP, hQ]
  have h0 : (0 : ℕ) < 306936 := by norm_num
  have hR0 : app T.π⁻¹ r < 306936 := app_lt _ hr_lt
  have e1 : (idx 306936 h 0 = idx 306936 h (app T.π⁻¹ r)) ↔ r = 0 := by
    constructor
    · intro hh'
      have := idx_injective h h0 hR0 hh'
      have h2 := congrArg (app T.π) this.symm
      rw [app_app_inv, pi_zero] at h2
      exact h2
    · intro hr0
      rw [hr0, piinv_zero]
  have e2 : (cl (idx 306936 h 0) * cl (idx 306936 h (app T.π⁻¹ r)) =
      cl (idx 306936 h (app T.π⁻¹ r)) * cl (idx 306936 h 0)) ↔ T.D0 r = r := by
    rw [cl_idx h h0, cl_idx h hR0, conj_comm_iff' (jR h), cl_zero]
    rw [T.h_D0 r hr_lt]
    constructor
    · intro hc
      have := (tNat_iff hR0).1 hc.symm
      rw [this, app_app_inv]
    · intro hD
      have h3 := congrArg (app T.π⁻¹) hD
      rw [app_inv_app] at h3
      exact ((tNat_iff hR0).2 h3).symm
  simp only [e1, e2]

/-- the transposition `π⁻¹ r` commutes with the root one iff `r = 0` or `r` is outside the level-1
tree -/
theorem comm_iff_cm (C : T.Checks) {r : ℕ} (hr : r < 306936) :
    cl (app T.π⁻¹ r) * tR = tR * cl (app T.π⁻¹ r) ↔ r = 0 ∨ ¬ T.inO1 r := by
  have hR : app T.π⁻¹ r < 306936 := app_lt _ hr
  have hcl : cl (app T.π⁻¹ r) = cls ⟨app T.π⁻¹ r, hR⟩ := by unfold cl; rw [dif_pos hR]
  rw [hcl, comm_tR_iff, tPerm_eq_self_iff, inO1_iff C hr]
  by_cases hr0 : r = 0
  · subst hr0
    have : (⟨app T.π⁻¹ 0, hR⟩ : Fin 306936) = root := Fin.ext (piinv_zero T)
    exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl this⟩
  · have hne : (⟨app T.π⁻¹ r, hR⟩ : Fin 306936) ≠ root := by
      intro h
      have h1 : app T.π⁻¹ r = 0 := congrArg Fin.val h
      apply hr0
      have h2 := congrArg (app T.π) h1
      rwa [app_app_inv, pi_zero] at h2
    have h2 := subLab_eq_two (p := (⟨app T.π⁻¹ r, hR⟩ : Fin 306936))
    constructor
    · rintro (h | h)
      · exact absurd h hne
      · exact Or.inr (fun hin => (h2.1 h).2 hin)
    · rintro (h | h)
      · exact absurd h hr0
      · exact Or.inr (h2.2 ⟨hne, h⟩)

/-- the relabelled involution fixes `r` iff `r = 0` or `r` is outside the level-1 tree -/
theorem D0_eq_iff (C : T.Checks) {r : ℕ} (hr : r < 306936) :
    T.D0 r = r ↔ r = 0 ∨ ¬ T.inO1 r := by
  have hR : app T.π⁻¹ r < 306936 := app_lt _ hr
  rw [← comm_iff_cm C hr, tNat_iff hR, T.h_D0 r hr]
  constructor
  · intro h
    have h2 := congrArg (app T.π⁻¹) h
    rwa [app_inv_app] at h2
  · intro h
    rw [h, app_app_inv]

end Fi24Tables

end CFSG.LeanEval.Ore.Fi24S
