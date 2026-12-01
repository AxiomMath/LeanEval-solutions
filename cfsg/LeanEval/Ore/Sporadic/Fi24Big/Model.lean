module

public import CFSG.Sporadic.Fi24.Simple
public import CFSG.Sporadic.Fi24.ExtClass
public import LeanEval.Ore.Sporadic.CertKitBig.Defs

/-!
# Fi24' on 306936 points: the permutation model `Gp = ρ(J)` and the structural label

`J` = Fi24' (matrix group in `GL₇₈₁(𝔽₃)`) acts faithfully on the 306936 transpositions of Fi24 (the
conjugates `cls k` of the involution `tR` in `R = J.2`).  The label
`labS p q = [p = q] + [cls p · cls q = cls q · cls p]` is `Gp`-invariant (`cls_smul`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

noncomputable def ρ : J →* Perm (Fin 306936) := MulAction.toPermHom J (Fin 306936)

theorem ρ_apply (g : J) (i : Fin 306936) : ρ g i = g • i := by simp [ρ]

theorem ρ_injective : Function.Injective ρ := MulAction.toPerm_injective

theorem ρ_val (g : J) (i : ℕ) (hi : i < 306936) : (ρ g ⟨i, hi⟩).val = idx 306936 g i := by
  rw [ρ_apply, idx_of_lt g hi]

noncomputable def Gp : Subgroup (Perm (Fin 306936)) := ρ.range

theorem ρ_mem_Gp (g : J) : ρ g ∈ Gp := MonoidHom.mem_range.2 ⟨g, rfl⟩

theorem mem_Gp_iff (x : Perm (Fin 306936)) : x ∈ Gp ↔ ∃ g, ρ g = x := MonoidHom.mem_range

theorem card_Gp : Nat.card Gp = 1255205709190661721292800 := by
  rw [← card_J]
  exact Nat.card_congr (MonoidHom.ofInjective ρ_injective).symm.toEquiv

theorem app_ρ (g : J) {i : ℕ} (hi : i < 306936) : app (ρ g) i = idx 306936 g i := by
  simp [app, hi, ρ_val g i hi]

/-! ### the structural label -/

/-- the transposition of the point `p` (junk `1` outside the range) -/
@[expose] noncomputable def cl (p : ℕ) : R := if h : p < 306936 then cls ⟨p, h⟩ else 1

open Classical in
/-- semantic label -/
@[expose] noncomputable def labS (p q : ℕ) : ℕ :=
  (if p = q then 1 else 0) + (if cl p * cl q = cl q * cl p then 1 else 0)

theorem cl_idx (g : J) {p : ℕ} (hp : p < 306936) :
    cl (idx 306936 g p) = jR g * cl p * (jR g)⁻¹ := by
  have h1 : idx 306936 g p < 306936 := idx_lt g hp
  unfold cl
  rw [dif_pos hp, dif_pos h1]
  have : (⟨idx 306936 g p, h1⟩ : Fin 306936) = g • (⟨p, hp⟩ : Fin 306936) :=
    Fin.ext (idx_of_lt g hp)
  rw [this, cls_smul]

theorem idx_injective (g : J) {p q : ℕ} (hp : p < 306936) (hq : q < 306936)
    (h : idx 306936 g p = idx 306936 g q) : p = q := by
  rw [idx_of_lt g hp, idx_of_lt g hq] at h
  have := smul_left_cancel g (Fin.ext h)
  exact congrArg Fin.val this

theorem conj_comm_iff' {G : Type*} [Group G] (g c c' : G) :
    g * c * g⁻¹ * (g * c' * g⁻¹) = g * c' * g⁻¹ * (g * c * g⁻¹) ↔ c * c' = c' * c := by
  have e1 : g * c * g⁻¹ * (g * c' * g⁻¹) = g * (c * c') * g⁻¹ := by group
  have e2 : g * c' * g⁻¹ * (g * c * g⁻¹) = g * (c' * c) * g⁻¹ := by group
  rw [e1, e2]
  constructor
  · intro e; simpa using e
  · intro e; rw [e]

theorem labS_idx (g : J) {p q : ℕ} (hp : p < 306936) (hq : q < 306936) :
    labS (idx 306936 g p) (idx 306936 g q) = labS p q := by
  unfold labS
  rw [cl_idx g hp, cl_idx g hq]
  have : (idx 306936 g p = idx 306936 g q) ↔ p = q :=
    ⟨idx_injective g hp hq, fun h => by rw [h]⟩
  simp only [this, conj_comm_iff' (jR g)]

/-- `labS` is invariant under `Gp` (this is `Setup.lab_inv`). -/
theorem labS_inv : ∀ σ ∈ Gp, ∀ p q : ℕ, p < 306936 → q < 306936 →
    labS (app σ p) (app σ q) = labS p q := by
  intro σ hσ p q hp hq
  obtain ⟨g, rfl⟩ := (mem_Gp_iff σ).1 hσ
  rw [app_ρ g hp, app_ρ g hq]
  exact labS_idx g hp hq

end CFSG.LeanEval.Ore.Fi24S
