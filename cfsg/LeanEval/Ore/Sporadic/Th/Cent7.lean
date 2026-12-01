module

public import LeanEval.Ore.Sporadic.Local.Power
public import Certificates.Kernel.ThCent.R7Glue
public import Certificates.Kernel.ThCent.LDefs
public import Certificates.Kernel.ThCent.Consumers
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSeven

/-!
# Th: centralisers of elements of `C_J(z7)` from the explicit list of its `1176` elements

`thSeven_complete`: `C_J(z7) = {el7 i | i < 1176}`.  If `z ^ m = z7` for some `z ∈ C_J(z7)`, then
`C_J(z) ≤ C_J(z7)`, so `|C_J(z)| ≤ #{i | el7 i commutes with z}`; the commutation is decided on the
packed matrices (`ncomm`).
-/

public section

namespace CFSG.LeanEval.Ore.Th7

open CFSG.Sporadic.Th CFSG.Sporadic.Bridge TauCeti CFSG.KC.Th CFSG.KC.Th.BigS CFSG.KC.Th.Spec
  CFSG.KC.Th.Spec.FwdRel CFSG.KC.ThCent CFSG.KD CFSG.KD.ThCent CFSG.KD.ThCent.L CertificateChecks
  CertificateChecks.KernelThList
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSeven

local notation "𝕄" g:max =>
  ((Subtype.val g : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2))

theorem mat_z7' : 𝕄 z7 = pkMat W.Z7 := KernelThCent.mat_z7

/-- Packed matrix of the `i`-th element `el7 i` of the list for `C_J(z7)`. -/
@[expose] noncomputable def Wm (i : ℕ) : ℕ := wordR ThS.c ThS.rm ThS.ONE V7 ((L7.E.getD i default).1)

theorem el7_mat' (i : ℕ) (hi : i < 1176) : 𝕄 (el7 i) = pkMat (Wm i) := by
  have hi' : i < L7.E.length := by rw [E7_length]; exact hi
  rw [el7_mat i hi', Wm, List.getD_eq_getElem _ _ hi']

/-- `true` when `el7 i` provably does not commute with the element of packed matrix `Z`. -/
@[expose] noncomputable def ncomm (Z i : ℕ) : Bool :=
  strictF (Wm i) fun E => neB ThS.c ThS.rm ThS.ONE (mulB ThS.c ThS.rm E Z) (mulB ThS.c ThS.rm Z E)

theorem ncomm_sound {z : J} {Z : ℕ} (hZ : 𝕄 z = pkMat Z) {i : ℕ} (hi : i < 1176)
    (h : ncomm Z i = true) : el7 i * z ≠ z * el7 i := by
  obtain ⟨-, -, -, hk⟩ := KernelThCent.fwd_mats
  intro e
  have e' := congrArg (fun g : J => 𝕄 g) e
  simp only [mat_mul, hZ, el7_mat' i hi] at e'
  rw [← pkMat_mulB hk, ← pkMat_mulB hk] at e'
  unfold ncomm at h
  rw [strictF_eq] at h
  exact neB_sound hk h e'

/-- Check, for the chunk `k` (49 indices), that each `i` is in `S` or `el7 i` provably does not
commute with the element of packed matrix `Z`. -/
@[expose] noncomputable def chkR (u : ℕ) (S : List ℕ) (k : ℕ) : Bool :=
  strictF (Wm u) fun Z => (List.range 49).all fun j =>
    S.elem (49 * k + j) || ncomm Z (49 * k + j)

theorem cover_of_chk {Z : ℕ} {S : List ℕ}
    (h : ∀ k < 24, (List.range 49).all (fun j => S.elem (49 * k + j) || ncomm Z (49 * k + j)) = true) :
    ∀ i < 1176, i ∈ S ∨ ncomm Z i = true := by
  intro i hi
  have h1 := h (i / 49) (by omega)
  rw [List.all_eq_true] at h1
  have h2 := h1 (i % 49) (List.mem_range.2 (by omega))
  have e : 49 * (i / 49) + i % 49 = i := by omega
  rw [e, Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq] at h2
  exact h2

set_option maxRecDepth 20000

/-- Centraliser bound from the explicit list: if a power of `z` is `z7` and every `i < 1176` is in
`S` or provably does not commute with `z`, then `|C_J(z)| ≤ |S|`. -/
theorem card_centralizer_le_of_cover {z : J} {Z : ℕ} (hZ : 𝕄 z = pkMat Z) {m : ℕ}
    (hm : z ^ m = z7) {S : List ℕ} (hS : ∀ i < 1176, i ∈ S ∨ ncomm Z i = true) :
    Nat.card (Subgroup.centralizer ({z} : Set J)) ≤ S.length := by
  have : Finite J := Nat.finite_of_card_ne_zero (by rw [CFSG.Sporadic.Th.Max3.natCard_J]; norm_num)
  have hle : Subgroup.centralizer ({z} : Set J) ≤ Subgroup.centralizer ({z7} : Set J) := by
    rw [← hm]; exact centralizer_singleton_le_pow z m
  obtain ⟨hcomp, -⟩ := thSeven_complete
  let f : Subgroup.centralizer ({z} : Set J) → {i // i ∈ S.toFinset} := fun g => by
    have h := hcomp g.1 (hle g.2)
    refine ⟨Classical.choose h, ?_⟩
    obtain ⟨hi, he⟩ := Classical.choose_spec h
    rw [List.mem_toFinset]
    rcases hS _ hi with h1 | h1
    · exact h1
    · exfalso
      refine ncomm_sound hZ hi h1 ?_
      rw [he]
      have := g.2
      rw [Subgroup.mem_centralizer_singleton_iff] at this
      exact this
  have hinj : Function.Injective f := by
    intro g g' hg
    have h1 := hcomp g.1 (hle g.2)
    have h2 := hcomp g'.1 (hle g'.2)
    have e1 := (Classical.choose_spec h1).2
    have e2 := (Classical.choose_spec h2).2
    apply Subtype.ext
    rw [← e1, ← e2]
    have : Classical.choose h1 = Classical.choose h2 := congrArg Subtype.val hg
    rw [this]
  calc Nat.card (Subgroup.centralizer ({z} : Set J)) ≤ Nat.card {i // i ∈ S.toFinset} :=
        Nat.card_le_card_of_injective f hinj
    _ = S.toFinset.card := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_coe _
    _ ≤ S.length := List.toFinset_card_le _

/-- Check `(el7 u)^m = z7` on packed matrices. -/
@[expose] noncomputable def powOK (u m : ℕ) : Bool :=
  strictF (Wm u) fun Z => Nat.beq (powB ThS.c ThS.rm ThS.ONE Z m 6) W.Z7

theorem rep_pow_eq (u m : ℕ) (hu : u < 1176) (hpow : powOK u m = true) (hm : m < 64) :
    el7 u ^ m = z7 := by
  obtain ⟨-, -, -, hk⟩ := KernelThCent.fwd_mats
  unfold powOK at hpow
  rw [strictF_eq] at hpow
  apply mat_inj
  rw [mat_pow, el7_mat' u hu, mat_z7', ← pkMat_powB hk _ _ 6 (by omega),
    Nat.eq_of_beq_eq_true hpow]

/-- **Centraliser bound for the element `el7 u`** from the three kernel checks. -/
theorem card_centralizer_el7_le (u m : ℕ) (hu : u < 1176) (hm : m < 64)
    (hpow : powOK u m = true) (S : List ℕ) (hchk : ∀ k < 24, chkR u S k = true) :
    Nat.card (Subgroup.centralizer ({el7 u} : Set J)) ≤ S.length := by
  refine card_centralizer_le_of_cover (el7_mat' u hu) (rep_pow_eq u m hu hpow hm) ?_
  refine cover_of_chk fun k hk => ?_
  have := hchk k hk
  unfold chkR at this
  rwa [strictF_eq] at this

end CFSG.LeanEval.Ore.Th7
