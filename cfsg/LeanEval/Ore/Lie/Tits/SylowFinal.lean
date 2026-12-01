module

public import LeanEval.Ore.Lie.Tits.SylowChk
public import LeanEval.Ore.Lie.Tits.SylowLines
public import LeanEval.Ore.Lie.Tits.SylowP13
public import LeanEval.Ore.Lie.Tits.SylowP5
public import LeanEval.Ore.Lie.Tits.SylowP3
public import LeanEval.Ore.Lie.Tits.SylowP13L
public import LeanEval.Ore.Lie.Tits.SylowP3L
public import CFSG.Sporadic.Schreier.TitsDAction

/-!
# Tits group: Sylow subgroups, final assembly

Combines the checked tables into the existence of subgroups `P` of `titsD` of orders `27`
(`cert_three_proof`) and `13` (`cert_thirteen_proof`) with the commutator and
fixed-point properties established by the checkers (`sylow_gen`, `sylow_fix`).
-/

public noncomputable section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Tits.Sylow

open CFSG.Sporadic.Schreier.Tits CFSG.KC.Enum CFSG.KS.Raw CFSG.KS.SporSch CFSG.LeanEval.Ore.Tits.Kern CertificateChecks.KernelSporSch CertificateChecks.KernelSporSch.TitsAbel

/-- a finite subgroup given by a table: all properties of its elements are per-index. -/
theorem sylow_gen {k : Nat} {W : List (List Int)} {XL M I : List Nat} {Wa Wb : List (List Int)}
    {c : Nat} {cl : Nat}
    (h : finSubOK k W XL M I = true) (h0 : nthW W 0 = []) (hk : 0 < k)
    (hcomm : allN k (fun i => commP (nthN XL i) (nthW Wa i) (nthW Wb i)) = true)
    (hfix : allN k (fun i => Bool.rec (motive := fun _ => Bool)
      (Nat.beq (cntK 1755 (fun p => Nat.beq (pgR (nthN XL i) p) p)) c) true (Nat.beq i 0)) = true)
    (hline : lineChk k W cl = true) :
    ∃ P : Subgroup titsD, Nat.card P = k ∧
      (∀ g ∈ P, g ∈ commutatorSet titsD) ∧
      (∀ g ∈ P, g ≠ 1 → Nat.card {p : Fin 1755 // (g : Equiv.Perm (Fin 1755)) p = p} = c ∧
        Nat.card {l : Fin 2925 // titsDLineAct g l = l} = cl) := by
  obtain ⟨P, hcard, hmem⟩ := finSub_sound h h0 hk
  refine ⟨P, hcard, fun g hg => ?_, fun g hg hg1 => ?_⟩
  · obtain ⟨i, hi, hgi⟩ := (hmem g).1 hg
    obtain ⟨x, hx, y, hy, hxy⟩ := comm_all h hcomm i hi
    exact Kern.mem_commSet_of_perm' ⟨x, hx, y, hy, hgi.trans hxy⟩
  · obtain ⟨i, hi, hgi⟩ := (hmem g).1 hg
    have hi0 : i ≠ 0 := by
      rintro rfl
      apply hg1
      apply Subtype.ext
      rw [hgi]
      show wordIn 13 titsT (nthW W 0) = 1
      rw [h0]
      rfl
    have hgE : g = ⟨wordIn 13 titsT (nthW W i), wordIn_titsT_mem_titsD _⟩ := Subtype.ext hgi
    refine ⟨?_, ?_⟩
    · rw [hgi]
      exact fix_all h hfix i hi hi0
    · rw [hgE]
      exact line_all hline i hi hi0


theorem sylow_fix {k : Nat} {W : List (List Int)} {XL M I : List Nat} {c : Nat}
    (h : finSubOK k W XL M I = true) (h0 : nthW W 0 = []) (hk : 0 < k)
    (hfix : allN k (fun i => Bool.rec (motive := fun _ => Bool)
      (Nat.beq (cntK 1755 (fun p => Nat.beq (pgR (nthN XL i) p) p)) c) true (Nat.beq i 0)) = true) :
    ∃ P : Subgroup titsD, Nat.card P = k ∧
      ∀ g ∈ P, g ≠ 1 → Nat.card {p : Fin 1755 // (g : Equiv.Perm (Fin 1755)) p = p} = c := by
  obtain ⟨P, hcard, hmem⟩ := finSub_sound h h0 hk
  refine ⟨P, hcard, fun g hg hg1 => ?_⟩
  obtain ⟨i, hi, hgi⟩ := (hmem g).1 hg
  have hi0 : i ≠ 0 := by
    rintro rfl
    apply hg1
    apply Subtype.ext
    rw [hgi]
    show wordIn 13 titsT (nthW W 0) = 1
    rw [h0]
    rfl
  rw [hgi]
  exact fix_all h hfix i hi hi0

theorem fpf_of_card_zero {α : Type*} [Finite α] {f : α → α} (h : Nat.card {a // f a = a} = 0) :
    ∀ a, f a ≠ a := by
  intro a ha
  have : Nonempty {a // f a = a} := ⟨⟨a, ha⟩⟩
  have := Nat.card_pos (α := {a // f a = a})
  omega

theorem cert_three_proof : ∃ P : Subgroup titsD, Nat.card P = 27 ∧
    (∀ g ∈ P, g ∈ commutatorSet titsD) ∧
    (∀ g ∈ P, g ≠ 1 → (∀ i : Fin 1755, (g : Equiv.Perm (Fin 1755)) i ≠ i) ∧
      Nat.card {l : Fin 2925 // titsDLineAct g l = l} = 9) := by
  obtain ⟨P, hc, hcomm, hprop⟩ := sylow_gen (cl := 9) P3.chk (by rfl) (by decide) P3.chkComm
    P3.chkFix P3L.chkLine
  refine ⟨P, hc, hcomm, fun g hg hg1 => ?_⟩
  obtain ⟨h1, h2⟩ := hprop g hg hg1
  exact ⟨fpf_of_card_zero h1, h2⟩

theorem cert_thirteen_proof : ∃ P : Subgroup titsD, Nat.card P = 13 ∧
    (∀ g ∈ P, g ∈ commutatorSet titsD) ∧
    (∀ g ∈ P, g ≠ 1 → (∀ i : Fin 1755, (g : Equiv.Perm (Fin 1755)) i ≠ i) ∧
      ∀ l : Fin 2925, titsDLineAct g l ≠ l) := by
  obtain ⟨P, hc, hcomm, hprop⟩ := sylow_gen (cl := 0) P13.chk (by rfl) (by decide) P13.chkComm
    P13.chkFix P13L.chkLine
  refine ⟨P, hc, hcomm, fun g hg hg1 => ?_⟩
  obtain ⟨h1, h2⟩ := hprop g hg hg1
  exact ⟨fpf_of_card_zero h1, fpf_of_card_zero h2⟩

theorem cert_five_proof : ∃ P : Subgroup titsD, Nat.card P = 25 ∧
    ∀ g ∈ P, g ≠ 1 → Nat.card {i : Fin 1755 // (g : Equiv.Perm (Fin 1755)) i = i} = 5 :=
  sylow_fix P5.chk (by rfl) (by decide) P5.chkFix

end CFSG.LeanEval.Ore.Tits.Sylow
