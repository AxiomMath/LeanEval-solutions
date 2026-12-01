module

public import LeanEval.Ore.Sporadic.Fi24D.Eval
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMThreeAFi24
public import Certificates.Kernel.Sporadic.Fi24Br.Rels

/-!
# J3A: the link between the matrices `kmJ k` and the chain letters of `Fi24'`

The 26 chain letters `gs j`, `(gs j)⁻¹` (`Fi24.gs`) are given matrix codes `L l` (data); the Boolean checks
`okV`, `okI`, `okW`, `okImg` (kernel) say that the codes are valid, mutually inverse, follow the chain program
and that the chain words `imgWord k` multiply to the stored matrices `RB (k+1)`.
-/

public section

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

namespace CFSG.LeanEval.Ore.J3A

open CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three CFSG.KD.BrFi24 CFSG.KS.Mat3
  CertificateChecks.KernelSpor.Fi24Rels

/-- the code of the letter `z` of a chain word -/
@[expose] noncomputable def letCode (L : ℕ → ℕ) (z : ℤ) : ℕ :=
  if z.natAbs ≤ 2 then (if z = 1 then L 0 else if z = -1 then L 1 else if z = 2 then L 2 else L 3)
  else if 0 < z then L (2 * (z.natAbs - 3)) else L (2 * (z.natAbs - 3) + 1)

/-- code of the product of the letters of a chain word -/
@[expose] noncomputable def wcode (L : ℕ → ℕ) (w : List ℤ) : ℕ := w.foldr (fun z acc => MUL (letCode L z) acc) ONE

/-- code of the product of the letters `L l` -/
@[expose] noncomputable def wcodeL (L : ℕ → ℕ) (w : List ℕ) : ℕ := w.foldr (fun l acc => MUL (L l) acc) ONE

/-- all 26 codes are valid -/
@[expose] noncomputable def okV (L : ℕ → ℕ) : Bool := (List.range 26).all fun l => VLD (L l)

/-- `L (2j+1)` is the inverse of `L (2j)` -/
@[expose] noncomputable def okI (L : ℕ → ℕ) : Bool :=
  (List.range 13).all fun j => Nat.beq (MUL (L (2 * j)) (L (2 * j + 1))) ONE

/-- the program word `j` multiplies to `L (2j)` -/
@[expose] noncomputable def okW (L : ℕ → ℕ) (j : ℕ) : Bool :=
  Nat.beq (wcode L (CFSG.Sporadic.Fi24.Native.chainWords ())[j]!) (L (2 * j)) &&
    (CFSG.Sporadic.Fi24.Native.chainWords ())[j]!.all fun z => decide (z.natAbs ≤ 2 ∨ z.natAbs < j + 3)

/-- the word `w` in the chain letters multiplies to the stored matrix `RB (k+1)` -/
@[expose] noncomputable def okImg (L : ℕ → ℕ) (w : List ℕ) (k : ℕ) : Bool :=
  Nat.beq (wcodeL L w) (RB (k + 1))

@[expose] noncomputable def matHom : J →* Matrix (Fin 781) (Fin 781) (ZMod 3) :=
  (Units.coeHom (Matrix (Fin 781) (Fin 781) (ZMod 3))).comp J.subtype

theorem matHom_apply (g : J) : matHom g = mat g := rfl

theorem Q_of_vld {x : ℕ} (h : VLD x = true) : Canon3 609961 x := hs.vld_q x h

theorem wcodeL_nil (L : ℕ → ℕ) : wcodeL L [] = ONE := by
  unfold wcodeL
  rw [List.foldr_nil]

theorem wcodeL_cons (L : ℕ → ℕ) (l : ℕ) (w : List ℕ) : wcodeL L (l :: w) = MUL (L l) (wcodeL L w) := by
  unfold wcodeL
  rw [List.foldr_cons]

theorem wcode_nil (L : ℕ → ℕ) : wcode L [] = ONE := by
  unfold wcode
  rw [List.foldr_nil]

theorem wcode_cons (L : ℕ → ℕ) (z : ℤ) (w : List ℤ) : wcode L (z :: w) = MUL (letCode L z) (wcode L w) := by
  unfold wcode
  rw [List.foldr_cons]

theorem wcodeL_spec {L : ℕ → ℕ} (hQ : ∀ l < 26, Canon3 609961 (L l)) :
    ∀ w : List ℕ, (∀ l ∈ w, l < 26) → Canon3 609961 (wcodeL L w) ∧
      mat3 781 609961 (wcodeL L w) = (w.map fun l => mat3 781 609961 (L l)).prod
  | [], _ => by
    rw [wcodeL_nil, List.map_nil, List.prod_nil]
    exact ⟨hs.one_q, hs.one_mt⟩
  | l :: w, h => by
    have hw := wcodeL_spec hQ w (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hl : l < 26 := h l List.mem_cons_self
    obtain ⟨h1, h2⟩ := hs.mul_sound (L l) (wcodeL L w) (hQ l hl) hw.1
    rw [wcodeL_cons, List.map_cons, List.prod_cons]
    refine ⟨h1, ?_⟩
    rw [h2, hw.2]

theorem wcode_spec {L : ℕ → ℕ} (hQ : ∀ l < 26, Canon3 609961 (L l)) :
    ∀ w : List ℤ, (∀ z ∈ w, z.natAbs ≤ 2 ∨ 2 * (z.natAbs - 3) + 1 < 26) →
    Canon3 609961 (wcode L w) ∧
      mat3 781 609961 (wcode L w) = (w.map fun z => mat3 781 609961 (letCode L z)).prod
  | [], _ => by
    rw [wcode_nil, List.map_nil, List.prod_nil]
    exact ⟨hs.one_q, hs.one_mt⟩
  | z :: w, hz => by
    have hw := wcode_spec hQ w (fun x hx => hz x (List.mem_cons_of_mem _ hx))
    have hLz : Canon3 609961 (letCode L z) := by
      have := hz z List.mem_cons_self
      unfold letCode
      split_ifs
      · exact hQ 0 (by norm_num)
      · exact hQ 1 (by norm_num)
      · exact hQ 2 (by norm_num)
      · exact hQ 3 (by norm_num)
      · exact hQ _ (by rcases this with h | h <;> omega)
      · exact hQ _ (by rcases this with h | h <;> omega)
    obtain ⟨h1, h2⟩ := hs.mul_sound (letCode L z) (wcode L w) hLz hw.1
    rw [wcode_cons, List.map_cons, List.prod_cons]
    refine ⟨h1, ?_⟩
    rw [h2, hw.2]

end CFSG.LeanEval.Ore.J3A
