module

public import CFSG.Certificates.Kernel.BabyMonster.PcFive.Cover
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group

/-!
# Commutator witnesses in the pc model of a Sylow 5-subgroup of the Baby Monster

Generic (group-agnostic) glue for the explicit table `y = [k·n_w, z]` used in `BFive/Main`:
if `x, q, z` satisfy the polycyclic hypotheses `PcHyp` of the Sylow 5-subgroup `P` of `B` and the
normaliser words `n_j` act on `P` through `alphaV (autAt j)`, then a word `n_w` in the `n_j`
is realised by conjugation by a group element (`exists_conj_word`), and a checked equation
`k · n_w(zi) = y · zi · k` in the model yields `psi y ∈ commutatorSet G` (`comm_of_wit`).
-/

public section

namespace CFSG.KC.BM.PcFive

variable {G : Type*} [Group G] {x : G} {q : Fin 4 → G} {z : G}

/-- the action on the pc model of a product `n_{j₁} n_{j₂} ⋯` of the normaliser words -/
@[expose] def wordA : List ℕ → V6 → V6
  | [], v => v
  | j :: w, v => alphaV (autAt j) (wordA w v)

/-- A word `w` in the normaliser generators acts on the pc model as conjugation by a single group element. -/
theorem exists_conj_word (H : PcHyp x q z) (hφ : phiOK () = true)
    (hN : ∀ j < 3, ∃ g, AutRel x q z g (autAt j)) :
    ∀ w : List ℕ, (∀ j ∈ w, j < 3) →
      ∃ g : G, ∀ v : V6, g * psi x q z v * g⁻¹ = psi x q z (wordA w v)
  | [], _ => ⟨1, fun v => by simp [wordA]⟩
  | j :: w, hw => by
    obtain ⟨g, hx, h0, h1, h2, h3, h5⟩ := hN j (hw j (by simp))
    obtain ⟨g', hg'⟩ := exists_conj_word H hφ hN w (fun i hi => hw i (by simp [hi]))
    refine ⟨g * g', fun v => ?_⟩
    have e := H.conj_alpha hφ hx h0 h1 h2 h3 h5 (wordA w v)
    calc g * g' * psi x q z v * (g * g')⁻¹ = g * (g' * psi x q z v * g'⁻¹) * g⁻¹ := by group
      _ = psi x q z (wordA (j :: w) v) := by rw [hg' v]; exact e

/-- The normaliser-word action preserves reduced pc vectors. -/
theorem wordA_red : ∀ (w : List ℕ) (v : V6), v.red → (wordA w v).red
  | [], v, hv => hv
  | j :: w, v, _ => by unfold wordA alphaV; exact mulV_red _ _

/-- one table entry: `psi y = [psi k · n_w, psi zi]`. -/
theorem comm_of_wit (H : PcHyp x q z) (hφ : phiOK () = true)
    (hN : ∀ j < 3, ∃ g, AutRel x q z g (autAt j)) (w : List ℕ) (hw : ∀ j ∈ w, j < 3)
    (k zi y : ℕ)
    (h : (mulV (dec k) (wordA w (dec zi))).beq (mulV (mulV (dec y) (dec zi)) (dec k)) = true) :
    psi x q z (dec y) ∈ commutatorSet G := by
  obtain ⟨g, hg⟩ := exists_conj_word H hφ hN w hw
  have e := congrArg (psi x q z) (V6.beq_eq h)
  have hA : (wordA w (dec zi)).red := wordA_red w _ (dec_red _)
  rw [← H.psi_mul hφ (dec_red _) hA, ← H.psi_mul hφ (mulV_red _ _) (dec_red _),
    ← H.psi_mul hφ (dec_red _) (dec_red _)] at e
  refine mem_commutatorSet_iff.2 ⟨psi x q z (dec k) * g, psi x q z (dec zi), ?_⟩
  have e2 : psi x q z (dec k) * g * psi x q z (dec zi) * (psi x q z (dec k) * g)⁻¹ =
      psi x q z (dec y) * psi x q z (dec zi) := by
    have : psi x q z (dec k) * g * psi x q z (dec zi) * (psi x q z (dec k) * g)⁻¹ =
        psi x q z (dec k) * (g * psi x q z (dec zi) * g⁻¹) * (psi x q z (dec k))⁻¹ := by group
    rw [this, hg, e]
    group
  simp only [commutatorElement_def]
  calc _ = (psi x q z (dec k) * g * psi x q z (dec zi) * (psi x q z (dec k) * g)⁻¹) *
        (psi x q z (dec zi))⁻¹ := by group
    _ = _ := by rw [e2]; group

end CFSG.KC.BM.PcFive
