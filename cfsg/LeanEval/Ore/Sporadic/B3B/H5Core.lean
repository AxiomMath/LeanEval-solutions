module

public import LeanEval.Ore.Sporadic.B3B.H5Count

/-!
# H5a: the total map `ψ : G → Mod` on `C = C_G(t)` and its basic properties
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

variable {G : Type*} [Group G] [Finite G]

namespace ConjData

variable (D : ConjData G)

/-- `ψ g` : the element of `Mod` by which `g` acts (junk outside `Act`) -/
@[expose] noncomputable def psi (g : G) : Mod := by
  classical exact if h : ∃ X, D.Acts g X then Classical.choose h else 1

theorem psi_eq {g : G} {X : Mod} (h : D.Acts g X) : D.psi g = X := by
  classical
  have h' : ∃ X, D.Acts g X := ⟨X, h⟩
  unfold psi
  rw [dif_pos h']
  exact ConjData.Acts.unique (Classical.choose_spec h') h

theorem acts_psi {g : G} (hg : g ∈ D.Act) : D.Acts g (D.psi g) := by
  obtain ⟨X, hX⟩ := hg
  rw [D.psi_eq hX]; exact hX

theorem mem_Act_iff {g : G} : g ∈ D.Act ↔ ∃ X, D.Acts g X := Iff.rfl

theorem psi_mul {g h : G} (hg : g ∈ D.Act) (hh : h ∈ D.Act) : D.psi (g * h) = D.psi g * D.psi h :=
  D.psi_eq (ConjData.Acts.mul (D.acts_psi hg) (D.acts_psi hh))

theorem psi_one : D.psi 1 = 1 := D.psi_eq D.acts_one

theorem psi_inv {g : G} (hg : g ∈ D.Act) : D.psi g⁻¹ = (D.psi g)⁻¹ :=
  D.psi_eq (ConjData.Acts.inv (D.acts_psi hg))

theorem psi_pow {g : G} (hg : g ∈ D.Act) (n : ℕ) : D.psi (g ^ n) = (D.psi g) ^ n := by
  induction n with
  | zero => simp [D.psi_one]
  | succ n ih => rw [pow_succ, D.psi_mul (D.Act.pow_mem hg n) hg, ih, pow_succ]

theorem psi_phi (x : Heis frmA) : D.psi (D.φ x) = ⟨x.v, 1⟩ := D.psi_eq (D.acts_phi x)

theorem psi_t : D.psi D.t = 1 := D.psi_eq D.t_acts

theorem psi_conj {g c : G} (hg : g ∈ D.Act) (hc : c ∈ D.Act) :
    D.psi (c * g * c⁻¹) = D.psi c * D.psi g * (D.psi c)⁻¹ := by
  rw [D.psi_mul (D.Act.mul_mem hc hg) (D.Act.inv_mem hc), D.psi_mul hc hg, D.psi_inv hc]

end ConjData

/-- the setup after counting: `C = Act`, `ker ψ = ⟨t⟩` -/
structure Setup (D : ConjData G) : Prop where
  act_eq : D.Act = Subgroup.centralizer ({D.t} : Set G)
  ker : ∀ g ∈ D.Act, D.psi g = 1 ↔ g ∈ Subgroup.zpowers D.t

theorem Setup.mk' (D : ConjData G) (hC : Nat.card (Subgroup.centralizer ({D.t} : Set G)) ≤ 65303470080)
    (hSge : 3317760 ≤ Nat.card S) : Setup D ∧ Nat.card S = 3317760 := by
  obtain ⟨h1, h2, h3, -⟩ := D.count hC hSge
  refine ⟨⟨h1, fun g hg => ?_⟩, h2⟩
  have := h3 ⟨g, hg⟩
  rw [← this]
  have e : D.Psi ⟨g, hg⟩ = D.psi g := D.psi_eq (D.Psi_acts ⟨g, hg⟩) |>.symm
  rw [e]

theorem card_cent_eq (D : ConjData G) (hC : Nat.card (Subgroup.centralizer ({D.t} : Set G)) ≤ 65303470080)
    (hSge : 3317760 ≤ Nat.card S) : Nat.card (Subgroup.centralizer ({D.t} : Set G)) = 65303470080 :=
  (D.count hC hSge).2.2.2

namespace Setup

variable {D : ConjData G} (hD : Setup D)

include hD

theorem mem_C {g : G} : g ∈ D.Act ↔ g ∈ Subgroup.centralizer ({D.t} : Set G) := by rw [hD.act_eq]

theorem psi_surj (X : Mod) : ∃ g ∈ D.Act, D.psi g = X := by
  obtain ⟨c, hc⟩ := D.exists_acts_all X
  exact ⟨c, ⟨X, hc⟩, D.psi_eq hc⟩

end Setup

end CFSG.LeanEval.Ore.B3B
