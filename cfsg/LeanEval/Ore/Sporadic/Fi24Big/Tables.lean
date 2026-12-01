module

public import LeanEval.Ore.Sporadic.Fi24Big.Model
public import LeanEval.Ore.Sporadic.CertKitBig.Trees

/-!
# Fi24' × CertKitBig: relabelled group, letter tables and Schreier trees

CertKitBig wants the base points to be `0, …, 5`; the corpus chain base is
`[0, 305530, 5604, 221549, 266275, 186844]`.  A relabelling `π` (with `π (chainBase i) = i`) conjugates
the model: `Gp' = π Gp π⁻¹`.  The data (letter tables, trees) live in the relabelled coordinates and
are tied to the corpus by *one-time agreement hypotheses* (`h_letter`), so that the generator may
use any compact format.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native
  CFSG.Perm CFSG.Perm.Native CFSG.Sporadic.Fi24.Native

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- the relabelled group `π Gp π⁻¹` -/
@[expose] def GpR (π : Perm (Fin 306936)) : Subgroup (Perm (Fin 306936)) :=
  Gp.map (MulAut.conj π).toMonoidHom

theorem mem_GpR_iff (π : Perm (Fin 306936)) (x : Perm (Fin 306936)) :
    x ∈ GpR π ↔ ∃ g : J, π * ρ g * π⁻¹ = x := by
  unfold GpR
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨g, rfl⟩ := (mem_Gp_iff y).1 hy
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨ρ g, ρ_mem_Gp g, rfl⟩

theorem card_GpR (π : Perm (Fin 306936)) : Nat.card (GpR π) = 1255205709190661721292800 := by
  rw [← card_Gp]
  exact (Nat.card_congr (Subgroup.equivMapOfInjective Gp (MulAut.conj π).toMonoidHom
    (MulAut.conj π).injective).symm.toEquiv)

/-- the letter `l` as a group element -/
@[expose] noncomputable def letG (l : ℕ) : J := pairG gs l

theorem letters_rep {l : ℕ} (hl : l < 26) {x : ℕ} (hx : x < 306936) :
    ap CFSG.Sporadic.Fi24.letters[l]! x = idx 306936 (letG l) x := by
  have hl' : l < CFSG.Sporadic.Fi24.letters.size := by rw [core_facts.letters_size]; exact hl
  exact rep_pairG_all l hl' x hx

theorem letG_inv (l : ℕ) : letG (invL l) = (letG l)⁻¹ := pairG_invL gs l

/-- the involution `tPerm` (conjugation by the outer transposition `tR`) on `ℕ` -/
@[expose] def tNat (k : ℕ) : ℕ := if h : k < 306936 then (tPerm ⟨k, h⟩).val else k

/-- The compact data, with one-time agreement hypotheses against the corpus. -/
structure Fi24Tables where
  π : Perm (Fin 306936)
  /-- the relabelling sends the corpus chain base to `0, …, 5` -/
  hπ : ∀ i < 6, app π (CFSG.Sporadic.Fi24.Native.chainBase[i]!) = i
  Lt : ℕ → ℕ → ℕ
  cnt : ℕ → ℕ
  par : ℕ → ℕ → ℕ
  lab : ℕ → ℕ → ℕ
  pos : ℕ → ℕ → ℕ
  /-- the letter tables, in relabelled coordinates -/
  h_letter : ∀ l < 26, ∀ x < 306936,
    Lt l x = app π (ap CFSG.Sporadic.Fi24.letters[l]! (app π⁻¹ x))
  hcnt : ∀ i < 6, cnt i = [306936, 275264, 218400, 93312, 243, 3][i]!
  /-- the involution `D₀` (the action of the outer involution `tR`), relabelled -/
  D0 : ℕ → ℕ
  h_D0 : ∀ r < 306936, D0 r = app π (tNat (app π⁻¹ r))

namespace Fi24Tables

variable (T : Fi24Tables)

/-- the tree data of the tables -/
@[expose] def tree : TreeData 306936 6 where
  nl := 26
  Lt := T.Lt
  Li := fun l x => T.Lt (invL l) x
  cnt := T.cnt
  par := T.par
  lab := T.lab

theorem letters_mem (l : ℕ) (hl : l < 26) :
    ∃ σ ∈ GpR T.π, (∀ p < 306936, T.Lt l p = app σ p) ∧
      (∀ p < 306936, T.Lt (invL l) p = app σ⁻¹ p) := by
  have hl2 : invL l < 26 := invL_lt (s := 26) (by norm_num) hl
  refine ⟨T.π * ρ (letG l) * T.π⁻¹, (mem_GpR_iff T.π _).2 ⟨_, rfl⟩, fun p hp => ?_, fun p hp => ?_⟩
  · rw [T.h_letter l hl p hp, letters_rep hl (app_lt _ hp), app_mul, app_mul,
      app_ρ _ (app_lt _ hp)]
  · rw [T.h_letter _ hl2 p hp, letters_rep hl2 (app_lt _ hp), letG_inv]
    have e : (T.π * ρ (letG l) * T.π⁻¹)⁻¹ = T.π * ρ (letG l)⁻¹ * T.π⁻¹ := by
      rw [map_inv]; group
    rw [e, app_mul, app_mul, app_ρ _ (app_lt _ hp)]

/-- The pointwise (chunkable) checks on the trees. -/
structure Checks : Prop where
  shape : ∀ i < 6, ∀ k < T.cnt i, 0 < k → T.par i k < k ∧ T.lab i k < 26
  fixC : ∀ i < 6, ∀ k < T.cnt i, ∀ j < i, T.tree.tev i k j = j
  posC : ∀ i < 6, ∀ k < T.cnt i, T.pos i (T.tree.tev i k i) = k

variable {T}

theorem treeFacts (C : T.Checks) : TreeFacts (GpR T.π) 6 T.tree :=
  ⟨fun l hl => T.letters_mem l hl, C.shape⟩

theorem prodC_eq : prodC T.cnt 0 6 = 1255205709190661721292800 := by
  simp only [prodC, T.hcnt 0 (by norm_num), T.hcnt 1 (by norm_num), T.hcnt 2 (by norm_num),
    T.hcnt 3 (by norm_num), T.hcnt 4 (by norm_num), T.hcnt 5 (by norm_num)]
  norm_num

/-- **Chain facts** for the relabelled group: cover, base, order. -/
theorem chain (C : T.Checks) :
    (∀ i < 6, ∀ x ∈ GpR T.π, (∀ j < i, app x j = j) →
      ∃ k < T.cnt i, (∀ j < i, app (T.tree.tau (GpR T.π) i k) j = j) ∧
        app (T.tree.tau (GpR T.π) i k) i = app x i) ∧
    (∀ x ∈ GpR T.π, (∀ j < 6, app x j = j) → x = 1) ∧
    Nat.card (GpR T.π) = prodC T.cnt 0 6 :=
  trees_chain T.tree (treeFacts C) (by norm_num) C.fixC T.pos C.posC
    (by show Nat.card (GpR T.π) ≤ prodC T.cnt 0 6
        rw [prodC_eq, card_GpR])

end Fi24Tables

/-- fuel independence of the pointwise tree evaluation (under the shape condition) -/
theorem tree_tevF_eq {n m : ℕ} (D : TreeData n m) (i : ℕ)
    (hs : ∀ k < D.cnt i, 0 < k → D.par i k < k) :
    ∀ k, k < D.cnt i → ∀ f, k ≤ f → ∀ x, D.tevF i f k x = D.tev i k x := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk f hkf x
    by_cases h0 : k = 0
    · subst h0
      cases f <;> simp [TreeData.tevF, TreeData.tev]
    · have hp := hs k hk (by omega)
      have step : ∀ f, k ≤ f → D.tevF i f k x = D.Lt (D.lab i k) (D.tev i (D.par i k) x) := by
        intro f hf
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        simp only [TreeData.tevF, h0, if_false]
        rw [ih _ hp (by omega) f' (by omega) x]
      rw [step f hkf]
      unfold TreeData.tev
      rw [step k le_rfl]
      rfl

theorem tree_tev_zero {n m : ℕ} (D : TreeData n m) (i x : ℕ) : D.tev i 0 x = x := rfl

theorem tree_tev_pos {n m : ℕ} (D : TreeData n m) (i : ℕ)
    (hs : ∀ k < D.cnt i, 0 < k → D.par i k < k) {k : ℕ} (hk : k < D.cnt i) (h0 : 0 < k) (x : ℕ) :
    D.tev i k x = D.Lt (D.lab i k) (D.tev i (D.par i k) x) := by
  have hp := hs k hk h0
  have e := tree_tevF_eq D i hs (D.par i k) (by omega) (k - 1) (by omega) x
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold TreeData.tev
  simp only [TreeData.tevF, Nat.succ_ne_zero, if_false]
  rw [Nat.add_sub_cancel] at e
  rw [e]
  rfl

namespace Fi24Tables

variable {T : Fi24Tables}

/-- `τ_{i,k}(i)`, the node point of the tree -/
@[expose] def PT (T : Fi24Tables) (i k : ℕ) : ℕ := T.tree.tev i k i

theorem Checks.ptRoot (C : T.Checks) (i : ℕ) (_ : i < 6) : T.PT i 0 = i := rfl

theorem Checks.tev_pos (C : T.Checks) {i : ℕ} (hi : i < 6) {k : ℕ} (hk : k < T.cnt i) (h0 : 0 < k)
    (x : ℕ) : T.tree.tev i k x = T.Lt (T.lab i k) (T.tree.tev i (T.par i k) x) :=
  tree_tev_pos T.tree i (fun k hk h0 => (C.shape i hi k hk h0).1) hk h0 x

theorem Checks.ptStep (C : T.Checks) (i : ℕ) (hi : i < 6) (k : ℕ) (hk : k < T.cnt i) (h0 : 0 < k) :
    T.PT i k = T.Lt (T.lab i k) (T.PT i (T.par i k)) :=
  C.tev_pos hi hk h0 i

theorem Checks.fixl (C : T.Checks) (i : ℕ) (hi : i < 6) (k : ℕ) (hk : k < T.cnt i) (h0 : 0 < k)
    (j : ℕ) (hj : j < i) : T.Lt (T.lab i k) j = j := by
  have h1 := C.fixC i hi k hk j hj
  have hp : T.par i k < T.cnt i := lt_trans (C.shape i hi k hk h0).1 hk
  rw [C.tev_pos hi hk h0, C.fixC i hi _ hp j hj] at h1
  exact h1

theorem Checks.posl (C : T.Checks) (i : ℕ) (hi : i < 6) (k : ℕ) (hk : k < T.cnt i) :
    T.pos i (T.PT i k) = k := C.posC i hi k hk

end Fi24Tables

end CFSG.LeanEval.Ore.Fi24S
