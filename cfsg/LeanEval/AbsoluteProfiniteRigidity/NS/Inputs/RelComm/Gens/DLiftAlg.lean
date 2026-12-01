module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Tactic.Group

/-! # GENS: D-lifting, the algebra of twist products

`tw m y = m⁻¹ y m y⁻¹` (the element `y^m y⁻¹`), and `TwP y m = ∏ᵢ ∏ₖ tw (m i k) (y i)`.
If `D = ⨆ₜ M t` is a product of pairwise commuting normal subgroups, and each `M t` consists
of products of `c` twists `tw m (y (a t))` with `m ∈ M t`, then every `h ∈ D` is a `TwP y m` with
`m i k ∈ D`: the twists belonging to the same `y i` are merged (`tw_mul`). -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

variable {Q : Type u} [Group Q]

/-- `tw m y = m⁻¹ y m y⁻¹`. -/
def tw (m y : Q) : Q := m⁻¹ * y * m * y⁻¹

theorem tw_one (y : Q) : tw 1 y = 1 := by simp [tw]

theorem tw_mem (A : Subgroup Q) [A.Normal] {m : Q} (hm : m ∈ A) (y : Q) : tw m y ∈ A := by
  have h := Subgroup.Normal.conj_mem ‹A.Normal› m hm y
  have e : tw m y = m⁻¹ * (y * m * y⁻¹) := by simp [tw, mul_assoc]
  rw [e]; exact A.mul_mem (A.inv_mem hm) h

theorem tw_mul {A B : Subgroup Q} [A.Normal] [B.Normal]
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) {a b : Q} (ha : a ∈ A) (hb : b ∈ B) (y : Q) :
    tw (a * b) y = tw a y * tw b y := by
  have hu : tw a y * b⁻¹ = b⁻¹ * tw a y := hAB _ (tw_mem A ha y) _ (B.inv_mem hb)
  calc tw (a * b) y = b⁻¹ * tw a y * (y * b * y⁻¹) := by simp only [tw]; group
    _ = tw a y * b⁻¹ * (y * b * y⁻¹) := by rw [hu]
    _ = tw a y * tw b y := by simp only [tw]; group

theorem prodFin_mem_sub (H : Subgroup Q) {n : ℕ} (f : Fin n → Q) (h : ∀ i, f i ∈ H) :
    prodFin f ∈ H :=
  list_prod_mem fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact h i

theorem prodFin_succ_eq {n : ℕ} (f : Fin (n + 1) → Q) :
    prodFin f = f 0 * prodFin (fun i : Fin n => f i.succ) := by
  unfold prodFin
  rw [List.ofFn_succ, List.prod_cons]

theorem prodFin_one_eq {n : ℕ} : prodFin (fun _ : Fin n => (1 : Q)) = 1 := by
  simp [prodFin]

theorem commute_prodFin {n : ℕ} (f : Fin n → Q) (z : Q) (h : ∀ k, f k * z = z * f k) :
    prodFin f * z = z * prodFin f := by
  have : Commute (prodFin f) z := Commute.list_prod_left _ _ fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact h i
  exact this.eq

theorem prodFin_mul_comm : ∀ {n : ℕ} (f g : Fin n → Q), (∀ k l, f k * g l = g l * f k) →
    prodFin (fun k => f k * g k) = prodFin f * prodFin g
  | 0, f, g, _ => by simp [prodFin]
  | n + 1, f, g, h => by
    rw [prodFin_succ_eq, prodFin_succ_eq f, prodFin_succ_eq g,
      prodFin_mul_comm (fun i : Fin n => f i.succ) (fun i : Fin n => g i.succ)
        (fun k l => h _ _)]
    have hc : prodFin (fun i : Fin n => f i.succ) * g 0 = g 0 * prodFin (fun i : Fin n => f i.succ) :=
      commute_prodFin _ _ fun k => h _ _
    calc f 0 * g 0 * (prodFin (fun i : Fin n => f i.succ) * prodFin (fun i : Fin n => g i.succ))
        = f 0 * (g 0 * prodFin (fun i : Fin n => f i.succ)) * prodFin (fun i : Fin n => g i.succ) := by
          simp only [mul_assoc]
      _ = _ := by rw [← hc]; simp only [mul_assoc]

theorem prodFin_eq_single : ∀ {n : ℕ} (g : Fin n → Q) (i0 : Fin n), (∀ i, i ≠ i0 → g i = 1) →
    prodFin g = g i0
  | 0, _, i0, _ => i0.elim0
  | n + 1, g, i0, h => by
    rw [prodFin_succ_eq]
    induction i0 using Fin.cases with
    | zero =>
      have : (fun i : Fin n => g i.succ) = fun _ => 1 :=
        funext fun i => h _ (Fin.succ_ne_zero i)
      rw [this, prodFin_one_eq, mul_one]
    | succ j =>
      rw [h 0 (Fin.succ_ne_zero j).symm, one_mul]
      exact prodFin_eq_single (fun i : Fin n => g i.succ) j fun i hi =>
        h _ fun e => hi (Fin.succ_injective _ e)

/-- The merged product of twists. -/
def TwP {r c : ℕ} (y : Fin r → Q) (m : Fin r → Fin c → Q) : Q :=
  prodFin fun i => prodFin fun k => tw (m i k) (y i)

theorem TwP_one {r c : ℕ} (y : Fin r → Q) : TwP (c := c) y (fun _ _ => 1) = 1 := by
  simp [TwP, tw_one, prodFin_one_eq]

theorem TwP_mul {r c : ℕ} {A B : Subgroup Q} [A.Normal] [B.Normal]
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) (y : Fin r → Q) (m n : Fin r → Fin c → Q)
    (hm : ∀ i k, m i k ∈ A) (hn : ∀ i k, n i k ∈ B) :
    TwP y (fun i k => m i k * n i k) = TwP y m * TwP y n := by
  unfold TwP
  have h1 : ∀ i, prodFin (fun k => tw (m i k * n i k) (y i)) =
      prodFin (fun k => tw (m i k) (y i)) * prodFin (fun k => tw (n i k) (y i)) := by
    intro i
    simp only [tw_mul hAB (hm i _) (hn i _)]
    exact prodFin_mul_comm _ _ fun k l => hAB _ (tw_mem A (hm i k) _) _ (tw_mem B (hn i l) _)
  simp only [h1]
  exact prodFin_mul_comm _ _ fun i j => hAB _ (prodFin_mem_sub A _ fun k => tw_mem A (hm i k) _)
    _ (prodFin_mem_sub B _ fun k => tw_mem B (hn j k) _)

theorem TwP_single {r c : ℕ} (y : Fin r → Q) (i0 : Fin r) (n : Fin c → Q) :
    TwP y (fun i k => if i = i0 then n k else 1) = prodFin fun k => tw (n k) (y i0) := by
  unfold TwP
  rw [prodFin_eq_single _ i0]
  · simp
  · intro i hi
    simp [hi, tw_one, prodFin_one_eq]

theorem exists_TwP_of_iSup {n r c : ℕ} (M : Fin n → Subgroup Q) (hN : ∀ t, (M t).Normal)
    (hcomm : ∀ s t, s ≠ t → ∀ a ∈ M s, ∀ b ∈ M t, a * b = b * a)
    (y : Fin r → Q) (a : Fin n → Fin r)
    (hB : ∀ t, ∀ h ∈ M t, ∃ m : Fin c → Q, (∀ k, m k ∈ M t) ∧
      h = prodFin fun k => tw (m k) (y (a t))) :
    ∀ h ∈ ⨆ t, M t, ∃ m : Fin r → Fin c → Q, (∀ i k, m i k ∈ ⨆ t, M t) ∧ h = TwP y m := by
  classical
  have key : ∀ F : Finset (Fin n), ∀ h ∈ ⨆ t ∈ F, M t, ∃ m : Fin r → Fin c → Q,
      (∀ i k, m i k ∈ ⨆ t ∈ F, M t) ∧ h = TwP y m := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro h hh
      simp only [Finset.notMem_empty, iSup_false, iSup_bot, Subgroup.mem_bot] at hh
      exact ⟨fun _ _ => 1, fun _ _ => by simp, by rw [hh, TwP_one]⟩
    | insert s F hs ih =>
      intro h hh
      rw [Finset.iSup_insert] at hh
      haveI : (M s).Normal := hN s
      haveI : (⨆ t ∈ F, M t).Normal :=
        Subgroup.biSup_normal _ _ fun t _ => hN t
      obtain ⟨b, hb, a', ha', rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hh
      obtain ⟨m, hm, ha''⟩ := ih a' ha'
      obtain ⟨n', hn', hb'⟩ := hB s b hb
      have hAB : ∀ z ∈ M s, ∀ x ∈ (⨆ t ∈ F, M t), z * x = x * z := by
        intro z hz x hx
        have : (⨆ t ∈ F, M t) ≤ Subgroup.centralizer (M s : Set Q) :=
          iSup₂_le fun t ht x hx z hz =>
            (hcomm t s (fun e => hs (e ▸ ht)) x hx z hz).symm
        exact Subgroup.mem_centralizer_iff.1 (this hx) z hz
      refine ⟨fun i k => (if i = a s then n' k else 1) * m i k, fun i k => ?_, ?_⟩
      · rw [Finset.iSup_insert]
        refine Subgroup.mul_mem_sup ?_ (hm i k)
        split_ifs
        · exact hn' k
        · exact (M s).one_mem
      · rw [TwP_mul (A := M s) (B := ⨆ t ∈ F, M t) hAB y _ m
          (fun i k => by split_ifs; exacts [hn' k, (M s).one_mem]) hm, TwP_single, ← hb', ← ha'']
  intro h hh
  have := key Finset.univ h (by simpa using hh)
  simpa using this

end NikolovSegal.RelComm
