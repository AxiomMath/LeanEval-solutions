module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Statement
import Mathlib.Tactic.Group
import Mathlib.Logic.Equiv.Fin.Basic

/-! # `RelCommBound` from GENS and ABS (node `rc-assemble`; NS12, proof of Theorem `rel`(i))

Apply ABS to the generating tuple `w_{(i,j)} = y_i^{x_ij}` (GENS). Then
`[h, y^x] = x⁻¹ [x h x⁻¹, y] x` and (NS12 Lemma `L1`) for `c, x ∈ H`:
`x⁻¹ [c,y] x = [c x, y] · [y⁻¹ x y, y⁻¹]`, with `y⁻¹ = y_j` by symmetry.  Similarly for
`[h, (y^x)⁻¹]`.  Each ABS factor becomes 4 terms `[·, y_?]`; pad to the `∏_k ∏_i` shape using
`[1, y] = 1`. -/

public section

namespace NikolovSegal.RelComm

universe u

/-- `g` is a product of `n` rounds of twisted commutators `[h, y_i]`, `h ∈ H`. -/
def Rnd {G : Type u} [Group G] (H : Subgroup G) {r : ℕ} (y : Fin r → G) (n : ℕ) (g : G) : Prop :=
  ∃ h : Fin n → Fin r → H,
    g = prodFin fun k => prodFin fun i => (h k i : G)⁻¹ * (y i)⁻¹ * (h k i : G) * y i

section Rnd

variable {G : Type u} [Group G] {H : Subgroup G} {r : ℕ} {y : Fin r → G}

theorem prodFin_zero_rnd (F : Fin 0 → G) : prodFin F = 1 := by simp [prodFin]

theorem prodFin_succ' {n : ℕ} (F : Fin (n + 1) → G) :
    prodFin F = F 0 * prodFin (fun i : Fin n => F i.succ) := by
  simp [prodFin, List.ofFn_succ]

theorem prodFin_one' (n : ℕ) : prodFin (fun _ : Fin n => (1 : G)) = 1 := by
  induction n with
  | zero => exact prodFin_zero_rnd _
  | succ n ih => rw [prodFin_succ', ih, one_mul]

theorem prodFin_add' {n m : ℕ} (F : Fin (n + m) → G) :
    prodFin F = prodFin (fun i : Fin n => F (Fin.castAdd m i)) *
      prodFin (fun j : Fin m => F (Fin.natAdd n j)) := by
  simp only [prodFin]
  rw [List.ofFn_add, List.prod_append]
  rfl

theorem Rnd.mul {n m : ℕ} {g g' : G} (h1 : Rnd H y n g) (h2 : Rnd H y m g') :
    Rnd H y (n + m) (g * g') := by
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, rfl⟩ := h2
  refine ⟨Fin.append a b, ?_⟩
  rw [prodFin_add']
  simp [Fin.append_left, Fin.append_right]

theorem Rnd.one (n : ℕ) : Rnd H y n 1 :=
  ⟨fun _ _ => 1, by
    simp only [OneMemClass.coe_one, inv_one, one_mul, mul_one, inv_mul_cancel, prodFin_one']⟩

theorem Rnd.mono {n m : ℕ} {g : G} (h : Rnd H y n g) (hnm : n ≤ m) : Rnd H y m g := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hnm
  simpa using h.mul (Rnd.one (H := H) (y := y) c)

theorem prodFin_eq_of_eq_one {n : ℕ} (F : Fin n → G) (l : Fin n) (hF : ∀ i, i ≠ l → F i = 1) :
    prodFin F = F l := by
  induction n with
  | zero => exact l.elim0
  | succ n ih =>
    rw [prodFin_succ']
    cases l using Fin.cases with
    | zero =>
      have : prodFin (fun i : Fin n => F i.succ) = 1 := by
        have : (fun i : Fin n => F i.succ) = fun _ => 1 := by
          funext i; exact hF _ (Fin.succ_ne_zero i)
        rw [this]; exact prodFin_one' n
      rw [this, mul_one]
    | succ l =>
      rw [hF 0 (Fin.succ_ne_zero l).symm.symm.symm, one_mul]
      exact ih _ l (fun i hi => hF _ (fun h => hi (Fin.succ_injective _ h)))

theorem Rnd.single (l : Fin r) (t : H) :
    Rnd H y 1 ((t : G)⁻¹ * (y l)⁻¹ * (t : G) * y l) := by
  classical
  refine ⟨fun _ i => if i = l then t else 1, ?_⟩
  rw [prodFin_succ', prodFin_zero_rnd, mul_one]
  rw [prodFin_eq_of_eq_one _ l]
  · simp
  · intro i hi; simp [hi]

theorem Rnd.prod {c : ℕ} : ∀ {n : ℕ} (F : Fin n → G), (∀ i, Rnd H y c (F i)) →
    Rnd H y (n * c) (prodFin F)
  | 0, F, _ => by rw [prodFin_zero_rnd, Nat.zero_mul]; exact Rnd.one 0
  | n + 1, F, hF => by
    rw [prodFin_succ']
    have := (hF 0).mul (Rnd.prod (fun i : Fin n => F i.succ) (fun i => hF _))
    rwa [show (n + 1) * c = c + n * c by rw [Nat.succ_mul, Nat.add_comm]]

theorem Rnd.conj_comm (hN : H.Normal) {l j : Fin r} (hj : y j = (y l)⁻¹) (a x : H) :
    Rnd H y 2 ((a : G)⁻¹ * ((x : G)⁻¹ * y l * x)⁻¹ * (a : G) * ((x : G)⁻¹ * y l * x)) := by
  have h2 : (y l)⁻¹ * (x : G) * y l ∈ H := by
    have := hN.conj_mem (x : G) x.2 (y l)⁻¹
    simpa using this
  have key := (Rnd.single (H := H) (y := y) l (x * a)).mul
    (Rnd.single (H := H) (y := y) j ⟨_, h2⟩)
  convert key using 1
  simp only [hj, Subgroup.coe_mul]
  group

end Rnd

theorem relCommBound_of_gens_abs (hG : GensBound.{u}) (hA : AbsBound.{u}) :
    RelCommBound.{u} := by
  intro r d
  obtain ⟨k, hk⟩ := hG r d
  obtain ⟨f, hf⟩ := hA (r * k)
  refine ⟨f * ((r * k) * 4), ?_⟩
  intro G _ _ s hs hcl H hN hH y hy hHy hcy g hg
  obtain ⟨x, hx⟩ := hk G s hs hcl H hN hH y hHy hcy
  have hcl' : Subgroup.closure (Set.range ((fun p : Fin r × Fin k =>
      ((x p.1 p.2 : G))⁻¹ * y p.1 * (x p.1 p.2 : G)) ∘ finProdFinEquiv.symm)) = ⊤ := by
    rw [finProdFinEquiv.symm.surjective.range_comp]; exact hx
  obtain ⟨a, b, hab⟩ := hf G _ hcl' H hN hH g hg
  rw [hab]
  refine Rnd.prod (c := (r * k) * 4) _ (fun kk => ?_)
  refine Rnd.prod (c := 4) _ (fun i => ?_)
  simp only [Function.comp_apply]
  rcases finProdFinEquiv.symm i with ⟨l, t⟩
  obtain ⟨j, hj⟩ := hy l
  have h1 := Rnd.conj_comm hN hj (a kk i) (x l t)
  have h2 := Rnd.conj_comm hN (y := y) (l := j) (j := l) (by rw [hj, inv_inv]) (b kk i) (x l t)
  have := h1.mul h2
  convert this using 1
  simp only [hj]
  group

end NikolovSegal.RelComm
