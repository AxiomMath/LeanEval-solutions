module

public import LeanEval.Ore.Sporadic.HS.Mat
public import LeanEval.Ore.Sporadic.HS.Data0

/-!
# HS: permutation tables on the 1100 points, coded as natural numbers

A table `F : ℕ` codes the map `x ↦ (F >>> (11 x)) % 2048` on the points `x < 1100`.
`Act g F` says that the group element `g` acts on the points (the vectors `PV x`) as `F`.
-/

public section

namespace CFSG.LeanEval.Ore.HS

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix

/-- Number of points. -/
@[expose] def NP : ℕ := 1100

@[expose] def ev (F x : ℕ) : ℕ := F / 2048 ^ x % 2048

/-- Code the first `n` values of `f` (each `< 2048`). -/
@[expose] def enc (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => enc f n + f n * 2048 ^ n

theorem enc_lt (f : ℕ → ℕ) (hf : ∀ x, f x < 2048) (n : ℕ) : enc f n < 2048 ^ n := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    simp only [enc]
    have h1 : f n + 1 ≤ 2048 := hf n
    calc enc f n + f n * 2048 ^ n < 2048 ^ n + f n * 2048 ^ n := by omega
      _ = (f n + 1) * 2048 ^ n := by ring
      _ ≤ 2048 * 2048 ^ n := Nat.mul_le_mul_right _ h1
      _ = 2048 ^ (n + 1) := by ring

theorem ev_enc (f : ℕ → ℕ) (hf : ∀ x, f x < 2048) :
    ∀ n x, x < n → ev (enc f n) x = f x := by
  intro n
  induction n with
  | zero => intro x hx; omega
  | succ n ih =>
    intro x hx
    simp only [ev, enc]
    have hA := enc_lt f hf n
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hxn | rfl
    · have := ih x hxn
      simp only [ev] at this
      obtain ⟨k, hk⟩ : ∃ k, n = x + 1 + k := ⟨n - x - 1, by omega⟩
      have hpow : 2048 ^ n = 2048 ^ x * (2048 * 2048 ^ k) := by
        rw [hk]; ring
      have h2 : f n * 2048 ^ n = 2048 ^ x * (f n * 2048 ^ k * 2048) := by
        rw [hpow]; ring
      rw [h2, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_right]
      exact this
    · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hA, zero_add]
      exact Nat.mod_eq_of_lt (hf _)

theorem ev_lt (F x : ℕ) : ev F x < 2048 := Nat.mod_lt _ (by norm_num)

@[expose] def idC : ℕ := enc (fun x => x % 2048) 1100

/-- Composition of coded tables: `ev (compC F G) x = ev F (ev G x)`. -/
@[expose] def compC (F G : ℕ) : ℕ := enc (fun x => ev F (ev G x)) 1100

theorem ev_idC {x : ℕ} (hx : x < 1100) : ev idC x = x := by
  rw [idC, ev_enc _ (fun x => Nat.mod_lt _ (by norm_num)) _ _ hx]
  exact Nat.mod_eq_of_lt (by omega)

theorem ev_compC (F G : ℕ) {x : ℕ} (hx : x < 1100) : ev (compC F G) x = ev F (ev G x) :=
  ev_enc _ (fun _ => ev_lt _ _) _ _ hx

/-! ### Points -/

@[expose] def PTS (x : ℕ) : ℕ := PTSC / 2 ^ (20 * x) % 2 ^ 20

@[expose] def PV (x : ℕ) : Vec D0 := toVecD D0.d (PTS x)

/-- `g` acts on the points as the table `F`. -/
@[expose] def Act (g : G0) (F : ℕ) : Prop :=
  ∀ x < 1100, ev F x < 1100 ∧ g • PV x = PV (ev F x)

theorem Act.one : Act 1 idC := fun x hx => by
  rw [ev_idC hx]; exact ⟨hx, one_smul _ _⟩

theorem Act.mul {g h : G0} {F G : ℕ} (hg : Act g F) (hh : Act h G) : Act (g * h) (compC F G) := by
  intro x hx
  rw [ev_compC _ _ hx]
  obtain ⟨h1, h2⟩ := hh x hx
  obtain ⟨h3, h4⟩ := hg _ h1
  exact ⟨h3, by rw [mul_smul, h2, h4]⟩

/-- Accumulator for the injectivity check of the point vectors. -/
@[expose] def maskStep (acc : ℕ × Bool) (x : ℕ) : ℕ × Bool :=
  (acc.1 ||| 2 ^ PTS x, acc.2 && !acc.1.testBit (PTS x))

@[expose] def ptsOK : Bool := ((List.range 1100).foldl maskStep (0, true)).2

theorem ptsOK_inv : ∀ n : ℕ, ((List.range n).foldl maskStep (0, true)).2 = true →
    (∀ v, ((List.range n).foldl maskStep (0, true)).1.testBit v = true ↔ ∃ x < n, PTS x = v) ∧
    ∀ x < n, ∀ y < n, PTS x = PTS y → x = y := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    rw [List.range_succ, List.foldl_append] at h ⊢
    simp only [List.foldl_cons, List.foldl_nil, maskStep] at h ⊢
    set acc := (List.range n).foldl maskStep (0, true) with hacc
    have h1 : acc.2 = true := by
      cases hh : acc.2 <;> simp_all
    have h2 : acc.1.testBit (PTS n) = false := by
      cases hh : acc.1.testBit (PTS n) <;> simp_all
    obtain ⟨ihm, ihi⟩ := ih h1
    refine ⟨fun v => ?_, fun x hx y hy hxy => ?_⟩
    · rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, ihm, decide_eq_true_eq]
      constructor
      · rintro (⟨x, hx, rfl⟩ | h)
        · exact ⟨x, by omega, rfl⟩
        · exact ⟨n, by omega, h⟩
      · rintro ⟨x, hx, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
        · exact Or.inl ⟨x, h, rfl⟩
        · exact Or.inr rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx' | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hy with hy' | rfl
      · exact ihi x hx' y hy' hxy
      · exfalso
        have := (ihm (PTS x)).2 ⟨x, hx', rfl⟩
        rw [hxy, h2] at this; simp at this
      · exfalso
        have := (ihm (PTS y)).2 ⟨y, hy', rfl⟩
        rw [← hxy, h2] at this; simp at this
      · rfl

theorem PTS_inj (h : ptsOK = true) {x y : ℕ} (hx : x < 1100) (hy : y < 1100)
    (hxy : PTS x = PTS y) : x = y :=
  (ptsOK_inv 1100 h).2 x hx y hy hxy

theorem PV_inj (h : ptsOK = true) {x y : ℕ} (hx : x < 1100) (hy : y < 1100)
    (hxy : PV x = PV y) : x = y := by
  apply PTS_inj h hx hy
  exact toVecD_injective (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) hxy

end CFSG.LeanEval.Ore.HS
