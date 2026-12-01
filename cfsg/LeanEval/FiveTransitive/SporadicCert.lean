module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

/-- product of prime powers -/
def ppProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: fs => p ^ e * ppProd fs

/-- leaf test: either `d` is below the cut-off or `(d)_5` does not divide `T`. -/
def degOk (T L d : ℕ) : Bool := Nat.blt d L || Nat.blt 0 (T % d.descFactorial 5)

/-- loop over the exponent of one prime. -/
def goPow (LIM : ℕ) (f : ℕ → Bool) (p : ℕ) : ℕ → ℕ → Bool
  | 0, cur => Nat.blt LIM cur || f cur
  | e + 1, cur => Nat.blt LIM cur || (f cur && goPow LIM f p e (cur * p))

/-- Enumerate all divisors `d * m` (`m ∣ ppProd fs`) up to `LIM`. -/
def degGen (T L LIM : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], d => degOk T L d
  | (p, e) :: fs, d => goPow LIM (degGen T L LIM fs) p e d

theorem goPow_sound (LIM : ℕ) (f : ℕ → Bool) (p : ℕ) (hp : 0 < p) :
    ∀ (e cur : ℕ), 0 < cur → goPow LIM f p e cur = true →
      ∀ k, k ≤ e → cur * p ^ k ≤ LIM → f (cur * p ^ k) = true := by
  intro e
  induction e with
  | zero =>
    intro cur _ h k hk hle
    obtain rfl : k = 0 := by omega
    simp only [goPow, Bool.or_eq_true, Nat.blt_eq] at h
    simp only [pow_zero, mul_one] at hle ⊢
    rcases h with h | h
    · omega
    · exact h
  | succ e ih =>
    intro cur hcur h k hk hle
    simp only [goPow, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
    rcases k with _ | k
    · simp only [pow_zero, mul_one] at hle ⊢
      rcases h with h | ⟨h, -⟩
      · omega
      · exact h
    · have hle' : cur * p * p ^ k ≤ LIM := by rw [mul_assoc, ← pow_succ']; exact hle
      rcases h with h | ⟨-, h⟩
      · have : cur ≤ cur * p ^ (k + 1) := Nat.le_mul_of_pos_right _ (by positivity)
        omega
      · have := ih (cur * p) (by positivity) h k (by omega) hle'
        rwa [mul_assoc, ← pow_succ'] at this

theorem ppProd_pos : ∀ fs : List (ℕ × ℕ), (∀ x ∈ fs, x.1.Prime) → 0 < ppProd fs
  | [], _ => by simp [ppProd]
  | (p, e) :: fs, h => by
    have := (h (p, e) (by simp)).pos
    have := ppProd_pos fs (fun x hx => h x (by simp [hx]))
    simp only [ppProd]; positivity

theorem degGen_sound (T L LIM : ℕ) :
    ∀ (fs : List (ℕ × ℕ)), (∀ x ∈ fs, x.1.Prime) → ∀ d, 0 < d → degGen T L LIM fs d = true →
      ∀ m, m ∣ ppProd fs → d * m ≤ LIM → degOk T L (d * m) = true := by
  intro fs
  induction fs with
  | nil =>
    intro _ d _ hd m hm hle
    have : m = 1 := Nat.dvd_one.mp hm
    subst this
    simpa [degGen] using hd
  | cons x fs ih =>
    obtain ⟨p, e⟩ := x
    intro hprime d hd0 hd m hm hle
    obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp hm
    have hpp : p.Prime := hprime (p, e) (by simp)
    obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hpp).mp hy
    have hzpos : 0 < z := Nat.pos_of_dvd_of_pos hz
      (ppProd_pos fs (fun x hx => hprime x (by simp [hx])))
    have hle' : d * p ^ k * z ≤ LIM := by rw [mul_assoc]; exact hle
    have hle'' : d * p ^ k ≤ LIM := le_trans (Nat.le_mul_of_pos_right _ hzpos) hle'
    have h := goPow_sound LIM (degGen T L LIM fs) p hpp.pos e d hd0 hd k hk hle''
    have := ih (fun x hx => hprime x (by simp [hx])) _ (by have := hpp.pos; positivity) h z hz hle'
    rwa [mul_assoc] at this

theorem no_degree_of_cert (T L LIM : ℕ) (fs : List (ℕ × ℕ)) (hfs : ∀ x ∈ fs, x.1.Prime)
    (hT : ppProd fs = T) (hT0 : 0 < T) (hlim : T < LIM.descFactorial 5)
    (hg : degGen T L LIM fs 1 = true) {n : ℕ} (hn : L ≤ n) (hL : 5 ≤ L)
    (hd : n.descFactorial 5 ∣ T) : False := by
  have hle := Nat.le_of_dvd hT0 hd
  have hnLIM : n ≤ LIM := by
    by_contra h
    have := Nat.descFactorial_le 5 (not_le.mp h).le
    omega
  have hn1 : n ∣ T := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.succ_descFactorial_succ] at hd
    exact (Nat.dvd_mul_right _ _).trans hd
  have := degGen_sound T L LIM fs hfs 1 one_pos hg n (hT ▸ hn1) (by omega)
  simp only [one_mul, degOk, Bool.or_eq_true, Nat.blt_eq] at this
  rcases this with h | h
  · omega
  · have := Nat.mod_eq_zero_of_dvd hd
    omega

def factorsM : List (ℕ × ℕ) :=
  [(71,1),(59,1),(47,1),(41,1),(31,1),(29,1),(23,1),(19,1),(17,1),(13,3),(11,2),(7,6),(5,9),
    (3,20),(2,47)]

def factorsB : List (ℕ × ℕ) :=
  [(47,1),(31,1),(23,1),(19,1),(17,1),(13,1),(11,1),(7,2),(5,6),(3,13),(2,42)]

theorem factorsM_prime : ∀ x ∈ factorsM, x.1.Prime := by
  simp only [factorsM, List.forall_mem_cons]; norm_num

theorem factorsB_prime : ∀ x ∈ factorsB, x.1.Prime := by
  simp only [factorsB, List.forall_mem_cons]; norm_num

set_option maxHeartbeats 0 in
theorem genM : degGen 1616034849589025751772919809923421514011508736000000000 8192 69452861626 factorsM 1 = true := by
  decide +kernel

theorem genB : degGen 8309562962452852382355161088000000 4096 6080171 factorsB 1 = true := by
  decide +kernel

theorem not_dvd_M {n : ℕ} (hn : 8192 ≤ n) :
    ¬ n.descFactorial 5 ∣ 1616034849589025751772919809923421514011508736000000000 :=
  fun hd => no_degree_of_cert 1616034849589025751772919809923421514011508736000000000 8192 69452861626 factorsM factorsM_prime (by decide +kernel)
    (by decide +kernel) (by decide +kernel) genM hn (by omega) hd

theorem not_dvd_B {n : ℕ} (hn : 4096 ≤ n) :
    ¬ n.descFactorial 5 ∣ 8309562962452852382355161088000000 :=
  fun hd => no_degree_of_cert 8309562962452852382355161088000000 4096 6080171 factorsB factorsB_prime (by decide +kernel)
    (by decide +kernel) (by decide +kernel) genB hn (by omega) hd

end CFSG.Applications.LeanEval.FiveTransitive
