module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalZDefinitions
public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalRamanujanSeries

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.LocalZPrincipal

open Complex LocalZ CompleteCharacterSumFourier CompleteCharacterSumTrivial LocalGeometricSeries

noncomputable def delta (n : ℕ) : ℂ := if n = 0 then 1 else 0

noncomputable def tensor (f : Fin 4 → ℕ → ℂ) (n : Index) : ℂ :=
  f 0 n.1.1 * f 1 n.1.2 * f 2 n.2.1 * f 3 n.2.2

theorem summable_norm_delta : Summable (fun n : ℕ => ‖delta n‖) := by
  have he (n : ℕ) : ‖delta n‖ = if n=0 then (1 : ℝ) else 0 := by
    by_cases hn : n=0 <;> simp [delta,hn]
  simpa only [he] using (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable

theorem tsum_delta : ∑' n : ℕ, delta n = 1 := by simp [delta]

theorem summable_norm_tensor (f : Fin 4 → ℕ → ℂ)
    (hf : ∀ i, Summable (fun n : ℕ => ‖f i n‖)) : Summable (fun n : Index => ‖tensor f n‖) := by
  simpa only [tensor,mul_assoc] using ((hf 0).mul_norm (hf 1)).mul_norm ((hf 2).mul_norm (hf 3))

theorem tsum_tensor (f : Fin 4 → ℕ → ℂ)
    (hf : ∀ i, Summable (fun n : ℕ => ‖f i n‖)) :
    (∑' n : Index, tensor f n) = (∑' n, f 0 n)*(∑' n, f 1 n)*(∑' n, f 2 n)*(∑' n, f 3 n) := by
  rw [mul_assoc ((∑' n, f 0 n)*(∑' n, f 1 n)),
    tsum_mul_tsum_of_summable_norm (hf 0) (hf 1),
    tsum_mul_tsum_of_summable_norm (hf 2) (hf 3),
    tsum_mul_tsum_of_summable_norm ((hf 0).mul_norm (hf 1)) ((hf 2).mul_norm (hf 3))]
  apply tsum_congr
  intro n
  simp only [tensor,mul_assoc]

variable {p : ℕ} [Fact p.Prime]

theorem principal_power (k : ℕ) (hk : 0 < k) (n : ℕ) :
    (1 : DirichletCharacter ℂ (p^k)) ((p : ZMod (p^k))^n) = delta n := by
  have hd : p ∣ p^k := dvd_pow_self p (Nat.ne_zero_of_lt hk)
  have hn : ¬IsUnit (p : ZMod (p^k)) := by
    intro hu
    have hh := hu.map (ZMod.castHom hd (ZMod p))
    simp at hh
  rw [map_pow, MulChar.map_nonunit _ hn]
  cases n <;> simp [delta]

theorem Hhat_expansion (k : ℕ) (hk : 0 < k) (χ : DirichletCharacter ℂ (p^k))
    (hχ : χ.IsPrimitive) (a b c d : ℕ) :
    Hhat 1 χ ((p : ZMod (p^k))^a) ((p : ZMod (p^k))^b) ((p : ZMod (p^k))^c) (p^d) =
      ramanujan ((p : ZMod (p^k))^a)*ramanujan ((p : ZMod (p^k))^b)*
        ramanujan ((p : ZMod (p^k))^c)*delta d +
      (p^k : ℕ)*χ (-1)*delta a*delta b*delta c*ramanujan ((p : ZMod (p^k))^d) := by
  rw [Hhat_trivial_primePower hk χ hχ]
  simp only [Nat.cast_pow,map_mul,principal_power k hk]
  ring

/-- Exact two supported tensor terms of the actual principal local Euler series. -/
theorem term_expansion (k : ℕ) (hk : 0 < k) (χ : DirichletCharacter ℂ (p^k))
    (hχ : χ.IsPrimitive) (η : Fin 4 → ℕ → ℂ) (hη0 : ∀ i, η i 0 = 1)
    (s : Fin 4 → ℂ) (n : Index) :
    LocalZ.term k 1 χ η s n =
      tensor ![LocalRamanujanSeries.term (p := p) k (η 0) (s 0),
        LocalRamanujanSeries.term (p := p) k (η 1) (s 1),
        LocalRamanujanSeries.term (p := p) k (η 2) (s 2),delta] n +
      ((p^k : ℕ) : ℂ)*χ (-1)*tensor ![delta,delta,delta,
        LocalRamanujanSeries.term (p := p) k (η 3) (s 3)] n := by
  rw [LocalZ.term,Hhat_expansion k hk χ hχ]
  rcases n with ⟨⟨a,b⟩,⟨c,d⟩⟩
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> by_cases hd : d = 0 <;>
    simp [tensor,LocalZ.weight,LocalZ.factor,LocalRamanujanSeries.term,delta,Allowed,
      ha,hb,hc,hd,hη0] <;> ring

theorem summable_term (k : ℕ) (hk : k = 1 ∨ k = 2) (χ : DirichletCharacter ℂ (p^k))
    (hχ : χ.IsPrimitive) (η : Fin 4 → ℕ → ℂ) (hη0 : ∀ i, η i 0 = 1)
    (hη : ∀ i n, ‖η i n‖ ≤ 1) (s : Fin 4 → ℂ) (hs : ∀ i, 1/2 < (s i).re) :
    Summable (LocalZ.term k 1 χ η s) := by
  have hk0 : 0 < k := by rcases hk with rfl | rfl <;> norm_num
  have hR (i : Fin 4) := LocalRamanujanSeries.summable_norm_term (p := p) k hk (η i) (hη i) (s i) (hs i)
  have hf : Summable (fun n => tensor ![LocalRamanujanSeries.term (p := p) k (η 0) (s 0),
      LocalRamanujanSeries.term (p := p) k (η 1) (s 1),LocalRamanujanSeries.term (p := p) k (η 2) (s 2),delta] n) :=
    (summable_norm_tensor _ (by
      intro i; fin_cases i
      · exact hR 0
      · exact hR 1
      · exact hR 2
      · exact summable_norm_delta)).of_norm
  have hg : Summable (fun n => tensor ![delta,delta,delta,LocalRamanujanSeries.term (p := p) k (η 3) (s 3)] n) :=
    (summable_norm_tensor _ (by
      intro i; fin_cases i
      · exact summable_norm_delta
      · exact summable_norm_delta
      · exact summable_norm_delta
      · exact hR 3)).of_norm
  exact (hf.add (hg.mul_left (((p^k : ℕ) : ℂ)*χ (-1)))).congr (fun n => (term_expansion k hk0 χ hχ η hη0 s n).symm)

/-- Actual four-variable local series equals the scalar Ramanujan product plus the r-axis term. -/
theorem series_eq (k : ℕ) (hk : k = 1 ∨ k = 2) (χ : DirichletCharacter ℂ (p^k))
    (hχ : χ.IsPrimitive) (η : Fin 4 → ℕ → ℂ) (hη0 : ∀ i, η i 0 = 1)
    (hη : ∀ i n, ‖η i n‖ ≤ 1) (s : Fin 4 → ℂ) (hs : ∀ i, 1/2 < (s i).re) :
    LocalZ.series k 1 χ η s =
      LocalRamanujanSeries.series (p := p) k (η 0) (s 0)*LocalRamanujanSeries.series (p := p) k (η 1) (s 1)*
      LocalRamanujanSeries.series (p := p) k (η 2) (s 2) +
      ((p^k : ℕ) : ℂ)*χ (-1)*LocalRamanujanSeries.series (p := p) k (η 3) (s 3) := by
  have hk0 : 0 < k := by rcases hk with rfl | rfl <;> norm_num
  have hR (i : Fin 4) := LocalRamanujanSeries.summable_norm_term (p := p) k hk (η i) (hη i) (s i) (hs i)
  let f : Fin 4 → ℕ → ℂ := ![LocalRamanujanSeries.term (p := p) k (η 0) (s 0),
    LocalRamanujanSeries.term (p := p) k (η 1) (s 1),LocalRamanujanSeries.term (p := p) k (η 2) (s 2),delta]
  let g : Fin 4 → ℕ → ℂ := ![delta,delta,delta,LocalRamanujanSeries.term (p := p) k (η 3) (s 3)]
  have hf : ∀ i, Summable (fun n : ℕ => ‖f i n‖) := by
    intro i; fin_cases i
    · exact hR 0
    · exact hR 1
    · exact hR 2
    · exact summable_norm_delta
  have hg : ∀ i, Summable (fun n : ℕ => ‖g i n‖) := by
    intro i; fin_cases i
    · exact summable_norm_delta
    · exact summable_norm_delta
    · exact summable_norm_delta
    · exact hR 3
  have he : LocalZ.term k 1 χ η s = fun n => tensor f n + (((p^k : ℕ) : ℂ)*χ (-1))*tensor g n := by
    funext n; exact term_expansion k hk0 χ hχ η hη0 s n
  rw [LocalZ.series,he,(summable_norm_tensor f hf).of_norm.tsum_add
    ((summable_norm_tensor g hg).of_norm.mul_left _),tsum_mul_left,tsum_tensor f hf,tsum_tensor g hg]
  simp [f,g,LocalRamanujanSeries.series,tsum_delta]

theorem norm_series_le (k : ℕ) (hk : k = 1 ∨ k = 2) (χ : DirichletCharacter ℂ (p^k))
    (hχ : χ.IsPrimitive) (η : Fin 4 → ℕ → ℂ) (hη0 : ∀ i, η i 0 = 1)
    (hη : ∀ i n, ‖η i n‖ ≤ 1) (s : Fin 4 → ℂ) (hs : ∀ i, 1/2 < (s i).re)
    (A : ℝ) (hA : 0 ≤ A)
    (hR : ∀ i, ‖LocalRamanujanSeries.series (p := p) k (η i) (s i)‖ ≤ A) :
    ‖LocalZ.series k 1 χ η s‖ ≤ A^3+(p : ℝ)^k*A := by
  rw [series_eq k hk χ hχ η hη0 hη s hs]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Nat.cast_pow,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ A*A*A+(p : ℝ)^k*1*A := by
      gcongr
      · exact hR 0
      · exact hR 1
      · exact hR 2
      · exact χ.norm_le_one (-1)
      · exact hR 3
    _ = _ := by ring

/-- Section7 principal local bound, uniformly on the full closed right half-polydisc. -/
theorem norm_series_half_bound (k : ℕ) (hk : k = 1 ∨ k = 2) (χ : DirichletCharacter ℂ (p^k))
    (hχ : χ.IsPrimitive) (η : Fin 4 → ℕ → ℂ) (hη0 : ∀ i, η i 0 = 1)
    (hη : ∀ i n, ‖η i n‖ ≤ 1) (s : Fin 4 → ℂ) {σ : ℝ} (hσ : 1/2 < σ)
    (hs : ∀ i, σ ≤ (s i).re) :
    ‖LocalZ.series k 1 χ η s‖ ≤
      (geometricConstant (σ-1/2)^3+geometricConstant (σ-1/2))*(p : ℝ)^(3*(k : ℝ)/2) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let B := geometricConstant (σ-1/2)
  have hB : 0 ≤ B := (geometricConstant_pos (by linarith : 0 < σ-1/2)).le
  have he1 : ((p : ℝ)^((k : ℝ)/2))^3 = (p : ℝ)^(3*(k : ℝ)/2) := by
    rw [←Real.rpow_mul_natCast hp0.le]
    congr 1; ring
  have he2 : (p : ℝ)^k*(p : ℝ)^((k : ℝ)/2) = (p : ℝ)^(3*(k : ℝ)/2) := by
    rw [←Real.rpow_natCast,←Real.rpow_add hp0]
    congr 1; ring
  calc
    _ ≤ ((p : ℝ)^((k : ℝ)/2)*B)^3+(p : ℝ)^k*((p : ℝ)^((k : ℝ)/2)*B) :=
      norm_series_le k hk χ hχ η hη0 hη s (fun i => hσ.trans_le (hs i)) _ (by positivity)
        (fun i => LocalRamanujanSeries.norm_series_half_le k hk (η i) (hη i) (s i) hσ (hs i))
    _ = _ := by rw [mul_pow,←mul_assoc ((p : ℝ)^k),he1,he2]; dsimp [B]; ring

/-- The sharper principal local bound in Re(s_i)>1 has size q=p^k. -/
theorem norm_series_strong_bound (k : ℕ) (hk : k = 1 ∨ k = 2) (χ : DirichletCharacter ℂ (p^k))
    (hχ : χ.IsPrimitive) (η : Fin 4 → ℕ → ℂ) (hη0 : ∀ i, η i 0 = 1)
    (hη : ∀ i n, ‖η i n‖ ≤ 1) (s : Fin 4 → ℂ) {σ : ℝ} (hσ : 1 < σ)
    (hs : ∀ i, σ ≤ (s i).re) :
    ‖LocalZ.series k 1 χ η s‖ ≤
      (geometricConstant (σ-1)^3+geometricConstant (σ-1))*(p : ℝ)^k := by
  let B := geometricConstant (σ-1)
  have hB : 0 ≤ B := (geometricConstant_pos (by linarith : 0 < σ-1)).le
  have hp : (1 : ℝ) ≤ (p : ℝ)^k := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  calc
    _ ≤ B^3+(p : ℝ)^k*B :=
      norm_series_le k hk χ hχ η hη0 hη s (fun i => by linarith [hs i]) B hB
        (fun i => LocalRamanujanSeries.norm_series_strong_le k hk (η i) (hη i) (s i) hσ (hs i))
    _ ≤ _ := by change _ ≤ (B^3+B)*(p : ℝ)^k; nlinarith [pow_nonneg hB 3]

end DirichletWeylBound.LocalZPrincipal
