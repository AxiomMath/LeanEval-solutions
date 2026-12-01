module

public import LeanEval.Ore.Lie.F4.GaussSupp2
public import LeanEval.Ore.Lie.F4.GaussH2Lvl
public import LeanEval.Ore.Lie.F4.GaussH2Bounds
public import LeanEval.Ore.Lie.TrialityD4.GaussTwY1Poly
public import LeanEval.Ore.Lie.TrialityD4.GaussTwX1Poly

/-!
# ³D₄: degree `≤ 3` of the conjugation polynomials for entries strictly above/below the diagonal

Every entry of `y_j(X)`, `x_j(X)` in the `D₄` adjoint module is a monomial `c X^k`, with `k = 2`
only at `(e_{-α_j}, e_{α_j})` (resp. `(e_{α_j}, e_{-α_j})`).  The three short `Y`'s act trivially on
the root vectors `±α_j` of the other two leaves, so in the three-variable polynomials the degree-2
terms in a variable `X_l` occur only at the pair `(−σα_l, σα_l)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg.TwistedD4 CFSG.LeanEval.Ore.Chev
  CFSG.LeanEval.Ore.GaussAbstract CFSG.TauCetiBridge.BigCell Polynomial

@[expose] def vecSetD4 : Finset (Fin d4.rank → ℤ) := insert 0 (rootFinset d4)

theorem lw_mem_vecSetD4 (ρ : Label d4) : ρ.latticeWeight ∈ vecSetD4 := by
  unfold vecSetD4
  rcases ρ with i | ⟨β, hβ⟩
  · simp [Label.latticeWeight]
  · exact Finset.mem_insert_of_mem (mem_rootFinset.2 hβ)

theorem two_step_d4 : ∀ j : Fin d4.rank, ∀ σ ∈ ({1, -1} : Finset ℤ), ∀ u ∈ vecSetD4, ∀ v ∈ vecSetD4,
    v = u + (2 * σ) • (Pi.single j 1 : Fin d4.rank → ℤ) →
      u = (-σ) • (Pi.single j 1 : Fin d4.rank → ℤ) ∧ v = σ • (Pi.single j 1 : Fin d4.rank → ℤ) := by
  decide +kernel

theorem orthR_d4 : ∀ j k : Fin d4.rank, j.val ≠ 2 → k.val ≠ 2 → j ≠ k → ∀ ε ∈ ({1, -1} : Finset ℤ),
    ∀ u ∈ vecSetD4, ∀ v ∈ vecSetD4,
    v = u + (height v - height u) • (Pi.single k 1 : Fin d4.rank → ℤ) →
      u = ε • (Pi.single j 1 : Fin d4.rank → ℤ) → v = u := by
  decide +kernel

theorem orthC_d4 : ∀ j k : Fin d4.rank, j.val ≠ 2 → k.val ≠ 2 → j ≠ k → ∀ ε ∈ ({1, -1} : Finset ℤ),
    ∀ u ∈ vecSetD4, ∀ v ∈ vecSetD4,
    v = u + (height v - height u) • (Pi.single k 1 : Fin d4.rank → ℤ) →
      v = ε • (Pi.single j 1 : Fin d4.rank → ℤ) → u = v := by
  decide +kernel

variable {K : Type} [Field K]

/-- Monomial entries with support `γ.lw = ρ.lw + k α_j`, `k = σ (wt γ - wt ρ) ∈ [0,2]`. -/
@[expose] def Mono (σ : ℤ) (j : Fin d4.rank) (B : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K[X]) : Prop :=
  ∀ ρ γ : Label d4, ∃ c : K,
    B (posEquiv d4 ρ) (posEquiv d4 γ) = C c * X ^ (σ * (γ.weight - ρ.weight)).toNat ∧
    (c ≠ 0 → 0 ≤ σ * (γ.weight - ρ.weight) ∧ σ * (γ.weight - ρ.weight) ≤ 2 ∧
      γ.latticeWeight = ρ.latticeWeight + (γ.weight - ρ.weight) • (Pi.single j 1 : Fin d4.rank → ℤ))

theorem Mono.cases {σ : ℤ} {j : Fin d4.rank} {B : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K[X]}
    (h : Mono σ j B) (ρ γ : Label d4) :
    B (posEquiv d4 ρ) (posEquiv d4 γ) = 0 ∨
      (0 ≤ σ * (γ.weight - ρ.weight) ∧ σ * (γ.weight - ρ.weight) ≤ 2 ∧
        γ.latticeWeight = ρ.latticeWeight + (γ.weight - ρ.weight) • (Pi.single j 1 : Fin d4.rank → ℤ) ∧
        (B (posEquiv d4 ρ) (posEquiv d4 γ)).natDegree = (σ * (γ.weight - ρ.weight)).toNat) := by
  obtain ⟨c, e, s⟩ := h ρ γ
  by_cases hc : c = 0
  · left; rw [e, hc]; simp
  · right
    obtain ⟨h1, h2, h3⟩ := s hc
    refine ⟨h1, h2, h3, ?_⟩
    rw [e]; exact natDegree_C_mul_X_pow _ _ hc

theorem sp_of_two {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {j : Fin d4.rank}
    {B : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K[X]} (h : Mono σ j B) (ρ γ : Label d4)
    (hne : B (posEquiv d4 ρ) (posEquiv d4 γ) ≠ 0)
    (hd : (B (posEquiv d4 ρ) (posEquiv d4 γ)).natDegree = 2) :
    ρ.latticeWeight = (-σ) • (Pi.single j 1 : Fin d4.rank → ℤ) ∧
      γ.latticeWeight = σ • (Pi.single j 1 : Fin d4.rank → ℤ) := by
  rcases h.cases ρ γ with h0 | ⟨h1, h2, h3, h4⟩
  · exact absurd h0 hne
  · have hk : γ.weight - ρ.weight = 2 * σ := by
      rw [h4] at hd
      rcases hσ with rfl | rfl <;> omega
    rw [hk] at h3
    have mem : σ ∈ ({1, -1} : Finset ℤ) := by rcases hσ with rfl | rfl <;> simp
    exact two_step_d4 j σ mem _ (lw_mem_vecSetD4 ρ) _ (lw_mem_vecSetD4 γ) h3

theorem height_lw (l : Label d4) : l.weight = height l.latticeWeight :=
  Label.weight_eq_height_latticeWeight l

theorem orthR_of {σ : ℤ} {j k : Fin d4.rank} (hj : j.val ≠ 2) (hk : k.val ≠ 2) (hjk : j ≠ k)
    {B : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K[X]} (h : Mono σ k B) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (x y : Label d4)
    (hne : B (posEquiv d4 x) (posEquiv d4 y) ≠ 0)
    (hx : x.latticeWeight = ε • (Pi.single j 1 : Fin d4.rank → ℤ)) :
    y.latticeWeight = x.latticeWeight := by
  rcases h.cases x y with h0 | ⟨-, -, h3, -⟩
  · exact absurd h0 hne
  · have mem : ε ∈ ({1, -1} : Finset ℤ) := by rcases hε with rfl | rfl <;> simp
    refine orthR_d4 j k hj hk hjk ε mem _ (lw_mem_vecSetD4 x) _ (lw_mem_vecSetD4 y) ?_ hx
    rw [← height_lw, ← height_lw]; exact h3

theorem orthC_of {σ : ℤ} {j k : Fin d4.rank} (hj : j.val ≠ 2) (hk : k.val ≠ 2) (hjk : j ≠ k)
    {B : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K[X]} (h : Mono σ k B) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (x y : Label d4)
    (hne : B (posEquiv d4 x) (posEquiv d4 y) ≠ 0)
    (hy : y.latticeWeight = ε • (Pi.single j 1 : Fin d4.rank → ℤ)) :
    x.latticeWeight = y.latticeWeight := by
  rcases h.cases x y with h0 | ⟨-, -, h3, -⟩
  · exact absurd h0 hne
  · have mem : ε ∈ ({1, -1} : Finset ℤ) := by rcases hε with rfl | rfl <;> simp
    refine orthC_d4 j k hj hk hjk ε mem _ (lw_mem_vecSetD4 x) _ (lw_mem_vecSetD4 y) ?_ hy
    rw [← height_lw, ← height_lw]; exact h3


/-! ### Single-variable degree bound -/

theorem ay_two (j : Fin d4.rank) (ρ γ : Label d4)
    (hne : Ay d4 j (posEquiv d4 ρ) (posEquiv d4 γ) ≠ 0)
    (hd : (Ay d4 j (posEquiv d4 ρ) (posEquiv d4 γ)).natDegree = 2) :
    ρ.latticeWeight = (-1 : ℤ) • (Pi.single j 1 : Fin d4.rank → ℤ) ∧
      γ.latticeWeight = (1 : ℤ) • (Pi.single j 1 : Fin d4.rank → ℤ) := by
  obtain ⟨c, e, s⟩ := Ay_entry j ρ γ
  have hc : c ≠ 0 := fun h => hne (by rw [e, h]; simp)
  obtain ⟨h1, h3⟩ := s hc
  rw [e, natDegree_C_mul_X_pow _ _ hc] at hd
  have hk : γ.weight - ρ.weight = 2 := by omega
  rw [hk] at h3
  have := two_step_d4 j 1 (by simp) _ (lw_mem_vecSetD4 ρ) _ (lw_mem_vecSetD4 γ)
    (by rw [h3]; simp)
  simpa using this

theorem ax_two (j : Fin d4.rank) (ρ γ : Label d4)
    (hne : AxP d4 j (posEquiv d4 ρ) (posEquiv d4 γ) ≠ 0)
    (hd : (AxP d4 j (posEquiv d4 ρ) (posEquiv d4 γ)).natDegree = 2) :
    ρ.latticeWeight = (1 : ℤ) • (Pi.single j 1 : Fin d4.rank → ℤ) ∧
      γ.latticeWeight = (-1 : ℤ) • (Pi.single j 1 : Fin d4.rank → ℤ) := by
  obtain ⟨c, e, s⟩ := Ax_entry j ρ γ
  have hc : c ≠ 0 := fun h => hne (by change Ax d4 j _ _ = 0; rw [e, h]; simp)
  obtain ⟨h1, h3⟩ := s hc
  change (Ax d4 j _ _).natDegree = 2 at hd
  rw [e, natDegree_C_mul_X_pow _ _ hc] at hd
  have hk : ρ.weight - γ.weight = 2 := by omega
  rw [hk] at h3
  have := two_step_d4 j 1 (by simp) _ (lw_mem_vecSetD4 γ) _ (lw_mem_vecSetD4 ρ)
    (by rw [h3]; simp)
  simpa using this.symm

theorem wtF_lab (l : Label d4) : wtF d4 (posEquiv d4 l) = l.weight := by simp [wtF]

theorem Ay_pair_le3 (j : Fin d4.rank) (r c : Fin (nLab d4)) (hrc : wtF d4 c < wtF d4 r) :
    ∀ a b, Ay d4 j r a ≠ 0 → Ay d4 j b c ≠ 0 →
      (Ay d4 j r a).natDegree + (Ay d4 j b c).natDegree ≤ 3 := by
  intro a b ha hb
  obtain ⟨ρ, rfl⟩ := (posEquiv d4).surjective r
  obtain ⟨γ, rfl⟩ := (posEquiv d4).surjective c
  obtain ⟨α, rfl⟩ := (posEquiv d4).surjective a
  obtain ⟨β, rfl⟩ := (posEquiv d4).surjective b
  have h1 := natDegree_Ay_le_two (by decide : d4 ≠ Tag.G2) j (posEquiv d4 ρ) (posEquiv d4 α)
  have h2 := natDegree_Ay_le_two (by decide : d4 ≠ Tag.G2) j (posEquiv d4 β) (posEquiv d4 γ)
  by_contra hcon
  have e1 : (Ay d4 j (posEquiv d4 ρ) (posEquiv d4 α)).natDegree = 2 := by omega
  have e2 : (Ay d4 j (posEquiv d4 β) (posEquiv d4 γ)).natDegree = 2 := by omega
  obtain ⟨p1, -⟩ := ay_two j ρ α ha e1
  obtain ⟨-, p2⟩ := ay_two j β γ hb e2
  rw [wtF_lab, wtF_lab, height_lw, height_lw, p1, p2] at hrc
  simp [height] at hrc

theorem Ax_pair_le3 (j : Fin d4.rank) (r c : Fin (nLab d4)) (hrc : wtF d4 r < wtF d4 c) :
    ∀ a b, AxP d4 j r a ≠ 0 → AxP d4 j b c ≠ 0 →
      (AxP d4 j r a).natDegree + (AxP d4 j b c).natDegree ≤ 3 := by
  intro a b ha hb
  obtain ⟨ρ, rfl⟩ := (posEquiv d4).surjective r
  obtain ⟨γ, rfl⟩ := (posEquiv d4).surjective c
  obtain ⟨α, rfl⟩ := (posEquiv d4).surjective a
  obtain ⟨β, rfl⟩ := (posEquiv d4).surjective b
  have h1 := natDegree_AxP_le_two (by decide : d4 ≠ Tag.G2) j (posEquiv d4 ρ) (posEquiv d4 α)
  have h2 := natDegree_AxP_le_two (by decide : d4 ≠ Tag.G2) j (posEquiv d4 β) (posEquiv d4 γ)
  by_contra hcon
  have e1 : (AxP d4 j (posEquiv d4 ρ) (posEquiv d4 α)).natDegree = 2 := by omega
  have e2 : (AxP d4 j (posEquiv d4 β) (posEquiv d4 γ)).natDegree = 2 := by omega
  obtain ⟨p1, -⟩ := ax_two j ρ α ha e1
  obtain ⟨-, p2⟩ := ax_two j β γ hb e2
  rw [wtF_lab, wtF_lab, height_lw, height_lw, p1, p2] at hrc
  simp [height] at hrc

theorem y_conj_matrix_poly_le3' (j : Fin d4.rank) (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K)
    (r c : Fin (nLab d4)) (hrc : wtF d4 c < wtF d4 r) :
    ∃ R : K[X], R.natDegree ≤ 3 ∧
      (∀ w : K, (Ymat j (-w) * Q * Ymat j w) r c = R.eval w) ∧
      R.coeff 1 = (Q * Fmat d4 K j - Fmat d4 K j * Q) r c := by
  obtain ⟨R, hRd, hRev, -, hR1⟩ := y_conj_matrix_poly_D (K := K) j Q r c 3 (Ay_pair_le3 j r c hrc)
  exact ⟨R, hRd, hRev, hR1⟩

theorem x_conj_matrix_poly_le3' (j : Fin d4.rank) (A : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K)
    (r c : Fin (nLab d4)) (hrc : wtF d4 r < wtF d4 c) :
    ∃ R : K[X], R.natDegree ≤ 3 ∧
      (∀ w : K, (Xmat j w * A * Xmat j (-w)) r c = R.eval w) ∧
      R.coeff 0 = A r c ∧ R.coeff 1 = (Emat d4 K j * A - A * Emat d4 K j) r c :=
  x_conj_matrix_poly_D (K := K) j A r c 3 (Ax_pair_le3 j r c hrc)

/-! ### Monomial structure of the `K[X]`-matrices -/

theorem mono_PAm (j : Fin d4.rank) : Mono (K := K) 1 j (PAm j) := by
  intro ρ γ
  obtain ⟨c, e, s⟩ := Ay_entry j ρ γ
  have hP : PAm (K := K) j (posEquiv d4 ρ) (posEquiv d4 γ) =
      C (c : K) * X ^ (γ.weight - ρ.weight).toNat := by
    rw [show PAm (K := K) j (posEquiv d4 ρ) (posEquiv d4 γ) =
      Polynomial.map (Int.castRingHom K) (Ay d4 j (posEquiv d4 ρ) (posEquiv d4 γ)) from rfl, e]
    simp
  refine ⟨(c : K), by rw [hP]; simp, fun hc => ?_⟩
  have hc0 : c ≠ 0 := fun h => hc (by simp [h])
  obtain ⟨h1, h3⟩ := s hc0
  have h2 := natDegree_Ay_le_two (by decide : d4 ≠ Tag.G2) j (posEquiv d4 ρ) (posEquiv d4 γ)
  rw [e, natDegree_C_mul_X_pow _ _ hc0] at h2
  exact ⟨by omega, by omega, h3⟩

theorem mono_PXm (j : Fin d4.rank) : Mono (K := K) (-1) j (PXm j) := by
  intro ρ γ
  obtain ⟨c, e, s⟩ := Ax_entry j ρ γ
  have hP : PXm (K := K) j (posEquiv d4 ρ) (posEquiv d4 γ) =
      C (c : K) * X ^ (ρ.weight - γ.weight).toNat := by
    rw [show PXm (K := K) j (posEquiv d4 ρ) (posEquiv d4 γ) =
      Polynomial.map (Int.castRingHom K) (AxP d4 j (posEquiv d4 ρ) (posEquiv d4 γ)) from rfl]
    change Polynomial.map (Int.castRingHom K) (Ax d4 j (posEquiv d4 ρ) (posEquiv d4 γ)) = _
    rw [e]
    simp
  refine ⟨(c : K), by rw [hP]; congr 2; ring_nf, fun hc => ?_⟩
  have hc0 : c ≠ 0 := fun h => hc (by simp [h])
  obtain ⟨h1, h3⟩ := s hc0
  have h2 := natDegree_AxP_le_two (by decide : d4 ≠ Tag.G2) j (posEquiv d4 ρ) (posEquiv d4 γ)
  change (Ax d4 j (posEquiv d4 ρ) (posEquiv d4 γ)).natDegree ≤ 2 at h2
  rw [e, natDegree_C_mul_X_pow _ _ hc0] at h2
  refine ⟨by omega, by omega, ?_⟩
  have : γ.weight - ρ.weight = -(ρ.weight - γ.weight) := by ring
  rw [this, neg_smul, ← sub_eq_add_neg, h3]; abel

theorem Mono.comp_neg {σ : ℤ} {j : Fin d4.rank} {B : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K[X]}
    (h : Mono σ j B) : Mono σ j (B.map fun q => q.comp (-X)) := by
  intro ρ γ
  obtain ⟨c, e, s⟩ := h ρ γ
  refine ⟨c * (-1) ^ (σ * (γ.weight - ρ.weight)).toNat, ?_, fun hc => s ?_⟩
  · have hn : ((-X : K[X]) ^ (σ * (γ.weight - ρ.weight)).toNat) =
        C ((-1 : K) ^ (σ * (γ.weight - ρ.weight)).toNat) * X ^ (σ * (γ.weight - ρ.weight)).toNat := by
      rw [neg_pow]; simp
    simp only [Matrix.map_apply, e, mul_comp, C_comp, pow_comp, X_comp, hn, C_mul, mul_assoc]
  · intro h0; apply hc; simp [h0]

/-! ### Triple products -/

@[expose] def Sp (σ : ℤ) (j : Fin d4.rank) (b c : Label d4) : Prop :=
  b.latticeWeight = (-σ) • (Pi.single j 1 : Fin d4.rank → ℤ) ∧
    c.latticeWeight = σ • (Pi.single j 1 : Fin d4.rank → ℤ)

theorem emb_zero (i : Fin 3) : emb i (0 : K[X]) = 0 := by simp [emb]

theorem emb_ne_zero {i : Fin 3} {q : K[X]} (h : emb i q ≠ 0) : q ≠ 0 := by
  intro h0; apply h; rw [h0]; exact emb_zero i

theorem prod3_deg {n : Type*} [Fintype n] (E0 E1 E2 : Matrix n n (R3 K)) (b c : n) (l : Fin 3)
    (P : Prop)
    (hT : ∀ s t, (E0 b s * E1 s t * E2 t c).degreeOf l ≤ 2 ∧
      (¬ P → (E0 b s * E1 s t * E2 t c).degreeOf l ≤ 1)) :
    ((E0 * E1 * E2) b c).degreeOf l ≤ 2 ∧ (¬ P → ((E0 * E1 * E2) b c).degreeOf l ≤ 1) := by
  have e : (E0 * E1 * E2) b c = ∑ t, ∑ s, E0 b s * E1 s t * E2 t c := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [e]
  refine ⟨(MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun t _ =>
      (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s _ => (hT s t).1)),
    fun hP => (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun t _ =>
      (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s _ => (hT s t).2 hP))⟩

theorem nat_le_two {σ : ℤ} {j : Fin d4.rank} {B : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K[X]}
    (h : Mono σ j B) (ρ γ : Label d4) : (B (posEquiv d4 ρ) (posEquiv d4 γ)).natDegree ≤ 2 := by
  rcases h.cases ρ γ with h0 | ⟨h1, h2, -, h4⟩
  · rw [h0]; simp
  · rw [h4]; omega

theorem three_ne {R : Type*} [CommRing R] [IsDomain R] {A B C : R} (h : A * B * C ≠ 0) :
    A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 := by
  refine ⟨fun e => h (by simp [e]), fun e => h (by simp [e]), fun e => h (by simp [e])⟩

section Triple
variable {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {j0 j1 j2 : Fin d4.rank}
    (l0 : j0.val ≠ 2) (l1 : j1.val ≠ 2) (l2 : j2.val ≠ 2) (h01 : j0 ≠ j1) (h02 : j0 ≠ j2)
    (h12 : j1 ≠ j2)
    {B0 B1 B2 : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K[X]}
    (m0 : Mono σ j0 B0) (m1 : Mono σ j1 B1) (m2 : Mono σ j2 B2)
include hσ

include l0 l1 l2 h01 h02 h12 m0 m1 m2

theorem tdeg0 (b s t c : Label d4) :
    ((B0.map (emb 0)) (posEquiv d4 b) (posEquiv d4 s) * (B1.map (emb 1)) (posEquiv d4 s) (posEquiv d4 t) *
        (B2.map (emb 2)) (posEquiv d4 t) (posEquiv d4 c)).degreeOf 0 ≤ 2 ∧
    (¬ Sp σ j0 b c → ((B0.map (emb 0)) (posEquiv d4 b) (posEquiv d4 s) *
        (B1.map (emb 1)) (posEquiv d4 s) (posEquiv d4 t) *
        (B2.map (emb 2)) (posEquiv d4 t) (posEquiv d4 c)).degreeOf 0 ≤ 1) := by
  simp only [Matrix.map_apply]
  by_cases hT : emb 0 (B0 (posEquiv d4 b) (posEquiv d4 s)) * emb 1 (B1 (posEquiv d4 s) (posEquiv d4 t)) *
      emb 2 (B2 (posEquiv d4 t) (posEquiv d4 c)) = 0
  · rw [hT]; simp
  obtain ⟨n0, n1, n2⟩ := three_ne hT
  have n0' := emb_ne_zero n0
  have n1' := emb_ne_zero n1
  have n2' := emb_ne_zero n2
  have hdeg := (MvPolynomial.degreeOf_mul_le (0 : Fin 3) (emb 0 (B0 (posEquiv d4 b) (posEquiv d4 s)) *
      emb 1 (B1 (posEquiv d4 s) (posEquiv d4 t))) (emb 2 (B2 (posEquiv d4 t) (posEquiv d4 c))))
  have hdeg2 := MvPolynomial.degreeOf_mul_le (0 : Fin 3) (emb 0 (B0 (posEquiv d4 b) (posEquiv d4 s)))
    (emb 1 (B1 (posEquiv d4 s) (posEquiv d4 t)))
  have d0 := degreeOf_emb (0 : Fin 3) 0 (B0 (posEquiv d4 b) (posEquiv d4 s))
  have d1 := degreeOf_emb (0 : Fin 3) 1 (B1 (posEquiv d4 s) (posEquiv d4 t))
  have d2 := degreeOf_emb (0 : Fin 3) 2 (B2 (posEquiv d4 t) (posEquiv d4 c))
  simp only [if_true] at d0
  rw [if_neg (by decide)] at d1 d2
  have hle : (emb 0 (B0 (posEquiv d4 b) (posEquiv d4 s)) * emb 1 (B1 (posEquiv d4 s) (posEquiv d4 t)) *
      emb 2 (B2 (posEquiv d4 t) (posEquiv d4 c))).degreeOf 0 ≤
      (B0 (posEquiv d4 b) (posEquiv d4 s)).natDegree := by omega
  have h2 := nat_le_two m0 b s
  refine ⟨by omega, fun hnsp => ?_⟩
  by_cases hk : (B0 (posEquiv d4 b) (posEquiv d4 s)).natDegree = 2
  · exfalso; apply hnsp
    obtain ⟨p1, p2⟩ := sp_of_two hσ m0 b s n0' hk
    have e1 : t.latticeWeight = s.latticeWeight :=
      orthR_of l0 l1 h01 m1 σ hσ s t n1' p2
    have e2 : c.latticeWeight = t.latticeWeight :=
      orthR_of l0 l2 h02 m2 σ hσ t c n2' (e1.trans p2)
    exact ⟨p1, e2.trans (e1.trans p2)⟩
  · omega

theorem tdeg1 (b s t c : Label d4) :
    ((B0.map (emb 0)) (posEquiv d4 b) (posEquiv d4 s) * (B1.map (emb 1)) (posEquiv d4 s) (posEquiv d4 t) *
        (B2.map (emb 2)) (posEquiv d4 t) (posEquiv d4 c)).degreeOf 1 ≤ 2 ∧
    (¬ Sp σ j1 b c → ((B0.map (emb 0)) (posEquiv d4 b) (posEquiv d4 s) *
        (B1.map (emb 1)) (posEquiv d4 s) (posEquiv d4 t) *
        (B2.map (emb 2)) (posEquiv d4 t) (posEquiv d4 c)).degreeOf 1 ≤ 1) := by
  simp only [Matrix.map_apply]
  by_cases hT : emb 0 (B0 (posEquiv d4 b) (posEquiv d4 s)) * emb 1 (B1 (posEquiv d4 s) (posEquiv d4 t)) *
      emb 2 (B2 (posEquiv d4 t) (posEquiv d4 c)) = 0
  · rw [hT]; simp
  obtain ⟨n0, n1, n2⟩ := three_ne hT
  have n0' := emb_ne_zero n0
  have n1' := emb_ne_zero n1
  have n2' := emb_ne_zero n2
  have hdeg := (MvPolynomial.degreeOf_mul_le (1 : Fin 3) (emb 0 (B0 (posEquiv d4 b) (posEquiv d4 s)) *
      emb 1 (B1 (posEquiv d4 s) (posEquiv d4 t))) (emb 2 (B2 (posEquiv d4 t) (posEquiv d4 c))))
  have hdeg2 := MvPolynomial.degreeOf_mul_le (1 : Fin 3) (emb 0 (B0 (posEquiv d4 b) (posEquiv d4 s)))
    (emb 1 (B1 (posEquiv d4 s) (posEquiv d4 t)))
  have d0 := degreeOf_emb (1 : Fin 3) 0 (B0 (posEquiv d4 b) (posEquiv d4 s))
  have d1 := degreeOf_emb (1 : Fin 3) 1 (B1 (posEquiv d4 s) (posEquiv d4 t))
  have d2 := degreeOf_emb (1 : Fin 3) 2 (B2 (posEquiv d4 t) (posEquiv d4 c))
  simp only [if_true] at d1
  rw [if_neg (by decide)] at d0 d2
  have hle : (emb 0 (B0 (posEquiv d4 b) (posEquiv d4 s)) * emb 1 (B1 (posEquiv d4 s) (posEquiv d4 t)) *
      emb 2 (B2 (posEquiv d4 t) (posEquiv d4 c))).degreeOf 1 ≤
      (B1 (posEquiv d4 s) (posEquiv d4 t)).natDegree := by omega
  have h2 := nat_le_two m1 s t
  refine ⟨by omega, fun hnsp => ?_⟩
  by_cases hk : (B1 (posEquiv d4 s) (posEquiv d4 t)).natDegree = 2
  · exfalso; apply hnsp
    obtain ⟨p1, p2⟩ := sp_of_two hσ m1 s t n1' hk
    have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
    have e1 : b.latticeWeight = s.latticeWeight :=
      orthC_of l1 l0 h01.symm m0 (-σ) hσ' b s n0' p1
    have e2 : c.latticeWeight = t.latticeWeight :=
      orthR_of l1 l2 h12 m2 σ hσ t c n2' p2
    exact ⟨e1.trans p1, e2.trans p2⟩
  · omega

theorem tdeg2 (b s t c : Label d4) :
    ((B0.map (emb 0)) (posEquiv d4 b) (posEquiv d4 s) * (B1.map (emb 1)) (posEquiv d4 s) (posEquiv d4 t) *
        (B2.map (emb 2)) (posEquiv d4 t) (posEquiv d4 c)).degreeOf 2 ≤ 2 ∧
    (¬ Sp σ j2 b c → ((B0.map (emb 0)) (posEquiv d4 b) (posEquiv d4 s) *
        (B1.map (emb 1)) (posEquiv d4 s) (posEquiv d4 t) *
        (B2.map (emb 2)) (posEquiv d4 t) (posEquiv d4 c)).degreeOf 2 ≤ 1) := by
  simp only [Matrix.map_apply]
  by_cases hT : emb 0 (B0 (posEquiv d4 b) (posEquiv d4 s)) * emb 1 (B1 (posEquiv d4 s) (posEquiv d4 t)) *
      emb 2 (B2 (posEquiv d4 t) (posEquiv d4 c)) = 0
  · rw [hT]; simp
  obtain ⟨n0, n1, n2⟩ := three_ne hT
  have n0' := emb_ne_zero n0
  have n1' := emb_ne_zero n1
  have n2' := emb_ne_zero n2
  have hdeg := (MvPolynomial.degreeOf_mul_le (2 : Fin 3) (emb 0 (B0 (posEquiv d4 b) (posEquiv d4 s)) *
      emb 1 (B1 (posEquiv d4 s) (posEquiv d4 t))) (emb 2 (B2 (posEquiv d4 t) (posEquiv d4 c))))
  have hdeg2 := MvPolynomial.degreeOf_mul_le (2 : Fin 3) (emb 0 (B0 (posEquiv d4 b) (posEquiv d4 s)))
    (emb 1 (B1 (posEquiv d4 s) (posEquiv d4 t)))
  have d0 := degreeOf_emb (2 : Fin 3) 0 (B0 (posEquiv d4 b) (posEquiv d4 s))
  have d1 := degreeOf_emb (2 : Fin 3) 1 (B1 (posEquiv d4 s) (posEquiv d4 t))
  have d2 := degreeOf_emb (2 : Fin 3) 2 (B2 (posEquiv d4 t) (posEquiv d4 c))
  simp only [if_true] at d2
  rw [if_neg (by decide)] at d0 d1
  have hle : (emb 0 (B0 (posEquiv d4 b) (posEquiv d4 s)) * emb 1 (B1 (posEquiv d4 s) (posEquiv d4 t)) *
      emb 2 (B2 (posEquiv d4 t) (posEquiv d4 c))).degreeOf 2 ≤
      (B2 (posEquiv d4 t) (posEquiv d4 c)).natDegree := by omega
  have h2 := nat_le_two m2 t c
  refine ⟨by omega, fun hnsp => ?_⟩
  by_cases hk : (B2 (posEquiv d4 t) (posEquiv d4 c)).natDegree = 2
  · exfalso; apply hnsp
    obtain ⟨p1, p2⟩ := sp_of_two hσ m2 t c n2' hk
    have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
    have e1 : s.latticeWeight = t.latticeWeight :=
      orthC_of l2 l1 h12.symm m1 (-σ) hσ' s t n1' p1
    have e2 : b.latticeWeight = s.latticeWeight :=
      orthC_of l2 l0 h02.symm m0 (-σ) hσ' b s n0' (e1.trans p1)
    exact ⟨e2.trans (e1.trans p1), p2⟩
  · omega

end Triple

/-! ### Assembly -/

@[expose] def jj : Fin 3 → Fin d4.rank := ![nd 0, nd 1, nd 3]

theorem jj_leaf : ∀ i, (jj i).val ≠ 2 := by decide
theorem jj_inj : ∀ i k, i ≠ k → jj i ≠ jj k := by decide

theorem triple_bound {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {B0 B1 B2 : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K[X]}
    (m0 : Mono σ (jj 0) B0) (m1 : Mono σ (jj 1) B1) (m2 : Mono σ (jj 2) B2) (l : Fin 3)
    (b c : Label d4) :
    (((B0.map (emb 0)) * (B1.map (emb 1)) * (B2.map (emb 2))) (posEquiv d4 b) (posEquiv d4 c)).degreeOf l ≤ 2 ∧
    (¬ Sp σ (jj l) b c →
      (((B0.map (emb 0)) * (B1.map (emb 1)) * (B2.map (emb 2))) (posEquiv d4 b) (posEquiv d4 c)).degreeOf l ≤ 1) := by
  have l0 := jj_leaf 0
  have l1 := jj_leaf 1
  have l2 := jj_leaf 2
  have h01 := jj_inj 0 1 (by decide)
  have h02 := jj_inj 0 2 (by decide)
  have h12 := jj_inj 1 2 (by decide)
  fin_cases l
  · refine prod3_deg _ _ _ _ _ _ _ fun s t => ?_
    obtain ⟨s', rfl⟩ := (posEquiv d4).surjective s
    obtain ⟨t', rfl⟩ := (posEquiv d4).surjective t
    exact tdeg0 hσ l0 l1 l2 h01 h02 h12 m0 m1 m2 b s' t' c
  · refine prod3_deg _ _ _ _ _ _ _ fun s t => ?_
    obtain ⟨s', rfl⟩ := (posEquiv d4).surjective s
    obtain ⟨t', rfl⟩ := (posEquiv d4).surjective t
    exact tdeg1 hσ l0 l1 l2 h01 h02 h12 m0 m1 m2 b s' t' c
  · refine prod3_deg _ _ _ _ _ _ _ fun s t => ?_
    obtain ⟨s', rfl⟩ := (posEquiv d4).surjective s
    obtain ⟨t', rfl⟩ := (posEquiv d4).surjective t
    exact tdeg2 hσ l0 l1 l2 h01 h02 h12 m0 m1 m2 b s' t' c

theorem sp_height {σ : ℤ} {j : Fin d4.rank} {b c : Label d4} (h : Sp σ j b c) :
    wtF d4 (posEquiv d4 b) = -σ ∧ wtF d4 (posEquiv d4 c) = σ := by
  rw [wtF_lab, wtF_lab, height_lw, height_lw, h.1, h.2]
  simp [height, Pi.single_apply, ← Finset.mul_sum]

theorem degreeOf_Ppoly_le_three' (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K)
    (r c : Fin (nLab d4)) (hrc : wtF d4 c < wtF d4 r) (l : Fin 3) :
    (Ppoly Q r c).degreeOf l ≤ 3 := by
  obtain ⟨ρ, rfl⟩ := (posEquiv d4).surjective r
  obtain ⟨γ, rfl⟩ := (posEquiv d4).surjective c
  unfold Ppoly
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun a _ => ?_)
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun b _ => ?_)
  obtain ⟨α, rfl⟩ := (posEquiv d4).surjective a
  obtain ⟨β, rfl⟩ := (posEquiv d4).surjective b
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have h1 := (MvPolynomial.degreeOf_mul_le l (YPneg (posEquiv d4 ρ) (posEquiv d4 α))
    (MvPolynomial.C (Q (posEquiv d4 α) (posEquiv d4 β))))
  rw [MvPolynomial.degreeOf_C] at h1
  have hn := triple_bound (K := K) (Or.inl rfl)
    ((mono_PAm (K := K) (jj 0)).comp_neg) ((mono_PAm (K := K) (jj 1)).comp_neg)
    ((mono_PAm (K := K) (jj 2)).comp_neg) l ρ α
  have hp := triple_bound (K := K) (Or.inl rfl)
    (mono_PAm (K := K) (jj 0)) (mono_PAm (K := K) (jj 1)) (mono_PAm (K := K) (jj 2)) l β γ
  have eN : YPneg (K := K) (posEquiv d4 ρ) (posEquiv d4 α) =
      ((((PAm (jj 0)).map fun q => q.comp (-X)).map (emb 0)) *
        (((PAm (jj 1)).map fun q => q.comp (-X)).map (emb 1)) *
        (((PAm (jj 2)).map fun q => q.comp (-X)).map (emb 2)) :
          Matrix (Fin (nLab d4)) (Fin (nLab d4)) (R3 K)) (posEquiv d4 ρ) (posEquiv d4 α) := rfl
  have eP : YPpos (K := K) (posEquiv d4 β) (posEquiv d4 γ) =
      (((PAm (jj 0)).map (emb 0)) * ((PAm (jj 1)).map (emb 1)) * ((PAm (jj 2)).map (emb 2)) :
          Matrix (Fin (nLab d4)) (Fin (nLab d4)) (R3 K))
        (posEquiv d4 β) (posEquiv d4 γ) := rfl
  rw [eN] at h1 ⊢
  rw [eP]
  by_cases s1 : Sp 1 (jj l) ρ α
  · have s2 : ¬ Sp 1 (jj l) β γ := fun s2 => by
      have a1 := sp_height s1
      have a2 := sp_height s2
      rw [a1.1, a2.2] at hrc; omega
    have := hn.1; have := hp.2 s2; omega
  · have := hn.2 s1; have := hp.1; omega

theorem degreeOf_Qpoly_le_three' (A : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K)
    (r c : Fin (nLab d4)) (hrc : wtF d4 r < wtF d4 c) (l : Fin 3) :
    (Qpoly A r c).degreeOf l ≤ 3 := by
  obtain ⟨ρ, rfl⟩ := (posEquiv d4).surjective r
  obtain ⟨γ, rfl⟩ := (posEquiv d4).surjective c
  unfold Qpoly
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun a _ => ?_)
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun b _ => ?_)
  obtain ⟨α, rfl⟩ := (posEquiv d4).surjective a
  obtain ⟨β, rfl⟩ := (posEquiv d4).surjective b
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have h1 := (MvPolynomial.degreeOf_mul_le l (XPpos (posEquiv d4 ρ) (posEquiv d4 α))
    (MvPolynomial.C (A (posEquiv d4 α) (posEquiv d4 β))))
  rw [MvPolynomial.degreeOf_C] at h1
  have hp := triple_bound (K := K) (Or.inr rfl)
    (mono_PXm (K := K) (jj 0)) (mono_PXm (K := K) (jj 1)) (mono_PXm (K := K) (jj 2)) l ρ α
  have hn := triple_bound (K := K) (Or.inr rfl)
    ((mono_PXm (K := K) (jj 0)).comp_neg) ((mono_PXm (K := K) (jj 1)).comp_neg)
    ((mono_PXm (K := K) (jj 2)).comp_neg) l β γ
  have eN : XPneg (K := K) (posEquiv d4 β) (posEquiv d4 γ) =
      ((((PXm (jj 0)).map fun q => q.comp (-X)).map (emb 0)) *
        (((PXm (jj 1)).map fun q => q.comp (-X)).map (emb 1)) *
        (((PXm (jj 2)).map fun q => q.comp (-X)).map (emb 2)) :
          Matrix (Fin (nLab d4)) (Fin (nLab d4)) (R3 K)) (posEquiv d4 β) (posEquiv d4 γ) := rfl
  have eP : XPpos (K := K) (posEquiv d4 ρ) (posEquiv d4 α) =
      (((PXm (jj 0)).map (emb 0)) * ((PXm (jj 1)).map (emb 1)) * ((PXm (jj 2)).map (emb 2)) :
          Matrix (Fin (nLab d4)) (Fin (nLab d4)) (R3 K))
        (posEquiv d4 ρ) (posEquiv d4 α) := rfl
  rw [eP] at h1 ⊢
  rw [eN]
  by_cases s1 : Sp (-1) (jj l) ρ α
  · have s2 : ¬ Sp (-1) (jj l) β γ := fun s2 => by
      have a1 := sp_height s1
      have a2 := sp_height s2
      rw [a1.1, a2.2] at hrc; omega
    have := hp.1; have := hn.2 s2; omega
  · have := hp.2 s1; have := hn.1; omega

end CFSG.LeanEval.Ore.TrialityD4Core
