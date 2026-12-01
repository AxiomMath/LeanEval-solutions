module

public import LeanEval.Ore.Lie.GaussAbstract.Step
public import LeanEval.Ore.Lie.GaussAbstract.Avoid
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Iteration over the relative simple roots, abstractly (port of `Lie/F4/GaussIter.lean`)

`DirtProp D` is the only place where the polynomial avoidance of the concrete root calculus enters:
after the `y_j(w)`-step, the `k`-th simple coordinate stays nonzero for all but `bad j k` parameters
`w ∈ A j`.  Produce it from `Avoid.exists_common_nonroot` (and, for field-extension orbits, from the
Frobenius-twisted version in `Avoid`).
-/

public section

namespace CFSG.LeanEval.Ore.GaussAbstract

open Polynomial

variable {G : Type*} [Group G] {n : ℕ} {A : Fin n → Type} [∀ j, Field (A j)]
  (D : GaussCore G n A)

/-- After a `y_j`-step, the `k`-th simple coordinate of `U'` is nonzero outside `bad j k` values. -/
@[expose] def DirtProp : Prop :=
  ∀ (j k : Fin n), k ≠ j → ∀ {U : G} {b : A j} {bk : A k},
    D.Coord j U b → D.Coord k U bk → bk ≠ 0 →
    ∃ B : Finset (A j), B.card ≤ D.bad j k ∧
      ∀ (w : A j) (h : G), h ∈ D.Tor → ∀ b' : A j, w ∉ B →
        ∃ b'' : A k, b'' ≠ 0 ∧ D.Coord k (h⁻¹ * (D.y j (-w) * (U * D.x j (-b)) *
          D.y j w) * h * D.x j b') b''

theorem GaussCore.conj_inv_rad {j : Fin n} {u q : G} (hu : u ∈ D.Levi j) (hq : q ∈ D.Rad j) :
    u⁻¹ * q * u ∈ D.Rad j := by
  have := D.conj_rad j (inv_mem hu) hq
  simpa using this

/-- Invariant of the iteration. -/
@[expose] def Inv (j : ℕ) (V T U : G) : Prop :=
  V ∈ D.Neg ∧ T ∈ D.Hge j ∧ U ∈ D.Pos ∧
    ∀ k : Fin n, j ≤ k.val → ∃ b : A k, b ≠ 0 ∧ D.Coord k U b

variable {D}

theorem step [∀ j, Finite (A j)] (hdirt : DirtProp D)
    (hK : ∀ j : Fin n, 3 + ∑ k ∈ Finset.univ.filter (fun k : Fin n => j.val < k.val), D.bad j k < Nat.card (A j))
    (j : Fin n) {V T U : G} (hI : Inv D j.val V T U) :
    ∃ kk ∈ D.Adj, ∃ V' T' U' : G,
      kk * (V * T * U) * kk⁻¹ = V' * T' * U' ∧ Inv D (j.val + 1) V' T' U' := by
  classical
  obtain ⟨hV, hT, hU, hC⟩ := hI
  obtain ⟨t, T0', hT0', rfl⟩ := D.hge_decomp j hT
  have hTtor : D.tor j t * T0' ∈ D.Tor := D.hge_le_tor _ hT
  have hT0'tor : T0' ∈ D.Tor := D.hge_le_tor _ (D.hge_anti (Nat.le_succ _) hT0')
  obtain ⟨c, nn, hn, hVd⟩ := D.neg_decomp j hV
  obtain ⟨b, hb, hUj⟩ := hC j le_rfl
  obtain ⟨ε, hε⟩ := (D.tor_conj j hTtor).2
  have hB : ∀ k : Fin n, ∃ B : Finset (A j), B.card ≤ D.bad j k ∧
      (j.val < k.val → ∀ (w : A j) (h : G), h ∈ D.Tor → ∀ b' : A j, w ∉ B →
        ∃ b'' : A k, b'' ≠ 0 ∧ D.Coord k (h⁻¹ * (D.y j (-w) * (U * D.x j (-b)) *
          D.y j w) * h * D.x j b') b'') := by
    intro k
    by_cases hk : j.val < k.val
    · obtain ⟨bk, hbk, hUk⟩ := hC k hk.le
      have hkj : k ≠ j := fun e => by rw [e] at hk; exact lt_irrefl _ hk
      obtain ⟨B, hBc, hBg⟩ := hdirt j k hkj hUj hUk hbk
      exact ⟨B, hBc, fun _ => hBg⟩
    · exact ⟨∅, by simp, fun h => absurd h hk⟩
  choose B hBc hBg using hB
  obtain ⟨γ, hγ⟩ : ∃ γ : A j, γ = -((ε : A j) * b) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : A j, α = (ε : A j) - 1 - c * b := ⟨_, rfl⟩
  set P : (A j)[X] := C c + C α * X + C γ * X ^ 2 with hP
  have hP2 : P.coeff 2 = γ := by
    rw [hP]
    simp [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  have hγne : γ ≠ 0 := by
    rw [hγ]
    exact neg_ne_zero.2 (mul_ne_zero ε.ne_zero hb)
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0] at hP2
    simp at hP2
    exact hγne hP2.symm
  have hPdeg : P.natDegree ≤ 2 := by
    rw [hP]
    compute_degree
  set S : Finset (A j) := {b⁻¹} ∪ P.roots.toFinset ∪
    (Finset.univ.filter fun k : Fin n => j.val < k.val).biUnion B with hS
  have hScard : S.card < Nat.card (A j) := by
    have h1 : S.card ≤ 1 + P.roots.toFinset.card +
        ((Finset.univ.filter fun k : Fin n => j.val < k.val).biUnion B).card := by
      refine (Finset.card_union_le _ _).trans ?_
      refine Nat.add_le_add ((Finset.card_union_le _ _).trans ?_) le_rfl
      simp
    have h2 : P.roots.toFinset.card ≤ 2 := (Multiset.toFinset_card_le _).trans
      ((card_roots' P).trans hPdeg)
    have h3 : ((Finset.univ.filter fun k : Fin n => j.val < k.val).biUnion B).card ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => j.val < k.val), D.bad j k :=
      (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun k _ => hBc k)
    have h6 := hK j
    omega
  obtain ⟨w, hwS⟩ := exists_notMem_finset S hScard
  have hwb : w ≠ b⁻¹ := fun e => hwS (by simp [hS, e])
  have hwP : P.eval w ≠ 0 := fun e => hwS (by
    simp only [hS, Finset.mem_union]
    left; right
    exact Multiset.mem_toFinset.2 ((mem_roots hPne).2 e))
  have hwB : ∀ k : Fin n, j.val < k.val → w ∉ B k := fun k hjk hk => hwS (by
    simp only [hS, Finset.mem_union]
    right
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjk⟩, hk⟩)
  have hbw : 1 - b * w ≠ 0 := by
    intro e
    apply hwb
    exact eq_inv_of_mul_eq_one_right (by linear_combination -e)
  have hbw' : 1 - w * b ≠ 0 := by rwa [mul_comm]
  -- the parameters
  obtain ⟨c0, hc0⟩ : ∃ c0 : A j, c0 = w / (1 - b * w) := ⟨_, rfl⟩
  have e1 : 1 + b * c0 = (1 - b * w)⁻¹ := by
    rw [hc0]; field_simp; ring
  have hνy : 1 + b * c0 ≠ 0 := by rw [e1]; exact inv_ne_zero hbw
  have hw' : c0 / (1 + b * c0) = w := by
    rw [e1, hc0]; field_simp
  have hq'rad : D.y j (-w) * (U * D.x j (-b)) * D.y j w ∈ D.Rad j := by
    obtain ⟨q0, hq0, hU0⟩ := hUj
    have hqx : U * D.x j (-b) = q0 := by rw [hU0, D.x_neg]; group
    rw [hqx]
    have := D.conj_rad j (D.y_mem_levi j (-w)) hq0
    have e : (D.y j (-w))⁻¹ = D.y j w := by rw [← D.y_neg, neg_neg]
    rwa [e] at this
  obtain ⟨n', hn', hRes⟩ := stepR j hTtor hn hVd hUj hνy ε hε
  rw [hw'] at hRes
  obtain ⟨hy, hhy⟩ : ∃ hy : G, hy = D.tor j (Units.mk0 (1 + b * c0) hνy) :=
    ⟨_, rfl⟩
  rw [← hhy] at hRes
  have hy_tor : hy ∈ D.Tor := by rw [hhy]; exact D.tor_mem_tor j _
  obtain ⟨c', hc'⟩ : ∃ c' : A j, c' = c - c0 + (ε : A j) * w := ⟨_, rfl⟩
  rw [← hc'] at hRes
  have hc'P : c' * (1 - b * w) = P.eval w := by
    have : P.eval w = c + α * w + γ * w ^ 2 := by simp [hP]
    rw [this, hα, hγ, hc', hc0]
    field_simp
    ring
  have hc'0 : c' ≠ 0 := by
    intro h0
    apply hwP
    rw [← hc'P, h0, zero_mul]
  obtain ⟨νx, hνx⟩ : ∃ νx : A j, νx = ((t⁻¹ : (A j)ˣ) : A j) * (1 - b * w) := ⟨_, rfl⟩
  have hνx0 : νx ≠ 0 := by rw [hνx]; exact mul_ne_zero (Units.ne_zero _) hbw
  obtain ⟨s, hs⟩ : ∃ s : A j, s = (νx - 1) / c' := ⟨_, rfl⟩
  have hsν : 1 + s * c' = νx := by rw [hs]; field_simp; ring
  have hν2 : 1 + s * c' ≠ 0 := by rw [hsν]; exact hνx0
  have hT1 : D.tor j t * T0' * hy ∈ D.Tor := mul_mem hTtor hy_tor
  obtain ⟨U', hU'⟩ : ∃ U' : G, U' = hy⁻¹ * (D.y j (-w) * (U * D.x j (-b)) *
    D.y j w) * hy * D.x j (b / (1 + b * c0)) := ⟨_, rfl⟩
  rw [← hU'] at hRes
  obtain ⟨ε', hε'⟩ := (D.tor_conj j (inv_mem hT1)).1
  obtain ⟨n'', hn'', hX⟩ := stepX j (U := U') hT1 hn' (c := c') (s := s) rfl hν2 ε' hε'
  have hkk : D.x j s * D.y j (-c0) ∈ D.Adj :=
    mul_mem (D.x_mem_adj j s) (D.y_mem_adj j (-c0))
  obtain ⟨hx, hhx⟩ : ∃ hx : G, hx = D.tor j (Units.mk0 (1 + s * c') hν2) :=
    ⟨_, rfl⟩
  rw [← hhx] at hX
  have hx_tor : hx ∈ D.Tor := by rw [hhx]; exact D.tor_mem_tor j _
  have hU'pos : U' ∈ D.Pos := by
    rw [hU']
    exact mul_mem (D.rad_le_pos j (D.conj_inv_rad (D.tor_le_levi j hy_tor) hq'rad))
      (D.x_mem_pos j _)
  refine ⟨_, hkk, D.y j (c' / (1 + s * c')) * n'', (D.tor j t * T0' * hy) * hx,
    D.x j ((ε' : A j) * (s / (1 + s * c'))) * U' * D.x j (-s), ?_, ?_⟩
  · have hconj : (D.x j s * D.y j (-c0)) * (V * (D.tor j t * T0') * U) *
        (D.x j s * D.y j (-c0))⁻¹ =
        D.x j s * (D.y j (-c0) * (V * (D.tor j t * T0') * U) *
          D.y j c0) * D.x j (-s) := by
      simp only [mul_inv_rev, D.y_neg, D.x_neg, inv_inv]; group
    rw [hconj, hRes]
    exact hX
  · refine ⟨mul_mem (D.y_mem_neg j _) (D.negrad_le_neg j hn''), ?_, ?_, ?_⟩
    · have hmk : hx = D.tor j (Units.mk0 νx hνx0) := by
        rw [hhx]; congr 1; exact Units.ext hsν
      have hprod : D.tor j t * hy * hx = 1 := by
        rw [hmk, hhy, ← D.tor_mul, ← D.tor_mul]
        have : t * Units.mk0 (1 + b * c0) hνy * Units.mk0 νx hνx0 = 1 := by
          apply Units.ext
          simp only [Units.val_mul, Units.val_mk0, Units.val_one]
          rw [e1, hνx]
          field_simp
          exact Units.mul_inv t
        rw [this, D.tor_one]
      have hc1 : T0' * hy = hy * T0' := D.tor_comm hT0'tor hy_tor
      have hc2 : T0' * hx = hx * T0' := D.tor_comm hT0'tor hx_tor
      have : D.tor j t * T0' * hy * hx = T0' := by
        calc D.tor j t * T0' * hy * hx
            = D.tor j t * (T0' * hy) * hx := by group
          _ = D.tor j t * (hy * T0') * hx := by rw [hc1]
          _ = D.tor j t * hy * (T0' * hx) := by group
          _ = D.tor j t * hy * (hx * T0') := by rw [hc2]
          _ = (D.tor j t * hy * hx) * T0' := by group
          _ = T0' := by rw [hprod, one_mul]
      rw [this]
      exact hT0'
    · exact mul_mem (mul_mem (D.x_mem_pos j _) hU'pos) (D.x_mem_pos j _)
    · intro k hk
      have hjk : j.val < k.val := by omega
      have hkj : k ≠ j := fun e => by rw [e] at hjk; exact lt_irrefl _ hjk
      obtain ⟨b'', hb'', hCk⟩ := hBg k hjk w hy hy_tor (b / (1 + b * c0)) (hwB k hjk)
      rw [← hU'] at hCk
      exact ⟨b'', hb'', (hCk.x_mul hkj.symm _).mul_x hkj.symm _⟩


theorem iterate [∀ j, Finite (A j)] (hdirt : DirtProp D)
    (hK : ∀ j : Fin n, 3 + ∑ k ∈ Finset.univ.filter (fun k : Fin n => j.val < k.val), D.bad j k < Nat.card (A j)) :
    ∀ (m j : ℕ), j + m = n → ∀ V T U : G, Inv D j V T U →
      ∃ kk ∈ D.Adj, ∃ V' U' : G, V' ∈ D.Neg ∧
        U' ∈ D.Pos ∧ kk * (V * T * U) * kk⁻¹ = V' * U' := by
  intro m
  induction m with
  | zero =>
    intro j hj V T U hI
    obtain ⟨hV, hT, hU, -⟩ := hI
    have : j = n := by omega
    subst this
    rw [D.hge_top, Subgroup.mem_bot] at hT
    subst hT
    exact ⟨1, one_mem _, V, U, hV, hU, by simp⟩
  | succ m ih =>
    intro j hj V T U hI
    have hjr : j < n := by omega
    obtain ⟨kk, hkk, V', T', U', he, hI'⟩ := step hdirt hK ⟨j, hjr⟩ hI
    obtain ⟨kk2, hkk2, V'', U'', hV'', hU'', he2⟩ := ih (j + 1) (by omega) V' T' U' hI'
    refine ⟨kk2 * kk, mul_mem hkk2 hkk, V'', U'', hV'', hU'', ?_⟩
    rw [← he2, ← he]
    group

end CFSG.LeanEval.Ore.GaussAbstract
