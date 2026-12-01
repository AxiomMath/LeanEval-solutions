module

public import LeanEval.Ore.Lie.F4.GaussStep

/-!
# Iteration over the simple roots
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
open Polynomial

variable {τ : Tag} {K : Type} [Field K]

/-- After a `y_j`-step, the `k`-th simple coordinate of `U'` is nonzero outside a small set of `w`. -/
theorem coord_after_R (j k : Fin τ.rank) (hkj : k ≠ j) {U : ModGL τ K} {b bk : K}
    (hU : Coord τ K j U b) (hUk : Coord τ K k U bk) (hbk : bk ≠ 0) :
    ∃ B : Finset K, B.card ≤ 2 * polySup τ ∧
      ∀ (w : K) (h : ModGL τ K), h ∈ torusGroup τ K → ∀ b' : K, w ∉ B →
        ∃ b'' : K, b'' ≠ 0 ∧ Coord τ K k (h⁻¹ * (yUnit τ K j (-w) * (U * xUnit τ K j (-b)) *
          yUnit τ K j w) * h * xUnit τ K j b') b'' := by
  classical
  obtain ⟨q, hq, rfl⟩ := hU
  have hqx : q * xUnit τ K j b * xUnit τ K j (-b) = q := by rw [xUnit_neg]; group
  rw [hqx]
  have hkq : Coord τ K k q bk := by
    have := hUk.mul_x (k := k) (j := j) hkj.symm (-b)
    rwa [hqx] at this
  have hE : Ecoord τ K k q = bk := hkq.E
  obtain ⟨R, hRdeg, hR⟩ := y_conj_poly (K := K) j q (eRow τ k) (eCol τ k)
  have hR0 : R.eval 0 = bk := by
    have := hR 0
    rw [neg_zero, yUnit_zero, one_mul, mul_one] at this
    rw [← this]
    exact hE
  have hRne : R ≠ 0 := by
    intro h; rw [h] at hR0; simp at hR0; exact hbk hR0.symm
  refine ⟨R.roots.toFinset, ?_, ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' R).trans hRdeg)
  · intro w h hh b' hw
    have hRw : R.eval w ≠ 0 := fun e =>
      hw (Multiset.mem_toFinset.2 ((mem_roots hRne).2 e))
    have hq'rad : yUnit τ K j (-w) * q * yUnit τ K j w ∈ Rad τ K j := by
      have := conj_mem_Rad (yUnit_mem_levi j (-w)) hq
      have e : (yUnit τ K j (-w))⁻¹ = yUnit τ K j w := by rw [← yUnit_neg, neg_neg]
      rwa [e] at this
    obtain ⟨β, hβ⟩ := Coord.exists (k := k) (Rad_le_pos j hq'rad)
    have hβE : β = R.eval w := by
      rw [← hβ.E, ← hR w]; rfl
    obtain ⟨ε, hε⟩ := Coord.torus (k := k) (inv_mem hh)
    have h1 := hε _ _ hβ
    simp only [inv_inv] at h1
    refine ⟨(ε : K) * β, ?_, h1.mul_x hkj.symm b'⟩
    rw [hβE]
    exact mul_ne_zero ε.ne_zero hRw


variable (τ K) in
/-- Invariant of the iteration. -/
@[expose] def Inv (j : ℕ) (V T U : ModGL τ K) : Prop :=
  V ∈ negUnipotent τ K ∧ T ∈ Hge τ K j ∧ U ∈ posUnipotent τ K ∧
    ∀ k : Fin τ.rank, j ≤ k.val → ∃ b : K, b ≠ 0 ∧ Coord τ K k U b

theorem exists_notMem_finset [Finite K] (S : Finset K) (h : S.card < Nat.card K) : ∃ w, w ∉ S := by
  classical
  by_contra hcon
  push Not at hcon
  haveI := Fintype.ofFinite K
  have : (Finset.univ : Finset K) ⊆ S := fun w _ => hcon w
  have h2 := Finset.card_le_card this
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h2
  omega

/-- The 'dirt' hypothesis: after a `y_j`-step the `k`-th coordinate survives outside a set of at
most `dd j k` parameters. -/
@[expose] def DirtHyp (τ : Tag) (K : Type) [Field K] (dd : Fin τ.rank → Fin τ.rank → ℕ) : Prop :=
  ∀ (j k : Fin τ.rank), k ≠ j → ∀ {U : ModGL τ K} {b bk : K}, Coord τ K j U b →
    Coord τ K k U bk → bk ≠ 0 →
    ∃ B : Finset K, B.card ≤ dd j k ∧
      ∀ (w : K) (h : ModGL τ K), h ∈ torusGroup τ K → ∀ b' : K, w ∉ B →
        ∃ b'' : K, b'' ≠ 0 ∧ Coord τ K k (h⁻¹ * (yUnit τ K j (-w) * (U * xUnit τ K j (-b)) *
          yUnit τ K j w) * h * xUnit τ K j b') b''

theorem step [Finite K] (dd : Fin τ.rank → Fin τ.rank → ℕ) (D : ℕ)
    (hD : ∀ j : Fin τ.rank, ∑ k ∈ Finset.univ.filter (fun k : Fin τ.rank => j.val < k.val), dd j k ≤ D) (hdirt : DirtHyp τ K dd)
    (j : Fin τ.rank) (hK : 3 + D < Nat.card K)
    {V T U : ModGL τ K} (hI : Inv τ K j.val V T U) :
    ∃ kk ∈ adjointGroup τ K, ∃ V' T' U' : ModGL τ K,
      kk * (V * T * U) * kk⁻¹ = V' * T' * U' ∧ Inv τ K (j.val + 1) V' T' U' := by
  classical
  obtain ⟨hV, hT, hU, hC⟩ := hI
  obtain ⟨t, T0', hT0', rfl⟩ := Hge_decomp j hT
  have hTtor : torusElt τ K j t * T0' ∈ torusGroup τ K := Hge_le_torus _ hT
  have hT0'tor : T0' ∈ torusGroup τ K := Hge_le_torus _ (Hge_anti (Nat.le_succ _) hT0')
  obtain ⟨c, n, hn, hVd⟩ := negUnipotent_decomp j hV
  obtain ⟨b, hb, hUj⟩ := hC j le_rfl
  obtain ⟨ε, hε⟩ := (torus_conj_xy j hTtor).2
  have hB : ∀ k : Fin τ.rank, ∃ B : Finset K, B.card ≤ dd j k ∧
      (j.val < k.val → ∀ (w : K) (h : ModGL τ K), h ∈ torusGroup τ K → ∀ b' : K, w ∉ B →
        ∃ b'' : K, b'' ≠ 0 ∧ Coord τ K k (h⁻¹ * (yUnit τ K j (-w) * (U * xUnit τ K j (-b)) *
          yUnit τ K j w) * h * xUnit τ K j b') b'') := by
    intro k
    by_cases hk : j.val < k.val
    · obtain ⟨bk, hbk, hUk⟩ := hC k hk.le
      have hkj : k ≠ j := fun e => by rw [e] at hk; exact lt_irrefl _ hk
      obtain ⟨B, hBc, hBg⟩ := hdirt j k hkj hUj hUk hbk
      exact ⟨B, hBc, fun _ => hBg⟩
    · exact ⟨∅, by simp, fun h => absurd h hk⟩
  choose B hBc hBg using hB
  obtain ⟨γ, hγ⟩ : ∃ γ : K, γ = -((ε : K) * b) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : K, α = (ε : K) - 1 - c * b := ⟨_, rfl⟩
  set P : K[X] := C c + C α * X + C γ * X ^ 2 with hP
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
  set S : Finset K := {b⁻¹} ∪ P.roots.toFinset ∪
    (Finset.univ.filter fun k : Fin τ.rank => j.val < k.val).biUnion B with hS
  have hScard : S.card < Nat.card K := by
    have h1 : S.card ≤ 1 + P.roots.toFinset.card +
        ((Finset.univ.filter fun k : Fin τ.rank => j.val < k.val).biUnion B).card := by
      refine (Finset.card_union_le _ _).trans ?_
      refine Nat.add_le_add ((Finset.card_union_le _ _).trans ?_) le_rfl
      simp
    have h2 : P.roots.toFinset.card ≤ 2 := (Multiset.toFinset_card_le _).trans
      ((card_roots' P).trans hPdeg)
    have h3 : ((Finset.univ.filter fun k : Fin τ.rank => j.val < k.val).biUnion B).card ≤ D := by
      refine (Finset.card_biUnion_le).trans ?_
      refine le_trans (Finset.sum_le_sum fun k _ => hBc k) ?_
      exact hD j
    omega
  obtain ⟨w, hwS⟩ := exists_notMem_finset S hScard
  have hwb : w ≠ b⁻¹ := fun e => hwS (by simp [hS, e])
  have hwP : P.eval w ≠ 0 := fun e => hwS (by
    simp only [hS, Finset.mem_union]
    left; right
    exact Multiset.mem_toFinset.2 ((mem_roots hPne).2 e))
  have hwB : ∀ k : Fin τ.rank, j.val < k.val → w ∉ B k := fun k hjk hk => hwS (by
    simp only [hS, Finset.mem_union]
    right
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjk⟩, hk⟩)
  have hbw : 1 - b * w ≠ 0 := by
    intro e
    apply hwb
    field_simp
    linear_combination -e
  have hbw' : 1 - w * b ≠ 0 := by rwa [mul_comm]
  -- the parameters
  obtain ⟨c0, hc0⟩ : ∃ c0 : K, c0 = w / (1 - b * w) := ⟨_, rfl⟩
  have e1 : 1 + b * c0 = (1 - b * w)⁻¹ := by
    rw [hc0]; field_simp; ring
  have hνy : 1 + b * c0 ≠ 0 := by rw [e1]; exact inv_ne_zero hbw
  have hw' : c0 / (1 + b * c0) = w := by
    rw [e1, hc0]; field_simp
  have hq'rad : yUnit τ K j (-w) * (U * xUnit τ K j (-b)) * yUnit τ K j w ∈ Rad τ K j := by
    obtain ⟨q0, hq0, hU0⟩ := hUj
    have hqx : U * xUnit τ K j (-b) = q0 := by rw [hU0, xUnit_neg]; group
    rw [hqx]
    have := conj_mem_Rad (yUnit_mem_levi j (-w)) hq0
    have e : (yUnit τ K j (-w))⁻¹ = yUnit τ K j w := by rw [← yUnit_neg, neg_neg]
    rwa [e] at this
  obtain ⟨n', hn', hRes⟩ := stepR j hTtor hn hVd hUj hνy ε hε
  rw [hw'] at hRes
  obtain ⟨hy, hhy⟩ : ∃ hy : ModGL τ K, hy = torusElt τ K j (Units.mk0 (1 + b * c0) hνy) :=
    ⟨_, rfl⟩
  rw [← hhy] at hRes
  have hy_tor : hy ∈ torusGroup τ K := by rw [hhy]; exact torusElt_mem_torusGroup j _
  obtain ⟨c', hc'⟩ : ∃ c' : K, c' = c - c0 + (ε : K) * w := ⟨_, rfl⟩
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
  obtain ⟨νx, hνx⟩ : ∃ νx : K, νx = ((t⁻¹ : Kˣ) : K) * (1 - b * w) := ⟨_, rfl⟩
  have hνx0 : νx ≠ 0 := by rw [hνx]; exact mul_ne_zero (Units.ne_zero _) hbw
  obtain ⟨s, hs⟩ : ∃ s : K, s = (νx - 1) / c' := ⟨_, rfl⟩
  have hsν : 1 + s * c' = νx := by rw [hs]; field_simp; ring
  have hν2 : 1 + s * c' ≠ 0 := by rw [hsν]; exact hνx0
  have hT1 : torusElt τ K j t * T0' * hy ∈ torusGroup τ K := mul_mem hTtor hy_tor
  obtain ⟨U', hU'⟩ : ∃ U' : ModGL τ K, U' = hy⁻¹ * (yUnit τ K j (-w) * (U * xUnit τ K j (-b)) *
    yUnit τ K j w) * hy * xUnit τ K j (b / (1 + b * c0)) := ⟨_, rfl⟩
  rw [← hU'] at hRes
  obtain ⟨ε', hε'⟩ := (torus_conj_xy j (inv_mem hT1)).1
  obtain ⟨n'', hn'', hX⟩ := stepX j (U := U') hT1 hn' (c := c') (s := s) rfl hν2 ε' hε'
  have hkk : xUnit τ K j s * yUnit τ K j (-c0) ∈ adjointGroup τ K :=
    mul_mem (xUnit_mem_adjointGroup j s) (yUnit_mem_adjointGroup j (-c0))
  obtain ⟨hx, hhx⟩ : ∃ hx : ModGL τ K, hx = torusElt τ K j (Units.mk0 (1 + s * c') hν2) :=
    ⟨_, rfl⟩
  rw [← hhx] at hX
  have hx_tor : hx ∈ torusGroup τ K := by rw [hhx]; exact torusElt_mem_torusGroup j _
  have hU'pos : U' ∈ posUnipotent τ K := by
    rw [hU']
    exact mul_mem (Rad_le_pos j (conj_inv_mem_Rad (torus_mem_levi hy_tor) hq'rad))
      (xUnit_mem_pos j _)
  refine ⟨_, hkk, yUnit τ K j (c' / (1 + s * c')) * n'', (torusElt τ K j t * T0' * hy) * hx,
    xUnit τ K j ((ε' : K) * (s / (1 + s * c'))) * U' * xUnit τ K j (-s), ?_, ?_⟩
  · have hconj : (xUnit τ K j s * yUnit τ K j (-c0)) * (V * (torusElt τ K j t * T0') * U) *
        (xUnit τ K j s * yUnit τ K j (-c0))⁻¹ =
        xUnit τ K j s * (yUnit τ K j (-c0) * (V * (torusElt τ K j t * T0') * U) *
          yUnit τ K j c0) * xUnit τ K j (-s) := by
      simp only [mul_inv_rev, yUnit_neg, xUnit_neg, inv_inv]; group
    rw [hconj, hRes]
    exact hX
  · refine ⟨mul_mem (yUnit_mem_neg j _) (NegRad_le_neg j hn''), ?_, ?_, ?_⟩
    · have hmk : hx = torusElt τ K j (Units.mk0 νx hνx0) := by
        rw [hhx]; congr 1; exact Units.ext hsν
      have hprod : torusElt τ K j t * hy * hx = 1 := by
        rw [hmk, hhy, ← torusElt_mul, ← torusElt_mul]
        have : t * Units.mk0 (1 + b * c0) hνy * Units.mk0 νx hνx0 = 1 := by
          apply Units.ext
          simp only [Units.val_mul, Units.val_mk0, Units.val_one]
          rw [e1, hνx]
          field_simp
          exact Units.mul_inv t
        rw [this, torusElt_one]
      have hc1 : T0' * hy = hy * T0' := torus_comm hT0'tor hy_tor
      have hc2 : T0' * hx = hx * T0' := torus_comm hT0'tor hx_tor
      have : torusElt τ K j t * T0' * hy * hx = T0' := by
        calc torusElt τ K j t * T0' * hy * hx
            = torusElt τ K j t * (T0' * hy) * hx := by group
          _ = torusElt τ K j t * (hy * T0') * hx := by rw [hc1]
          _ = torusElt τ K j t * hy * (T0' * hx) := by group
          _ = torusElt τ K j t * hy * (hx * T0') := by rw [hc2]
          _ = (torusElt τ K j t * hy * hx) * T0' := by group
          _ = T0' := by rw [hprod, one_mul]
      rw [this]
      exact hT0'
    · exact mul_mem (mul_mem (xUnit_mem_pos j _) hU'pos) (xUnit_mem_pos j _)
    · intro k hk
      have hjk : j.val < k.val := by omega
      have hkj : k ≠ j := fun e => by rw [e] at hjk; exact lt_irrefl _ hjk
      obtain ⟨b'', hb'', hCk⟩ := hBg k hjk w hy hy_tor (b / (1 + b * c0)) (hwB k hjk)
      rw [← hU'] at hCk
      exact ⟨b'', hb'', (hCk.x_mul hkj.symm _).mul_x hkj.symm _⟩


theorem iterate [Finite K] (dd : Fin τ.rank → Fin τ.rank → ℕ) (D : ℕ)
    (hD : ∀ j : Fin τ.rank, ∑ k ∈ Finset.univ.filter (fun k : Fin τ.rank => j.val < k.val), dd j k ≤ D) (hdirt : DirtHyp τ K dd)
    (hK : 3 + D < Nat.card K) :
    ∀ (m j : ℕ), j + m = τ.rank → ∀ V T U : ModGL τ K, Inv τ K j V T U →
      ∃ kk ∈ adjointGroup τ K, ∃ V' U' : ModGL τ K, V' ∈ negUnipotent τ K ∧
        U' ∈ posUnipotent τ K ∧ kk * (V * T * U) * kk⁻¹ = V' * U' := by
  intro m
  induction m with
  | zero =>
    intro j hj V T U hI
    obtain ⟨hV, hT, hU, -⟩ := hI
    have : j = τ.rank := by omega
    subst this
    rw [Hge_rank, Subgroup.mem_bot] at hT
    subst hT
    exact ⟨1, one_mem _, V, U, hV, hU, by simp⟩
  | succ m ih =>
    intro j hj V T U hI
    have hjr : j < τ.rank := by omega
    obtain ⟨kk, hkk, V', T', U', he, hI'⟩ := step dd D hD hdirt ⟨j, hjr⟩ hK hI
    obtain ⟨kk2, hkk2, V'', U'', hV'', hU'', he2⟩ := ih (j + 1) (by omega) V' T' U' hI'
    refine ⟨kk2 * kk, mul_mem hkk2 hkk, V'', U'', hV'', hU'', ?_⟩
    rw [← he2, ← he]
    group

end CFSG.LeanEval.Ore.Chev
