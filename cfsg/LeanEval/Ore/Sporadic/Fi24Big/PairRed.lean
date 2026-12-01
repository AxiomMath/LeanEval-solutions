module

public import LeanEval.Ore.Sporadic.Fi24Big.ClsFinal
public import LeanEval.Ore.Sporadic.Fi24Big.FixT
public import LeanEval.Ore.Sporadic.Fi24Big.ClsPair
public import LeanEval.Ore.Sporadic.CertKitBig.PairRed

/-!
# Fi24' × CertKitBig: non-conjugacy by an orbit-reduced transporter search

`nonconj_of_search_red0`: as `nonconj_of_search`, but only the level-0 nodes whose image lies in the
mask `M0` (representatives of the cycles of `g₂'` on the points) are searched; the forest
`forestMask … [cs2] M0 F = some Mf` certifies that all level-0 images lie in the `⟨g₂'⟩`-orbits of `M0`.
Chunkable forms: `forestMask_append`, `rangeOK_split`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Fi24.Native CFSG.Sporadic.Th
  CFSG.Sporadic.Th.Native CFSG.Perm CFSG.Perm.Native CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three _root_.Timmesfeld.Fi24Cl
  CFSG.KC.Fi24FixP CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt
  CertificateChecks.KernelFi24OrbL CFSG.KD.Fi24Net CFSG.KS.Fi24Net

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000


/-- forest steps along the chains `r, v₁, v₂, …` (each `vᵢ` is sent to its predecessor by `g₂'`) -/
@[expose] def cycG : List (ℕ × List ℕ) → List (ℕ × ℕ × ℕ)
  | [] => []
  | (r, vs) :: rest => chainG r vs ++ cycG rest
where
  chainG (u : ℕ) : List ℕ → List (ℕ × ℕ × ℕ)
    | [] => []
    | v :: vs => (v, u, 0) :: chainG v vs

theorem cycG_append (a b : List (ℕ × List ℕ)) : cycG (a ++ b) = cycG a ++ cycG b := by
  induction a with
  | nil => rfl
  | cons e a ih =>
    obtain ⟨r, vs⟩ := e
    simp only [List.cons_append, cycG, ih, List.append_assoc]

/-- `k` forest edges `(v, u, j)` packed as 42-bit digits of `D` (little endian) -/
@[expose] def edgesU (D : ℕ) : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | k + 1 => (D % 2 ^ 19, D / 2 ^ 19 % 2 ^ 19, D / 2 ^ 38 % 16) :: edgesU (D / 2 ^ 42) k

open Fi24Tables in
/-- two valid path codes agreeing on the six base points commute -/
theorem comm_of_base {x y : List PA} (hx : (pathR fi24_checks).Valid x)
    (hy : (pathR fi24_checks).Valid y)
    (h : ∀ j < 6, (pathR fi24_checks).ev (x ++ y) j = (pathR fi24_checks).ev (y ++ x) j) :
    (pathR fi24_checks).perm x * (pathR fi24_checks).perm y =
      (pathR fi24_checks).perm y * (pathR fi24_checks).perm x := by
  have hxy := (pathEnc (pathR fi24_checks)).mc_pr (x := x) (y := y) ⟨hx, rfl⟩ ⟨hy, rfl⟩
  have hyx := (pathEnc (pathR fi24_checks)).mc_pr (x := y) (y := x) ⟨hy, rfl⟩ ⟨hx, rfl⟩
  have h1 := (pathR fi24_checks).perm_mem x hx
  have h2 := (pathR fi24_checks).perm_mem y hy
  have : ((pathR fi24_checks).perm y * (pathR fi24_checks).perm x)⁻¹ *
      ((pathR fi24_checks).perm x * (pathR fi24_checks).perm y) = 1 := by
    apply (chain fi24_checks).2.1 _ ((GpR fi24T.π).mul_mem ((GpR fi24T.π).inv_mem
      ((GpR fi24T.π).mul_mem h2 h1)) ((GpR fi24T.π).mul_mem h1 h2))
    intro j hj
    rw [app_mul]
    have e1 := (pathEnc (pathR fi24_checks)).dg_pr hxy (show j < 306936 by omega)
    have e2 := (pathEnc (pathR fi24_checks)).dg_pr hyx (show j < 306936 by omega)
    change (pathR fi24_checks).ev (x ++ y) j = _ at e1
    change (pathR fi24_checks).ev (y ++ x) j = _ at e2
    rw [← e1, h j hj, e2, app_inv_app]
  exact (inv_mul_eq_one.1 this).symm

theorem rangeOK_split (P : ℕ → Bool) {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi)
    (a : rangeOK P lo mid = true) (b : rangeOK P mid hi = true) : rangeOK P lo hi = true := by
  unfold rangeOK at *
  rw [List.all_eq_true] at *
  intro k hk
  rw [List.mem_range'] at hk
  obtain ⟨i, hi', rfl⟩ := hk
  by_cases hc : i < mid - lo
  · exact a _ (List.mem_range'.2 ⟨i, hc, rfl⟩)
  · exact b _ (List.mem_range'.2 ⟨i - (mid - lo), by omega, by omega⟩)

theorem rangeOK_all {P : ℕ → Bool} {N : ℕ} (h : rangeOK P 0 N = true) : ∀ k < N, P k = true := by
  intro k hk
  unfold rangeOK at h
  exact List.all_eq_true.1 h k (List.mem_range'.2 ⟨k, by omega, by omega⟩)

/-- the per-node condition of the reduced level-0 scan -/
@[expose] def redT (c : Cfg 306936 6 (List PA)) (M0 : ℕ) (k : ℕ) : Bool :=
  !M0.testBit (c.E.dg [(false, 0, k)] 0) || !c.condK 0 c.E.idC [(false, 0, k)] ||
    Nat.beq (c.sub 5 1 [(false, 0, k)]) 0

open Fi24Tables in
/-- **Non-conjugacy by an orbit-reduced transporter search.** -/
theorem nonconj_of_search_red0 (rw1 cw1 rw2 cw2 : List ℕ)
    (hr1 : ∀ l ∈ rw1, l < 26) (hc1 : ∀ l ∈ cw1, l < 26)
    (hr2 : ∀ l ∈ rw2, l < 26) (hc2 : ∀ l ∈ cw2, l < 26)
    {cs cs2 : List PA} (hv : (pathR fi24_checks).Valid cs) (hv2 : (pathR fi24_checks).Valid cs2)
    (hb : ∀ j < 6, (pathR fi24_checks).ev cs j = piF (evS (cw1 ++ rw1 ++ invW cw1).reverse cb[j]!))
    (hb2 : ∀ j < 6, (pathR fi24_checks).ev cs2 j = piF (evS (cw2 ++ rw2 ++ invW cw2).reverse cb[j]!))
    (ord FXs : ℕ) (frc : ℕ → Option (ℕ × ℕ)) (hf0 : frc 0 = none)
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧
      (fun z => (pathR fi24_checks).ev cs z)^[e] j = i)
    (xs : List (List PA))
    (hxs : ∀ x ∈ xs, (pathR fi24_checks).Valid x ∧ ∀ j < 6,
      (pathR fi24_checks).ev (x ++ cs2) j = (pathR fi24_checks).ev (cs2 ++ x) j)
    {M0 : ℕ} {F : List (ℕ × ℕ × ℕ)}
    (hfor : forestMask (cfgF fi24_checks ord FXs [] frc cs cs2).E (cs2 :: xs) M0 F =
      some (2 ^ 306936 - 1))
    (hsub : rangeOK (redT (cfgF fi24_checks ord FXs [] frc cs cs2) M0) 0 306936 = true) :
    ¬ IsConj (wordElt rw1) (wordElt rw2) := by
  intro hconj
  set g1 : J := wordElt cw1 * wordElt rw1 * (wordElt cw1)⁻¹ with hg1
  set g2 : J := wordElt cw2 * wordElt rw2 * (wordElt cw2)⁻¹ with hg2
  have hc : IsConj g1 g2 := by
    obtain ⟨u, hu⟩ := isConj_iff.1 hconj
    rw [isConj_iff]
    refine ⟨wordElt cw2 * u * (wordElt cw1)⁻¹, ?_⟩
    rw [hg1, hg2, ← hu]
    group
  have hbase1 := hbase_word rw1 cw1 hr1 hc1 hb
  have hbase2 := hbase_word rw2 cw2 hr2 hc2 hb2
  have hτ1 := perm_eq_img fi24_checks g1 hv hbase1
  have hτ2 := perm_eq_img fi24_checks g2 hv2 hbase2
  have hG1 : (pathR fi24_checks).perm cs ∈ GpR fi24T.π := (pathR fi24_checks).perm_mem cs hv
  have hG2 : (pathR fi24_checks).perm cs2 ∈ GpR fi24T.π := (pathR fi24_checks).perm_mem cs2 hv2
  have S := setupF fi24_checks ord FXs [] frc hv hv2 (fwd_frc fi24_checks g1 hv frc hbase1 hfrc)
    (by intro fp hfp; simp at hfp)
  have hT0 := hT0_of (cs := cs2) hf0 []
  have hnt : ¬ ∃ y ∈ GpR fi24T.π, y * (pathR fi24_checks).perm cs = (pathR fi24_checks).perm cs2 * y := by
    refine no_transporter_red0 S (by norm_num) (gens := cs2 :: xs) (F := F) (M0 := M0)
      (Mf := 2 ^ 306936 - 1) ?_ hfor ?_ ?_
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, hG2, ⟨hv2, rfl⟩, rfl⟩
      · obtain ⟨hxv, hxb⟩ := hxs x hx
        exact ⟨_, (pathR fi24_checks).perm_mem x hxv, ⟨hxv, rfl⟩,
          comm_of_base hxv hv2 (fun j hj => hxb j hj)⟩
    · intro t ht
      obtain ⟨τ, -, hτ⟩ := S.Ts_mem 0 (by norm_num) _ t ht
      rw [(cfgF fi24_checks ord FXs [] frc cs cs2).E.dg_pr hτ (by norm_num), Nat.testBit_two_pow_sub_one]
      simpa using app_lt τ (show 0 < 306936 by norm_num)
    · intro t ht hcond hM
      obtain ⟨k, hk, rfl⟩ := hT0 t ht
      have := rangeOK_all hsub k hk
      unfold redT at this
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at this
      rcases this with (h | h) | h
      · rw [hM] at h; exact absurd h (by simp)
      · rw [hcond] at h; exact absurd h (by simp)
      · exact h
  apply not_conj_of_no_transporter hG1 hG2 hnt
  obtain ⟨u, hu⟩ := isConj_iff.1 hc
  rw [isConj_iff]
  refine ⟨⟨fi24T.img u, fi24T.img_mem u⟩, ?_⟩
  apply Subtype.ext
  show fi24T.img u * (pathR fi24_checks).perm cs * (fi24T.img u)⁻¹ = (pathR fi24_checks).perm cs2
  have hinv : fi24T.img u⁻¹ = (fi24T.img u)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← fi24T.img_mul, inv_mul_cancel, img_one]
  rw [hτ1, hτ2, ← hinv, ← fi24T.img_mul, ← fi24T.img_mul, hu]

end CFSG.LeanEval.Ore.Fi24S
