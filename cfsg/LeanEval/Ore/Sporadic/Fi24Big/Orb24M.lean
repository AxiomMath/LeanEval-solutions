module

public import LeanEval.Ore.Sporadic.Fi24Big.Orb24Final
public import LeanEval.Ore.Sporadic.CertKitBig.OrbM

/-!
# Fi24' × CertKitBig: orbit-reduced centraliser bound with bitmask-certified dead vertices

As `Orb24.lean`/`Orb24Final.lean` (`cent_plain_orb`), but the set of orbit-certified dead vertices of a level is a
bitmask `MV i` and the forest is replaced by a rank table (`rk`, `ptr`, `jj`): every certified vertex is a
representative of `R i` (rank 0) or is moved by the generator `jj` to the certified vertex `ptr` of smaller rank.
No list membership against `~3·10^5` entries is needed.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Fi24.Native CFSG.Sporadic.Th CFSG.Sporadic.Th.Native
  CFSG.Perm CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three _root_.Timmesfeld.Fi24Cl
  CFSG.KC.Fi24FixP CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt
  CertificateChecks.KernelFi24OrbL CFSG.KD.Fi24Net CFSG.KS.Fi24Net Fi24Tables

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 2000000

/-- the scan test with bitmasks `Am` (for `A`) and `Vm` (certified dead vertices) -/
@[expose] def clsM (c : Cfg 306936 6 (List PA)) (Am Vm : ℕ) (i : ℕ) (t : List PA) : Bool :=
  Am.testBit (c.E.dg t i) || Vm.testBit (c.E.dg t i) || !(c.condK i c.E.idC t) ||
    (c.sub (6 - 1 - i) (i + 1) t == 0)

theorem clsM_spec {c : Cfg 306936 6 (List PA)} {Am Vm : ℕ} {i : ℕ} {t : List PA}
    (h : clsM c Am Vm i t = true) :
    Am.testBit (c.E.dg t i) = true ∨ c.condK i c.E.idC t = false ∨
      c.sub (6 - 1 - i) (i + 1) t = 0 ∨ Vm.testBit (c.E.dg t i) = true := by
  unfold clsM at h
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  tauto

/-- the mask of a list -/
@[expose] def maskOf (L : List ℕ) : ℕ := L.foldl (fun m a => m ||| (1 <<< a)) 0

theorem testBit_maskOf_aux (L : List ℕ) : ∀ (m0 : ℕ) (v : ℕ),
    (L.foldl (fun m a => m ||| (1 <<< a)) m0).testBit v = true → m0.testBit v = true ∨ v ∈ L := by
  induction L with
  | nil => intro m0 v h; exact Or.inl h
  | cons a L ih =>
    intro m0 v h
    rcases ih (m0 ||| (1 <<< a)) v h with h1 | h1
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with h2 | h2
      · exact Or.inl h2
      · right
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h2
        have : a = v := by simpa using h2
        rw [← this]; exact List.mem_cons_self ..
    · exact Or.inr (List.mem_cons_of_mem _ h1)

theorem mem_of_testBit_maskOf {L : List ℕ} {v : ℕ} (h : (maskOf L).testBit v = true) : v ∈ L := by
  rcases testBit_maskOf_aux L 0 v h with h1 | h1
  · simp at h1
  · exact h1

theorem lt_of_testBit_lt_two_pow {M v n : ℕ} (h : M < 2 ^ n) (hb : M.testBit v = true) : v < n := by
  by_contra hc
  have h1 : 2 ^ v ≤ M := Nat.ge_two_pow_of_testBit hb
  have h2 : 2 ^ n ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- the per-vertex check of the rank table -/
@[expose] def vchkB (MV : ℕ) (R : List ℕ) (rk ptr jj : ℕ → ℕ) (nY : ℕ) (act : ℕ → ℕ → ℕ) (v : ℕ) : Bool :=
  !MV.testBit v || (rk v == 0 && R.contains v) ||
    (decide (0 < rk v) && decide (jj v < nY) && MV.testBit (ptr v) && decide (rk (ptr v) < rk v) &&
      (act (jj v) v == ptr v))

theorem vchkB_sound {MV : ℕ} {R : List ℕ} {rk ptr jj : ℕ → ℕ} {nY : ℕ} {act : ℕ → ℕ → ℕ} {v : ℕ}
    (h : vchkB MV R rk ptr jj nY act v = true) (hv : MV.testBit v = true) :
    (rk v = 0 ∧ v ∈ R) ∨ (0 < rk v ∧ jj v < nY ∧ MV.testBit (ptr v) = true ∧ rk (ptr v) < rk v ∧
      act (jj v) v = ptr v) := by
  unfold vchkB at h
  simp only [hv, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h3, h4, h5⟩

theorem hA_of_coverM (c : Cfg 306936 6 (List PA)) (A : List ℕ) (Am Vm : ℕ) (i : ℕ)
    (hAm : ∀ v, Am.testBit v = true → v ∈ A) (ws : List (ℕ × ℕ))
    (hcov : coverOK ws (c.Ts i c.E.idC).length = true)
    (h : ∀ p ∈ ws, (((c.Ts i c.E.idC).drop p.1).take p.2).all (clsM c Am Vm i) = true) :
    ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ A ∨ c.condK i c.E.idC t = false ∨
      c.sub (6 - 1 - i) (i + 1) t = 0 ∨ Vm.testBit (c.E.dg t i) = true := by
  intro t ht
  have := List.all_eq_true.1 (all_of_cover _ _ ws hcov h) t ht
  rcases clsM_spec this with h1 | h1 | h1 | h1
  · exact Or.inl (hAm _ h1)
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr h1))

/-- common tail: from the setup and the orbit-reduction data (bitmask version) -/
theorem cent_orb_coreM {c : Cfg 306936 6 (List PA)} {cs : List PA}
    (hv : (pathR fi24_checks).Valid cs)
    (hτG : (pathR fi24_checks).perm cs ∈ GpR fi24T.π)
    (S : Setup (GpR fi24T.π) ((pathR fi24_checks).perm cs) ((pathR fi24_checks).perm cs) c)
    (hTs : ∀ i, ∀ t ∈ c.Ts i c.E.idC, ∃ k < (pathR fi24_checks).cnt i, t = [(false, i, k)])
    (hdg : ∀ i k, c.E.dg [(false, i, k)] i = (pathR fi24_checks).tev i k i)
    (A R : ℕ → List ℕ) (Ys : ℕ → List (List PA)) (MV : ℕ → ℕ) (rk ptr jj : ℕ → ℕ → ℕ)
    (hY : ∀ i < 6, ∀ y ∈ Ys i, chkY cs y i = true)
    (hMV : ∀ i < 6, ∀ v, (MV i).testBit v = true → v < 306936)
    (hstep : ∀ i < 6, ∀ v < 306936, (MV i).testBit v = true → (rk i v = 0 ∧ v ∈ R i) ∨
      (0 < rk i v ∧ jj i v < (Ys i).length ∧ (MV i).testBit (ptr i v) = true ∧
        rk i (ptr i v) < rk i v ∧
        (pathR fi24_checks).ev ((Ys i).getD (jj i v) []) v = ptr i v))
    (hR : ∀ i < 6, ∀ r ∈ R i, RepOK c i r)
    (hA : ∀ i < 6, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨
      c.sub (6 - 1 - i) (i + 1) t = 0 ∨ (MV i).testBit (c.E.dg t i) = true) :
    Nat.card (Subgroup.centralizer ({(⟨(pathR fi24_checks).perm cs, hτG⟩ : GpR fi24T.π)} :
      Set (GpR fi24T.π))) ≤ Nprod A 0 6 := by
  have hact : ∀ i < 6, ∀ j < (Ys i).length, ∃ σ ∈ Cset (GpR fi24T.π) ((pathR fi24_checks).perm cs) i,
      ∀ v < 306936, (pathR fi24_checks).ev ((Ys i).getD j []) v = app σ v := by
    intro i hi j hj
    have hy := hY i hi ((Ys i).getD j []) (by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
    exact chkY_sound (by omega) hv hy
  refine cent_card_le_orbM hτG S A R MV ?_ ?_ hA
  · intro i hi v hvm hl
    exact hV_rank (hact i hi) (R i) (MV i) (rk i) (ptr i) (jj i) (hMV i hi) (hstep i hi) v hvm hl
  · intro i hi t ht hr
    obtain ⟨k, hk, rfl⟩ := hTs i t ht
    rw [hdg] at hr
    have hpos : fi24T.pos i ((pathR fi24_checks).tev i k i) = k := fi24_checks.posC i hi k hk
    have h := hR i hi _ hr
    unfold RepOK at h
    rw [hpos] at h
    rcases h with h | h | h
    · exact absurd hk h
    · exact Or.inl h
    · exact Or.inr h

/-- **Orbit-reduced centraliser bound**, plain configuration, bitmask version. -/
theorem fi24_cent_of_dataC_orbM (g : J) {cs : List PA} (hv : (pathR fi24_checks).Valid cs)
    (hbase : ∀ j < 6, (pathR fi24_checks).ev cs j =
      app fi24T.π (idx 306936 g (app fi24T.π⁻¹ j)))
    (ord FXs : ℕ) (frc : ℕ → Option (ℕ × ℕ)) (A : ℕ → List ℕ)
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧
      (fun z => (pathR fi24_checks).ev cs z)^[e] j = i)
    (R : ℕ → List ℕ) (Ys : ℕ → List (List PA)) (MV : ℕ → ℕ) (rk ptr jj : ℕ → ℕ → ℕ)
    (hY : ∀ i < 6, ∀ y ∈ Ys i, chkY cs y i = true)
    (hMV : ∀ i < 6, ∀ v, (MV i).testBit v = true → v < 306936)
    (hstep : ∀ i < 6, ∀ v < 306936, (MV i).testBit v = true → (rk i v = 0 ∧ v ∈ R i) ∨
      (0 < rk i v ∧ jj i v < (Ys i).length ∧ (MV i).testBit (ptr i v) = true ∧
        rk i (ptr i v) < rk i v ∧
        (pathR fi24_checks).ev ((Ys i).getD (jj i v) []) v = ptr i v))
    (hR : ∀ i < 6, ∀ r ∈ R i, RepOK (cfgC ord FXs [] frc cs) i r)
    (hA : ∀ i < 6, ∀ t ∈ (cfgC ord FXs [] frc cs).Ts i (cfgC ord FXs [] frc cs).E.idC,
      (cfgC ord FXs [] frc cs).E.dg t i ∈ A i ∨
      (cfgC ord FXs [] frc cs).condK i (cfgC ord FXs [] frc cs).E.idC t = false ∨
      (cfgC ord FXs [] frc cs).sub (6 - 1 - i) (i + 1) t = 0 ∨
      (MV i).testBit ((cfgC ord FXs [] frc cs).E.dg t i) = true) :
    Nat.card (Subgroup.centralizer ({g} : Set J)) ≤ Nprod A 0 6 := by
  classical
  have hτG : (pathR fi24_checks).perm cs ∈ GpR fi24T.π := (pathR fi24_checks).perm_mem cs hv
  have S := setupF fi24_checks ord FXs [] frc hv hv (fwd_frc fi24_checks g hv frc hbase hfrc)
    (by intro fp hfp; simp at hfp)
  exact le_trans (cent_J_le g hv hbase hτG)
    (cent_orb_coreM (c := cfgC ord FXs [] frc cs) hv hτG S
      (fun i t ht => forcedTs_shape24 cs frc ht) hdg_pathEnc A R Ys MV rk ptr jj hY hMV hstep hR hA)

end CFSG.LeanEval.Ore.Fi24S
