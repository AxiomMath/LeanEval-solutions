module

public import LeanEval.Ore.Sporadic.B.P5A.HS2Main
public import LeanEval.Ore.Sporadic.B.P5A.HS2Rel
public import LeanEval.Ore.Sporadic.B.P5A.Words

/-!
# The outer element `u1` of `hs100R`, and the representatives `repRfin k` as words in `hs100A, hs100B, u1`
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native CFSG.KC.BfsPin

@[expose] def u1P : ℕ := 3705428431618197773749455204592183580120134771894970244486904127640049931703249630421521760223669836251093551212847651889529910686540823586731349686318484818820942490563145380190460638660850619199929207334711471
@[expose] def u1iP : ℕ := 701505013167083946362576187698402778540956790113209677598296557804816560405624698815858651340155449168175924565465609026916629992763731518173918224493088351214472422066681784009712363149073839756683193837791428
@[expose] def aiP : ℕ := 4099131611363370371413857911384237047476909731841145542723325604870918465389257043332994502659353948589084305789977608718953456736576650335830063755192945239691361024210930196158047173468700601623678551387602945
@[expose] def biP : ℕ := 3975510954468490599977591409097900211083306881077760168423483347279007488258158758669936623068097615472178190127166342243724536621020059289637973370925339199016008092310937086529745850458656448863291484732918288

@[expose] def w1Letters : List Letter := [(0, true), (1, false), (1, false), (0, true), (1, true), (1, true), (0, true), (1, true), (0, true), (1, false), (0, true), (1, false), (0, true), (1, false), (0, true), (1, true), (0, true), (1, false), (0, true), (1, true), (0, true), (1, true), (0, true), (1, true), (0, true), (1, true), (1, true), (0, true), (1, true), (1, true), (0, true), (1, false), (1, false), (0, true), (1, true), (1, true), (0, true), (1, false), (0, true), (1, true), (0, true), (1, true), (0, true), (1, false), (0, true), (1, true), (0, true), (1, false), (1, false), (0, true)]

@[expose] def w2Letters : List Letter := [(0, false), (1, true), (1, true), (0, false), (1, false), (1, false), (0, false), (1, true), (0, true), (1, true), (0, true), (1, false), (0, true), (1, true), (1, true), (0, true), (1, false), (1, false), (0, false), (1, false), (0, false), (1, false), (0, false), (1, true), (1, true), (0, false), (1, true), (0, false), (1, false), (0, false), (1, true), (0, false), (1, false), (1, false), (0, false), (1, true), (1, true), (0, false)]

@[expose] def vWords : List (List Letter) :=
  [[(1, false), (2, true), (1, false), (1, false), (2, false), (1, true), (2, false), (2, false), (1, false), (1, false), (2, true), (1, false), (2, false), (0, false), (1, true), (2, false), (1, true), (2, false), (1, false), (0, true), (1, true), (2, true), (1, true), (2, false), (0, true), (2, true), (1, true), (2, true), (2, true), (1, true), (0, true), (1, true), (0, true), (1, false)],
   [(0, false), (2, false), (2, false), (1, true), (0, false), (1, false), (1, false), (2, false), (0, false), (1, false), (2, true), (2, true), (1, false), (2, true), (1, false), (1, false), (2, false), (1, true), (2, false), (2, false), (1, false), (1, false), (2, false), (1, false), (2, true), (0, false), (2, false), (1, true), (2, true), (1, false), (0, false), (2, true), (2, true), (1, true), (1, true), (2, false), (1, false), (2, true), (1, false), (1, false), (0, true), (1, true), (1, true), (0, true), (1, false)],
   [(1, true), (0, false), (2, true), (0, true), (2, true), (1, true), (1, true), (0, true), (1, false), (2, true), (1, false), (1, false), (1, false), (2, true), (2, true), (1, false), (2, false), (0, true), (2, true), (1, true)],
   [(0, false), (2, true), (1, false), (2, false), (1, true), (2, true), (0, false), (2, false), (2, false), (2, false), (1, true), (2, true), (1, true), (1, true)],
   [(1, false), (1, false), (2, false), (2, false), (2, false), (1, true), (2, false), (2, false), (1, true), (2, false), (1, false), (1, false), (1, false), (0, false), (2, true), (1, false), (2, false), (2, false), (2, false), (0, false), (2, false)],
   [(2, false), (1, true), (1, true), (2, false), (1, false), (1, false), (1, false), (2, false), (0, true), (2, false), (2, false), (1, true), (1, true), (1, true), (2, true), (2, true), (1, false), (2, true), (1, true), (1, true), (2, false), (1, true)],
   [(1, true), (1, true), (2, true), (1, false), (2, true), (2, true), (1, true), (1, true), (2, false), (1, true), (1, true), (1, true), (2, false), (2, false), (0, true), (2, true), (1, true), (1, true), (2, true), (0, true), (2, false), (1, false), (1, false), (2, false), (1, true), (0, false), (2, false), (1, false)],
   [(0, false), (2, false), (2, false), (1, true), (0, false), (1, false), (1, false), (2, false), (0, false), (1, false), (2, true), (2, true), (2, true), (1, false), (2, true), (2, true), (1, false), (2, false), (1, true), (1, true), (1, true), (2, false), (1, false), (1, false), (2, true), (0, false), (1, false), (2, true), (2, true), (1, true), (0, false), (2, true), (2, true)]]

theorem permB_u1 : permB 100 7 u1P = true := by decide +kernel
theorem permB_u1i : permB 100 7 u1iP = true := by decide +kernel
theorem permB_ai : permB 100 7 aiP = true := by decide +kernel
theorem permB_bi : permB 100 7 biP = true := by decide +kernel
theorem sift_u1 : siftUX u1P = true := by decide +kernel

theorem Rep_eq_of_beq {X Y : ℕ} {g h : Equiv.Perm (Fin 100)} (hX : PP 100 7 X) (hY : PP 100 7 Y)
    (rX : Rep 100 (unpack 100 7 X) g) (rY : Rep 100 (unpack 100 7 Y) h)
    (hb : Nat.beq X Y = true) : g = h :=
  (eqA_iff rX rY).1 (by rw [eqA_PP hX hY]; exact hb)

theorem rep_pcomp {X Y : ℕ} {g h : Equiv.Perm (Fin 100)} (hX : PP 100 7 X) (hY : PP 100 7 Y)
    (rX : Rep 100 (unpack 100 7 X) g) (rY : Rep 100 (unpack 100 7 Y) h) :
    Rep 100 (unpack 100 7 (pcomp 100 7 (mask 7) X Y)) (g * h) := by
  rw [← compA_PP hX hY]; exact rep_compA rX rY

theorem hidP : Rep 100 (unpack 100 7 (pidn 100 7)) 1 := by
  rw [← idA_eq hsz100]; exact rep_idA

theorem pperm_inv_of {X Y : ℕ} (hX : permB 100 7 X = true) (hY : permB 100 7 Y = true)
    (h : Nat.beq (pcomp 100 7 (mask 7) X Y) (pidn 100 7) = true) : pperm Y = (pperm X)⁻¹ := by
  have hpX := pp_of_permB hsz100 hX
  have hpY := pp_of_permB hsz100 hY
  have := Rep_eq_of_beq (PP.mul hpX hpY) (PP.id hsz100)
    (rep_pcomp hpX hpY (rep_pperm hX) (rep_pperm hY)) hidP h
  exact eq_inv_of_mul_eq_one_right this

/-- packed letter -/
@[expose] noncomputable def L3 (a b c ai bi ci : ℕ) (l : Letter) : ℕ :=
  if l.2 then (if l.1 = 0 then ai else if l.1 = 1 then bi else ci)
  else (if l.1 = 0 then a else if l.1 = 1 then b else c)

@[expose] noncomputable def ev3 (a b c ai bi ci : ℕ) (v : List Letter) : ℕ :=
  v.foldl (fun acc l => pcomp 100 7 (mask 7) acc (L3 a b c ai bi ci l)) (pidn 100 7)

theorem ev3_rep {a b c ai bi ci : ℕ}
    (ha : permB 100 7 a = true) (hb : permB 100 7 b = true) (hc : permB 100 7 c = true)
    (hai : permB 100 7 ai = true) (hbi : permB 100 7 bi = true) (hci : permB 100 7 ci = true)
    (ea : pperm ai = (pperm a)⁻¹) (eb : pperm bi = (pperm b)⁻¹) (ec : pperm ci = (pperm c)⁻¹)
    (v : List Letter) : ∀ (acc : ℕ) (σ : Equiv.Perm (Fin 100)), PP 100 7 acc →
    Rep 100 (unpack 100 7 acc) σ →
    PP 100 7 (v.foldl (fun acc l => pcomp 100 7 (mask 7) acc (L3 a b c ai bi ci l)) acc) ∧
    Rep 100 (unpack 100 7 (v.foldl (fun acc l => pcomp 100 7 (mask 7) acc (L3 a b c ai bi ci l)) acc))
      (σ * evalW (pperm a) (pperm b) (pperm c) v) := by
  have hl : ∀ l : Letter, PP 100 7 (L3 a b c ai bi ci l) ∧
      Rep 100 (unpack 100 7 (L3 a b c ai bi ci l))
        (let g := if l.1 = 0 then pperm a else if l.1 = 1 then pperm b else pperm c
         if l.2 then g⁻¹ else g) := by
    intro l
    obtain ⟨⟨i, hi⟩, s⟩ := l
    have hA := pp_of_permB hsz100 ha
    have hB := pp_of_permB hsz100 hb
    have hC := pp_of_permB hsz100 hc
    have hAi := pp_of_permB hsz100 hai
    have hBi := pp_of_permB hsz100 hbi
    have hCi := pp_of_permB hsz100 hci
    have rAi : Rep 100 (unpack 100 7 ai) (pperm a)⁻¹ := by rw [← ea]; exact rep_pperm hai
    have rBi : Rep 100 (unpack 100 7 bi) (pperm b)⁻¹ := by rw [← eb]; exact rep_pperm hbi
    have rCi : Rep 100 (unpack 100 7 ci) (pperm c)⁻¹ := by rw [← ec]; exact rep_pperm hci
    interval_cases i <;> cases s
    · exact ⟨hA, rep_pperm ha⟩
    · exact ⟨hAi, rAi⟩
    · exact ⟨hB, rep_pperm hb⟩
    · exact ⟨hBi, rBi⟩
    · exact ⟨hC, rep_pperm hc⟩
    · exact ⟨hCi, rCi⟩
  induction v with
  | nil => intro acc σ hp hr; simpa using ⟨hp, hr⟩
  | cons l v ih =>
    intro acc σ hp hr
    obtain ⟨hp1, hr1⟩ := hl l
    have hc' := rep_pcomp hp hp1 hr hr1
    have := ih _ _ (PP.mul hp hp1) hc'
    simpa [evalW_cons, mul_assoc] using this

theorem ev3_spec {a b c ai bi ci : ℕ}
    (ha : permB 100 7 a = true) (hb : permB 100 7 b = true) (hc : permB 100 7 c = true)
    (hai : permB 100 7 ai = true) (hbi : permB 100 7 bi = true) (hci : permB 100 7 ci = true)
    (ea : pperm ai = (pperm a)⁻¹) (eb : pperm bi = (pperm b)⁻¹) (ec : pperm ci = (pperm c)⁻¹)
    (v : List Letter) :
    PP 100 7 (ev3 a b c ai bi ci v) ∧
    Rep 100 (unpack 100 7 (ev3 a b c ai bi ci v)) (evalW (pperm a) (pperm b) (pperm c) v) := by
  have := ev3_rep ha hb hc hai hbi hci ea eb ec v (pidn 100 7) 1 (PP.id hsz100) hidP
  simpa [ev3] using this

theorem permB_A : permB 100 7 (HP.F 0) = true := permB_HA
theorem permB_B : permB 100 7 (HP.F 1) = true := permB_HB

theorem inv_a : pperm aiP = (pperm (HP.F 0))⁻¹ :=
  pperm_inv_of permB_A permB_ai (by decide +kernel)
theorem inv_b : pperm biP = (pperm (HP.F 1))⁻¹ :=
  pperm_inv_of permB_B permB_bi (by decide +kernel)
theorem inv_u : pperm u1iP = (pperm u1P)⁻¹ :=
  pperm_inv_of permB_u1 permB_u1i (by decide +kernel)

/-- the outer element -/
noncomputable def u1 : Equiv.Perm (Fin 100) := pperm u1P

theorem u1_outer : u1 ∈ hs100R ∧ u1 ∉ hs100P := outer_mem permB_u1 sift_u1

theorem ev3_spec' (v : List Letter) :
    PP 100 7 (ev3 (HP.F 0) (HP.F 1) u1P aiP biP u1iP v) ∧
    Rep 100 (unpack 100 7 (ev3 (HP.F 0) (HP.F 1) u1P aiP biP u1iP v)) (evalW hs100A hs100B u1 v) := by
  rw [hs100A_eq, hs100B_eq]
  exact ev3_spec permB_A permB_B permB_u1 permB_ai permB_bi permB_u1i inv_a inv_b inv_u v

theorem evalW_noQ {G : Type*} [Group G] (x y z z' : G) :
    ∀ w : List Letter, w.all (fun l => decide (l.1 ≠ 2)) = true →
      evalW x y z w = evalW x y z' w := by
  intro w
  induction w with
  | nil => intro _; rfl
  | cons l w ih =>
    intro h
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [evalW_cons, evalW_cons, ih h.2]
    obtain ⟨i, s⟩ := l
    have h2 : i ≠ 2 := h.1
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp

theorem noQ_w1 : w1Letters.all (fun l => decide (l.1 ≠ 2)) = true := by decide +kernel
theorem noQ_w2 : w2Letters.all (fun l => decide (l.1 ≠ 2)) = true := by decide +kernel

theorem conj_of_beq {w : List Letter} (hw : w.all (fun l => decide (l.1 ≠ 2)) = true)
    {X : ℕ} (hX : X = HP.F 0 ∨ X = HP.F 1)
    (hb : Nat.beq (pcomp 100 7 (mask 7) u1P X)
      (pcomp 100 7 (mask 7) (ev3 (HP.F 0) (HP.F 1) u1P aiP biP u1iP w) u1P) = true) :
    u1 * pperm X * u1⁻¹ = evalW hs100A hs100B 1 w := by
  have hpX : PP 100 7 X := by
    rcases hX with rfl | rfl
    · exact pp_of_permB hsz100 permB_A
    · exact pp_of_permB hsz100 permB_B
  have hrX : Rep 100 (unpack 100 7 X) (pperm X) := by
    rcases hX with rfl | rfl
    · exact rep_pperm permB_A
    · exact rep_pperm permB_B
  obtain ⟨hpw, hrw⟩ := ev3_spec' w
  have hpu := pp_of_permB hsz100 permB_u1
  have e := Rep_eq_of_beq (PP.mul hpu hpX) (PP.mul hpw hpu)
    (rep_pcomp hpu hpX (rep_pperm permB_u1) hrX)
    (rep_pcomp hpw hpu hrw (rep_pperm permB_u1)) hb
  rw [evalW_noQ hs100A hs100B u1 1 w hw] at e
  exact mul_inv_eq_iff_eq_mul.2 e

theorem u1_conj_A : u1 * hs100A * u1⁻¹ = evalW hs100A hs100B 1 w1Letters := by
  have h := conj_of_beq noQ_w1 (Or.inl rfl) (by decide +kernel)
  rwa [← hs100A_eq] at h

theorem u1_conj_B : u1 * hs100B * u1⁻¹ = evalW hs100A hs100B 1 w2Letters := by
  have h := conj_of_beq noQ_w2 (Or.inr rfl) (by decide +kernel)
  rwa [← hs100B_eq] at h

theorem vWords_check : ∀ k : Fin 8,
    Nat.beq (ev3 (HP.F 0) (HP.F 1) u1P aiP biP u1iP (vWords.getD k [])) (Xk (idx8 k)) = true := by
  decide +kernel

/-- **Words for the outer representatives.** `repRfin k` is the word `vWords k` in `hs100A`,
`hs100B`, `u1`. -/
theorem repRfin_word (k : Fin 8) :
    ((repRfin k : hs100R) : Equiv.Perm (Fin 100)) =
      evalW hs100A hs100B u1 (vWords.getD k []) := by
  obtain ⟨hp, hr⟩ := ev3_spec' (vWords.getD k [])
  have hX := Xk_perm (idx8 k)
  exact (Rep_eq_of_beq (pp_of_permB hsz100 hX) hp (rep_pperm hX) hr
    (by rw [Nat.eq_of_beq_eq_true (vWords_check k)]; exact Nat.beq_refl _))

end CFSG.LeanEval.Ore.P5A
