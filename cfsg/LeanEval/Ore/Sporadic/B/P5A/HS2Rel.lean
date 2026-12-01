module

public import LeanEval.Ore.Sporadic.B.P5A.HS2Rep
public import CFSG.Certificates.Kernel.Bounds.HSAlt.RelsTC
public import CFSG.Certificates.Kernel.BabyMonster.HSFacts
public import CFSG.Sporadic.Bridge.HSSurj

/-!
# `hs100A`, `hs100B` satisfy the Higman–Sims presentation relators
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native CFSG.KC.BfsPin

/-- packed letter of a relator word -/
@[expose] noncomputable def letP (l : ℕ × Bool) : ℕ :=
  if l.1 = 0 then HP.F 0 else if l.2 then HP.F 1
    else ppow 100 7 (mask 7) (pidn 100 7) (HP.F 1) 4

@[expose] noncomputable def evP (v : List (ℕ × Bool)) : ℕ :=
  v.foldl (fun acc l => pcomp 100 7 (mask 7) acc (letP l)) (pidn 100 7)

@[expose] noncomputable def relsOK : Bool :=
  CFSG.KC.HSK.relsLit.all fun v => Nat.beq (evP v) (pidn 100 7)

theorem relsOK_true : relsOK = true := by decide +kernel

theorem permB_HA : permB 100 7 (HP.F 0) = true := by decide +kernel
theorem permB_HB : permB 100 7 (HP.F 1) = true := by decide +kernel

theorem hs100A_eq : hs100A = pperm (HP.F 0) := by
  unfold hs100A pperm; rw [hs100Arr_eq 0 (by norm_num)]

theorem hs100B_eq : hs100B = pperm (HP.F 1) := by
  unfold hs100B pperm; rw [hs100Arr_eq 1 (by norm_num)]

theorem pp_letP (l : ℕ × Bool) : PP 100 7 (letP l) := by
  unfold letP
  split_ifs
  · exact pp_of_permB hsz100 permB_HA
  · exact pp_of_permB hsz100 permB_HB
  · exact pp_ppow hsz100 (pp_of_permB hsz100 permB_HB) 4

theorem rep_letP (l : ℕ × Bool) :
    Rep 100 (unpack 100 7 (letP l)) (CFSG.KC.BM.HS.letter hs100A hs100B l) := by
  unfold letP CFSG.KC.BM.HS.letter
  split_ifs
  · rw [hs100A_eq]; exact rep_pperm permB_HA
  · rw [hs100B_eq]; exact rep_pperm permB_HB
  · rw [hs100B_eq]; exact pperm_pow_rep permB_HB 4

theorem evP_rep (v : List (ℕ × Bool)) : ∀ (acc : ℕ) (σ : Equiv.Perm (Fin 100)),
    PP 100 7 acc → Rep 100 (unpack 100 7 acc) σ →
    PP 100 7 (v.foldl (fun acc l => pcomp 100 7 (mask 7) acc (letP l)) acc) ∧
    Rep 100 (unpack 100 7 (v.foldl (fun acc l => pcomp 100 7 (mask 7) acc (letP l)) acc))
      (σ * (v.map (CFSG.KC.BM.HS.letter hs100A hs100B)).prod) := by
  induction v with
  | nil => intro acc σ hp hr; simpa using ⟨hp, hr⟩
  | cons l v ih =>
    intro acc σ hp hr
    have hc : Rep 100 (unpack 100 7 (pcomp 100 7 (mask 7) acc (letP l)))
        (σ * CFSG.KC.BM.HS.letter hs100A hs100B l) := by
      rw [← compA_PP hp (pp_letP l)]
      exact rep_compA hr (rep_letP l)
    have := ih _ _ (PP.mul hp (pp_letP l)) hc
    simpa [mul_assoc] using this

theorem relsOK_sound : ∀ v ∈ CFSG.KC.HSK.relsLit,
    CFSG.KC.BM.HS.relVal hs100A hs100B v = 1 := by
  intro v hv
  have h := List.all_eq_true.1 relsOK_true v hv
  have hid : Rep 100 (unpack 100 7 (pidn 100 7)) 1 := by
    rw [← idA_eq hsz100]; exact rep_idA
  have hr := (evP_rep v (pidn 100 7) 1 (PP.id hsz100) hid).2
  have h' : evP v = pidn 100 7 := Nat.eq_of_beq_eq_true h
  unfold evP at h'
  rw [h'] at hr
  have := (eqA_iff hr hid).1 (by rw [eqA_PP (PP.id hsz100) (PP.id hsz100)]; exact Nat.beq_refl _)
  simpa [CFSG.KC.BM.HS.relVal] using this

theorem relVal_eq_wordProd {G : Type*} [Group G] {a b : G} (ha : a * a = 1) (hb : b ^ 5 = 1)
    (v : List (ℕ × Bool)) :
    CFSG.KC.BM.HS.relVal a b v = CFSG.Sporadic.Bridge.wordProd (CFSG.Sporadic.Bridge.TwoGen.img2 a b) v := by
  have hai : a⁻¹ = a := (eq_inv_of_mul_eq_one_left ha).symm
  have hbi : b⁻¹ = b ^ 4 :=
    (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hb)).symm
  induction v with
  | nil => simp [CFSG.KC.BM.HS.relVal, CFSG.Sporadic.Bridge.wordProd]
  | cons l v ih =>
    simp only [CFSG.KC.BM.HS.relVal, CFSG.Sporadic.Bridge.wordProd, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    congr 1
    obtain ⟨i, s⟩ := l
    unfold CFSG.KC.BM.HS.letter CFSG.Sporadic.Bridge.TwoGen.img2
    by_cases hi : i = 0 <;> cases s <;> simp [hi, hai, hbi]

theorem hs100_relators :
    ∀ v ∈ TauCeti.Sporadic.hsPresentation.relatorLetters,
      CFSG.Sporadic.Bridge.wordProd (CFSG.Sporadic.Bridge.TwoGen.img2 hs100A hs100B) v = 1 := by
  have h := relsOK_sound
  have ha : hs100A * hs100A = 1 := by
    have := h [(0, true), (0, true)] (by simp [CFSG.KC.HSK.relsLit])
    simpa [CFSG.KC.BM.HS.relVal, CFSG.KC.BM.HS.letter] using this
  have hb : hs100B ^ 5 = 1 := by
    have := h [(1, true), (1, true), (1, true), (1, true), (1, true)] (by simp [CFSG.KC.HSK.relsLit])
    simpa [CFSG.KC.BM.HS.relVal, CFSG.KC.BM.HS.letter, pow_succ, mul_assoc] using this
  intro v hv
  rw [← relVal_eq_wordProd ha hb]
  rw [CFSG.KC.HSK.rels_eq] at hv
  exact h v hv

end CFSG.LeanEval.Ore.P5A
