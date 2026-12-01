module

public import LeanEval.Ore.Sporadic.Fi24Big.Determ2
public import LeanEval.Ore.Sporadic.Fi24Big.Orb24FinalN

/-!
# Fi24' × CertKitBig: helpers for the two-level orbit route (`C3e`)

* `repOKB`: a dead representative is refuted by the count invariant, from the tree words of its
  reference points (`refPtsC` is the computable form of `refPts`).
* `hA_level`: from the bulk survivor bitset to the cover `A ∪ Dead`.
* `Y`-generators: `hact_of_hY`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig Fi24Tables CFSG.Sporadic.Fi24 CFSG.Sporadic.Fi24.Native CFSG.Sporadic.Th CFSG.Sporadic.Th.Native
  CFSG.Perm CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three _root_.Timmesfeld.Fi24Cl
  CFSG.KC.Fi24FixP CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt
  CertificateChecks.KernelFi24OrbL CFSG.KD.Fi24Net CFSG.KS.Fi24Net

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000

/-- computable form of `refPts` for the path code `cs` -/
@[expose] def refPtsC (cs : List PA) (ord i z : ℕ) : List ℕ :=
  (List.range i) ++
    (List.range ord).map (fun e => (fun x => (pathR fi24_checks).ev cs x)^[e] z) ++
    (List.range i).flatMap (fun j => (List.range' 1 (ord - 1)).map
      (fun e => (fun x => (pathR fi24_checks).ev cs x)^[e] j))

theorem refPts_eq_C {cs : List PA} (hv : (pathR fi24_checks).Valid cs) {ord i z : ℕ} (hi : i < 306936)
    (hz : z < 306936) : refPts ((pathR fi24_checks).perm cs) ord i z = refPtsC cs ord i z := by
  have hit : ∀ e x, x < 306936 → (fun w => (pathR fi24_checks).ev cs w)^[e] x =
      app ((pathR fi24_checks).perm cs ^ e) x := fun e x hx =>
    iter_ev (D := pathR fi24_checks) (cg2 := cs) ⟨hv, rfl⟩ e x hx
  unfold refPts refPtsC
  congr 1
  · congr 1
    apply List.map_congr_left
    intro e _
    rw [hit e z hz]
  · apply List.flatMap_congr
    intro j hj
    apply List.map_congr_left
    intro e _
    rw [hit e j (by have := List.mem_range.1 hj; omega)]

/-- one representative: tree words of its reference points and a differing count -/
@[expose] def repOKB (cs : List PA) (i : ℕ) (pat : List ℕ) (N0 : ℕ) (e : ℕ × List (List ℕ)) : Bool :=
  decide (e.1 < 306936) && wordsOK e.2 (refPtsC cs 3 i e.1) && (typeCntB e.2 pat != N0)

theorem repOKB_sound {cs : List PA} (hv : (pathR fi24_checks).Valid cs) {i : ℕ} (hi : i < 6)
    {pat : List ℕ} {N0 : ℕ} {hQi_ : List (List ℕ)}
    (hw : wordsOK hQi_ (refPtsC cs 3 i i) = true) (hc : typeCntB hQi_ pat = N0)
    {e : ℕ × List (List ℕ)} (h : repOKB cs i pat N0 e = true) :
    ¬ Live (GpR fi24T.π) ((pathR fi24_checks).perm cs) i e.1 := by
  unfold repOKB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hr, hwr⟩, hne⟩ := h
  have hτ : (pathR fi24_checks).perm cs ∈ GpR fi24T.π := (pathR fi24_checks).perm_mem cs hv
  have hcl := (pathR fi24_checks).perm_mem cs hv
  refine not_live_of_typeCnt hτ (ord := 3) hi hr pat ?_
  have hQr := refPts_lt ((pathR fi24_checks).perm cs) 3 i e.1 (by omega) hr
  have hQi := refPts_lt ((pathR fi24_checks).perm cs) 3 i i (by omega) (by omega)
  obtain ⟨hl1, hq1⟩ := wordsOK_sound hwr
  obtain ⟨hl2, hq2⟩ := wordsOK_sound hw
  rw [refPts_eq_C hv (by omega) hr] at hQr ⊢
  rw [refPts_eq_C hv (by omega) (by omega)] at hQi ⊢
  have e1 := typeCntB_eq (hW := e.2) (Q := refPtsC cs 3 i e.1) (pat := pat) hl1
    (fun k hk => hq1 k hk) hQr
  have e2 := typeCntB_eq (hW := hQi_) (Q := refPtsC cs 3 i i) (pat := pat) hl2
    (fun k hk => hq2 k hk) hQi
  rw [← e1, ← e2, hc]
  exact hne


/-- the list of the points whose bit is set -/
@[expose] def bitsList (b : ℕ) : List ℕ := (List.range 306936).filter fun x => b.testBit x

theorem mem_bitsList {b x : ℕ} (hx : x < 306936) (h : b.testBit x = true) : x ∈ bitsList b := by
  unfold bitsList
  rw [List.mem_filter]
  exact ⟨List.mem_range.2 hx, h⟩

theorem cover_bits {S Ab V x : ℕ} (h : S &&& (Ab ||| V) = S) (hx : S.testBit x = true) :
    Ab.testBit x = true ∨ V.testBit x = true := by
  have h1 := congrArg (fun z => z.testBit x) h
  simp only [Nat.testBit_and, Nat.testBit_or, hx, Bool.true_and] at h1
  exact Bool.or_eq_true_iff.1 h1

theorem hA_level {W : List ℕ} {cs : List PA} {hbs : List (List ℕ)} {i : ℕ} (hi : i < 6)
    (hr : ∀ l ∈ W, l < 26)
    (hF : ∀ z < 306936, (pathR fi24_checks).ev cs z = piF (evW W (piF z)))
    (hhb : ∀ j ≤ i, (∀ l ∈ hbs.getD j [], l < 26) ∧ evW (hbs.getD j []) 0 = cb[j]!)
    (Ab Cum : ℕ)
    (hcov : relabelBits (survBits W hbs 3 i) &&& (Ab ||| Cum) = relabelBits (survBits W hbs 3 i)) :
    ∀ k < (pathR fi24_checks).cnt i,
      (cfgC 3 0 [] (fun _ => none) cs).condK i (cfgC 3 0 [] (fun _ => none) cs).E.idC
        [(false, i, k)] = true →
      (pathR fi24_checks).tev i k i ∈ bitsList Ab ∨
        Cum.testBit ((pathR fi24_checks).tev i k i) = true := by
  intro k hk h
  have hz : (pathR fi24_checks).tev i k i < 306936 := by
    rw [(pathR fi24_checks).tev_eq i hi k hk i (by omega)]; exact app_lt _ (by omega)
  rcases cover_bits hcov (survBits_sound hi hr hF hhb hk h) with h1 | h1
  · exact Or.inl (mem_bitsList hz h1)
  · exact Or.inr h1

/-- **Two-level centraliser bound from orbit data**: representatives `R`, BFS layers `Ls` with cumulative
bitsets `Cum`, live orbit `A`, bulk survivor cover. -/
theorem cent_two_level (rw W : List ℕ) (hr : ∀ l ∈ rw, l < 26) (hW : W = [] ++ rw ++ invW [])
    {cs : List PA} (hv : (pathR fi24_checks).Valid cs)
    (hb : ∀ j < 6, (pathR fi24_checks).ev cs j = piF (evS (([] : List ℕ) ++ rw ++ invW []).reverse cb[j]!))
    (hbs : List (List ℕ))
    (hhb : ∀ j < 2, (∀ l ∈ hbs.getD j [], l < 26) ∧ evW (hbs.getD j []) 0 = cb[j]!)
    (hC2 : (Cset (GpR fi24T.π) ((pathR fi24_checks).perm cs) 2).card ≤ 1)
    (Ab : ℕ → ℕ) (R : ℕ → List ℕ) (Ys : ℕ → List (List PA)) (Cum : ℕ → ℕ → ℕ)
    (Ls : ℕ → ℕ → List (ℕ × ℕ)) (D : ℕ → ℕ)
    (hY : ∀ i < 2, ∀ y ∈ Ys i, chkY cs y i = true)
    (hRn : ∀ i < 2, ∀ r ∈ R i, ¬ Live (GpR fi24T.π) ((pathR fi24_checks).perm cs) i r)
    (h0 : ∀ i < 2, Cum i 0 = bitsOf (R i))
    (hstep : ∀ i < 2, ∀ d < D i,
      layerGo 306936 (Ys i).length (fun j v => (pathR fi24_checks).ev ((Ys i).getD j []) v)
        (Cum i d) (Ls i d) = true ∧
      Cum i (d + 1) = Cum i d ||| bitsOf ((Ls i d).map Prod.fst))
    (hcov : ∀ i < 2, relabelBits (survBits W hbs 3 i) &&& (Ab i ||| Cum i (D i)) =
      relabelBits (survBits W hbs 3 i)) :
    Nat.card (Subgroup.centralizer ({wordElt rw} : Set J)) ≤
      (bitsList (Ab 0)).length * (bitsList (Ab 1)).length := by
  have hW' : ∀ l ∈ W, l < 26 := by
    rw [hW]; intro l hl
    simp only [List.nil_append, invW, List.map_nil, List.reverse_nil, List.append_nil] at hl
    exact hr l hl
  have hF := hF_of_hb hW' hv (by rw [hW]; exact hb)
  refine cent_plain_orbN rw [] hr (fun l hl => absurd hl (by simp)) hv hb 3 0 (fun _ => none)
    (fun i _ e j h => by simp at h) hC2 (fun i => bitsList (Ab i)) (fun i q => (Cum i (D i)).testBit q = true) ?_ ?_
  · intro i hi q hq
    have hact : ∀ j < (Ys i).length, ∃ σ ∈ Cset (GpR fi24T.π) ((pathR fi24_checks).perm cs) i,
        ∀ v < 306936, (pathR fi24_checks).ev ((Ys i).getD j []) v = app σ v := by
      intro j hj
      have hy := hY i hi ((Ys i).getD j []) (by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
      exact chkY_sound (by omega) hv hy
    exact dead_of_layers hact (R i) (hRn i hi) (Cum i) (Ls i) (D i) (h0 i hi)
      (fun d hd => hstep i hi d hd) q hq
  · intro i hi k hk h
    exact hA_level (by omega) hW' hF (fun j hj => hhb j (by omega)) (Ab i) (Cum i (D i)) (hcov i hi) k hk h


theorem all_flatten_chunks {α : Type} (f : α → Bool) (Ls : List (List α)) :
    Ls.flatten.all f = Ls.all (fun l => l.all f) := by
  induction Ls with
  | nil => rfl
  | cons L Ls ih => rw [List.flatten_cons, List.all_append, ih, List.all_cons]

theorem hRn_of_group {cs : List PA} (hv : (pathR fi24_checks).Valid cs) {i : ℕ} (hi : i < 6)
    {pat : List ℕ} {N0 : ℕ} (hQi_ : List (List ℕ))
    (hw : wordsOK hQi_ (refPtsC cs 3 i i) = true) (hc : typeCntB hQi_ pat = N0)
    (G : List (ℕ × List (List ℕ))) (hall : G.all (repOKB cs i pat N0) = true) :
    ∀ r ∈ G.map Prod.fst, ¬ Live (GpR fi24T.π) ((pathR fi24_checks).perm cs) i r := by
  intro r hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
  exact repOKB_sound hv hi hw hc (List.all_eq_true.1 hall e he)

end CFSG.LeanEval.Ore.Fi24S
