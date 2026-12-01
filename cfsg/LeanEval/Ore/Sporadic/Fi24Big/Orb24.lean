module

public import LeanEval.Ore.Sporadic.Fi24Big.ClsFinal
public import LeanEval.Ore.Sporadic.CertKitBig.Orb

/-!
# Fi24' × CertKitBig: orbit-reduced centraliser bound

Port of `Fi23/BigOrb.lean`: generators `Ys i` (path codes of elements of `C(g')` fixing the first `i`
base points, checked on the six base points only), the forest `Fo i` of dead candidates, and the
(expensive) search only for the dead representatives `R i`.
-/

set_option maxRecDepth 100000

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th Fi24Tables

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- Boolean validity of a path code -/
@[expose] def validB (y : List PA) : Bool :=
  y.all (fun a => Nat.blt a.2.1 6 && Nat.blt a.2.2 (cntF a.2.1))

theorem validB_sound {y : List PA} (h : validB y = true) : (pathR fi24_checks).Valid y :=
  valid_of_chk h

/-- the code `y` commutes with `cs` (on the base points) and fixes the first `i` base points -/
@[expose] def chkY (cs y : List PA) (i : ℕ) : Bool :=
  validB y &&
    (List.range 6).all (fun j => (pathR fi24_checks).ev y ((pathR fi24_checks).ev cs j) ==
      (pathR fi24_checks).ev cs ((pathR fi24_checks).ev y j)) &&
    (List.range i).all (fun j => (pathR fi24_checks).ev y j == j)

theorem chkY_sound {cs y : List PA} {i : ℕ} (hi : i ≤ 6) (hg : (pathR fi24_checks).Valid cs)
    (h : chkY cs y i = true) :
    ∃ σ ∈ Cset (GpR fi24T.π) ((pathR fi24_checks).perm cs) i, ∀ v < 306936,
      (pathR fi24_checks).ev y v = app σ v := by
  unfold chkY at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨hv, hc⟩, hf⟩ := h
  have hvy : (pathR fi24_checks).Valid y := validB_sound hv
  set P := pathR fi24_checks with hP
  have hyG : P.perm y ∈ GpR fi24T.π := P.perm_mem y hvy
  have hgG : P.perm cs ∈ GpR fi24T.π := P.perm_mem cs hg
  have hgj : ∀ j < 6, P.ev cs j = app (P.perm cs) j := fun j hj => P.ev_eq cs hg j (by omega)
  have hyj : ∀ j < 6, P.ev y j = app (P.perm y) j := fun j hj => P.ev_eq y hvy j (by omega)
  have hglt : ∀ j < 6, P.ev cs j < 306936 := fun j hj => by
    rw [hgj j hj]; exact app_lt _ (by omega)
  have hylt : ∀ j < 6, P.ev y j < 306936 := fun j hj => by
    rw [hyj j hj]; exact app_lt _ (by omega)
  refine ⟨P.perm y, ?_, fun v hv' => P.ev_eq y hvy v hv'⟩
  rw [mem_Cset]
  refine ⟨hyG, ?_, fun j hj => ?_⟩
  · have hb : (P.perm y * P.perm cs)⁻¹ * (P.perm cs * P.perm y) = 1 := by
      apply (chain fi24_checks).2.1 _
        ((GpR fi24T.π).mul_mem ((GpR fi24T.π).inv_mem ((GpR fi24T.π).mul_mem hyG hgG))
          ((GpR fi24T.π).mul_mem hgG hyG))
      intro j hj
      have e1 : app (P.perm y * P.perm cs) j = P.ev y (P.ev cs j) := by
        rw [app_mul, P.ev_eq y hvy _ (hglt j hj), hgj j hj]
      have e2 : app (P.perm cs * P.perm y) j = P.ev cs (P.ev y j) := by
        rw [app_mul, P.ev_eq cs hg _ (hylt j hj), hyj j hj]
      rw [app_mul, e2, ← hc j hj, ← e1]
      exact app_inv_app _ _
    exact inv_mul_eq_one.1 hb
  · rw [← hyj j (by omega)]
    exact hf j hj

theorem forcedTs_shape24 (cs : List PA) (frc : ℕ → Option (ℕ × ℕ)) {i : ℕ}
    {t : List PA} (ht : t ∈ forcedTs (pathR fi24_checks) cs frc fi24T.pos i []) :
    ∃ k < (pathR fi24_checks).cnt i, t = [(false, i, k)] := by
  unfold forcedTs at ht
  cases h : frc i with
  | none =>
    rw [h] at ht
    simp only [Option.elim] at ht
    unfold pathTs at ht
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
    exact ⟨k, List.mem_range.1 hk, rfl⟩
  | some p =>
    rw [h] at ht
    simp only [Option.elim] at ht
    split_ifs at ht with hc
    · rw [List.mem_singleton] at ht
      exact ⟨_, hc, ht⟩
    · simp at ht

theorem restrTs_shape {cs : List PA} {frc : ℕ → Option (ℕ × ℕ)} {F : List ℕ} {i : ℕ}
    {t : List PA} (ht : t ∈ restrTs cs frc F i []) :
    ∃ k < (pathR fi24_checks).cnt i, t = [(false, i, k)] := by
  unfold restrTs at ht
  by_cases h0 : i = 0
  · subst h0
    simp only [if_true, List.mem_filterMap] at ht
    obtain ⟨a, _, ha⟩ := ht
    split_ifs at ha with hc
    · rw [Option.some.injEq] at ha
      subst ha
      exact ⟨_, hc, rfl⟩
  · simp only [h0, if_false] at ht
    exact forcedTs_shape24 cs frc ht

/-- the representative check: the search for the candidate with image `r` fails -/
@[expose] def RepOK (c : Cfg 306936 6 (List PA)) (i r : ℕ) : Prop :=
  ¬ fi24T.pos i r < (pathR fi24_checks).cnt i ∨
    c.condK i c.E.idC [(false, i, fi24T.pos i r)] = false ∨
      c.sub (6 - 1 - i) (i + 1) [(false, i, fi24T.pos i r)] = 0

/-- Boolean version of `RepOK` -/
@[expose] def repBool (c : Cfg 306936 6 (List PA)) (i r : ℕ) : Bool :=
  decide (¬ fi24T.pos i r < (pathR fi24_checks).cnt i) ||
    (c.condK i c.E.idC [(false, i, fi24T.pos i r)] == false ||
      c.sub (6 - 1 - i) (i + 1) [(false, i, fi24T.pos i r)] == 0)

theorem repBool_sound {c : Cfg 306936 6 (List PA)} {i r : ℕ} (h : repBool c i r = true) :
    RepOK c i r := by
  unfold repBool at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  unfold RepOK
  tauto

/-- the scan test of the orbit-reduced `hcls` -/
@[expose] def clsTo (c : Cfg 306936 6 (List PA)) (A V : List ℕ) (i : ℕ) (t : List PA) : Bool :=
  decide (c.E.dg t i ∈ A) || decide (c.E.dg t i ∈ V) || !(c.condK i c.E.idC t) ||
    (c.sub (6 - 1 - i) (i + 1) t == 0)

theorem clsTo_spec {c : Cfg 306936 6 (List PA)} {A V : List ℕ} {i : ℕ} {t : List PA}
    (h : clsTo c A V i t = true) :
    c.E.dg t i ∈ A ∨ c.condK i c.E.idC t = false ∨ c.sub (6 - 1 - i) (i + 1) t = 0 ∨
      c.E.dg t i ∈ V := by
  unfold clsTo at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h
  tauto

/-- common tail: from the setup and the orbit-reduction data -/
theorem cent_orb_core {c : Cfg 306936 6 (List PA)} {cs : List PA}
    (hv : (pathR fi24_checks).Valid cs)
    (hτG : (pathR fi24_checks).perm cs ∈ GpR fi24T.π)
    (S : Setup (GpR fi24T.π) ((pathR fi24_checks).perm cs) ((pathR fi24_checks).perm cs) c)
    (hTs : ∀ i, ∀ t ∈ c.Ts i c.E.idC, ∃ k < (pathR fi24_checks).cnt i, t = [(false, i, k)])
    (hdg : ∀ i k, c.E.dg [(false, i, k)] i = (pathR fi24_checks).tev i k i)
    (A R : ℕ → List ℕ) (Fo : ℕ → List (ℕ × ℕ × ℕ)) (Ys : ℕ → List (List PA))
    (hY : ∀ i < 6, ∀ y ∈ Ys i, chkY cs y i = true)
    (hFo : ∀ i < 6, forestGo 306936 (Ys i).length
      (fun j v => (pathR fi24_checks).ev ((Ys i).getD j []) v) (R i) (Fo i) = true)
    (hR : ∀ i < 6, ∀ r ∈ R i, RepOK c i r)
    (hA : ∀ i < 6, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨
      c.sub (6 - 1 - i) (i + 1) t = 0 ∨ c.E.dg t i ∈ R i ++ (Fo i).map (fun e => e.1)) :
    Nat.card (Subgroup.centralizer ({(⟨(pathR fi24_checks).perm cs, hτG⟩ : GpR fi24T.π)} :
      Set (GpR fi24T.π))) ≤ Nprod A 0 6 := by
  refine cent_card_le_orb hτG S A R Fo (fun i => (Ys i).length)
    (fun i j v => (pathR fi24_checks).ev ((Ys i).getD j []) v) ?_ hFo ?_ hA
  · intro i hi j hj
    have hy := hY i hi ((Ys i).getD j []) (by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
    exact chkY_sound (by omega) hv hy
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

theorem hdg_pathEnc (i k : ℕ) :
    (pathEnc (pathR fi24_checks)).dg [(false, i, k)] i = (pathR fi24_checks).tev i k i := rfl

/-- transfer of the bound from the relabelled group to `J` -/
theorem cent_J_le (g : J) {cs : List PA} (hv : (pathR fi24_checks).Valid cs)
    (hbase : ∀ j < 6, (pathR fi24_checks).ev cs j =
      app fi24T.π (idx 306936 g (app fi24T.π⁻¹ j)))
    (hτG : (pathR fi24_checks).perm cs ∈ GpR fi24T.π) :
    Nat.card (Subgroup.centralizer ({g} : Set J)) ≤
      Nat.card (Subgroup.centralizer ({(⟨(pathR fi24_checks).perm cs, hτG⟩ : GpR fi24T.π)} :
        Set (GpR fi24T.π))) := by
  have hτ := perm_eq_img fi24_checks g hv hbase
  let f : Subgroup.centralizer ({g} : Set J) →
      Subgroup.centralizer ({(⟨(pathR fi24_checks).perm cs, hτG⟩ : GpR fi24T.π)} :
        Set (GpR fi24T.π)) :=
    fun c => ⟨⟨fi24T.img c.1, fi24T.img_mem c.1⟩, by
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      subst hh
      apply Subtype.ext
      show (pathR fi24_checks).perm cs * fi24T.img c.1 = fi24T.img c.1 * (pathR fi24_checks).perm cs
      rw [hτ, ← fi24T.img_mul, ← fi24T.img_mul]
      have := Subgroup.mem_centralizer_iff.1 c.2 g (Set.mem_singleton _)
      rw [this]⟩
  refine Nat.card_le_card_of_injective f fun a b hab => ?_
  have h1 : fi24T.img a.1 = fi24T.img b.1 := congrArg (fun z => (z.1 : GpR fi24T.π).1) hab
  exact Subtype.ext (fi24T.img_injective h1)

/-- **Orbit-reduced centraliser bound**, plain configuration (no power trick). -/
theorem fi24_cent_of_dataC_orb (g : J) {cs : List PA} (hv : (pathR fi24_checks).Valid cs)
    (hbase : ∀ j < 6, (pathR fi24_checks).ev cs j =
      app fi24T.π (idx 306936 g (app fi24T.π⁻¹ j)))
    (ord FXs : ℕ) (frc : ℕ → Option (ℕ × ℕ)) (A : ℕ → List ℕ)
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧
      (fun z => (pathR fi24_checks).ev cs z)^[e] j = i)
    (R : ℕ → List ℕ) (Fo : ℕ → List (ℕ × ℕ × ℕ)) (Ys : ℕ → List (List PA))
    (hY : ∀ i < 6, ∀ y ∈ Ys i, chkY cs y i = true)
    (hFo : ∀ i < 6, forestGo 306936 (Ys i).length
      (fun j v => (pathR fi24_checks).ev ((Ys i).getD j []) v) (R i) (Fo i) = true)
    (hR : ∀ i < 6, ∀ r ∈ R i, RepOK (cfgC ord FXs [] frc cs) i r)
    (hA : ∀ i < 6, ∀ t ∈ (cfgC ord FXs [] frc cs).Ts i (cfgC ord FXs [] frc cs).E.idC,
      (cfgC ord FXs [] frc cs).E.dg t i ∈ A i ∨
      (cfgC ord FXs [] frc cs).condK i (cfgC ord FXs [] frc cs).E.idC t = false ∨
      (cfgC ord FXs [] frc cs).sub (6 - 1 - i) (i + 1) t = 0 ∨
      (cfgC ord FXs [] frc cs).E.dg t i ∈ R i ++ (Fo i).map (fun e => e.1)) :
    Nat.card (Subgroup.centralizer ({g} : Set J)) ≤ Nprod A 0 6 := by
  classical
  have hτG : (pathR fi24_checks).perm cs ∈ GpR fi24T.π := (pathR fi24_checks).perm_mem cs hv
  have S := setupF fi24_checks ord FXs [] frc hv hv (fwd_frc fi24_checks g hv frc hbase hfrc)
    (by intro fp hfp; simp at hfp)
  exact le_trans (cent_J_le g hv hbase hτG)
    (cent_orb_core (c := cfgC ord FXs [] frc cs) hv hτG S
      (fun i t ht => forcedTs_shape24 cs frc ht) hdg_pathEnc A R Fo Ys hY hFo hR hA)

/-- **Orbit-reduced centraliser bound** with level 0 restricted to `F ⊇ Fix(g^m)`. -/
theorem fi24_cent_of_dataH_orb (g : J) {cs : List PA} (hv : (pathR fi24_checks).Valid cs)
    (hbase : ∀ j < 6, (pathR fi24_checks).ev cs j =
      app fi24T.π (idx 306936 g (app fi24T.π⁻¹ j)))
    (ord FXs : ℕ) (frc : ℕ → Option (ℕ × ℕ)) (A : ℕ → List ℕ)
    (m : ℕ) (F : List ℕ)
    (h0m : (fun z => (pathR fi24_checks).ev cs z)^[m] 0 = 0)
    (hF : ∀ y < 306936, (fun z => (pathR fi24_checks).ev cs z)^[m] y = y → y ∈ F)
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧
      (fun z => (pathR fi24_checks).ev cs z)^[e] j = i)
    (R : ℕ → List ℕ) (Fo : ℕ → List (ℕ × ℕ × ℕ)) (Ys : ℕ → List (List PA))
    (hY : ∀ i < 6, ∀ y ∈ Ys i, chkY cs y i = true)
    (hFo : ∀ i < 6, forestGo 306936 (Ys i).length
      (fun j v => (pathR fi24_checks).ev ((Ys i).getD j []) v) (R i) (Fo i) = true)
    (hR : ∀ i < 6, ∀ r ∈ R i, RepOK (cfgH ord FXs [] frc cs F) i r)
    (hA : ∀ i < 6, ∀ t ∈ (cfgH ord FXs [] frc cs F).Ts i (cfgH ord FXs [] frc cs F).E.idC,
      (cfgH ord FXs [] frc cs F).E.dg t i ∈ A i ∨
      (cfgH ord FXs [] frc cs F).condK i (cfgH ord FXs [] frc cs F).E.idC t = false ∨
      (cfgH ord FXs [] frc cs F).sub (6 - 1 - i) (i + 1) t = 0 ∨
      (cfgH ord FXs [] frc cs F).E.dg t i ∈ R i ++ (Fo i).map (fun e => e.1)) :
    Nat.card (Subgroup.centralizer ({g} : Set J)) ≤ Nprod A 0 6 := by
  classical
  have hτG : (pathR fi24_checks).perm cs ∈ GpR fi24T.π := (pathR fi24_checks).perm_mem cs hv
  have hit : ∀ e z, z < 306936 → (fun w => (pathR fi24_checks).ev cs w)^[e] z =
      app ((pathR fi24_checks).perm cs ^ e) z := fun e z hz =>
    iter_ev (D := pathR fi24_checks) (cg2 := cs) ⟨hv, rfl⟩ e z hz
  have S := setupH ord FXs [] frc hv m F (by rw [← hit m 0 (by norm_num)]; exact h0m)
    (fun y hy h => hF y hy (by rw [hit m y hy]; exact h))
    (fwd_frc fi24_checks g hv frc hbase hfrc) (by intro fp hfp; simp at hfp)
  exact le_trans (cent_J_le g hv hbase hτG)
    (cent_orb_core (c := cfgH ord FXs [] frc cs F) hv hτG S
      (fun i t ht => restrTs_shape ht) hdg_pathEnc A R Fo Ys hY hFo hR hA)

/-- the candidate of the representative `r` at level `i` -/
@[expose] def repT (i r : ℕ) : List PA := [(false, i, fi24T.pos i r)]

theorem repOK_of_subT (c : Cfg 306936 6 (List PA)) (i r : ℕ)
    (hmc : c.E.mc c.E.idC (repT i r) = repT i r)
    (h : c.subT (6 - 1 - i) i c.E.idC (repT i r) = 0) : RepOK c i r := by
  unfold RepOK
  right
  unfold Cfg.subT at h
  by_cases hc : c.condK i c.E.idC (repT i r) = true
  · right
    rw [if_pos hc, hmc] at h
    exact h
  · left
    have h2 : c.condK i c.E.idC (repT i r) = false := by simpa using hc
    exact h2

theorem repOK_of_cover (c : Cfg 306936 6 (List PA)) (i : ℕ) (hi : i < 5) (r : ℕ)
    (ws : List (ℕ × ℕ))
    (hcov : coverOK ws (c.Ts (i + 1) (repT i r)).length = true)
    (h : ∀ p ∈ ws, (((c.Ts (i + 1) (repT i r)).drop p.1).take p.2).all
      (fun t => c.subT (4 - i) (i + 1) (repT i r) t == 0) = true) : RepOK c i r := by
  right; right
  have e : 6 - 1 - i = 4 - i + 1 := by omega
  rw [e]
  exact Cfg.sub_zero_of_cover c (4 - i) (i + 1) (repT i r) ws hcov h

theorem hA_of_cover (c : Cfg 306936 6 (List PA)) (A V : List ℕ) (i : ℕ) (ws : List (ℕ × ℕ))
    (hcov : coverOK ws (c.Ts i c.E.idC).length = true)
    (h : ∀ p ∈ ws, (((c.Ts i c.E.idC).drop p.1).take p.2).all (clsTo c A V i) = true) :
    ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ A ∨ c.condK i c.E.idC t = false ∨
      c.sub (6 - 1 - i) (i + 1) t = 0 ∨ c.E.dg t i ∈ V := by
  intro t ht
  have := List.all_eq_true.1 (all_of_cover _ _ ws hcov h) t ht
  exact clsTo_spec this

end CFSG.LeanEval.Ore.Fi24S
