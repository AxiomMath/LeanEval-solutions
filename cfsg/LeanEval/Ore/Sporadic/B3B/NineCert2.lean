module

public import LeanEval.Ore.Sporadic.B3B.NineCert

/-!
# 9-layer: the orbit certificate tree and its soundness
-/

public section

namespace CFSG.LeanEval.Ore.B3B

/-- a map `X ↦ G * X * H` on digit-list matrices (`HR = packRows H`) -/
structure Mp where
  G : Dg
  HR : List Nat

@[expose] def Mp.app (m : Mp) (X : Dg) : Dg := convD m.G m.HR X

structure Rec where
  code : Nat
  depth : Nat
  par : Nat
  pg : Nat
  q : List Nat

inductive PT where
  | nil : PT
  | node (r : Rec) (l rr : PT) : PT

/-- positional lookup -/
@[expose] def PT.get : PT → Nat → Option Rec
  | .nil, _ => none
  | .node r _ _, 0 => some r
  | .node _ l rr, k + 1 => if k % 2 = 0 then l.get (k / 2) else rr.get (k / 2)

/-- image check of one record -/
@[expose] def imgOK (t : PT) (N : Nat) (X : Dg) : List Mp → List Nat → Bool
  | [], [] => true
  | m :: ms, q :: qs =>
    (q < N && (match t.get q with
      | some r' => enc3 (m.app X) == r'.code
      | none => false)) && imgOK t N X ms qs
  | _, _ => false

@[expose] def chkRec (ms : List Mp) (t : PT) (N rootCode ri i : Nat) : Bool :=
  match t.get i with
  | none => false
  | some r =>
    r.code < 3 ^ 64 && imgOK t N (decode3 r.code) ms r.q &&
    (if i == ri then r.depth == 0 && r.code == rootCode
     else r.par < N && (match t.get r.par with
       | some rp => rp.depth + 1 == r.depth && rp.q.getD r.pg N == i
       | none => false))

@[expose] def sortedAt (t : PT) (i : Nat) : Bool :=
  match t.get i, t.get (i + 1) with
  | some a, some b => a.code < b.code
  | _, _ => false

/-- record check and sortedness together -/
@[expose] def chkFull (ms : List Mp) (t : PT) (N rootCode ri i : Nat) : Bool :=
  chkRec ms t N rootCode ri i && (decide (N ≤ i + 1) || sortedAt t i)

inductive Reach (ms : List Mp) (root : Dg) : Dg → Prop
  | base : Reach ms root root
  | step {X : Dg} (k : ℕ) (hk : k < ms.length) : Reach ms root X → Reach ms root (ms[k].app X)

theorem imgOK_spec (t : PT) (N : ℕ) (X : Dg) :
    ∀ (ms : List Mp) (qs : List ℕ), imgOK t N X ms qs = true →
      ms.length = qs.length ∧ ∀ k (hk : k < ms.length), ∃ r', qs.getD k N < N ∧ t.get (qs.getD k N) = some r' ∧
        enc3 (ms[k].app X) = r'.code := by
  intro ms
  induction ms with
  | nil =>
    intro qs h
    cases qs with
    | nil => exact ⟨rfl, fun k hk => absurd hk (by simp)⟩
    | cons _ _ => simp [imgOK] at h
  | cons m ms ih =>
    intro qs h
    cases qs with
    | nil => simp [imgOK] at h
    | cons q qs =>
      simp only [imgOK, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hq, h2⟩, h3⟩ := h
      obtain ⟨hl, hk⟩ := ih qs h3
      refine ⟨by simp [hl], fun k hk' => ?_⟩
      cases k with
      | zero =>
        simp only [List.getD_cons_zero, List.getElem_cons_zero]
        cases hg : t.get q with
        | none => simp [hg] at h2
        | some r' =>
          simp only [hg, beq_iff_eq] at h2
          exact ⟨r', hq, rfl, h2⟩
      | succ k =>
        simp only [List.getD_cons_succ, List.getElem_cons_succ]
        exact hk k (by simpa using hk')

/-- the map is of the form `X ↦ G * X * H` with well-formed `G, H` -/
@[expose] def Mp.Good (m : Mp) : Prop := WF m.G ∧ ∃ H, WF H ∧ m.HR = packRows H

theorem Mp.app_wf {m : Mp} (hm : m.Good) {X : Dg} (hX : WF X) : WF (m.app X) := by
  obtain ⟨hG, H, hH, hHR⟩ := hm
  unfold Mp.app; rw [hHR]; exact (convD_sound hG hX hH).1

theorem Mp.app_mat {m : Mp} (hm : m.Good) {X : Dg} (hX : WF X) :
    ∃ H, WF H ∧ toMat (m.app X) = toMat m.G * toMat X * toMat H := by
  obtain ⟨hG, H, hH, hHR⟩ := hm
  exact ⟨H, hH, by unfold Mp.app; rw [hHR]; exact (convD_sound hG hX hH).2⟩

theorem chkRec_spec {ms : List Mp} {t : PT} {N rc ri i : ℕ} (h : chkRec ms t N rc ri i = true) :
    ∃ r, t.get i = some r ∧ r.code < 3 ^ 64 ∧ imgOK t N (decode3 r.code) ms r.q = true ∧
      (i = ri → r.depth = 0 ∧ r.code = rc) ∧
      (i ≠ ri → r.par < N ∧ ∃ rp, t.get r.par = some rp ∧ rp.depth + 1 = r.depth ∧ rp.q.getD r.pg N = i) := by
  unfold chkRec at h
  cases hg : t.get i with
  | none => simp [hg] at h
  | some r =>
    simp only [hg, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨r, rfl, h1, h2, ?_, ?_⟩
    · intro hi
      subst hi
      simpa using h3
    · intro hi
      have hi' : (i == ri) = false := by simpa using hi
      simp only [hi', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h3
      obtain ⟨hp, h4⟩ := h3
      refine ⟨hp, ?_⟩
      cases hr : t.get r.par with
      | none => simp [hr] at h4
      | some rp =>
        simp only [hr, Bool.and_eq_true, beq_iff_eq] at h4
        exact ⟨rp, rfl, h4.1, h4.2⟩

theorem sorted_mono (t : PT) (N : ℕ) (hs : ∀ i, i + 1 < N → sortedAt t i = true)
    (hd : ∀ i < N, ∃ r, t.get i = some r) :
    ∀ i j, i < j → j < N → ∃ a b, t.get i = some a ∧ t.get j = some b ∧ a.code < b.code := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base =>
    intro hj
    have := hs i hj
    unfold sortedAt at this
    cases ha : t.get i with
    | none => simp [ha] at this
    | some a =>
      cases hb : t.get (i + 1) with
      | none => simp [ha, hb] at this
      | some b => simp only [ha, hb, decide_eq_true_eq] at this; exact ⟨a, b, rfl, rfl, this⟩
  | succ j hij ih =>
    intro hj
    obtain ⟨a, b, ha, hb, hab⟩ := ih (by omega)
    have := hs j hj
    unfold sortedAt at this
    rw [hb] at this
    cases hc : t.get (j + 1) with
    | none => simp [hc] at this
    | some c => simp only [hc, decide_eq_true_eq] at this; exact ⟨a, c, ha, rfl, by omega⟩

/-- the matrix at position `i` of a certificate tree -/
@[expose] def certX (t : PT) (i : ℕ) : Dg := decode3 (((t.get i).map Rec.code).getD 0)

theorem cert_sound (ms : List Mp) (hms : ∀ m ∈ ms, m.Good) (t : PT) (N ri : ℕ) (root : Dg)
    (hroot : WF root) (hri : ri < N)
    (hchk : ∀ i < N, chkRec ms t N (enc3 root) ri i = true)
    (hsort : ∀ i, i + 1 < N → sortedAt t i = true) :
    (∀ i < N, WF (certX t i)) ∧ (∀ i < N, ∀ j < N, certX t i = certX t j → i = j) ∧
      certX t ri = root ∧
      (∀ i < N, ∀ k (hk : k < ms.length), ∃ j < N, ms[k].app (certX t i) = certX t j) ∧
      (∀ i < N, Reach ms root (certX t i)) := by
  have spec : ∀ i < N, ∃ r, t.get i = some r ∧ r.code < 3 ^ 64 ∧
      imgOK t N (decode3 r.code) ms r.q = true ∧ (i = ri → r.depth = 0 ∧ r.code = enc3 root) ∧
      (i ≠ ri → r.par < N ∧ ∃ rp, t.get r.par = some rp ∧ rp.depth + 1 = r.depth ∧
        rp.q.getD r.pg N = i) := fun i hi => chkRec_spec (hchk i hi)
  let cd : ℕ → ℕ := fun i => ((t.get i).map Rec.code).getD 0
  have e : ∀ i, certX t i = decode3 (cd i) := fun _ => rfl
  have hcd : ∀ i < N, ∃ r, t.get i = some r ∧ cd i = r.code := by
    intro i hi
    obtain ⟨r, hr, -⟩ := spec i hi
    exact ⟨r, hr, by simp [cd, hr]⟩
  have hlt : ∀ i < N, cd i < 3 ^ 64 := by
    intro i hi
    obtain ⟨r, hr, h1, -⟩ := spec i hi
    have : cd i = r.code := by simp [cd, hr]
    rw [this]; exact h1
  refine ⟨fun i _ => WF_decode3 _, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    have hij' : cd i = cd j := by
      have := congrArg enc3 hij
      rw [e, e, enc3_decode3 _ (hlt i hi), enc3_decode3 _ (hlt j hj)] at this
      exact this
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · obtain ⟨a, b, ha, hb, hab⟩ := sorted_mono t N hsort (fun i hi => (spec i hi).imp fun r hr => hr.1) i j h hj
      obtain ⟨ra, hra, hca⟩ := hcd i hi
      obtain ⟨rb, hrb, hcb⟩ := hcd j hj
      rw [ha] at hra; rw [hb] at hrb
      cases hra; cases hrb; omega
    · obtain ⟨a, b, ha, hb, hab⟩ := sorted_mono t N hsort (fun i hi => (spec i hi).imp fun r hr => hr.1) j i h hi
      obtain ⟨ra, hra, hca⟩ := hcd j hj
      obtain ⟨rb, hrb, hcb⟩ := hcd i hi
      rw [ha] at hra; rw [hb] at hrb
      cases hra; cases hrb; omega
  · obtain ⟨r, hr, -, -, h0, -⟩ := spec ri hri
    obtain ⟨-, hc⟩ := h0 rfl
    have : cd ri = enc3 root := by simp [cd, hr, hc]
    rw [e, this]
    exact decode3_enc3 hroot
  · intro i hi k hk
    obtain ⟨r, hr, -, himg, -⟩ := spec i hi
    obtain ⟨hl, hk'⟩ := imgOK_spec t N _ ms r.q himg
    obtain ⟨r', hq, hg, he⟩ := hk' k hk
    refine ⟨r.q.getD k N, hq, ?_⟩
    show ms[k].app (decode3 (cd i)) = decode3 (cd (r.q.getD k N))
    have hcdq : cd (r.q.getD k N) = r'.code := by
      show ((t.get (r.q.getD k N)).map Rec.code).getD 0 = _
      rw [hg]; rfl
    have hwf : WF (decode3 (cd i)) := WF_decode3 _
    have hX : decode3 (cd i) = decode3 r.code := by simp [cd, hr]
    rw [hX] at hwf ⊢
    rw [hcdq, ← he]
    exact (decode3_enc3 (Mp.app_wf (hms _ (List.getElem_mem hk)) hwf)).symm
  · -- reachability by induction on the depth
    have key : ∀ d, ∀ i < N, (∃ r, t.get i = some r ∧ r.depth = d) → Reach ms root (decode3 (cd i)) := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro i hi ⟨r, hr, hd⟩
        obtain ⟨r1, hr1, -, -, h0, hpar⟩ := spec i hi
        rw [hr] at hr1; cases hr1
        by_cases hi0 : i = ri
        · subst hi0
          obtain ⟨-, hc⟩ := h0 rfl
          have : cd i = enc3 root := by simp [cd, hr, hc]
          rw [this, decode3_enc3 hroot]
          exact Reach.base
        · obtain ⟨hp, rp, hrp, hdp, hq⟩ := hpar hi0
          have hpN := hp
          obtain ⟨r2, hr2, -, himg, -⟩ := spec r.par hp
          rw [hrp] at hr2; cases hr2
          have := ih rp.depth (by omega) r.par hp ⟨rp, hrp, rfl⟩
          obtain ⟨hl, hk'⟩ := imgOK_spec t N _ ms rp.q himg
          have hk : r.pg < ms.length := by
            by_contra hcon
            have : rp.q.getD r.pg N = N := by
              simp only [List.getD_eq_getElem?_getD]
              rw [List.getElem?_eq_none (by omega)]; rfl
            omega
          obtain ⟨r', hq', hg, he⟩ := hk' r.pg hk
          have hcdp : cd r.par = rp.code := by simp [cd, hrp]
          rw [hq] at hg
          have hr'eq : r' = r := by rw [hr] at hg; exact (Option.some.inj hg).symm
          rw [hr'eq] at he
          have hcdi : cd i = r.code := by simp [cd, hr]
          have hwf : WF (decode3 rp.code) := WF_decode3 _
          rw [hcdi, ← he, decode3_enc3 (Mp.app_wf (hms _ (List.getElem_mem hk)) hwf)]
          rw [hcdp] at this
          exact Reach.step r.pg hk this
    intro i hi
    obtain ⟨r, hr, -⟩ := spec i hi
    exact key r.depth i hi ⟨r, hr, rfl⟩

theorem chkFull_split {ms : List Mp} {t : PT} {N rc ri : ℕ}
    (h : ∀ i < N, chkFull ms t N rc ri i = true) :
    (∀ i < N, chkRec ms t N rc ri i = true) ∧ (∀ i, i + 1 < N → sortedAt t i = true) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := h i hi
    simp only [chkFull, Bool.and_eq_true] at this
    exact this.1
  · have := h i (by omega)
    simp only [chkFull, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this.2 with h2 | h2
    · omega
    · exact h2

/-- `f` holds on `[a, b)` -/
@[expose] def chkRange (f : ℕ → Bool) (a b : ℕ) : Bool := (List.range' a (b - a)).all f

theorem chkRange_spec {f : ℕ → Bool} {a b : ℕ} (h : chkRange f a b = true) :
    ∀ i, a ≤ i → i < b → f i = true := by
  intro i h1 h2
  unfold chkRange at h
  rw [List.all_eq_true] at h
  exact h i (List.mem_range'_1.2 ⟨h1, by omega⟩)

theorem chkRange_append {f : ℕ → Bool} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : chkRange f a b = true) (h2 : chkRange f b c = true) : chkRange f a c = true := by
  unfold chkRange at *
  rw [List.all_eq_true] at *
  intro i hi
  rw [List.mem_range'_1] at hi
  by_cases hib : i < b
  · exact h1 i (List.mem_range'_1.2 ⟨hi.1, by omega⟩)
  · exact h2 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)

end CFSG.LeanEval.Ore.B3B
