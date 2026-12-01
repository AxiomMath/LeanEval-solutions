module

public import LeanEval.Ore.Sporadic.Fi24Big.TabReal
public import LeanEval.Ore.Sporadic.Fi24Big.RangeOK
public import LeanEval.Ore.Sporadic.Fi24Big.Final

/-!
# Fi24' × CertKitBig: kernel-checkable form of the centraliser-search hypothesis `hcls`

`okT` is the Boolean form of `dg t i ∈ A i ∨ condK i [] t = false ∨ sub (5 - i) (i + 1) t = 0`;
`okRange` checks the level-`i` candidates `[(false, i, k)]`, `lo ≤ k < hi`; `ok_of_chunks` glues
chunks of a full level; `okForced` checks a (short) candidate list of a forced level.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- the search configuration of a class with path code `cs` (against the checked tables) -/
@[expose] noncomputable def cfgC (ord FXs : ℕ) (FX : List (List ℕ × List ℕ))
    (frc : ℕ → Option (ℕ × ℕ)) (cs : List PA) : Cfg 306936 6 (List PA) :=
  Fi24Tables.cfgF fi24_checks ord FXs FX frc cs cs

@[expose] def okT (c : Cfg 306936 6 (List PA)) (A : List ℕ) (i : ℕ) (t : List PA) : Bool :=
  A.any (fun a => Nat.beq a (c.E.dg t i)) || !c.condK i c.E.idC t || Nat.beq (c.sub (5 - i) (i + 1) t) 0

theorem okT_spec {c : Cfg 306936 6 (List PA)} {A : List ℕ} {i : ℕ} {t : List PA}
    (h : okT c A i t = true) :
    c.E.dg t i ∈ A ∨ c.condK i c.E.idC t = false ∨ c.sub (6 - 1 - i) (i + 1) t = 0 := by
  unfold okT at h
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, Nat.beq_eq] at h
  rcases h with (⟨a, ha, hb⟩ | h) | h
  · left; rw [← hb]; exact ha
  · right; left; exact h
  · right; right; exact h

/-- candidates `[(false, i, k)]`, `lo ≤ k < hi` of a full level -/
@[expose] def okRange (c : Cfg 306936 6 (List PA)) (A : List ℕ) (i lo hi : ℕ) : Bool :=
  rangeOK (fun k => okT c A i [(false, i, k)]) lo hi

/-- a (short) candidate list -/
@[expose] def okForced (c : Cfg 306936 6 (List PA)) (A : List ℕ) (i : ℕ) (ts : List (List PA)) : Bool :=
  ts.all fun t => okT c A i t

theorem okForced_spec {c : Cfg 306936 6 (List PA)} {A : List ℕ} {i : ℕ} {ts : List (List PA)}
    (h : okForced c A i ts = true) : ∀ t ∈ ts, okT c A i t = true := by
  unfold okForced at h
  exact List.all_eq_true.1 h

theorem hT0_of {cs : List PA} {frc : ℕ → Option (ℕ × ℕ)} (hf0 : frc 0 = none) (x : List PA) :
    ∀ t ∈ forcedTs (Fi24Tables.pathR fi24_checks) cs frc fi24T.pos 0 x,
      ∃ k < 306936, t = [(false, 0, k)] := by
  intro t ht
  unfold forcedTs at ht
  rw [hf0] at ht
  simp only [Option.elim] at ht
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
  exact ⟨k, List.mem_range.1 hk, rfl⟩

theorem hT0_cfgC (ord FXs : ℕ) (FX : List (List ℕ × List ℕ)) (frc : ℕ → Option (ℕ × ℕ))
    (cs : List PA) (hf0 : frc 0 = none) :
    ∀ t ∈ (cfgC ord FXs FX frc cs).Ts 0 (cfgC ord FXs FX frc cs).E.idC,
      ∃ k < 306936, t = [(false, 0, k)] :=
  fun t ht => hT0_of hf0 _ t ht

/-- generic `hA` from the level-0 range check and short checks of levels `1..5` -/
theorem hA_of (c : Cfg 306936 6 (List PA)) (A : ℕ → List ℕ)
    (hT0 : ∀ t ∈ c.Ts 0 c.E.idC, ∃ k < 306936, t = [(false, 0, k)])
    (h0 : ∀ k < 306936, okT c (A 0) 0 [(false, 0, k)] = true)
    (h1 : okForced c (A 1) 1 (c.Ts 1 c.E.idC) = true) (h2 : okForced c (A 2) 2 (c.Ts 2 c.E.idC) = true)
    (h3 : okForced c (A 3) 3 (c.Ts 3 c.E.idC) = true) (h4 : okForced c (A 4) 4 (c.Ts 4 c.E.idC) = true)
    (h5 : okForced c (A 5) 5 (c.Ts 5 c.E.idC) = true) :
    ∀ i < 6, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨
      c.sub (6 - 1 - i) (i + 1) t = 0 := by
  intro i hi t ht
  interval_cases i
  · obtain ⟨k, hk, rfl⟩ := hT0 t ht
    exact okT_spec (h0 k hk)
  · exact okT_spec (okForced_spec h1 t ht)
  · exact okT_spec (okForced_spec h2 t ht)
  · exact okT_spec (okForced_spec h3 t ht)
  · exact okT_spec (okForced_spec h4 t ht)
  · exact okT_spec (okForced_spec h5 t ht)

/-! ### Table-accelerated configuration

`dg` of the class code `cs` is read from a table `gt` (checked once against `ev cs`); the label
`lab p 0` is read from a short association list `la` (checked against `labC`). -/

open Fi24Tables in
/-- the encoding with the table `gt` for the code `cs` -/
@[expose] noncomputable def pathEncG (cs : List PA) (gt : ℕ → ℕ)
    (hgt : ∀ p < 306936, gt p = (pathR fi24_checks).ev cs p) : Enc 306936 (List PA) :=
  { pathEnc (pathR fi24_checks) with
    dg := fun x p => if x = cs then gt p else (pathR fi24_checks).ev x p
    dg_pr := by
      rintro x σ ⟨hv, rfl⟩ k hk
      by_cases h : x = cs
      · simp only [h, if_true]
        rw [hgt k hk]
        exact (pathR fi24_checks).ev_eq cs (h ▸ hv) k hk
      · simp only [h, if_false]
        exact (pathR fi24_checks).ev_eq x hv k hk }

/-- association-list lookup -/
@[expose] def lk : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | e :: r, p => if e.1 = p then some e.2 else lk r p

theorem lk_mem : ∀ (l : List (ℕ × ℕ)) (p v : ℕ), lk l p = some v → ∃ e ∈ l, e.1 = p ∧ e.2 = v
  | [], p, v, h => by simp [lk] at h
  | e :: r, p, v, h => by
    unfold lk at h
    by_cases hp : e.1 = p
    · rw [if_pos hp] at h
      exact ⟨e, List.mem_cons_self, hp, Option.some.inj h⟩
    · rw [if_neg hp] at h
      obtain ⟨e', he', h1, h2⟩ := lk_mem r p v h
      exact ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩

/-- label with the values at `q = 0` read from the list `la` -/
@[expose] def labA (la : List (ℕ × ℕ)) (p q : ℕ) : ℕ :=
  if q = 0 then (match lk la p with | some v => v | none => fi24T.labC p q) else fi24T.labC p q

theorem labA_eq (la : List (ℕ × ℕ)) (hla : ∀ e ∈ la, fi24T.labC e.1 0 = e.2) (p q : ℕ) :
    labA la p q = fi24T.labC p q := by
  unfold labA
  by_cases hq : q = 0
  · subst hq
    simp only [if_true]
    cases h : lk la p with
    | none => rfl
    | some v =>
      obtain ⟨e, he, h1, h2⟩ := lk_mem la p v h
      have := hla e he
      rw [h1, h2] at this
      exact this.symm
  · simp [hq]

open Fi24Tables in
/-- the table-accelerated search configuration -/
@[expose] noncomputable def cfgG (ord FXs : ℕ) (FX : List (List ℕ × List ℕ))
    (frc : ℕ → Option (ℕ × ℕ)) (cs : List PA) (gt : ℕ → ℕ)
    (hgt : ∀ p < 306936, gt p = (pathR fi24_checks).ev cs p) (la : List (ℕ × ℕ)) :
    Cfg 306936 6 (List PA) where
  E := pathEncG cs gt hgt
  lab := labA la
  Ts := forcedTs (pathR fi24_checks) cs frc fi24T.pos
  ord := ord
  cg := cs
  cg2 := cs
  FX := FX
  FXs := FXs

open Fi24Tables in
theorem setupG (ord FXs : ℕ) (FX : List (List ℕ × List ℕ)) (frc : ℕ → Option (ℕ × ℕ))
    {cs : List PA} (hv : (pathR fi24_checks).Valid cs) (gt : ℕ → ℕ)
    (hgt : ∀ p < 306936, gt p = (pathR fi24_checks).ev cs p) (la : List (ℕ × ℕ))
    (hla : ∀ e ∈ la, fi24T.labC e.1 0 = e.2)
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧
      app ((pathR fi24_checks).perm cs ^ e) j = i)
    (hFX : ∀ fp ∈ FX, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < 306936) ∧
      (∀ y ∈ fp.2, y < 306936) ∧
      (∀ y < 306936, (y ∈ fp.1 ↔ app ((pathR fi24_checks).perm cs ^ e) y = y)) ∧
      (∀ y < 306936, (y ∈ fp.2 ↔ app ((pathR fi24_checks).perm cs ^ e) y = y))) :
    Setup (GpR fi24T.π) ((pathR fi24_checks).perm cs) ((pathR fi24_checks).perm cs)
      (cfgG ord FXs FX frc cs gt hgt la) where
  hmn := by norm_num
  FX_spec := hFX
  cg_pr := ⟨hv, rfl⟩
  cg2_pr := ⟨hv, rfl⟩
  lab_inv := fun σ hσ p q hp hq => by
    show labA la (app σ p) (app σ q) = labA la p q
    rw [labA_eq la hla, labA_eq la hla]
    exact labC_inv fi24_checks σ hσ p q hp hq
  Ts_mem := fun i hi x t ht => forcedTs_mem (pathR fi24_checks) cs frc fi24T.pos hi x ht
  cover := forced_cover (pathR fi24_checks) (by norm_num) ⟨hv, rfl⟩ ⟨hv, rfl⟩ frc fi24T.pos hfrc
    (fun i hi k hk => fi24_checks.posC i hi k hk) (chain fi24_checks).1
  base := (chain fi24_checks).2.1

open Fi24Tables in
/-- **Centraliser bound** (table-accelerated search). -/
theorem fi24_cent_of_dataG (g : J) {cs : List PA} (hv : (pathR fi24_checks).Valid cs)
    (hbase : ∀ j < 6, (pathR fi24_checks).ev cs j =
      app fi24T.π (idx 306936 g (app fi24T.π⁻¹ j)))
    (ord FXs : ℕ) (FX : List (List ℕ × List ℕ)) (frc : ℕ → Option (ℕ × ℕ)) (A : ℕ → List ℕ)
    (gt : ℕ → ℕ) (hgt : ∀ p < 306936, gt p = (pathR fi24_checks).ev cs p)
    (la : List (ℕ × ℕ)) (hla : ∀ e ∈ la, fi24T.labC e.1 0 = e.2)
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧
      (fun z => (pathR fi24_checks).ev cs z)^[e] j = i)
    (hFX : ∀ fp ∈ FX, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < 306936) ∧
      (∀ y ∈ fp.2, y < 306936) ∧
      (∀ y < 306936, (y ∈ fp.1 ↔ app ((pathR fi24_checks).perm cs ^ e) y = y)) ∧
      (∀ y < 306936, (y ∈ fp.2 ↔ app ((pathR fi24_checks).perm cs ^ e) y = y)))
    (hA : ∀ i < 6, ∀ t ∈ (cfgG ord FXs FX frc cs gt hgt la).Ts i (cfgG ord FXs FX frc cs gt hgt la).E.idC,
      (cfgG ord FXs FX frc cs gt hgt la).E.dg t i ∈ A i ∨
      (cfgG ord FXs FX frc cs gt hgt la).condK i (cfgG ord FXs FX frc cs gt hgt la).E.idC t = false ∨
      (cfgG ord FXs FX frc cs gt hgt la).sub (6 - 1 - i) (i + 1) t = 0) :
    Nat.card (Subgroup.centralizer ({g} : Set J)) ≤ Nprod A 0 6 := by
  classical
  have hτ := perm_eq_img fi24_checks g hv hbase
  have hτG : (pathR fi24_checks).perm cs ∈ GpR fi24T.π := (pathR fi24_checks).perm_mem cs hv
  have S := setupG ord FXs FX frc hv gt hgt la hla (fwd_frc fi24_checks g hv frc hbase hfrc) hFX
  have hb := cent_card_le hτG S A hA
  refine le_trans ?_ hb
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

/-! ### Level 0 restricted to a fixed-point set (power trick)

If `0 ∈ Fix(g^m)` then every `y` commuting with `g` has `y 0 ∈ Fix(g^m)`; with `Fix(g^m) ⊆ F` the level-0
candidates of the node `x` are the transversals sending `0` to `x⁻¹ a`, `a ∈ F`. -/

open Fi24Tables in
/-- level-0 candidates restricted to `F`; other levels as `forcedTs` -/
@[expose] def restrTs (cs : List PA) (frc : ℕ → Option (ℕ × ℕ)) (F : List ℕ) (i : ℕ)
    (x : List PA) : List (List PA) :=
  if i = 0 then
    F.filterMap fun a =>
      if fi24T.pos 0 ((pathR fi24_checks).ev (invPath x) a) < (pathR fi24_checks).cnt 0 then
        some [(false, 0, fi24T.pos 0 ((pathR fi24_checks).ev (invPath x) a))] else none
  else forcedTs (pathR fi24_checks) cs frc fi24T.pos i x

open Fi24Tables in
@[expose] noncomputable def cfgH (ord FXs : ℕ) (FX : List (List ℕ × List ℕ))
    (frc : ℕ → Option (ℕ × ℕ)) (cs : List PA) (F : List ℕ) : Cfg 306936 6 (List PA) :=
  { cfgF fi24_checks ord FXs FX frc cs cs with Ts := restrTs cs frc F }

theorem restrTs_mem {cs : List PA} {frc : ℕ → Option (ℕ × ℕ)} {F : List ℕ} {i : ℕ} (hi : i < 6)
    (x : List PA) {t : List PA} (ht : t ∈ restrTs cs frc F i x) :
    ∃ τ ∈ GpR fi24T.π, (pathEnc (Fi24Tables.pathR fi24_checks)).PR t τ := by
  unfold restrTs at ht
  by_cases h0 : i = 0
  · subst h0
    simp only [if_true, List.mem_filterMap] at ht
    obtain ⟨a, _, ha⟩ := ht
    split_ifs at ha with hc
    · rw [Option.some.injEq] at ha
      subst ha
      have hv : (Fi24Tables.pathR fi24_checks).Valid
          [(false, 0, fi24T.pos 0 ((Fi24Tables.pathR fi24_checks).ev (invPath x) a))] := by
        intro b hb
        rw [List.mem_singleton] at hb
        subst hb
        exact ⟨by norm_num, hc⟩
      exact ⟨_, (Fi24Tables.pathR fi24_checks).perm_mem _ hv, hv, rfl⟩
  · simp only [h0, if_false] at ht
    exact forcedTs_mem (Fi24Tables.pathR fi24_checks) cs frc fi24T.pos hi x ht

open Fi24Tables in
theorem setupH (ord FXs : ℕ) (FX : List (List ℕ × List ℕ)) (frc : ℕ → Option (ℕ × ℕ))
    {cs : List PA} (hv : (pathR fi24_checks).Valid cs) (m : ℕ) (F : List ℕ)
    (h0m : app ((pathR fi24_checks).perm cs ^ m) 0 = 0)
    (hF : ∀ y < 306936, app ((pathR fi24_checks).perm cs ^ m) y = y → y ∈ F)
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧
      app ((pathR fi24_checks).perm cs ^ e) j = i)
    (hFX : ∀ fp ∈ FX, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < 306936) ∧
      (∀ y ∈ fp.2, y < 306936) ∧
      (∀ y < 306936, (y ∈ fp.1 ↔ app ((pathR fi24_checks).perm cs ^ e) y = y)) ∧
      (∀ y < 306936, (y ∈ fp.2 ↔ app ((pathR fi24_checks).perm cs ^ e) y = y))) :
    Setup (GpR fi24T.π) ((pathR fi24_checks).perm cs) ((pathR fi24_checks).perm cs)
      (cfgH ord FXs FX frc cs F) := by
  have S := setupF fi24_checks ord FXs FX frc hv hv hfrc hFX
  refine { S with
    Ts_mem := fun i hi x t ht => restrTs_mem hi x ht
    cover := ?_ }
  intro i hi x hx xc hxc y hy hyc hag
  by_cases h0 : i = 0
  · subst h0
    set D := pathR fi24_checks with hD
    have hx' : x⁻¹ * y ∈ GpR fi24T.π := (GpR fi24T.π).mul_mem ((GpR fi24T.π).inv_mem hx) hy
    obtain ⟨k, hk, hfk, hik⟩ := (chain fi24_checks).1 0 (by norm_num) _ hx'
      (fun j hj => absurd hj (by omega))
    -- `y 0` is fixed by `g^m`
    have hpow : y * (D.perm cs) ^ m = (D.perm cs) ^ m * y :=
      ((show Commute y (D.perm cs) from hyc).pow_right m).eq
    have hya : app y 0 < 306936 := app_lt y (by norm_num)
    have hfixa : app ((D.perm cs) ^ m) (app y 0) = app y 0 := by
      have h1 := congrArg (fun z => app z 0) hpow
      simp only [app_mul] at h1
      rw [h0m] at h1
      exact h1.symm
    have haF := hF _ hya hfixa
    have hev : D.ev (invPath xc) (app y 0) = app (x⁻¹ * y) 0 := by
      have h := (pathEnc D).dg_pr (pathEnc_inv D hxc) hya
      change D.ev (invPath xc) (app y 0) = _ at h
      rw [h, app_mul]
    have htev : D.tev 0 k 0 = app (x⁻¹ * y) 0 := by
      exact (D.tev_eq 0 (by norm_num) k hk 0 (by norm_num)).trans hik
    have hpk : fi24T.pos 0 (app (x⁻¹ * y) 0) = k := by
      rw [← htev]; exact fi24_checks.posC 0 (by norm_num) k hk
    have hv1 : D.Valid [(false, 0, k)] := by
      intro a ha
      rw [List.mem_singleton] at ha
      subst ha
      exact ⟨by norm_num, hk⟩
    have hp : D.perm [(false, 0, k)] = D.τ 0 k := by simp [PathData.perm, PathData.letter]
    refine ⟨D.τ 0 k, D.τ_mem 0 (by norm_num) k hk, [(false, 0, k)], ?_, ⟨hv1, hp.symm⟩, hfk, hik⟩
    show [(false, 0, k)] ∈ restrTs cs frc F 0 xc
    unfold restrTs
    simp only [if_true, List.mem_filterMap]
    refine ⟨app y 0, haF, ?_⟩
    have hk' : k < (pathR fi24_checks).cnt 0 := hk
    rw [hev, hpk]
    simp [hk']
  · have := S.cover i hi x hx xc hxc y hy hyc hag
    obtain ⟨τ, hτ, t, ht, rest⟩ := this
    refine ⟨τ, hτ, t, ?_, rest⟩
    show t ∈ restrTs cs frc F i xc
    unfold restrTs
    simp only [h0, if_false]
    exact ht

open Fi24Tables in
/-- **Centraliser bound** with level 0 restricted to `F ⊇ Fix(g^m)`, `0 ∈ Fix(g^m)`. -/
theorem fi24_cent_of_dataH (g : J) {cs : List PA} (hv : (pathR fi24_checks).Valid cs)
    (hbase : ∀ j < 6, (pathR fi24_checks).ev cs j =
      app fi24T.π (idx 306936 g (app fi24T.π⁻¹ j)))
    (ord FXs : ℕ) (FX : List (List ℕ × List ℕ)) (frc : ℕ → Option (ℕ × ℕ)) (A : ℕ → List ℕ)
    (m : ℕ) (F : List ℕ)
    (h0m : (fun z => (pathR fi24_checks).ev cs z)^[m] 0 = 0)
    (hF : ∀ y < 306936, (fun z => (pathR fi24_checks).ev cs z)^[m] y = y → y ∈ F)
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧
      (fun z => (pathR fi24_checks).ev cs z)^[e] j = i)
    (hFX : ∀ fp ∈ FX, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < 306936) ∧
      (∀ y ∈ fp.2, y < 306936) ∧
      (∀ y < 306936, (y ∈ fp.1 ↔ app ((pathR fi24_checks).perm cs ^ e) y = y)) ∧
      (∀ y < 306936, (y ∈ fp.2 ↔ app ((pathR fi24_checks).perm cs ^ e) y = y)))
    (hA : ∀ i < 6, ∀ t ∈ (cfgH ord FXs FX frc cs F).Ts i (cfgH ord FXs FX frc cs F).E.idC,
      (cfgH ord FXs FX frc cs F).E.dg t i ∈ A i ∨
      (cfgH ord FXs FX frc cs F).condK i (cfgH ord FXs FX frc cs F).E.idC t = false ∨
      (cfgH ord FXs FX frc cs F).sub (6 - 1 - i) (i + 1) t = 0) :
    Nat.card (Subgroup.centralizer ({g} : Set J)) ≤ Nprod A 0 6 := by
  classical
  have hτ := perm_eq_img fi24_checks g hv hbase
  have hτG : (pathR fi24_checks).perm cs ∈ GpR fi24T.π := (pathR fi24_checks).perm_mem cs hv
  have hit : ∀ e z, z < 306936 → (fun w => (pathR fi24_checks).ev cs w)^[e] z =
      app ((pathR fi24_checks).perm cs ^ e) z := fun e z hz =>
    iter_ev (D := pathR fi24_checks) (cg2 := cs) ⟨hv, rfl⟩ e z hz
  have S := setupH ord FXs FX frc hv m F (by rw [← hit m 0 (by norm_num)]; exact h0m)
    (fun y hy h => hF y hy (by rw [hit m y hy]; exact h))
    (fwd_frc fi24_checks g hv frc hbase hfrc) hFX
  have hb := cent_card_le hτG S A hA
  refine le_trans ?_ hb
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

/-- `hA` when every level is checked by `okForced` -/
theorem hA_all (c : Cfg 306936 6 (List PA)) (A : ℕ → List ℕ)
    (h0 : okForced c (A 0) 0 (c.Ts 0 c.E.idC) = true)
    (h1 : okForced c (A 1) 1 (c.Ts 1 c.E.idC) = true) (h2 : okForced c (A 2) 2 (c.Ts 2 c.E.idC) = true)
    (h3 : okForced c (A 3) 3 (c.Ts 3 c.E.idC) = true) (h4 : okForced c (A 4) 4 (c.Ts 4 c.E.idC) = true)
    (h5 : okForced c (A 5) 5 (c.Ts 5 c.E.idC) = true) :
    ∀ i < 6, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨
      c.sub (6 - 1 - i) (i + 1) t = 0 := by
  intro i hi t ht
  interval_cases i
  · exact okT_spec (okForced_spec h0 t ht)
  · exact okT_spec (okForced_spec h1 t ht)
  · exact okT_spec (okForced_spec h2 t ht)
  · exact okT_spec (okForced_spec h3 t ht)
  · exact okT_spec (okForced_spec h4 t ht)
  · exact okT_spec (okForced_spec h5 t ht)

/-- a list is checked slice by slice -/
theorem all_of_slices {α : Type} (P : α → Bool) : ∀ (q L : ℕ) (ts : List α), ts.length ≤ q * L →
    (∀ j < q, ((ts.drop (j * L)).take L).all P = true) → ts.all P = true := by
  intro q
  induction q with
  | zero =>
    intro L ts hl _
    have : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | succ q ih =>
    intro L ts hl h
    have h0 := h 0 (by omega)
    simp only [Nat.zero_mul, List.drop_zero] at h0
    have h1 : (ts.drop L).all P = true := by
      refine ih L (ts.drop L) ?_ ?_
      · rw [List.length_drop]; rw [Nat.succ_mul] at hl; omega
      · intro j hj
        have := h (j + 1) (by omega)
        rwa [Nat.succ_mul, Nat.add_comm (j * L) L, ← List.drop_drop] at this
    have e := List.take_append_drop L ts
    rw [← e, List.all_append]
    simp [h0, h1]

end CFSG.LeanEval.Ore.Fi24S
