module

public import LeanEval.Ore.Lie.ExcSmall.LeviDefs
public import LeanEval.Ore.Lie.ExcSmall.LeviTransport
public import LeanEval.Ore.Lie.ExcSmall.LeviTri
public import CFSG.LieType.Steinberg.Classical.SpecialLinearSteinberg
public import CFSG.LieType.Chevalley.RootCharacterConjugation
public import CFSG.LieType.Chevalley.LangRootRankOne
public import CFSG.RankThree.PartOne.KE.SLnFamily
public import CFSG.LinearAlgebra.LinearGroups.Generation
public import CFSG.ClassicalInvolution.ModelFacts.PairFrameExcLevi

/-!
# Generic `SL_{m+1}(K) → ModGL τ K` for a type-A path of simple roots (SPEC, sorried pieces)

`node : Fin m → Fin τ.rank` lists a path of simple roots (consecutive Cartan entries `-1`, others
`0`).  `pathRoot node i k` is the root `α_i + … + α_{k-1}` (`i < k`) or its negative (`i > k`).

Goal: a hom `π : SL_{m+1}(K) →* ModGL τ K` with `π (transvection i k c) = pinnedX (pathRoot i k)
(ε i k * c)`, `ε = ±1`, from the Steinberg presentation (`stHom_bijective`, `m ≥ 2`).  Then the
cover lemmas let `levi_transport` give `levi_unip_factor` for the path component.

Pieces (each independent):
* `pathRoot_isRoot`            — pure root-system.
* `path_hom`                   — now `path_hom_ct` (LeviCT5.lean).
* `path_hom_mem_levi`          — range lies in `parabolicLevi` (uses SL_n = closure of transvections).
* `roots_supported_path`       — roots supported on the path are exactly `pathRoot i k`.
* `path_cover_lower/upper`     — `negLeviUnipotent`/`parabolicLeviUnipotent` ⊆ π(unitriangular).

* `path_torus`                 — diagonal conjugation realised by `rootDiagUnit`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley Matrix
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley CFSG.LocalAnalysis.ComponentInitial

variable {τ : Tag} {K : Type} [Field K] {m : ℕ}

/-- `node` is an (embedded) path of type `A_m` in the Dynkin diagram of `τ`. -/
structure IsPath (τ : Tag) (m : ℕ) (node : Fin m → Fin τ.rank) : Prop where
  inj : Function.Injective node
  adj : ∀ a b : Fin m, a.val + 1 = b.val →
    τ.cartan (node a) (node b) = -1 ∧ τ.cartan (node b) (node a) = -1
  nonadj : ∀ a b : Fin m, a.val + 1 < b.val →
    τ.cartan (node a) (node b) = 0 ∧ τ.cartan (node b) (node a) = 0

open Classical in
/-- `α_i + … + α_{k-1}` for `i < k`, its negative for `i > k`, `0` for `i = k`; indices in `Fin (m+1)`. -/
@[expose] def pathRoot (node : Fin m → Fin τ.rank) (i k : Fin (m + 1)) : Fin τ.rank → ℤ :=
  if i < k then ∑ l : Fin m, if i.val ≤ l.val ∧ l.val < k.val then Pi.single (node l) 1 else 0
  else -∑ l : Fin m, if k.val ≤ l.val ∧ l.val < i.val then Pi.single (node l) 1 else 0

open Classical in
/-- `α_a + … + α_{b-1}` as a function on naturals. -/
@[expose] def Spath (node : Fin m → Fin τ.rank) (a b : ℕ) : Fin τ.rank → ℤ :=
  ∑ l : Fin m, if a ≤ l.val ∧ l.val < b then Pi.single (node l) 1 else 0

theorem Spath_succ (node : Fin m → Fin τ.rank) {a b : ℕ} (hab : a ≤ b) (hb : b < m) :
    Spath node a (b + 1) = Spath node a b + Pi.single (node ⟨b, hb⟩) 1 := by
  classical
  unfold Spath
  have : Pi.single (node ⟨b, hb⟩) (1 : ℤ) = ∑ l : Fin m, if l.val = b then
      (Pi.single (node l) (1 : ℤ) : Fin τ.rank → ℤ) else 0 := by
    rw [Finset.sum_eq_single ⟨b, hb⟩]
    · simp
    · intro l _ hl
      have : l.val ≠ b := fun h => hl (Fin.ext h)
      simp [this]
    · simp
  rw [this, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h1 : l.val = b
  · have h2 : a ≤ l.val ∧ l.val < b + 1 := ⟨by omega, by omega⟩
    have h3 : ¬ (a ≤ l.val ∧ l.val < b) := by omega
    rw [if_pos h2, if_neg h3, if_pos h1, zero_add]
  · by_cases h2 : a ≤ l.val ∧ l.val < b
    · have h3 : a ≤ l.val ∧ l.val < b + 1 := ⟨h2.1, by omega⟩
      rw [if_pos h3, if_pos h2, if_neg h1, add_zero]
    · have h3 : ¬ (a ≤ l.val ∧ l.val < b + 1) := by omega
      rw [if_neg h3, if_neg h2, if_neg h1, add_zero]

theorem Spath_single (node : Fin m → Fin τ.rank) {a : ℕ} (ha : a < m) :
    Spath node a (a + 1) = Pi.single (node ⟨a, ha⟩) 1 := by
  classical
  unfold Spath
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro l _ hl
    have : l.val ≠ a := fun h => hl (Fin.ext h)
    have : ¬ (a ≤ l.val ∧ l.val < a + 1) := by omega
    rw [if_neg this]
  · simp

theorem Spath_isRoot {node : Fin m → Fin τ.rank} (hp : IsPath τ m node) (a : ℕ) :
    ∀ d : ℕ, a + d < m → IsRoot τ (Spath node a (a + d + 1)) := by
  classical
  intro d
  induction d with
  | zero =>
    intro h
    rw [Spath_single node (by omega)]
    exact IsRoot.basis _
  | succ d ih =>
    intro h
    have hr := ih (by omega)
    have hb : a + d + 1 < m := by omega
    have key : reflect τ (node ⟨a + d + 1, hb⟩) (Spath node a (a + d + 1)) =
        Spath node a (a + d + 1 + 1) := by
      rw [Spath_succ node (by omega) hb]
      unfold reflect
      have hpair : ∑ j, τ.cartan (node ⟨a + d + 1, hb⟩) j * Spath node a (a + d + 1) j = -1 := by
        unfold Spath
        simp only [Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        have : ∀ l : Fin m, ∑ j, τ.cartan (node ⟨a + d + 1, hb⟩) j *
            (if a ≤ l.val ∧ l.val < a + d + 1 then (Pi.single (node l) (1 : ℤ) : Fin τ.rank → ℤ) else 0) j =
            if a ≤ l.val ∧ l.val < a + d + 1 then τ.cartan (node ⟨a + d + 1, hb⟩) (node l) else 0 := by
          intro l
          split_ifs
          · simp [Pi.single_apply]
          · simp
        simp only [this]
        rw [Finset.sum_eq_single ⟨a + d, by omega⟩]
        · have h1 := (hp.adj ⟨a + d, by omega⟩ ⟨a + d + 1, hb⟩ rfl).2
          simp [h1]
        · intro l _ hl
          by_cases hc : a ≤ l.val ∧ l.val < a + d + 1
          · have hlt : l.val + 1 < a + d + 1 := by
              have : l.val ≠ a + d := fun e => hl (Fin.ext e)
              omega
            have := (hp.nonadj l ⟨a + d + 1, hb⟩ hlt).2
            simp [hc, this]
          · rw [if_neg hc]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      rw [hpair]
      simp
    rw [show a + (d + 1) + 1 = a + d + 1 + 1 by omega, ← key]
    exact IsRoot.reflect _ hr

theorem pathRoot_isRoot {node : Fin m → Fin τ.rank} (hp : IsPath τ m node) {i k : Fin (m + 1)}
    (hik : i ≠ k) : IsRoot τ (pathRoot node i k) := by
  classical
  have hS : ∀ a b : Fin (m + 1), a < b → IsRoot τ (Spath node a.val b.val) := by
    intro a b hab
    obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d + 1 := ⟨b.val - a.val - 1, by have := Fin.lt_def.1 hab; omega⟩
    rw [hd]
    exact Spath_isRoot hp a.val d (by have := b.2; omega)
  rcases lt_or_gt_of_ne hik with h | h
  · simp only [pathRoot, h, if_true]
    exact hS i k h
  · have h' : ¬ i < k := not_lt.2 h.le
    simp only [pathRoot, h', if_false]
    exact IsRoot.neg (hS k i h)

-- `path_hom` (the SL_n → ModGL hom along a path) is `path_hom_ct` in `LeviCT5.lean`.

/-- Parabolic data of the path: `J = range node`. -/
@[expose] def pathSet (node : Fin m → Fin τ.rank) : Set (Fin τ.rank) := Set.range node

section WithHom

variable {ε : Fin (m + 1) → Fin (m + 1) → ℤ}
  {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K} {node : Fin m → Fin τ.rank}

/-- hypothesis packaging for the statements below -/
@[expose] def PathHomSpec (node : Fin m → Fin τ.rank) (ε : Fin (m + 1) → Fin (m + 1) → ℤ)
    (π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K) : Prop :=
  (∀ i k, ε i k = 1 ∨ ε i k = -1) ∧
    ∀ (i k : Fin (m + 1)) (hik : i ≠ k) (c : K),
      π (Matrix.SpecialLinearGroup.transvection hik c) =
        pinnedX τ K (pathRoot node i k) ((ε i k : K) * c)

/-- roots supported on the path are exactly the `pathRoot`s (to be checked by `decide` on
`rootFinset τ` in the concrete cases, or proved generically). -/
@[expose] def PathRootsOK (τ : Tag) (node : Fin m → Fin τ.rank) : Prop :=
  ∀ α : Fin τ.rank → ℤ, IsRoot τ α → (∀ j, j ∉ pathSet node → α j = 0) →
    ∃ i k : Fin (m + 1), i ≠ k ∧ α = pathRoot node i k

theorem pathRoot_neg (node : Fin m → Fin τ.rank) {i k : Fin (m + 1)} (hik : i ≠ k) :
    pathRoot node k i = -pathRoot node i k := by
  classical
  rcases lt_or_gt_of_ne hik with h | h
  · have h' : ¬ k < i := not_lt.2 h.le
    simp [pathRoot, h, h']
  · have h' : ¬ i < k := not_lt.2 h.le
    simp [pathRoot, h, h']

theorem height_ite_sum (node : Fin m → Fin τ.rank) (P : Fin m → Prop) [DecidablePred P] :
    height (∑ l : Fin m, if P l then (Pi.single (node l) (1 : ℤ) : Fin τ.rank → ℤ) else 0) =
      ((Finset.univ.filter P).card : ℤ) := by
  unfold height
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  have : ∀ l : Fin m, (∑ j, (if P l then (Pi.single (node l) (1 : ℤ) : Fin τ.rank → ℤ) else 0) j) =
      if P l then 1 else 0 := by
    intro l
    split_ifs
    · simp
    · simp
  simp only [this]
  rw [Finset.sum_boole]

theorem height_pathRoot_pos (node : Fin m → Fin τ.rank) {i k : Fin (m + 1)} :
    0 < height (pathRoot node i k) ↔ i < k := by
  classical
  unfold pathRoot
  by_cases h : i < k
  · simp only [h, if_true, iff_true]
    rw [height_ite_sum]
    have hi : i.val < m := by have := k.2; have := Fin.lt_def.1 h; omega
    have : (⟨i.val, hi⟩ : Fin m) ∈ Finset.univ.filter
        (fun l : Fin m => i.val ≤ l.val ∧ l.val < k.val) := by
      simp [Fin.lt_def.1 h]
    exact_mod_cast Finset.card_pos.2 ⟨_, this⟩
  · simp only [h, if_false, iff_false, not_lt]
    have hh : height (-∑ l : Fin m, if k.val ≤ l.val ∧ l.val < i.val then
        (Pi.single (node l) (1 : ℤ) : Fin τ.rank → ℤ) else 0) =
        -((Finset.univ.filter (fun l : Fin m => k.val ≤ l.val ∧ l.val < i.val)).card : ℤ) := by
      rw [← height_ite_sum node (fun l => k.val ≤ l.val ∧ l.val < i.val)]
      unfold height; simp
    rw [hh]; simp

/-- lower Levi unipotent group is the image of lower unitriangular matrices -/
theorem path_cover_lower (hR : PathRootsOK τ node) (h : PathHomSpec node ε π)
    {v : ModGL τ K} (hv : v ∈ negLeviUnipotent τ K (pathSet node)) :
    ∃ L : Matrix.SpecialLinearGroup (Fin (m + 1)) K,
      LowerUni (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) ∧ π L = v := by
  have hle : negLeviUnipotent τ K (pathSet node) ≤ (LoSub (m + 1) K).map π := by
    unfold negLeviUnipotent rootSpan
    refine iSup₂_le fun α hα => ?_
    obtain ⟨hr, hpos⟩ := hα
    obtain ⟨⟨hr', hsupp⟩, -, hh⟩ := hpos
    obtain ⟨i, k, hik, hik'⟩ := hR (-α) hr' (fun j hj => hsupp j hj)
    have hlt : i < k := (height_pathRoot_pos node).1 (hik' ▸ hh)
    have hα : α = pathRoot node k i := by
      rw [pathRoot_neg node hik, ← hik']; simp
    unfold rootSubgroup
    rw [Subgroup.closure_le]
    rintro _ ⟨c, rfl⟩
    rw [hα]
    have hε := h.1 k i
    refine ⟨Matrix.SpecialLinearGroup.transvection (ne_of_gt hlt) ((ε k i : K) * c),
      transvection_mem_LoSub hlt _, ?_⟩
    rw [h.2 k i (ne_of_gt hlt)]
    congr 1
    rcases hε with e | e <;> simp [e]
  obtain ⟨L, hL, hLv⟩ := hle hv
  exact ⟨L, hL.1, hLv⟩

theorem path_cover_upper (hR : PathRootsOK τ node) (h : PathHomSpec node ε π)
    {u : ModGL τ K} (hu : u ∈ parabolicLeviUnipotent τ K (pathSet node)) :
    ∃ U : Matrix.SpecialLinearGroup (Fin (m + 1)) K,
      UpperUni (U : Matrix (Fin (m + 1)) (Fin (m + 1)) K) ∧ π U = u := by
  have hle : parabolicLeviUnipotent τ K (pathSet node) ≤ (UpSub (m + 1) K).map π := by
    unfold parabolicLeviUnipotent rootSpan
    refine iSup₂_le fun α hα => ?_
    obtain ⟨⟨hr', hsupp⟩, -, hh⟩ := hα
    obtain ⟨i, k, hik, hik'⟩ := hR α hr' (fun j hj => hsupp j hj)
    have hlt : i < k := (height_pathRoot_pos node).1 (hik' ▸ hh)
    unfold rootSubgroup
    rw [Subgroup.closure_le]
    rintro _ ⟨c, rfl⟩
    rw [hik']
    have hε := h.1 i k
    refine ⟨Matrix.SpecialLinearGroup.transvection (ne_of_lt hlt) ((ε i k : K) * c),
      transvection_mem_UpSub hlt _, ?_⟩
    rw [h.2 i k (ne_of_lt hlt)]
    congr 1
    rcases hε with e | e <;> simp [e]
  obtain ⟨L, hL, hLv⟩ := hle hu
  exact ⟨L, hL.1, hLv⟩

open Classical in
/-- `α_0 + … + α_{x-1}` -/
@[expose] def Ppath (node : Fin m → Fin τ.rank) (x : ℕ) : Fin τ.rank → ℤ :=
  ∑ l : Fin m, if l.val < x then Pi.single (node l) 1 else 0

theorem pathRoot_eq_sub (node : Fin m → Fin τ.rank) (i k : Fin (m + 1)) :
    pathRoot node i k = Ppath node k.val - Ppath node i.val := by
  classical
  unfold pathRoot Ppath
  by_cases h : i < k
  · rw [if_pos h, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := Fin.lt_def.1 h
    by_cases h1 : l.val < i.val
    · have h2 : l.val < k.val := by omega
      have h3 : ¬ (i.val ≤ l.val ∧ l.val < k.val) := by omega
      rw [if_neg h3, if_pos h1, if_pos h2]; simp
    · by_cases h2 : l.val < k.val
      · have h3 : i.val ≤ l.val ∧ l.val < k.val := ⟨by omega, h2⟩
        rw [if_pos h3, if_neg h1, if_pos h2]; simp
      · have h3 : ¬ (i.val ≤ l.val ∧ l.val < k.val) := by omega
        rw [if_neg h3, if_neg h1, if_neg h2]; simp
  · rw [if_neg h, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    have := not_lt.1 h
    have := Fin.le_def.1 this
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h1 : l.val < k.val
    · have h2 : l.val < i.val := by omega
      have h3 : ¬ (k.val ≤ l.val ∧ l.val < i.val) := by omega
      rw [if_neg h3, if_pos h1, if_pos h2]; simp
    · by_cases h2 : l.val < i.val
      · have h3 : k.val ≤ l.val ∧ l.val < i.val := ⟨by omega, h2⟩
        rw [if_pos h3, if_neg h1, if_pos h2]; simp
      · have h3 : ¬ (k.val ≤ l.val ∧ l.val < i.val) := by omega
        rw [if_neg h3, if_neg h1, if_neg h2]; simp

theorem rootChar_single_one (b : Fin τ.rank → Kˣ) (j : Fin τ.rank) :
    rootChar b (Pi.single j 1) = b j := by
  rw [rootChar, Finset.prod_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zpow_zero])
    (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, zpow_one]

theorem rootChar_Ppath (hp : IsPath τ m node) (hm : 0 < m) (d : Kˣ) (b : Fin τ.rank → Kˣ)
    (hb0 : b (node ⟨0, hm⟩) = d) (hb1 : ∀ a : Fin m, a ≠ ⟨0, hm⟩ → b (node a) = 1) (x : ℕ) :
    rootChar b (Ppath node x) = if 0 < x then d else 1 := by
  classical
  unfold Ppath
  rw [rootChar_sum]
  rw [Finset.prod_eq_single ⟨0, hm⟩]
  · by_cases hx : 0 < x
    · simp [hx, rootChar_single_one, hb0]
    · simp [hx, rootChar_zero]
  · intro l _ hl
    by_cases hlx : l.val < x
    · rw [if_pos hlx, rootChar_single_one, hb1 l hl]
    · rw [if_neg hlx, rootChar_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
theorem Ppath_apply_off (node : Fin m → Fin τ.rank) (x : ℕ) {j : Fin τ.rank}
    (hj : j ∉ pathSet node) : Ppath node x j = 0 := by
  unfold Ppath
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hne : node l ≠ j := fun e => hj ⟨l, e⟩
  by_cases hl : l.val < x
  · rw [if_pos hl, Pi.single_eq_of_ne' hne]
  · rw [if_neg hl]; rfl

theorem pathRoot_mem_parabolicRoots (hp : IsPath τ m node) {i k : Fin (m + 1)} (hik : i ≠ k) :
    pathRoot node i k ∈ parabolicRoots τ (pathSet node) := by
  refine ⟨pathRoot_isRoot hp hik, fun j hj => ?_⟩
  rw [pathRoot_eq_sub, Pi.sub_apply, Ppath_apply_off node _ hj, Ppath_apply_off node _ hj, sub_zero]

theorem path_hom_mem_levi (hp : IsPath τ m node) (h : PathHomSpec node ε π)
    (A : Matrix.SpecialLinearGroup (Fin (m + 1)) K) : π A ∈ parabolicLevi τ K (pathSet node) := by
  have hle : Subgroup.closure (CFSG.LinearGroups.elementarySet (m + 1) K)
      ≤ (parabolicLevi τ K (pathSet node)).comap π := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, j, hij, t, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, h.2 i j hij]
    exact CFSG.ClassicalInvolution.ModelFacts.Levi.rootSubgroup_le_parabolicLevi'
      (pathRoot_mem_parabolicRoots hp hij) (Subgroup.subset_closure ⟨_, rfl⟩)
  have hgen := CFSG.LinearGroups.special_linear_elementary_generation (n := m + 1) (K := K)
  rw [hgen] at hle
  exact hle (Subgroup.mem_top A)

/-- Conjugation by `diag(d,1,…,1)` (with `d` at index `0`) is realised by every `rootDiagUnit b` with
`b (node 0) = d` and `b j = 1` for the other path nodes `j` (values off the path are irrelevant). -/
theorem path_torus (hp : IsPath τ m node) (h : PathHomSpec node ε π) (hm : 0 < m)
    (hm2 : 2 ≤ m + 1) (d : Kˣ) (b : Fin τ.rank → Kˣ) (hb0 : b (node ⟨0, hm⟩) = d)
    (hb1 : ∀ a : Fin m, a ≠ ⟨0, hm⟩ → b (node a) = 1)
    (A S : Matrix.SpecialLinearGroup (Fin (m + 1)) K)
    (hAS : (S : Matrix (Fin (m + 1)) (Fin (m + 1)) K) * dg hm2 (d : K) = dg hm2 (d : K) * A) :
    π S = rootDiagUnit τ b * π A * (rootDiagUnit τ b)⁻¹ := by
  classical
  set dvec : Fin (m + 1) → Kˣ := fun i => if i.val = 0 then d else 1 with hdvec
  have hS : S = CFSG.RankThree.PartOne.KE.conjDiagn dvec A := by
    apply Subtype.ext
    rw [CFSG.RankThree.PartOne.KE.coe_conjDiagn]
    have hD : (CFSG.RankThree.PartOne.KE.diagGLn dvec : Matrix (Fin (m + 1)) (Fin (m + 1)) K) =
        dg hm2 (d : K) := by
      unfold CFSG.RankThree.PartOne.KE.diagGLn dg
      show Matrix.diagonal (fun i => (dvec i : K)) = _
      congr 1
      funext i
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi; simp [hdvec]
      · have : i.val ≠ 0 := fun e => hi (Fin.ext e)
        have h1 : (dvec i) = 1 := by simp only [hdvec]; exact if_neg this
        rw [Function.update_of_ne hi, h1]; rfl
    have hinv : ((CFSG.RankThree.PartOne.KE.diagGLn dvec)⁻¹ : GL (Fin (m + 1)) K) *
        (CFSG.RankThree.PartOne.KE.diagGLn dvec : Matrix (Fin (m + 1)) (Fin (m + 1)) K) = 1 := by
      have := congrArg Units.val (inv_mul_cancel (CFSG.RankThree.PartOne.KE.diagGLn dvec))
      simpa using this
    rw [← hD] at hAS
    calc (S : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
        = S * (CFSG.RankThree.PartOne.KE.diagGLn dvec : Matrix (Fin (m + 1)) (Fin (m + 1)) K) *
          ((CFSG.RankThree.PartOne.KE.diagGLn dvec)⁻¹ : GL (Fin (m + 1)) K) := by
          rw [mul_assoc]
          have := congrArg Units.val (mul_inv_cancel (CFSG.RankThree.PartOne.KE.diagGLn dvec))
          rw [Units.val_mul, Units.val_one] at this
          rw [this, mul_one]
      _ = _ := by rw [hAS]
  rw [hS]
  have hh : (MulAut.conj (rootDiagUnit τ b)).toMonoidHom.comp π =
      π.comp (CFSG.RankThree.PartOne.KE.conjDiagnHom dvec) := by
    refine MonoidHom.eq_of_eqOn_dense
      (CFSG.LinearGroups.special_linear_elementary_generation (n := m + 1) (K := K)) ?_
    rintro _ ⟨i, j, hij, t, rfl⟩
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      CFSG.RankThree.PartOne.KE.conjDiagnHom_apply]
    rw [h.2 i j hij, CFSG.RankThree.PartOne.KE.conjDiagn_transvection, h.2 i j hij,
      rootDiagUnit_conj_pinnedX b (pathRoot_isRoot hp hij)]
    congr 1
    rw [pathRoot_eq_sub, rootChar_sub, rootChar_Ppath hp hm d b hb0 hb1,
      rootChar_Ppath hp hm d b hb0 hb1]
    have hv0 : ∀ x : Fin (m + 1), x.val = 0 → dvec x = d := fun x hx => by
      simp only [hdvec]; exact if_pos hx
    have hv1 : ∀ x : Fin (m + 1), x.val ≠ 0 → dvec x = 1 := fun x hx => by
      simp only [hdvec]; exact if_neg hx
    by_cases hi : i.val = 0
    · have hj : 0 < j.val := by
        have : i ≠ j := hij
        have : j.val ≠ 0 := fun e => this (Fin.ext (hi.trans e.symm))
        omega
      rw [hv0 i hi, hv1 j hj.ne', if_pos hj, if_neg (by omega)]
      simp only [Units.val_one, inv_one, Units.val_div_eq_div_val, div_one, one_div, mul_one]
      ring
    · by_cases hj : j.val = 0
      · rw [hv1 i hi, hv0 j hj, if_neg (by omega), if_pos (Nat.pos_of_ne_zero hi)]
        simp only [Units.val_one, inv_one, Units.val_div_eq_div_val, div_one, one_div, one_mul]
        ring
      · rw [hv1 i hi, hv1 j hj, if_pos (Nat.pos_of_ne_zero hj), if_pos (Nat.pos_of_ne_zero hi)]
        simp
  exact (DFunLike.congr_fun hh A).symm

/-- `levi_unip_factor` for one type-A path component, from the pieces above.  The adjoint torus
hypothesis `hT` holds for G2, F4, E8. -/
theorem levi_unip_factor_path [Finite K] (hK : 4 ≤ Nat.card K) (hm : 0 < m)
    (hR : PathRootsOK τ node) (hp : IsPath τ m node) (h : PathHomSpec node ε π)
    (hT : ∀ d : Kˣ, ∃ b : Fin τ.rank → Kˣ, rootDiagUnit τ b ∈ torusGroup τ K ∧
      b (node ⟨0, by omega⟩) = d ∧ ∀ a : Fin m, a ≠ ⟨0, by omega⟩ → b (node a) = 1)
    {v u : ModGL τ K} (hv : v ∈ negLeviUnipotent τ K (pathSet node))
    (hu : u ∈ parabolicLeviUnipotent τ K (pathSet node)) :
    ∃ b₁ n : ModGL τ K, b₁ ∈ parabolicLevi τ K (pathSet node) ∧
      n ∈ parabolicLevi τ K (pathSet node) ∧
      (∃ N : ℕ, ((b₁ : Module.End K (RootModule τ K)) - 1) ^ N = 0) ∧
      v * u = b₁ * (n * b₁⁻¹ * n⁻¹) := by
  refine levi_transport (parabolicLevi τ K (pathSet node))
    (fun b => ∃ N : ℕ, ((b : Module.End K (RootModule τ K)) - 1) ^ N = 0) (by omega) hK π
    (path_hom_mem_levi hp h) ⟨1, by simp⟩ ?_ ?_
    (V := {v | v ∈ negLeviUnipotent τ K (pathSet node)})
    (W := {u | u ∈ parabolicLeviUnipotent τ K (pathSet node)})
    (fun v hv => path_cover_lower hR h hv) (fun u hu => path_cover_upper hR h hu) hv hu
  · intro B hB
    exact unip_image (by omega) π B hB
  · intro d
    obtain ⟨b, hbT, hb0, hb1⟩ := hT d
    exact ⟨rootDiagUnit τ b, le_sup_left (b := Subgroup.closure _) hbT, fun A S hAS =>
      path_torus hp h (by omega) (by omega) d b hb0 hb1 A S hAS⟩

end WithHom

end CFSG.LeanEval.Ore.ExcSmall
