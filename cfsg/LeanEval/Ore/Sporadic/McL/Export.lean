module

public import LeanEval.Ore.Sporadic.McL.Main
public import LeanEval.Ore.Sporadic.CertKit.Export

/-!
# McL: exported class data

For the 23 non-identity classes of McL (CertKit class order, see `mclOrd`/`mclCent`): representatives
`rep k` of order `mclOrd k` with `|C(rep k)| = mclCent k`, pairwise non-conjugate, covering every
element, each a commutator.  Classes 3,4 = 11A/B (`|C| = 11`), 15,16 = 7A/B (`|C| = 14`).
-/

public section

namespace CFSG.LeanEval.Ore.McLS

open CFSG.LeanEval.Ore.CertKit CFSG.LeanEval.Ore.CertKit.McL CFSG.LeanEval.Ore.Sporadic Equiv

/-- Orders of the 23 class representatives. -/
@[expose] def mclOrd : Fin 23 → ℕ := fun k =>
  ([2, 4, 8, 11, 11, 3, 5, 6, 10, 15, 15, 30, 30, 3, 6, 7, 7, 12, 14, 14, 5, 9, 9] : List ℕ).getD k 0

/-- Centraliser orders of the 23 class representatives. -/
@[expose] def mclCent : Fin 23 → ℕ := fun k =>
  ([40320, 96, 8, 11, 11, 29160, 750, 360, 30, 30, 30, 30, 30, 972, 36, 14, 14, 12, 14, 14, 25,
    27, 27] : List ℕ).getD k 0

/-- `G` has 23 class representatives with the exported data. -/
@[expose] def ClassExport (G : Type*) [Group G] : Prop :=
  ∃ rep : Fin 23 → G, (∀ k, rep k ≠ 1) ∧ (∀ k, orderOf (rep k) = mclOrd k) ∧
    (∀ k, Nat.card (Subgroup.centralizer ({rep k} : Set G)) = mclCent k) ∧
    (∀ j k, j ≠ k → ¬ IsConj (rep j) (rep k)) ∧
    (∀ x : G, x = 1 ∨ ∃ k, IsConj (rep k) x) ∧
    (∀ k, ∃ x y : G, x * y * x⁻¹ * y⁻¹ = rep k)

theorem card_centralizer_equiv' {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) (x : X) :
    Nat.card ↥(Subgroup.centralizer ({x} : Set X)) =
      Nat.card ↥(Subgroup.centralizer ({e x} : Set Y)) := by
  have h : (Subgroup.centralizer ({x} : Set X)).map e.toMonoidHom =
      Subgroup.centralizer ({e x} : Set Y) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z * x = x * z := Subgroup.mem_centralizer_singleton_iff.1 hz
      rw [Subgroup.mem_centralizer_singleton_iff]
      simpa using congrArg e hz'
    · intro hy
      have hy' : y * e x = e x * y := Subgroup.mem_centralizer_singleton_iff.1 hy
      refine ⟨e.symm y, ?_, by simp⟩
      show e.symm y ∈ Subgroup.centralizer ({x} : Set X)
      rw [Subgroup.mem_centralizer_singleton_iff]
      apply e.injective
      simpa using hy'
  rw [← h, Subgroup.card_map_of_injective e.injective]

theorem ClassExport.of_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (h : ClassExport G) :
    ClassExport H := by
  obtain ⟨rep, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun k => e (rep k), fun k => ?_, fun k => ?_, fun k => ?_, fun j k hjk => ?_,
    fun x => ?_, fun k => ?_⟩
  · simpa using h1 k
  · rw [MulEquiv.orderOf_eq]; exact h2 k
  · rw [← card_centralizer_equiv' e]; exact h3 k
  · intro hc
    exact h4 j k hjk (by
      obtain ⟨c, hc⟩ := isConj_iff.1 hc
      exact isConj_iff.2 ⟨e.symm c, e.injective (by simpa using hc)⟩)
  · rcases h5 (e.symm x) with h | ⟨k, hk⟩
    · left; simpa using congrArg e h
    · right; refine ⟨k, ?_⟩
      obtain ⟨c, hc⟩ := isConj_iff.1 hk
      exact isConj_iff.2 ⟨e c, by simpa using congrArg e hc⟩
  · obtain ⟨x, y, hxy⟩ := h6 k
    exact ⟨e x, e y, by simpa using congrArg e hxy⟩

/-- Boolean order check on the stored power tables (exact orders, including `o = pw` via a
doubling). -/
@[expose] noncomputable def ordOK (k : ℕ) : Bool :=
  let o := data.ordL.getD k 1
  let T := data.PWlit.getD k []
  if o < data.pw then
    (T.getD o 0 == data.E.idC) &&
      (List.range o).all fun j => j == 0 || T.getD j 0 != data.E.idC
  else
    (o % 2 == 0) && (data.E.mc (T.getD (o / 2) 0) (T.getD (o / 2) 0) == data.E.idC) &&
      decide (o / 2 < data.pw) && decide (o ≤ data.pw) &&
      (List.range o).all fun j => j == 0 || T.getD j 0 != data.E.idC

theorem ordOK_all : (List.range 23).all ordOK = true := by decide +kernel

theorem dvd_all : ∀ k < data.K, data.Nk k ∣ data.order := by decide +kernel

theorem mclOrd_eq (k : Fin 23) : mclOrd k = data.ordL.getD k 1 := by
  fin_cases k <;> decide +kernel

theorem mclCent_eq (k : Fin 23) : mclCent k = data.Nk k := by
  fin_cases k <;> decide +kernel

theorem Gp_classExport : ClassExport Gp := by
  obtain ⟨τ0, h1, h2, h3, h4, h5, h6⟩ := export_of_certs mclFacts labInvOK_true coverOK_true
    TsOK_true fxOK_true repOK_all sumOK_true classOK_all pairOK_all dvd_all
  let τ : Fin 23 → Gp := τ0
  have g1 : ∀ k : Fin 23, τ k ≠ 1 := h1
  have g2 : ∀ k : Fin 23, Nat.card (Subgroup.centralizer ({τ k} : Set Gp)) = data.Nk k := h2
  have g3 : ∀ j k : Fin 23, j ≠ k → ¬ IsConj (τ j) (τ k) := h3
  have g4 : ∀ x : Gp, x = 1 ∨ ∃ k : Fin 23, IsConj (τ k) x := h4
  have g5 : ∀ k : Fin 23, ∃ x y : Gp, x * y * x⁻¹ * y⁻¹ = τ k := h5
  have g6 : ∀ k : Fin 23, ∀ e < data.pw,
      data.E.PR ((data.PWlit.getD k []).getD e 0) ((τ k).1 ^ e) := h6
  have hinj : ∀ {x y : ℕ} {σ : Equiv.Perm (Fin data.n)},
      data.E.PR x σ → data.E.PR y σ → x = y := by
    intro x y σ hx hy
    have hx' : x = cd σ := hx
    have hy' : y = cd σ := hy
    exact hx'.trans hy'.symm
  refine ⟨τ, g1, fun k => ?_, fun k => ?_, g3, g4, g5⟩
  · have hk : k.val < 23 := k.2
    have h := List.all_eq_true.1 ordOK_all k.val (List.mem_range.2 hk)
    rw [mclOrd_eq]
    unfold ordOK at h
    by_cases hp : data.ordL.getD k 1 < data.pw
    · simp only [hp, if_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      rw [← Subgroup.orderOf_coe]
      refine orderOf_of_table hinj (τ k).1 k _ (g6 k) hp h.1 ?_ ?_
      · intro j hj0 hj
        rcases h.2 j hj with h' | h'
        · exact absurd h' (by omega)
        · exact h'
      · have : 0 < data.ordL.getD k 1 := by
          have := mclOrd_eq k
          fin_cases k <;> decide +kernel
        exact this
    · simp only [hp, if_false, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hmod, hmc⟩, hh⟩, hle⟩, hne⟩ := h
      have e2 : data.ordL.getD k 1 = 2 * (data.ordL.getD k 1 / 2) := by omega
      rw [e2, ← Subgroup.orderOf_coe]
      refine orderOf_of_table_double hinj (τ k).1 k _ (g6 k) hh hmc ?_ ?_ ?_
      · intro j hj0 hj _
        rcases hne j (by omega) with h' | h'
        · exact absurd h' (by omega)
        · exact h'
      · omega
      · have : 0 < data.ordL.getD k 1 / 2 := by
          fin_cases k <;> decide +kernel
        exact this
  · rw [g2 k]; exact (mclCent_eq k).symm

open CFSG.Blueprint.NativeSporadic in
/-- The exported class data, for the native McL carrier. -/
theorem McL_classExport : ClassExport (Carrier .McL) :=
  Gp_classExport.of_equiv (CFSG.Sporadic.McL.mclEquivJ.trans JequivGp).symm

end CFSG.LeanEval.Ore.McLS
