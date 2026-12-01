module

public import LeanEval.Ore.Sporadic.MLoc.Cg13.Final
public import LeanEval.Ore.Sporadic.MLoc.Good3A.Cover39
public import LeanEval.Ore.Sporadic.MLoc.CgL3root
public import LeanEval.Ore.Sporadic.MWord.Dih78.Facts
public import LeanEval.Ore.Sporadic.M3B.L3B.FixFree13
public import LeanEval.Ore.Sporadic.M3B.L3B.X9Inst
public import LeanEval.Ore.Sporadic.M3B.MainIn
public import LeanEval.Ore.Sporadic.M3B.Leaf.Hlift
public import LeanEval.Ore.Sporadic.M3B.Leaf.HP13
public import LeanEval.Ore.Sporadic.M3B.Leaf.HHxGe
public import LeanEval.Ore.Sporadic.M3B.Leaf.HRat

/-!
# M-3B leaf `leaf_Cg13Three`

`Cg13Three` (`MLoc/Cg13/Final.lean`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B in
/-- no order-39 element `u` of `C(tGmat)` has a `3B` cube.

Conjugating, `u ^ 13 = tbw` and `tGmat` becomes a `2A` involution `t'` of `H0 = C(tbw)` commuting
with `y = u ^ 3` of order `13`.  The order-13 element `ρ y` of `GL₁₂(𝔽₃)` has no nonzero fixed
vector (`rho_fixfree`), so every matrix commuting with it has fixed space of dimension `≢ 8`
(`mfix_ne_eight_of_comm`, as `13 ∤ 3 ^ 8 - 1`); by `h2B_of`, `t'` would then be `2B`. -/
theorem u39_cube_not_3B :
    ∀ u ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf u = 39 →
      ¬ IsConj tbw (u ^ 13) := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  intro u hu h39 hconj
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have hI : M3B.MainIn M3B.bridge_holds :=
    M3B.mainIn_of M3B.leaf_hlift M3B.leaf_hP13 M3B.leaf_hHx_ge M3B.leaf_hrat
  have hker := hI.hker
  have hker' : ∀ g : M3B.H0, rhoH0 g = 1 → (g : Gmat) ∈ QQ := fun g h =>
    Subgroup.mem_subgroupOf.mp (hker ▸ MonoidHom.mem_ker.mpr h)
  set cc : MulAut Gmat := MulAut.conj c⁻¹ with hcc
  set u' : Gmat := c⁻¹ * u * c with hu'
  set t' : Gmat := c⁻¹ * tGmat * c with ht'
  have hu'e : u' = cc u := by simp [hu', hcc, MulAut.conj_apply]
  have ht'e : t' = cc tGmat := by simp [ht', hcc, MulAut.conj_apply]
  have hu'13 : u' ^ 13 = tbw := by
    rw [hu'e, ← map_pow, ← hc]; simp [hcc, MulAut.conj_apply, mul_assoc]
  have hu'o : orderOf u' = 39 := by
    rw [hu'e, ← h39]; exact orderOf_injective cc.toMonoidHom cc.injective u
  have ht'o : orderOf t' = 2 := by
    have h2 : orderOf tGmat = 2 := orderOf_eq_prime (by rw [pow_two]; exact tGmat_sq) tGmat_ne_one
    rw [ht'e, ← h2]; exact orderOf_injective cc.toMonoidHom cc.injective tGmat
  have hcomm : t' * u' = u' * t' := by
    have := Subgroup.mem_centralizer_iff.mp hu tGmat rfl
    rw [ht', hu']
    calc c⁻¹ * tGmat * c * (c⁻¹ * u * c) = c⁻¹ * (tGmat * u) * c := by group
      _ = c⁻¹ * (u * tGmat) * c := by rw [this]
      _ = _ := by group
  have hu'H : u' ∈ M3B.H0 := by
    rw [← hI.eq, Subgroup.mem_centralizer_iff]
    intro h hh; rw [Set.mem_singleton_iff] at hh; subst hh
    rw [← hu'13]; exact (Commute.self_pow u' 13).eq.symm
  have ht'H : t' ∈ M3B.H0 := by
    rw [← hI.eq, Subgroup.mem_centralizer_iff]
    intro h hh; rw [Set.mem_singleton_iff] at hh; subst hh
    rw [← hu'13]; exact ((Commute.pow_left (show Commute u' t' from hcomm.symm) 13).eq)
  set U : M3B.H0 := ⟨u', hu'H⟩
  set T : M3B.H0 := ⟨t', ht'H⟩
  set Y : M3B.H0 := U ^ 3 with hY
  have hUo : orderOf U = 39 := by rw [← Subgroup.orderOf_coe U]; exact hu'o
  have hTo : orderOf T = 2 := by rw [← Subgroup.orderOf_coe T]; exact ht'o
  have hYo : orderOf Y = 13 := by
    rw [hY, orderOf_pow' _ (by norm_num), hUo]; norm_num
  have hTY : T * Y = Y * T := by
    rw [hY]
    exact ((Commute.pow_right (show Commute T U from Subtype.ext hcomm) 3).eq)
  have hρY : orderOf (rhoH0 Y) = 13 := by
    apply orderOf_eq_prime (hp := ⟨by norm_num⟩)
    · rw [← map_pow, ← hYo, pow_orderOf_eq_one, map_one]
    · intro h1
      have hm : (Y : Gmat) ∈ QQ := hker' Y h1
      have := orderOf_dvd_of_pow_eq_one (QQ_pow3 _ hm)
      rw [Subgroup.orderOf_coe, hYo] at this; omega
  have hne : mfix (rhoH0 T) ≠ 8 :=
    mfix_ne_eight_of_comm _ _ hρY (rho_fixfree _ ⟨Y, rfl⟩ hρY) (by rw [← map_mul, ← map_mul, hTY])
  have hx : IsConj xGmat (T : Gmat) := h2B_of hI T hTo hne
  refine CFSG.Monster.Existence.not_isConj_xGmat_tGmat (hx.trans ?_)
  exact isConj_iff.2 ⟨c⁻¹⁻¹, by
    show c⁻¹⁻¹ * (c⁻¹ * tGmat * c) * c⁻¹⁻¹⁻¹ = tGmat
    group⟩

open CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih78 in
/-- the Dih78 element `g78 ^ 40` has order `39` and centralises `tGmat = g78 ^ 39`. -/
theorem g78_pow40_data :
    g78 ^ 40 ∈ Subgroup.centralizer ({tGmat} : Set Gmat) ∧ orderOf (g78 ^ 40) = 39 := by
  refine ⟨?_, ?_⟩
  · rw [Subgroup.mem_centralizer_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
    rw [← g78_pow39]; exact ((Commute.pow_pow_self g78 40 39).eq).symm
  · rw [orderOf_pow' _ (by norm_num), g78_order]; norm_num

/-- the cube of an order-39 element of `C(tGmat)` is a `3A` element: it is `3A`, `3C` or `3B`
(`x3root'_holds`), and `3C` is excluded by `No3CinCgen`, `3B` by `u39_cube_not_3B`. -/
theorem exists_u39_cube_3A :
    ∃ u0 ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf u0 = 39 ∧ IsConj t3A (u0 ^ 13) := by
  obtain ⟨hC, h39⟩ := g78_pow40_data
  refine ⟨_, hC, h39, ?_⟩
  have h3 : orderOf ((CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih78.g78 ^ 40) ^ 13) = 3 := by
    rw [orderOf_pow' _ (by norm_num), h39]; norm_num
  have hz : (CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih78.g78 ^ 40) ^ 13 ∈
      Subgroup.centralizer ({tGmat} : Set Gmat) := Subgroup.pow_mem _ hC _
  rcases x3root'_holds _ h3 with h | h | h
  · exact h
  · exact absurd h (no3CinCgen _ hz h3)
  · exact absurd h (u39_cube_not_3B _ hC h39)

/-- `Cg13Three`: a candidate cannot have order divisible by `39`.  Its order-39 part is
`C(t)`-conjugate to a fixed `u0` (`cgen_cover39`), whose cube is `3A`, a good root. -/
theorem leaf_Cg13Three :
    Cg13Three := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  unfold Cg13Three
  intro g hC h3 h13
  have h39 : 39 ∣ orderOf g :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 3 13) h3 h13
  set u := g ^ (orderOf g / 39) with hu
  have hu39 : orderOf u = 39 := orderOf_pow_orderOf_div (orderOf_pos g).ne' h39
  have huC : u ∈ Subgroup.centralizer ({tGmat} : Set Gmat) := Subgroup.pow_mem _ hC.1 _
  obtain ⟨u0, hu0C, hu0, hA⟩ := exists_u39_cube_3A
  obtain ⟨x, -, hx⟩ := CFSG.LeanEval.Ore.BM.cgen_cover39 u0 hu0C hu0 u huC hu39
  have hconj : IsConj t3A (u ^ 13) := by
    have : u ^ 13 = x * u0 ^ 13 * x⁻¹ := by rw [← hx, conj_pow]
    rw [this]
    exact hA.trans (isConj_iff.2 ⟨x, rfl⟩)
  have hord : orderOf (u ^ 13) = 3 := by
    rw [orderOf_pow' _ (by norm_num), hu39]; norm_num
  refine hC.2.2.1 ⟨u ^ 13, ?_, ?_, Or.inl hconj⟩
  · rw [hu, ← pow_mul]; exact Subgroup.npow_mem_zpowers _ _
  · intro h; rw [h, orderOf_one] at hord; omega

end CFSG.LeanEval.Ore.M
