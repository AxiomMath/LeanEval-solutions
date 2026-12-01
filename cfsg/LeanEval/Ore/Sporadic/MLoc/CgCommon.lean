module

public import LeanEval.Ore.Sporadic.MLoc.CgenCent
public import LeanEval.Ore.Sporadic.MLoc.CgenSplit
public import LeanEval.Ore.Sporadic.Local.Sylow

/-!
# Shared pieces of the `CgLp p` rows: `|C(t) ∩ C(Y)| ≤ 2N` and the conjugation into `C(t) ∩ C(Y)`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint

theorem card_cent_inf_le [Finite NativeSporadic.B] {p N : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hB : ∀ s : NativeSporadic.B, orderOf s = p →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ N)
    {Y : Gmat} (hY : orderOf Y = p) (hYt : Y * tGmat = tGmat * Y) :
    Nat.card ↥(Subgroup.centralizer ({tGmat} : Set Gmat) ⊓
      Subgroup.centralizer ({Y} : Set Gmat) : Subgroup Gmat) ≤ 2 * N := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hYC : Y ∈ cent tGmat := Subgroup.mem_centralizer_singleton_iff.2 hYt
  let yC : ↥(cent tGmat) := ⟨Y, hYC⟩
  have hyCo : orderOf yC = p := by rw [Subgroup.orderOf_mk]; exact hY
  have hcard : Nat.card (Subgroup.centralizer ({tGmat} : Set Gmat) ⊓
      Subgroup.centralizer ({Y} : Set Gmat) : Subgroup Gmat) =
      Nat.card (Subgroup.centralizer ({yC} : Set ↥(cent tGmat))) := by
    refine Nat.card_congr
      { toFun := fun y => ⟨⟨y.1, (Subgroup.mem_inf.1 y.2).1⟩,
          Subgroup.mem_centralizer_singleton_iff.2
            (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 y.2).2))⟩
        invFun := fun y => ⟨y.1.1, Subgroup.mem_inf.2 ⟨y.1.2,
          Subgroup.mem_centralizer_singleton_iff.2
            (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 y.2))⟩⟩
        left_inv := fun y => rfl
        right_inv := fun y => rfl }
  have hπo : orderOf (BM.πB yC) = p := by
    have hpow : BM.πB yC ^ p = 1 := by rw [← map_pow, ← hyCo, pow_orderOf_eq_one, map_one]
    have hd : orderOf (BM.πB yC) ∣ p := orderOf_dvd_of_pow_eq_one hpow
    rcases (Nat.dvd_prime hp).1 hd with h | h
    · exfalso
      rw [orderOf_eq_one_iff] at h
      have hk : yC ∈ BM.πB.ker := h
      rw [BM.πB_ker] at hk
      have h2 : orderOf yC ∣ orderOf (⟨tGmat, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ :
          ↥(cent tGmat)) := orderOf_dvd_of_mem_zpowers hk
      rw [hyCo, Subgroup.orderOf_mk, orderOf_tGmat] at h2
      have := Nat.le_of_dvd (by norm_num) h2
      have := hp.two_le
      exact hp2 (by omega)
    · exact h
  rw [hcard]
  exact (card_cent_cgen_le yC).trans (Nat.mul_le_mul_left 2 (hB _ hπo))


/-- generic: a candidate of order divisible by `p` is `C(t)`-conjugate into `C(t) ∩ C(Y)`,
for a fixed `Y ∈ C(t)` of order `p` (`p ∥ |C(t)|`) -/
theorem exists_conj_into_cent {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card (cent tGmat))
    (hnd : ¬ p ^ 2 ∣ Nat.card (cent tGmat)) {Y : Gmat} (hY : orderOf Y = p)
    (hYt : Y * tGmat = tGmat * Y) {g : Gmat} (hg : g ∈ cent tGmat) (hd : p ∣ orderOf g) :
    ∃ d ∈ cent tGmat, d * g * d⁻¹ ∈ (Subgroup.centralizer ({tGmat} : Set Gmat) ⊓
      Subgroup.centralizer ({Y} : Set Gmat) : Subgroup Gmat) := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨hm, ho, h1⟩ := root_spec hp hd
  set z := g ^ (orderOf g / p) with hz
  have hzC : z ∈ cent tGmat := Subgroup.pow_mem _ hg _
  have hYC : Y ∈ cent tGmat := Subgroup.mem_centralizer_singleton_iff.2 hYt
  let zC : ↥(cent tGmat) := ⟨z, hzC⟩
  let yC : ↥(cent tGmat) := ⟨Y, hYC⟩
  have hzo : orderOf zC = p := by rw [Subgroup.orderOf_mk]; exact ho
  have hyo : orderOf yC = p := by rw [Subgroup.orderOf_mk]; exact hY
  obtain ⟨x, k, hk0, hkp, hx⟩ := exists_conj_eq_pow hp hdvd hnd hyo hzo
  have hx' : (x : Gmat) * z * (x : Gmat)⁻¹ = Y ^ k := by
    simpa using congrArg Subtype.val hx
  refine ⟨x, x.2, Subgroup.mem_inf.2 ⟨?_, ?_⟩⟩
  · exact (cent tGmat).mul_mem ((cent tGmat).mul_mem x.2 hg) ((cent tGmat).inv_mem x.2)
  · rw [Subgroup.mem_centralizer_singleton_iff]
    have hcop : Nat.Coprime k p :=
      ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hk0 hkp)).symm
    have hm : k * k ^ (p - 2) % p = 1 := by
      have h := Nat.ModEq.pow_totient hcop
      rw [Nat.totient_prime hp] at h
      have e : k * k ^ (p - 2) = k ^ (p - 1) := by
        rw [← pow_succ']; congr 1; have := hp.two_le; omega
      rw [e]
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using h
    set m := k ^ (p - 2)
    have hYm : (Y ^ k) ^ m = Y := by
      rw [← pow_mul, ← pow_mod_orderOf, hY, hm, pow_one]
    have hgz : Commute g z := Commute.self_pow g _
    have hc := hgz.map (MulAut.conj (x : Gmat)).toMonoidHom
    have hc' : Commute ((x : Gmat) * g * (x : Gmat)⁻¹) (Y ^ k) := by
      rw [← hx']
      simpa [MulAut.conj_apply] using hc
    have := (hc'.pow_right m)
    rw [hYm] at this
    exact this.eq


theorem tGmat_sq : tGmat * tGmat = 1 := by
  have := pow_orderOf_eq_one tGmat
  rwa [orderOf_tGmat, sq] at this

theorem tGmat_ne_one : tGmat ≠ 1 := by
  intro h
  have := orderOf_tGmat
  rw [h, orderOf_one] at this
  omega

theorem isConj_of_witness {g d t w : Gmat} (hdt : d * t = t * d) (h : w * (d * g * d⁻¹) * w⁻¹ =
    (d * g * d⁻¹) * t) : IsConj g (g * t) := by
  refine isConj_iff.2 ⟨d⁻¹ * w * d, ?_⟩
  have h2 : d⁻¹ * (w * (d * g * d⁻¹) * w⁻¹) * d = d⁻¹ * ((d * g * d⁻¹) * t) * d := by rw [h]
  have e1 : d⁻¹ * t * d = t := by
    rw [mul_assoc, ← hdt]; group
  calc d⁻¹ * w * d * g * (d⁻¹ * w * d)⁻¹ = d⁻¹ * (w * (d * g * d⁻¹) * w⁻¹) * d := by group
    _ = d⁻¹ * ((d * g * d⁻¹) * t) * d := h2
    _ = g * (d⁻¹ * t * d) := by group
    _ = g * t := by rw [e1]

end CFSG.LeanEval.Ore.M
