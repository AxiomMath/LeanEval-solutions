module

public import LeanEval.Ore.Sporadic.J4D.Cls11
public import LeanEval.Ore.Sporadic.J4D.Defs
public import LeanEval.Ore.Sporadic.J4.P.GenSylow
public import CFSG.Sporadic.Schreier.J4SEleven
public import CFSG.Sporadic.Schreier.J4SSylow11
public import LeanEval.Ore.Sporadic.J4.P.P11

/-!
# J4: the two classes of elements of order 11

`Q = ⟨qx, qy⟩` is a Sylow 11-subgroup (extraspecial `11^{1+2}`) with `qz = [qx, qy]` central; the
normaliser elements `nrm₁`, `nrm₂` act on `Q/Z` through two matrices generating a group transitive on
the 120 non-zero vectors.  Hence every element of order 11 is conjugate to `qz` (11A) or to `qx`.
-/

public section

namespace CFSG.LeanEval.Ore.J4D

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier CFSG.LeanEval.Ore.J4P Subgroup




theorem central_of {G : Type*} [Group G] {Q : Subgroup G} {z : G}
    (h : Subgroup.map Q.subtype (Subgroup.center Q) = zpowers z) : ∀ g ∈ Q, z * g = g * z := by
  intro g hg
  have hz : z ∈ (Subgroup.center Q).map Q.subtype := by rw [h]; exact mem_zpowers z
  obtain ⟨w, hw, hwz⟩ := hz
  have := congrArg Subtype.val (Subgroup.mem_center_iff.1 hw ⟨g, hg⟩)
  simpa [← hwz] using this.symm

theorem pow_of_exponent {G : Type*} [Group G] {Q : Subgroup G} {n : ℕ}
    (h : Monoid.exponent Q = n) : ∀ g ∈ Q, g ^ n = 1 := by
  intro g hg
  have := Monoid.pow_exponent_eq_one (⟨g, hg⟩ : Q)
  rw [h] at this
  have h2 := congrArg Subtype.val this
  simpa using h2

theorem ext11 : Ext11 qx qy qz := by
  have hex := exponent_Q11
  have hpow : ∀ g ∈ Q11, g ^ 11 = 1 := pow_of_exponent exponent_Q11
  have hcen : ∀ g ∈ Q11, qz * g = g * qz := central_of center_Q11
  have hqx : qx ∈ Q11 := qx_mem
  have hqy : qy ∈ Q11 := qy_mem
  have hqz : qz ∈ Q11 := qz_mem
  exact ⟨by simp [qz, commutatorElement_def], hcen qx hqx, hcen qy hqy, hpow _ hqx, hpow _ hqy,
    hpow _ hqz⟩

/-- every element of order 11 is conjugate to `qz` or to `qx` -/
theorem eleven_classes (s : J) (hs : orderOf s = 11) : IsConj qz s ∨ IsConj qx s := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  haveI : Finite J := CertificateChecks.KernelJ4Hub.finite_J
  have hS : IsPGroup 11 (zpowers s) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hs]; simp)
  obtain ⟨c, hc⟩ := exists_conj_sylow Q11 card_Q11_sylow hS
  have hq : c * s * c⁻¹ ∈ Subgroup.closure ({qx, qy} : Set J) := hc s (mem_zpowers s)
  have hq1 : c * s * c⁻¹ ≠ 1 := by
    intro h
    have : s = 1 := by
      calc s = c⁻¹ * (c * s * c⁻¹) * c := by group
        _ = 1 := by rw [h]; group
    rw [this, orderOf_one] at hs; exact absurd hs (by norm_num)
  have htr : ∀ v w : Fin 2 → ZMod 11, v ≠ 0 → w ≠ 0 →
      ∃ g ∈ Submonoid.closure ({!![7, 3; 3, 3], !![8, 10; 6, 5]} :
        Set (Matrix (Fin 2) (Fin 2) (ZMod 11))), g.mulVec v = w :=
    fun v w hv hw => matAB_transitive v w hv hw
  have key := ext11.classify nrm₁_qx nrm₁_qy nrm₁_qz nrm₂_qx nrm₂_qy nrm₂_qz htr hq hq1
  rcases key with ⟨g, hg⟩ | ⟨g, hg⟩
  · left
    refine isConj_iff.2 ⟨c⁻¹ * g, ?_⟩
    have : s = c⁻¹ * (c * s * c⁻¹) * c := by group
    rw [this, ← hg]; group
  · right
    refine isConj_iff.2 ⟨c⁻¹ * g, ?_⟩
    have : s = c⁻¹ * (c * s * c⁻¹) * c := by group
    rw [this, ← hg]; group

theorem card_conj_map {G : Type*} [Group G] (Q : Subgroup G) (g : G) :
    Nat.card (Q.map (MulAut.conj g).toMonoidHom) = Nat.card Q :=
  Subgroup.card_map_of_injective (MulAut.conj g).injective

/-- `pJ` (11B, `|C| = 242`) is conjugate to `qx`, not to the central element `qz` (`11^3 ∤ 242`) -/
theorem pJ_conj_qx : IsConj qx CFSG.EvenSporadicStandard.J4Std.Data11.pJ := by
  rcases eleven_classes _ CertificateChecks.KernelJ4Count.orderOf_pJ with h | h
  · exfalso
    obtain ⟨g, hg⟩ := isConj_iff.1 h
    have hle : Q11.map (MulAut.conj g).toMonoidHom ≤
        Subgroup.centralizer ({CFSG.EvenSporadicStandard.J4Std.Data11.pJ} : Set J) := by
      rintro _ ⟨q, hq, rfl⟩
      rw [Subgroup.mem_centralizer_singleton_iff, ← hg]
      have hc := (ext11.zx : qz * qx = qx * qz)
      have hq' : qz * q = q * qz := by
        have hcen : ∀ g ∈ Q11, qz * g = g * qz := central_of center_Q11
        exact hcen q hq
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      calc g * q * g⁻¹ * (g * qz * g⁻¹) = g * (q * qz) * g⁻¹ := by group
        _ = g * (qz * q) * g⁻¹ := by rw [hq']
        _ = g * qz * g⁻¹ * (g * q * g⁻¹) := by group
    have hd := Subgroup.card_dvd_of_le hle
    rw [card_conj_map, card_Q11, CFSG.LeanEval.Ore.J4P.card_cent_pJ] at hd
    norm_num at hd
  · exact h

end CFSG.LeanEval.Ore.J4D
