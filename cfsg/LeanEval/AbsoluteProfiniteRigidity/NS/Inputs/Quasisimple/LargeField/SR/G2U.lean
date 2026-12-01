module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.G2Block

/-!
# Node `lf-SR-G2-U`: the unipotent radical `U` of `²G₂(q)` is `StdCover`ed (12 automorphisms)
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  CFSG.Walter.Ree.Model NikolovSegal.Quasisimple NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.E NikolovSegal.Quasisimple.LargeField.A
  NikolovSegal.Quasisimple.LargeField.AutForm

variable {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.G2.prime]
  (hK : Nat.card K = 3 ^ (2 * a + 1))

include hK in
theorem g2_cover_bot : StdCover ({1} : Set (ReeTag.G2.reeGamma K a))
    (Set.range (ReeTag.G2.reeGammaFieldAut K a)) 0 := by
  intro γ _
  refine ⟨fun i => i.elim0, ?_⟩
  intro g hg
  exact ⟨fun i => i.elim0, fun i => i.elim0, by rw [Set.mem_singleton_iff.1 hg]; simp [prodFin]⟩

include hK in
theorem g2_cover_N2 (h6 : 2 * (2 + 1) < Nat.card K) :
    StdCover (N2 hK : Set (ReeTag.G2.reeGamma K a)) (Set.range (ReeTag.G2.reeGammaFieldAut K a))
      (4 + 0) := by
  refine sr_stdCover_layer (fun g => (cd hK g).2.2) (g2_cover_bot hK) ?_ ?_
  · rintro g ⟨c, rfl⟩ h ⟨c', rfl⟩ hh
    rw [cd_sU, cd_sU] at hh
    simp only at hh
    rw [Set.mem_singleton_iff, sU_inv, sU_mul]
    subst hh
    rw [← sU_zero hK]
    congr 1 <;> simp [smallReeSigma_zero]
  · intro γ hγ
    obtain ⟨σ, s, hσ, hs⟩ := g2_layer h6 1 ⟨one_pos, by norm_num⟩ (chi3 a)
      (fun lam h0 => unit_exists_chi3 hK lam h0) γ hγ
    refine ⟨fun l => sH hK (s l), fun y => ?_⟩
    obtain ⟨t, ht⟩ := hs y
    refine ⟨fun l => sU hK 0 0 (t l), ?_⟩
    have h1 := prod_sU_mid (a := a) hK (fun _ : Fin 4 => (0 : K))
      (fun l => chi3 a (s l) * σ l (t l) - t l)
    have h2 : (prodFin fun l => twComm (MulAut.conj (sH (a := a) hK (s l)) * γ l)
        (sU hK 0 0 (t l))) =
        prodFin fun l => sU (a := a) hK 0 0 (chi3 a (s l) * σ l (t l) - t l) := by
      refine congrArg prodFin (funext fun l => ?_)
      rw [hσ l]
      exact sU_twComm_bot hK (σ l) (s l) (t l)
    have h3 : (prodFin fun l => twComm (MulAut.conj (sH (a := a) hK (s l)) * γ l)
        (sU hK 0 0 (t l))) = sU hK 0 0 y := by
      rw [h2]
      have h1' : (prodFin fun l => sU (a := a) hK 0 0 (chi3 a (s l) * σ l (t l) - t l)) =
          sU hK 0 (∑ _l : Fin 4, (0 : K)) (∑ l : Fin 4, (chi3 a (s l) * σ l (t l) - t l)) := h1
      rw [h1', ← ht]
      simp
    rw [h3]
    exact ⟨⟨y, rfl⟩, by rw [cd_sU]⟩


theorem sU_inv_mul_mid (b' c' b c : K) :
    (sU (a := a) hK 0 b' c')⁻¹ * sU hK 0 b c = sU hK 0 (b - b') (c - c') := by
  rw [sU_inv, sU_mul]
  simp only [smallReeSigma_zero, mul_zero, zero_mul, neg_zero, zero_add, add_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  congr 1 <;> ring

include hK in
theorem g2_cover_N1 (h6 : 2 * (2 + 1) < Nat.card K) :
    StdCover (N1 hK : Set (ReeTag.G2.reeGamma K a)) (Set.range (ReeTag.G2.reeGammaFieldAut K a))
      (4 + (4 + 0)) := by
  refine sr_stdCover_layer (fun g => (cd hK g).2.1) (g2_cover_N2 hK h6) ?_ ?_
  · rintro g ⟨b, c, rfl⟩ h ⟨b', c', rfl⟩ hh
    rw [cd_sU, cd_sU] at hh
    simp only at hh
    rw [sU_inv_mul_mid, hh, sub_self]
    exact ⟨_, rfl⟩
  · intro γ hγ
    obtain ⟨σ, s, hσ, hs⟩ := g2_layer h6 2 ⟨two_pos, le_rfl⟩ (chi2 a)
      (fun lam h0 => unit_exists_chi2 hK lam h0) γ hγ
    refine ⟨fun l => sH hK (s l), fun y => ?_⟩
    obtain ⟨t, ht⟩ := hs y
    refine ⟨fun l => sU hK 0 (t l) 0, ?_⟩
    have h1 := prod_sU_mid (a := a) hK (fun l => chi2 a (s l) * σ l (t l) - t l)
      (fun _ : Fin 4 => (0 : K))
    have h2 : (prodFin fun l => twComm (MulAut.conj (sH (a := a) hK (s l)) * γ l)
        (sU hK 0 (t l) 0)) =
        prodFin fun l => sU (a := a) hK 0 (chi2 a (s l) * σ l (t l) - t l) 0 := by
      refine congrArg prodFin (funext fun l => ?_)
      rw [hσ l]
      exact sU_twComm_mid hK (σ l) (s l) (t l)
    have h3 : (prodFin fun l => twComm (MulAut.conj (sH (a := a) hK (s l)) * γ l)
        (sU hK 0 (t l) 0)) = sU hK 0 y (∑ _l : Fin 4, (0 : K)) := by
      rw [h2]
      have h1' : (prodFin fun l => sU (a := a) hK 0 (chi2 a (s l) * σ l (t l) - t l) 0) =
          sU hK 0 (∑ l : Fin 4, (chi2 a (s l) * σ l (t l) - t l)) (∑ _l : Fin 4, (0 : K)) := h1
      rw [h1', ← ht]
    rw [h3]
    exact ⟨⟨y, _, rfl⟩, by rw [cd_sU]⟩

include hK in
theorem g2_cover_N0 (h6 : 2 * (2 + 1) < Nat.card K) :
    StdCover (N0 hK : Set (ReeTag.G2.reeGamma K a)) (Set.range (ReeTag.G2.reeGammaFieldAut K a))
      (4 + (4 + (4 + 0))) := by
  refine sr_stdCover_layer (fun g => (cd hK g).1) (g2_cover_N1 hK h6) ?_ ?_
  · rintro g ⟨t, b, c, rfl⟩ h ⟨t', b', c', rfl⟩ hh
    rw [cd_sU, cd_sU] at hh
    simp only at hh
    obtain ⟨B, C, hBC⟩ : ∃ B C : K, (sU (a := a) hK t' b' c')⁻¹ * sU hK t b c =
        sU hK (-t' + t) B C := by
      rw [sU_inv, sU_mul]
      exact ⟨_, _, rfl⟩
    exact ⟨B, C, by rw [hBC, hh, neg_add_cancel]⟩
  · intro γ hγ
    obtain ⟨σ, s, hσ, hs⟩ := g2_layer h6 1 ⟨one_pos, by norm_num⟩ (chi0 a)
      (fun lam h0 => unit_exists_chi0 hK lam h0) γ hγ
    refine ⟨fun l => sH hK (s l), fun y => ?_⟩
    obtain ⟨t, ht⟩ := hs y
    refine ⟨fun l => sU hK (t l) 0 0, ?_⟩
    have key := fun l => sU_twComm_fst hK (σ l) (s l) (t l)
    choose B C hBC using key
    obtain ⟨B', C', h1⟩ := prod_sU_fst (a := a) hK (fun l => -t l + chi0 a (s l) * σ l (t l)) B C
    have h2 : (prodFin fun l => twComm (MulAut.conj (sH (a := a) hK (s l)) * γ l)
        (sU hK (t l) 0 0)) =
        prodFin fun l => sU (a := a) hK (-t l + chi0 a (s l) * σ l (t l)) (B l) (C l) := by
      refine congrArg prodFin (funext fun l => ?_)
      rw [hσ l]
      exact hBC l
    have hy : (∑ l : Fin 4, (-t l + chi0 a (s l) * σ l (t l))) = y := by
      rw [ht]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h2, h1, hy]
    exact ⟨⟨y, _, _, rfl⟩, by rw [cd_sU]⟩

end NikolovSegal.Quasisimple.LargeField.SR
