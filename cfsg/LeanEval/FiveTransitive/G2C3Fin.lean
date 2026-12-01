module

public import LeanEval.FiveTransitive.G2C3Asm

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open HeisCtr

namespace HD

theorem index_comap_le_aux' {G' G : Type} [Group G'] [Group G] [Finite G] (f : G' →* G)
    (H : Subgroup G) : (H.comap f).index ≤ H.index := by
  let g : G' ⧸ H.comap f → G ⧸ H :=
    Quotient.map' f (fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      simpa using hab)
  have hinj : Function.Injective g := by
    intro x y
    induction x using QuotientGroup.induction_on
    induction y using QuotientGroup.induction_on
    intro h
    have h' : (QuotientGroup.mk (f _) : G ⧸ H) = QuotientGroup.mk (f _) := h
    rw [QuotientGroup.eq] at h'
    rw [QuotientGroup.eq]
    simpa using h'
  exact Nat.card_le_card_of_injective g hinj

variable {K F : Type} [Group K] [Field F] {D : HD K F}

theorem HC.hL' [Fintype F] [Finite K] (C : HC D) (h2 : (2 : F) ≠ 0) (N : Subgroup K)
    (hN : N ≤ C.Θ.range) (hne : N ≠ C.Θ.range) :
    (Fintype.card F + 1) / 2 ≤ N.relIndex C.Θ.range := by
  let Θ' : Matrix.SpecialLinearGroup (Fin 2) F →* C.Θ.range := C.Θ.rangeRestrict
  let H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F) := (N.subgroupOf C.Θ.range).comap Θ'
  haveI : Finite C.Θ.range := inferInstance
  have hle : H.index ≤ N.relIndex C.Θ.range := index_comap_le_aux' Θ' _
  have hH : H ≠ ⊤ := by
    intro hH
    apply hne
    refine le_antisymm hN ?_
    rintro _ ⟨γ, rfl⟩
    have : γ ∈ H := by rw [hH]; trivial
    exact this
  have := SL2.sl2_index_ge h2 H hH
  omega

/-- **Orbit bound for `G2(3^f)`-type data.** -/
theorem orbit_ge [Fintype F] [Finite K] [CharP F 3] (C : HC D)
    (hE : Nat.card D.Ez = Fintype.card F ^ 5) {Ω : Type} [Finite Ω] [MulAction K Ω]
    (hfaith : ∀ g : K, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, Fintype.card F ^ 2 * ((Fintype.card F + 1) / 2) ≤ (MulAction.orbit K y).ncard := by
  classical
  have hinj := D.ι_injective hE
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have h3 : (3 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 3
    exact one_ne_zero (by linear_combination h3 - h)
  have hcube : ∀ t : F, ∃ c : F, c ^ 3 = t := cube_surj rfl
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have key := HeisCtr.orbit_bound (Ω := Ω) D.Ez D.Az D.Zz (Dgrp D) C.Θ.range (Fintype.card F)
    (Fintype.card F) ((Fintype.card F + 1) / 2)
    D.Zz_le_Az D.Az_le_Ez (C.range_le_Dgrp hinj)
    (fun d hd => hd.1) (fun d hd => hd.2.1) (fun d hd => hd.2.2)
    (fun a ha b hb => D.comm_mem_Zz ha hb) (fun e he z hz => D.central_Ez he hz)
    (D.card_Zz D.hz) hq
    (by rw [hE, D.card_Az hE]; ring)
    (fun Z0 h0 hne S hS hc => D.hiso hinj Z0 h0 hne S hS hc)
    (fun Z0 h0 hne => by
      have := card_le_card_conj_of_scalingD (Dgrp D) D.z D.hz (fun lam => C.tor_mem hinj lam)
        Z0 h0 hne
      have e : (fun d : Dgrp D => Z0.map (MulAut.conj d.1).toMonoidHom) =
          fun d : Dgrp D => cj d.1 Z0 := funext fun d => (cj_eq_map d.1 Z0).symm
      rw [e] at this
      exact this)
    C.range_central
    (fun N hN hne => C.hL' h2 N hN hne)
    (fun Z0 h0 hne S hS hc hst => D.hirr C hinj hcube Z0 h0 hne S hS hc hst)
    (by omega) hfaith
  obtain ⟨y, hy⟩ := key
  exact ⟨y, by rw [pow_two]; exact hy⟩

end HD

end CFSG.Applications.LeanEval.FiveTransitive
