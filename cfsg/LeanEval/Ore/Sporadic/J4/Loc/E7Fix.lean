module

public import LeanEval.Ore.Sporadic.J4.Loc.E7NC
public import LeanEval.Ore.Sporadic.Local.ConjBound

/-!
# Fixed points of `x7` on `Ω`: `|Fix_Ω(x7)| ≤ 5`

`x7` can fix points only in the `Hj`-orbits whose stabiliser order is divisible by `7`: the point `v` and the
`15180`-orbit of `q0`.  On that orbit the stabiliser `S` has order `33030144 = 2^19 · 3^2 · 7`; the elements of
`S` conjugate in `Hj` to `x7` form a single `S`-class of size `≤ |S| / 42` (`ConjBound`: `x7 ≁ x7⁻¹`,
`C_S(x7)` has order divisible by `2 · 3 · 7`, `r x7 r⁻¹ = x7²`).  With `|C_Hj(x7)| ≤ 168` this gives at most `4`
fixed points on the orbit.
-/

public section

namespace CertificateChecks.KernelJ4Count

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier CFSG.Sporadic.GLQ MulAction
open CFSG.KC.J4Slp CFSG.KS.SporSch.J4B CFSG.KC.J4Q CFSG.KD.J4Q
open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native CertificateChecks.KernelSporSch
open CFSG.LeanEval.Ore.J4Loc CFSG.LeanEval.Ore.Cyclic

theorem seven_sizes : ∀ s ∈ L7, 7 ∣ 501397585920 / s → s = 1 ∨ s = 15180 := by
  decide +kernel

theorem x7_mem_H : x7 ∈ H := Hj_le_H x7_mem_Hj

theorem fix_cases7 {w : Row} (hw : w ∈ orbit J v) (hf : x7 • w = w) :
    w = v ∨ (orbit H w).ncard = 15180 := by
  have hs := ncard_orbit_mem hw
  have hst := stab_mul_sz w
  have h7 : 7 ∣ Nat.card (stabilizer H w) := by
    have hm : (⟨x7, x7_mem_H⟩ : H) ∈ stabilizer H w := hf
    have := Subgroup.orderOf_dvd_natCard (stabilizer H w) hm
    rwa [← Subgroup.orderOf_coe, Subgroup.coe_mk, orderOf_x7] at this
  have hdiv : Nat.card (stabilizer H w) = 501397585920 / (orbit H w).ncard :=
    (Nat.div_eq_of_eq_mul_left (L7_pos _ hs) hst.symm).symm
  rcases seven_sizes _ hs (hdiv ▸ h7) with e | e
  · left
    have h0 : (orbit H v).ncard = 1 := by
      rw [← qv_zero]
      exact sz_zero
    obtain ⟨g, rfl⟩ := mem_orbit_of_ncard (mem_orbit_self v) hw (e.trans h0.symm)
    have hg : (g : J) ∈ stabilizer J v := by
      rw [stabilizer_v]
      exact g.2
    exact hg
  · exact Or.inr e

theorem card_G24_x7 :
    Nat.card ↥(Five.G24 ⊓ Subgroup.centralizer ({Stars.starHom ⟨x7, x7_mem_Hj⟩} :
      Set (Equiv.Perm (Fin 24)))) ≤ 42 := by
  rw [show Stars.starHom ⟨x7, x7_mem_Hj⟩ = xi7 from phi_x7]
  exact card_cent_xi7_le

theorem card_centralizer_x7_Hj_le :
    Nat.card ↥(Subgroup.centralizer ({x7} : Set J) ⊓ Hj) ≤ 168 := by
  have := Five.card_centralizer_Hj_le' (c := x7) x7_mem_Hj (n := 4) (m := 42) card_Eg_x7.le
    card_G24_x7
  simpa using this

theorem card_centralizer_H_x7 :
    Nat.card (Subgroup.centralizer ({⟨x7, x7_mem_H⟩} : Set H)) ≤ 168 := by
  have hmap : (Subgroup.centralizer ({⟨x7, x7_mem_H⟩} : Set H)).map H.subtype =
      Subgroup.centralizer ({x7} : Set J) ⊓ Hj := by
    rw [← H_eq_Hj']
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Five.centJ_iff.2 (Five.coe_comm' ((Five.mem_cent_iff' (G := ↥H)).1 hy)).symm, y.2⟩
    · rintro ⟨hx, hxH⟩
      refine ⟨⟨x, hxH⟩, (Five.mem_cent_iff' (G := ↥H)).2 (Subtype.ext ?_), rfl⟩
      exact (Five.centJ_iff.1 hx).symm
  have key := card_centralizer_x7_Hj_le
  rw [← hmap, Subgroup.card_map_of_injective H.subtype_injective] at key
  exact key

end CertificateChecks.KernelJ4Count
