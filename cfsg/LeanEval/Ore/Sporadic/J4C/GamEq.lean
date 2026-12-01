module

public import LeanEval.Ore.Sporadic.J4C.TabChain

public section

namespace CFSG.LeanEval.Ore.J4C

open CFSG.Sporadic.J4

theorem card_Gam_ge : 2661120 ≤ Nat.card Gam := by
  rw [← card_Gp]
  exact Nat.card_le_card_of_surjective _ (MonoidHom.rangeRestrict_surjective rho)

theorem card_Gam : Nat.card Gam = 2661120 := le_antisymm card_Gam_le card_Gam_ge

theorem Gam_eq_cent : Gam = Subgroup.centralizer ({CFSG.Quasithin.J4M2.cE} : Set J) := by
  refine Subgroup.eq_of_le_of_card_ge Gam_le_cent ?_
  exact le_trans Certificates.certificate12619 card_Gam_ge

theorem rho_injective : Function.Injective rho := by
  have hb : Function.Bijective rho.rangeRestrict :=
    (MonoidHom.rangeRestrict_surjective rho).bijective_of_nat_card_le (by
      show Nat.card Gam ≤ Nat.card Gp
      rw [card_Gam, card_Gp])
  intro a b h
  exact hb.1 (Subtype.ext h)

end CFSG.LeanEval.Ore.J4C
