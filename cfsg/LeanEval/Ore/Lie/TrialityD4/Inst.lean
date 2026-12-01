module

public import LeanEval.Ore.Lie.TrialityD4.Fields
public import LeanEval.Ore.Lie.TrialityD4.FieldsA
public import LeanEval.Ore.Lie.TrialityD4.FieldsB

/-!
# ³D₄: the `GaussCore` instance (assembly of the field lemmas of `Fields.lean`)

`bad j k` (the dirt-polynomial avoidance count of `GaussAbstract.DirtProp`) is a parameter, to be
fixed by item I2.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedD4

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

/-- The `GaussCore` of ³D₄ on `twistedGroup σ` (relative rank `2`). -/
@[expose] def d4tCore (bad : Fin (Tag.rank .G2) → Fin (Tag.rank .G2) → ℕ) :
    GaussCore (twistedGroup σ) (Tag.rank .G2) (Apar σ) where
  Pos := Pos
  Neg := Neg
  Tor := Tor hσ
  Adj := ⊤
  Levi := Levi hσ
  Rad := Rad
  NegRad := NegRad
  Hge := Hge hσ
  x := xx hσ
  y := yy hσ
  tor := tt hσ
  bad := bad
  x_add := xx_add hσ
  y_add := yy_add hσ
  x_zero := xx_zero hσ
  y_zero := yy_zero hσ
  tor_mul := tt_mul hσ
  tor_one := tt_one hσ
  x_mem_pos := A.xx_mem_pos hσ
  y_mem_neg := A.yy_mem_neg hσ
  x_mem_levi := xx_mem_levi hσ
  y_mem_levi := yy_mem_levi hσ
  tor_mem_tor := tt_mem_tor hσ
  tor_mem_hge := tt_mem_hge hσ
  tor_le_levi := tor_le_levi hσ
  x_mem_adj := fun _ _ => Subgroup.mem_top _
  y_mem_adj := fun _ _ => Subgroup.mem_top _
  rank_one := rank_one hσ
  rad_le_pos := A.rad_le_pos
  negrad_le_neg := A.negrad_le_neg
  conj_rad := fun j {_ _} hu hq => A.conj_rad hσ j hu hq
  conj_negrad := fun j {_ _} hu hq => A.conj_negrad hσ j hu hq
  x_mem_rad := fun {_ _} hkj c => A.xx_mem_rad hσ hkj c
  pos_decomp := fun j {_} hU => FieldsB.pos_decomp hσ j hU
  neg_decomp := fun j {_} hV => FieldsB.neg_decomp hσ j hV
  tor_comm := fun {_ _} ha hb => FieldsB.tor_comm hσ ha hb
  tor_conj := fun j {_} hT => FieldsB.tor_conj hσ j hT
  hge_le_tor := hge_le_tor hσ
  hge_anti := fun {_ _} h => hge_anti hσ h
  hge_top := hge_top hσ
  hge_decomp := fun j {_} ht => FieldsB.hge_decomp hσ j ht

end CFSG.LeanEval.Ore.TrialityD4Core
