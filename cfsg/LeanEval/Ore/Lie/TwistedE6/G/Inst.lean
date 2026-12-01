module

public import LeanEval.Ore.Lie.TwistedE6.G.Fields
public import LeanEval.Ore.Lie.TwistedE6.G.FieldsA3
public import LeanEval.Ore.Lie.TwistedE6.G.FieldsB6

/-!
# ²E₆: the `GaussCore` instance (assembly of the field lemmas of `Fields.lean`)

`bad j k` (the dirt-polynomial avoidance count of `GaussAbstract.DirtProp`) is a parameter, to be
fixed by the dirt item.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- The `GaussCore` of ²E₆ on `fixedGroup k θ` (relative rank `4`). -/
@[expose] def e6tCore (bad : Fin (Tag.rank .F4) → Fin (Tag.rank .F4) → ℕ) :
    GaussCore (fixedGroup k θ) (Tag.rank .F4) (Apar θ) where
  Pos := Pos
  Neg := Neg
  Tor := Tor hθ
  Adj := ⊤
  Levi := Levi hθ
  Rad := Rad
  NegRad := NegRad
  Hge := Hge hθ
  x := xx hθ
  y := yy hθ
  tor := tt hθ
  bad := bad
  x_add := xx_add hθ
  y_add := yy_add hθ
  x_zero := xx_zero hθ
  y_zero := yy_zero hθ
  tor_mul := tt_mul hθ
  tor_one := tt_one hθ
  x_mem_pos := A.xx_mem_pos hθ
  y_mem_neg := A.yy_mem_neg hθ
  x_mem_levi := xx_mem_levi hθ
  y_mem_levi := yy_mem_levi hθ
  tor_mem_tor := tt_mem_tor hθ
  tor_mem_hge := tt_mem_hge hθ
  tor_le_levi := tor_le_levi hθ
  x_mem_adj := fun _ _ => Subgroup.mem_top _
  y_mem_adj := fun _ _ => Subgroup.mem_top _
  rank_one := rank_one hθ
  rad_le_pos := A.rad_le_pos
  negrad_le_neg := A.negrad_le_neg
  conj_rad := fun j {_ _} hu hq => A.conj_rad hθ j hu hq
  conj_negrad := fun j {_ _} hu hq => A.conj_negrad hθ j hu hq
  x_mem_rad := fun {_ _} hkj c => A.xx_mem_rad hθ hkj c
  pos_decomp := fun j {_} hU => B.pos_decomp hθ j hU
  neg_decomp := fun j {_} hV => B.neg_decomp hθ j hV
  tor_comm := fun {_ _} ha hb => B.tor_comm hθ ha hb
  tor_conj := fun j {_} hT => B.tor_conj hθ j hT
  hge_le_tor := hge_le_tor hθ
  hge_anti := fun {_ _} h => hge_anti hθ h
  hge_top := hge_top hθ
  hge_decomp := fun j {_} ht => B.hge_decomp hθ j ht

end CFSG.LeanEval.Ore.TwistedE6Core
