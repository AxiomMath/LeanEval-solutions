module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PrimitiveResidueRows
open Classical

/-- Literal primitive integral bottom rows with positive c and 0<=d<cq. -/
abbrev Row (c q : ℕ+) := {d : Fin ((c:ℕ)*(q:ℕ)) // Nat.Coprime d.val c}

instance rowFintype (c q : ℕ+) : Fintype (Row c q) :=
  inferInstanceAs (Fintype {d : Fin ((c:ℕ)*(q:ℕ)) // Nat.Coprime d.val c})

/-- A unit modulo c and a full-level translation give the actual integer bottom-right entry. -/
def number (c q : ℕ+) (v : (ZMod c)ˣ × ZMod q) : ℕ :=
  (v.1:ZMod c).val+(c:ℕ)*v.2.val

lemma number_lt (c q : ℕ+) (v : (ZMod c)ˣ × ZMod q) : number c q v<(c:ℕ)*(q:ℕ) := by
  have hu := ZMod.val_lt (v.1:ZMod c)
  have hr := ZMod.val_lt v.2
  dsimp only [number]
  nlinarith

lemma number_coprime (c q : ℕ+) (v : (ZMod c)ˣ × ZMod q) : Nat.Coprime (number c q v) c := by
  unfold number
  rw [Nat.mul_comm (c:ℕ),Nat.coprime_add_mul_right_left]
  exact ZMod.val_coe_unit_coprime v.1

/-- The concrete primitive row attached to the two residues. -/
def join (c q : ℕ+) (v : (ZMod c)ˣ × ZMod q) : Row c q :=
  ⟨⟨number c q v,number_lt c q v⟩,number_coprime c q v⟩

lemma number_mod (c q : ℕ+) (v : (ZMod c)ˣ × ZMod q) :
    number c q v%(c:ℕ)=(v.1:ZMod c).val := by
  simp only [number,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (ZMod.val_lt (v.1:ZMod c))]

lemma join_injective (c q : ℕ+) : Function.Injective (join c q) := by
  intro v w h
  have he : number c q v=number c q w := congrArg (fun d : Row c q=>d.val.val) h
  have hu : (v.1:ZMod c).val=(w.1:ZMod c).val := by
    simpa only [number_mod] using congrArg (fun n : ℕ=>n%(c:ℕ)) he
  have hu' : v.1=w.1 := Units.ext (ZMod.val_injective c hu)
  have hr : v.2.val=w.2.val := by
    dsimp only [number] at he
    rw [hu] at he
    exact Nat.eq_of_mul_eq_mul_left c.property (Nat.add_left_cancel he)
  exact Prod.ext hu' (ZMod.val_injective q hr)

lemma join_surjective (c q : ℕ+) : Function.Surjective (join c q) := by
  intro d
  let u : (ZMod c)ˣ := ZMod.unitOfCoprime d.val.val d.property
  let r : ZMod q := (d.val.val/(c:ℕ):ℕ)
  have hr : d.val.val/(c:ℕ)<(q:ℕ) := by
    apply (Nat.div_lt_iff_lt_mul c.property).mpr
    exact d.val.isLt.trans_eq (Nat.mul_comm _ _)
  refine ⟨(u,r),Subtype.ext (Fin.ext ?_)⟩
  change (u:ZMod c).val+(c:ℕ)*r.val=d.val.val
  simp only [u,r,ZMod.coe_unitOfCoprime,ZMod.val_natCast,Nat.mod_eq_of_lt hr]
  exact Nat.mod_add_div _ _

/-- Exact finite primitive-row parametrization, valid also for c=1 and q=1. -/
def equivalence (c q : ℕ+) : (ZMod c)ˣ × ZMod q ≃ Row c q :=
  Equiv.ofBijective (join c q) ⟨join_injective c q,join_surjective c q⟩

lemma sum_primitive_rows (c q : ℕ+) {A : Type*} [AddCommMonoid A] (F : ℕ → A) :
    (∑ u : (ZMod c)ˣ,∑ r : ZMod q,F ((u:ZMod c).val+(c:ℕ)*r.val))=
      ∑ d : Row c q,F d.val.val := by
  have H := (equivalence c q).sum_comp (fun d=>F d.val.val)
  change (∑ v : (ZMod c)ˣ × ZMod q,F (number c q v))=∑ d : Row c q,F d.val.val at H
  simpa only [Fintype.sum_prod_type,number] using H

end DirichletWeylBound.PrimitiveResidueRows
