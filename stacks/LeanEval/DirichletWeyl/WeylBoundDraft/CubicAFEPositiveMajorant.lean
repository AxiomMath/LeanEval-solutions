module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicAFEIndex
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositivePowerLattice

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CubicAFEPositiveMajorant
open Real CubicAFEIndex

/-- The actual four-coordinate power majorant, including the coprime d restriction. -/
def weight {q : ℕ} (p : EisensteinAFE.CubicIndex q) : ℝ :=
  (p.1.val.val:ℝ)^(-5:ℝ)*(p.2.1.val:ℝ)^(-3/2:ℝ)*
    (p.2.2.1.val:ℝ)^(-3/2:ℝ)*(p.2.2.2.val:ℝ)^(-3/2:ℝ)

lemma nonneg {q : ℕ} (p : EisensteinAFE.CubicIndex q) : 0≤weight p := by unfold weight;positivity

lemma summable (q : ℕ) : Summable (weight (q:=q)) := by
  have hd := (PositivePowerLattice.summable_coordinate (by norm_num : (1:ℝ)<5)).subtype (fun d : ℕ+ => d.val.Coprime q)
  have hn := PositivePowerLattice.summable_coordinate (by norm_num : (1:ℝ)<3/2)
  have hn0 := fun n : ℕ+ => (PositivePowerLattice.coordinate_pos (3/2) n).le
  have hn2 := hn.mul_of_nonneg hn hn0 hn0
  have hn3 := hn.mul_of_nonneg hn2 hn0 (fun n => mul_nonneg (hn0 n.1) (hn0 n.2))
  have h := hd.mul_of_nonneg hn3
    (fun d => (PositivePowerLattice.coordinate_pos 5 d.val).le)
    (fun n => mul_nonneg (hn0 n.1) (mul_nonneg (hn0 n.2.1) (hn0 n.2.2)))
  change Summable (fun p : EisensteinAFE.CubicIndex q => weight p)
  simpa only [weight,Function.comp_def,PositivePowerLattice.coordinate,mul_assoc,neg_div] using h

lemma three_half {x : ℝ} (hx : 0<x) : x^(-3/2:ℝ)=1/(x*Real.sqrt x) := by
  rw [show (-3/2:ℝ)=-(1+1/2) by ring,Real.rpow_neg hx.le,Real.rpow_add hx,
    Real.rpow_one,←Real.sqrt_eq_rpow]
  simp only [one_div]

lemma weight_eq {q : ℕ} (p : EisensteinAFE.CubicIndex q) :
    weight p=1/((p.1.val.val:ℝ)^5*(right p:ℝ)*(left p:ℝ)*Real.sqrt ((right p:ℝ)*(left p:ℝ))) := by
  have hn : (0:ℝ)<p.2.1.val := by exact_mod_cast p.2.1.property
  have hm : (0:ℝ)<p.2.2.1.val := by exact_mod_cast p.2.2.1.property
  have hk : (0:ℝ)<p.2.2.2.val := by exact_mod_cast p.2.2.2.property
  simp only [weight,right,left,Nat.cast_mul,three_half hn,three_half hm,three_half hk,
    Real.sqrt_mul hn.le,Real.sqrt_mul hm.le]
  rw [Real.rpow_neg (by positivity : (0:ℝ)≤p.1.val.val),Real.rpow_ofNat]
  simp only [div_eq_mul_inv,mul_inv,←inv_pow,one_mul]
  ring

/-- Re2 argument powers and the genuine d*sqrt(n1*n2*n3) denominator give the four p-series. -/
theorem argument_bound {q : ℕ} [NeZero q] (p : EisensteinAFE.CubicIndex q) :
    ((1+(right p:ℝ))*(firstArgument p)^(-2:ℝ))*
      ((1+(left p:ℝ))*(secondArgument p)^(-2:ℝ))/denominator p≤
      (4*(q:ℝ)^6)*weight p := by
  have hn : (0:ℝ)<right p := by exact_mod_cast right_pos p
  have hm : (0:ℝ)<left p := by exact_mod_cast left_pos p
  have hd : (0:ℝ)<p.1.val.val := by exact_mod_cast p.1.val.property
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hn1 : (1:ℝ)≤right p := by exact_mod_cast (Nat.succ_le_of_lt (right_pos p))
  have hm1 : (1:ℝ)≤left p := by exact_mod_cast (Nat.succ_le_of_lt (left_pos p))
  have hle : ((1+(right p:ℝ))*(firstArgument p)^(-2:ℝ))*
      ((1+(left p:ℝ))*(secondArgument p)^(-2:ℝ))/denominator p≤
      ((2*(right p:ℝ))*(firstArgument p)^(-2:ℝ))*
      ((2*(left p:ℝ))*(secondArgument p)^(-2:ℝ))/denominator p := by
    have hx := firstArgument_pos p
    have hy := secondArgument_pos p
    have hden := denominator_pos p
    gcongr <;> first | positivity | linarith
  apply hle.trans_eq
  have hy : secondArgument p=(p.1.val.val:ℝ)^2*(left p:ℝ)/(q:ℝ)^2 := by
    simp [secondArgument,left,Nat.cast_mul,Nat.cast_pow,mul_assoc]
  rw [firstArgument,show (p.2.1.val:ℝ)=(right p:ℝ) from rfl,hy,denominator_eq,weight_eq]
  simp only [Real.rpow_neg_ofNat,zpow_neg]
  have hs : Real.sqrt ((right p:ℝ)*(left p:ℝ))≠0 := (Real.sqrt_pos.mpr (mul_pos hn hm)).ne'
  field_simp [hn.ne',hm.ne',hd.ne',hq.ne',hs]
  ring

end DirichletWeylBound.CubicAFEPositiveMajorant
