module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellPath
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianTransverseChart

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.SinhShellTransverseChart
open AdmissibleShortSinhShellGaussian AdmissibleShortSinhShellIdentity
open GaussianTransverseChart
abbrev Domain := ProductMellin.Space 4×ℝ
abbrev Augmented := (ℝ×Param)×ℝ

def shape (r : ℝ)(a : Fin 3→ℝ)(p : Domain) : Augmented :=
  ((p.1 3+SinhShellPath.logScale (r,p.2),point r p.2 (scaled a p.1) 0),p.2)

lemma smooth_shape : ContDiff ℝ ∞
    (fun p : Domain×(ℝ×(Fin 3→ℝ))=>shape p.2.1 p.2.2 p.1) := by
  apply ContDiff.prodMk _ contDiff_fst.snd
  apply ContDiff.prodMk
  · exact ((ProductMellin.contDiff_coordinate 3).comp contDiff_fst.fst).add
      (SinhShellPath.contDiff_logScale.comp (contDiff_snd.fst.prodMk contDiff_fst.snd))
  · apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i <;> dsimp [shape,point,scaled] <;> fun_prop

def velocity (V : ℝ) : ℝ×Param := (0,point 0 0 (fun _=>0) V)

lemma norm_velocity {V : ℝ}(hV : 0≤V) : ‖velocity V‖≤V := by
  have hs : ‖point 0 0 (fun _=>0) V‖^2=V^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [point,Fin.sum_univ_succ]
  rw [velocity,Prod.norm_def,norm_zero]
  apply max_le hV
  nlinarith only [hs,norm_nonneg (point 0 0 (fun _=>0) V),hV]

def lift (V : ℝ) : Augmented→L[ℝ](ℝ×Param) :=
  (ContinuousLinearMap.fst ℝ (ℝ×Param) ℝ)+
    (ContinuousLinearMap.snd ℝ (ℝ×Param) ℝ).smulRight (velocity V)

lemma norm_lift {V : ℝ}(hV : 0≤V) : ‖lift V‖≤1+V := by
  apply (lift V).opNorm_le_bound (by linarith only [hV])
  intro x
  change ‖x.1+x.2 • velocity V‖≤(1+V)*‖x‖
  apply (norm_add_le _ _).trans
  rw [norm_smul]
  have h := mul_le_mul (norm_snd_le x) (norm_velocity hV) (norm_nonneg _) (norm_nonneg _)
  nlinarith only [h,norm_fst_le x]

/-- Actual log-H and three frequency scalings together with the original shell parameter. -/
def path (u r V : ℝ)(a : Fin 3→ℝ)(p : Domain) : ℝ×Param :=
  lift V (shape r a p)+(u,0)

lemma path_eq (u r V : ℝ)(a : Fin 3→ℝ)(p : Domain) :
    path u r V a p=(u+p.1 3+SinhShellPath.logScale (r,p.2),point r p.2 (scaled a p.1) (V*p.2)) := by
  apply Prod.ext
  · simp [path,lift,shape,velocity];ring
  · ext i
    fin_cases i <;> simp [path,lift,shape,velocity,point,mul_comm]

lemma smooth (u r V : ℝ)(a : Fin 3→ℝ) : ContDiff ℝ ∞ (path u r V a) :=
  ((lift V).contDiff.comp (smooth_shape.comp (contDiff_id.prodMk (contDiff_const (c:=(r,a)))))).add contDiff_const

lemma shape_shift (r : ℝ)(a : Fin 3→ℝ)(z h : ProductMellin.Space 4)(w : ℝ) :
    shape r a (h+z,w)=shape r (scaled a z) (h,w)+((z 3,0),0) := by
  apply Prod.ext
  · apply Prod.ext
    · simp only [shape,Prod.fst_add,PiLp.add_apply]
      ring
    · ext i
      fin_cases i <;> simp [shape,point,scaled,Real.exp_add] <;> ring
  · simp [shape]

/-- Simultaneous shell/transverse path jets cost only (1+Delta*r)^n; all log and frequency translations are exact. -/
theorem exists_bound {A : Set (Fin 3→ℝ)}(hA : IsCompact A)(N : ℕ) :
    ∃D : ℝ,1≤D ∧ ∀u r V : ℝ,∀a : Fin 3→ℝ,∀z : ProductMellin.Space 4,
      0≤V → r∈Icc (0:ℝ) (1/2) → scaled a z∈A → ∀n,1≤n → n≤N → ∀w∈Icc (1/2:ℝ) 2,
      ‖iteratedFDeriv ℝ n (path u r V a) (z,w)‖≤(D*(1+V))^n := by
  obtain ⟨D,hD,hb⟩ := CompactJetBounds.exists_jet_bound smooth_shape
    (((isCompact_singleton (x:=(0:ProductMellin.Space 4))).prod
      (isCompact_Icc : IsCompact (Icc (1/2:ℝ) 2))).prod
      ((isCompact_Icc : IsCompact (Icc (0:ℝ) (1/2))).prod hA)) N
  refine ⟨D,hD,?_⟩
  intro u r V a z hV hr ha n hn hnN w hw
  let base : Domain→Augmented := shape r (scaled a z)
  have hbase : ContDiff ℝ ∞ base := smooth_shape.comp (contDiff_id.prodMk (contDiff_const (c:=(r,scaled a z))))
  have hf : ContDiff ℝ ∞ (fun p=>lift V (base p)) := (lift V).contDiff.comp hbase
  have hconst : ContDiff ℝ ∞ (fun _ : Domain=>lift V ((z 3,0),0)+(u,0)) := contDiff_const
  have he : (fun p : Domain=>path u r V a (p+(z,0)))=
      fun p=>lift V (base p)+(lift V ((z 3,0),0)+(u,0)) := by
    funext p
    rcases p with ⟨h,t⟩
    simp only [path,Prod.mk_add_mk,add_zero,shape_shift,map_add,add_assoc]
    rfl
  have hs := iteratedFDeriv_comp_add_right (𝕜:=ℝ) n (z,0) (0,w) (f:=path u r V a)
  simp only [Prod.mk_add_mk,zero_add,add_zero] at hs
  rw [←hs,he,fun_iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by simp))
    (hconst.contDiffAt.of_le (by simp)),iteratedFDeriv_const_of_ne (by omega)]
  simp only [Pi.zero_apply,add_zero]
  have hp := (PartialJetNorm.norm_slice_le smooth_shape n (0,w) (r,scaled a z)).trans
    (hb n hnN ((0,w),(r,scaled a z)) ⟨⟨rfl,hw⟩,hr,ha⟩)
  calc
    _ ≤ ‖lift V‖*‖iteratedFDeriv ℝ n base (0,w)‖ :=
      (lift V).norm_iteratedFDeriv_comp_left hbase.contDiffAt (by simp)
    _ ≤ (1+V)*D := mul_le_mul (norm_lift hV) hp (norm_nonneg _) (by linarith only [hV])
    _ = (D*(1+V))^1 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by nlinarith only [hD,hV] : 1≤D*(1+V)) hn

end DirichletWeylBound.SinhShellTransverseChart
