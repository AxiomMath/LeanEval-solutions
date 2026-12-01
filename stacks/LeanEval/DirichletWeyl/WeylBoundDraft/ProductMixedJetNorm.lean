module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMixedJetIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmoothIteratedSymmetry
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMultilinearBound
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ProductMixedJetNorm
open ProductMixedJetIdentity
open scoped ContDiff
variable {E P G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ E] [NormedSpace ℝ P] in
lemma directions_left (n j : ℕ) (a : Fin j → E) (b : Fin n → P) (i : Fin j) :
    directions n j a b ⟨i.val,by omega⟩ = (a i,0) := by
  induction j with
  | zero => exact Fin.elim0 i
  | succ j ih =>
    induction i using Fin.cases with
    | zero => simp [directions]
    | succ i =>
      change directions n j (Fin.tail a) b ⟨i.val,by omega⟩ = (a i.succ,0)
      exact ih (Fin.tail a) i

omit [NormedSpace ℝ E] [NormedSpace ℝ P] in
lemma directions_right (n j : ℕ) (a : Fin j → E) (b : Fin n → P) (i : Fin n) :
    directions n j a b ⟨j+i.val,by omega⟩ = (0,b i) := by
  induction j with
  | zero => simp [directions]
  | succ j ih =>
    have hi : (⟨j+1+i.val,by omega⟩ : Fin (n+(j+1))) =
        (⟨j+i.val,by omega⟩ : Fin (n+j)).succ := by apply Fin.ext; dsimp; omega
    rw [hi]
    change directions n j (Fin.tail a) b ⟨j+i.val,by omega⟩ = (0,b i)
    exact ih (Fin.tail a)

def orderEquiv (n j : ℕ) : Fin j ⊕ Fin n ≃ Fin (n+j) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm j n))

omit [NormedSpace ℝ E] [NormedSpace ℝ P] in
lemma directions_order (n j : ℕ) (a : Fin j → E) (b : Fin n → P) (i : Fin j ⊕ Fin n) :
    directions n j a b (orderEquiv n j i) =
      Sum.elim (fun k => (a k,0)) (fun k => (0,b k)) i := by
  cases i with
  | inl i => exact directions_left n j a b i
  | inr i => exact directions_right n j a b i

lemma cast_apply {F : E → G} {n m : ℕ} (h : n=m) (x : E) (v : Fin n → E) :
    iteratedFDeriv ℝ n F x v = iteratedFDeriv ℝ m F x (v ∘ (finCongr h).symm) := by
  subst m
  rfl

/-- Smooth symmetry sorts every coordinate sector into one genuine mixed block. -/
theorem norm_sector_le {F : E × P → G} (hF : ContDiff ℝ ∞ F) (N : ℕ)
    (u : E) (p : P) {B : ℝ} (hB : 0≤B)
    (hm : ∀ j n, j+n≤N →
      ‖iteratedFDeriv ℝ j (fun u => iteratedFDeriv ℝ n (fun p => F (u,p)) p) u‖≤B)
    (s : Finset (Fin N)) :
    ‖ProductMultilinearBound.sector (iteratedFDeriv ℝ N F (u,p)) s‖≤B := by
  classical
  let j := s.card
  let n := sᶜ.card
  let e : Fin j ⊕ Fin n ≃ Fin N := finSumEquivOfFinset rfl rfl
  have hlen : n+j=N := by
    dsimp [n,j]
    simpa only [Fintype.card_fin] using Finset.card_compl_add_card s
  let π : Equiv.Perm (Fin N) := (finCongr hlen).symm.trans ((orderEquiv n j).symm.trans e)
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro v
  let a : Fin j → E := fun i => (v (e (Sum.inl i))).1
  let b : Fin n → P := fun i => (v (e (Sum.inr i))).2
  let w : Fin N → E × P := s.piecewise (fun i => ((v i).1,0)) (fun i => (0,(v i).2))
  have hvec : w ∘ π = directions n j a b ∘ (finCongr hlen).symm := by
    funext i
    obtain ⟨z,rfl⟩ := ((orderEquiv n j).trans (finCongr hlen)).surjective i
    cases z with
    | inl k =>
      have hk : e (Sum.inl k) ∈ s := s.orderEmbOfFin_mem rfl k
      simp only [Function.comp_apply,π,Equiv.trans_apply,Equiv.symm_apply_apply,
        directions_order,Sum.elim_inl]
      simp [w,hk,a]
    | inr k =>
      have hk : e (Sum.inr k) ∉ s := Finset.mem_compl.mp (sᶜ.orderEmbOfFin_mem rfl k)
      simp only [Function.comp_apply,π,Equiv.trans_apply,Equiv.symm_apply_apply,
        directions_order,Sum.elim_inr]
      simp [w,hk,b]
  have heq : ProductMultilinearBound.sector (iteratedFDeriv ℝ N F (u,p)) s v =
      (iteratedFDeriv ℝ j (fun u => iteratedFDeriv ℝ n (fun p => F (u,p)) p) u a) b := by
    rw [ProductMultilinearBound.sector_apply]
    change iteratedFDeriv ℝ N F (u,p) w = _
    rw [←SmoothIteratedSymmetry.comp_perm hF N (u,p) w π,hvec]
    rw [←cast_apply hlen (u,p) (directions n j a b)]
    exact block_eq hF n j u p a b
  have hprod : (∏ i,‖a i‖)*(∏ i,‖b i‖)≤∏ i,‖v i‖ := by
    calc
      _ ≤ (∏ i,‖v (e (Sum.inl i))‖)*(∏ i,‖v (e (Sum.inr i))‖) := by
        apply mul_le_mul
        · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_fst_le _)
        · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_snd_le _)
        · positivity
        · positivity
      _ = ∏ i : Fin j ⊕ Fin n,‖v (e i)‖ := (Fintype.prod_sum_type (fun i : Fin j ⊕ Fin n => ‖v (e i)‖)).symm
      _ = _ := e.prod_comp (fun i => ‖v i‖)
  rw [heq]
  let M := iteratedFDeriv ℝ j (fun u => iteratedFDeriv ℝ n (fun p => F (u,p)) p) u
  calc
    _ ≤ ‖M a‖ * ∏ i,‖b i‖ := (M a).le_opNorm b
    _ ≤ (‖M‖ * ∏ i,‖a i‖) * ∏ i,‖b i‖ :=
      mul_le_mul_of_nonneg_right (M.le_opNorm a) (by positivity)
    _ = ‖M‖ * ((∏ i,‖a i‖)*(∏ i,‖b i‖)) := by ring
    _ ≤ B * ∏ i,‖v i‖ := mul_le_mul (hm j n (by omega)) hprod (by positivity) hB

/-- Mixed partial operator bounds control the full joint jet, uniformly in both
normed spaces and in the map. -/
theorem norm_joint_le {F : E × P → G} (hF : ContDiff ℝ ∞ F) (N : ℕ)
    (u : E) (p : P) {B : ℝ} (hB : 0≤B)
    (hm : ∀ j n, j+n≤N →
      ‖iteratedFDeriv ℝ j (fun u => iteratedFDeriv ℝ n (fun p => F (u,p)) p) u‖≤B) :
    ‖iteratedFDeriv ℝ N F (u,p)‖≤2^N*B :=
  ProductMultilinearBound.norm_le _ hB (norm_sector_le hF N u p hB hm)

end DirichletWeylBound.ProductMixedJetNorm
