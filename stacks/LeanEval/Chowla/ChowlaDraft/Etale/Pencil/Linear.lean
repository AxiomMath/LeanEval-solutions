module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Linear algebra for the SNC check of the pencil (SS21, Lemma 2.4)

For a finite set `S` of points of a field `k` and `t : ℕ`, let `D = ∏_{α∈S} (X - α)`.
* `evalLM S t : degreeLT k t →ₗ (S → k)`, `h ↦ (h(α))_α`, is surjective iff `|S| ≤ t` (Lagrange).
* Hence `{h ∈ degreeLT t | D ∣ a + h}` is a (nonempty) affine subspace, a translate of
  `ker (evalLM S t)`, of dimension `t - |S|` (`exists_affine_dvd_add`).
* "At infinity": the linear forms `h ↦ h(α)` (`α ∈ S`) and `h ↦ coeff h (t-1)` (the value of the
  boundary divisor `H_∞`) on `degreeLT t` are linearly independent (map `evalTopLM` surjective)
  iff `|S| + 1 ≤ t`, i.e. `H_∞` and the `H_α` meet properly iff `|S| < t`; the `H_α` alone
  (`α ∈ S`) are independent iff `|S| ≤ t`.
-/

@[expose] public section

open Polynomial Module

namespace ChowlaDraft.Pencil

variable {k : Type*} [Field k] [DecidableEq k]

/-- `h ↦ (h(α))_{α ∈ S}` on polynomials of degree `< t`. -/
noncomputable def evalLM (S : Finset k) (t : ℕ) : degreeLT k t →ₗ[k] (S → k) :=
  LinearMap.pi fun α => (Polynomial.leval (α : k)).comp (degreeLT k t).subtype

@[simp] lemma evalLM_apply (S : Finset k) (t : ℕ) (h : degreeLT k t) (α : S) :
    evalLM S t h α = (h : k[X]).eval (α : k) := rfl

/-- `∏_{α∈S}(X-α) ∣ p` iff `p` vanishes on `S`. -/
lemma prod_X_sub_C_dvd_iff (S : Finset k) (p : k[X]) :
    (∏ α ∈ S, (X - C α)) ∣ p ↔ ∀ α ∈ S, p.eval α = 0 := by
  by_cases hp : p = 0
  · subst hp; simp
  · have := Multiset.prod_X_sub_C_dvd_iff_le_roots hp S.val
    have e : (∏ α ∈ S, (X - C α)) = (S.val.map fun a => X - C a).prod := rfl
    rw [e, this, Multiset.le_iff_subset S.nodup]
    constructor
    · intro h α hα
      exact (mem_roots hp).1 (h hα) |> fun x => x
    · intro h α hα
      exact (mem_roots hp).2 (h α hα)

/-- Lagrange: `evalLM S t` is surjective when `|S| ≤ t`. -/
lemma evalLM_surjective (S : Finset k) (t : ℕ) (hS : S.card ≤ t) :
    Function.Surjective (evalLM S t) := by
  intro r
  have hv : Set.InjOn (id : k → k) (S : Set k) := Function.injective_id.injOn
  let r' : k → k := fun a => if h : a ∈ S then r ⟨a, h⟩ else 0
  have hdeg := Lagrange.degree_interpolate_lt (s := S) (v := id) (r := r') hv
  refine ⟨⟨Lagrange.interpolate S id r', ?_⟩, ?_⟩
  · rw [mem_degreeLT]
    exact lt_of_lt_of_le hdeg (by exact_mod_cast hS)
  · funext α
    simp only [evalLM_apply]
    have := Lagrange.eval_interpolate_at_node (s := S) (v := id) r' hv α.2
    simpa [r'] using this

/-- `finrank (degreeLT k t) = t`. -/
lemma finrank_degreeLT (t : ℕ) : finrank k (degreeLT k t) = t := by
  rw [(degreeLTEquiv k t).finrank_eq]; simp

/-- **Lemma 2.4 (codimension).** For `|S| ≤ t`, the set `{h ∈ degreeLT t | ∏_{α∈S}(X-α) ∣ a + h}`
is a translate of the subspace `ker (evalLM S t)`, of dimension `t - |S|`. -/
theorem exists_affine_dvd_add (S : Finset k) (t : ℕ) (hS : S.card ≤ t) (a : k[X]) :
    ∃ h₀ : degreeLT k t, (∀ h : degreeLT k t,
        (∏ α ∈ S, (X - C α)) ∣ a + (h : k[X]) ↔ h - h₀ ∈ LinearMap.ker (evalLM S t)) ∧
      finrank k (LinearMap.ker (evalLM S t)) = t - S.card := by
  obtain ⟨h₀, hh₀⟩ := evalLM_surjective S t hS (fun α => - a.eval (α : k))
  refine ⟨h₀, fun h => ?_, ?_⟩
  · rw [prod_X_sub_C_dvd_iff, LinearMap.mem_ker, map_sub]
    constructor
    · intro H; funext α
      have := H α α.2
      have h2 := congrFun hh₀ α
      simp only [evalLM_apply] at h2
      simp only [Pi.sub_apply, evalLM_apply, Pi.zero_apply]
      simp only [eval_add] at this
      linear_combination this - h2
    · intro H α hα
      have := congrFun H ⟨α, hα⟩
      have h2 := congrFun hh₀ ⟨α, hα⟩
      simp only [Pi.sub_apply, evalLM_apply, Pi.zero_apply] at this h2
      simp only [eval_add]; linear_combination this + h2
  · have := LinearMap.finrank_range_add_finrank_ker (evalLM S t)
    rw [LinearMap.range_eq_top.2 (evalLM_surjective S t hS)] at this
    simp [finrank_degreeLT] at this
    omega

/-- `h ↦ ((h(α))_{α∈S}, coeff h (t-1))`: the `H_α` together with the boundary divisor `H_∞`. -/
noncomputable def evalTopLM (S : Finset k) (t : ℕ) : degreeLT k t →ₗ[k] (Option S → k) :=
  LinearMap.pi fun i => match i with
    | none => (Polynomial.lcoeff k (t - 1)).comp (degreeLT k t).subtype
    | some α => (Polynomial.leval (α : k)).comp (degreeLT k t).subtype

/-- **Lemma 2.4 (at infinity).** The forms `h(α)` (`α∈S`) and `coeff_{t-1} h` are linearly
independent on `degreeLT t` (the map `evalTopLM` is onto) iff `|S| + 1 ≤ t`. -/
theorem evalTopLM_surjective_iff (S : Finset k) (t : ℕ) :
    Function.Surjective (evalTopLM S t) ↔ S.card + 1 ≤ t := by
  constructor
  · intro h
    have := LinearMap.finrank_range_le (evalTopLM S t)
    rw [LinearMap.range_eq_top.2 h] at this
    simp [finrank_degreeLT] at this
    exact this
  · intro hS r
    have hS' : S.card ≤ t := by omega
    obtain ⟨h₁, hh₁⟩ := evalLM_surjective S t hS' (fun α => r (some α))
    set D : k[X] := ∏ α ∈ S, (X - C α) with hD
    have hDm : D.Monic := monic_prod_of_monic _ _ fun α _ => monic_X_sub_C α
    have hDd : D.natDegree = S.card := by
      rw [hD, natDegree_prod_of_monic _ _ fun α _ => monic_X_sub_C α]; simp
    have hDe : ∀ α ∈ S, D.eval α = 0 := fun α hα => by
      simpa using (prod_X_sub_C_dvd_iff S D).1 dvd_rfl α hα
    set m := t - 1 - S.card with hm
    have ht : t - 1 = S.card + m := by omega
    have hDX : D * X ^ m ∈ degreeLT k t := by
      rw [mem_degreeLT]
      have : (D * X ^ m).natDegree = S.card + m := by
        rw [natDegree_mul_X_pow _ hDm.ne_zero, hDd]
      have h0 : D * X ^ m ≠ 0 := mul_ne_zero hDm.ne_zero (pow_ne_zero _ X_ne_zero)
      rw [degree_eq_natDegree h0, this]
      exact_mod_cast (by omega : S.card + m < t)
    have hcoef : (D * X ^ m).coeff (t - 1) = 1 := by
      rw [ht, coeff_mul_X_pow, ← hDd]; exact hDm
    set c : k := r none - (h₁ : k[X]).coeff (t - 1) with hc
    refine ⟨h₁ + c • ⟨D * X ^ m, hDX⟩, ?_⟩
    funext i
    rcases i with _ | α
    · simp [evalTopLM, hcoef, hc]
    · have := congrFun hh₁ α
      simp only [evalLM_apply] at this
      simp only [evalTopLM, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
        Submodule.coe_subtype, leval_apply, Submodule.coe_add, Submodule.coe_smul, eval_add,
        eval_smul, eval_mul, eval_pow, eval_X, smul_eq_mul]
      rw [this, hDe α α.2]; simp

end ChowlaDraft.Pencil
