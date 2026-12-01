module

public import LeanEval.Ore.Sporadic.J4C.Dfs
public import LeanEval.Ore.Sporadic.CertKitBig.Label

/-!
# J4-3A: non-conjugacy certificates (orders, fixed-point counts, centrality)
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.J4C

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.J4

/-! ### fixed-point counts -/

open Classical in
@[expose] noncomputable def fixCard (g : Perm (Fin 1980)) (e : Nat) : Nat :=
  ((Finset.range 1980).filter fun q => app (g ^ e) q = q).card

theorem fixCard_eq {g g2 y : Perm (Fin 1980)} (hyc : y * g = g2 * y) (e : Nat) :
    fixCard g2 e = fixCard g e := by
  classical
  unfold fixCard
  have hpow : y * g ^ e = g2 ^ e * y := by
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, mul_assoc, ← hyc]
  have key : ∀ q, app y (app (g ^ e) q) = app (g2 ^ e) (app y q) := fun q => by
    have := congrArg (fun z => app z q) hpow
    simpa only [app_mul] using this
  refine Finset.card_bij (fun q _ => app y⁻¹ q) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
    refine ⟨app_lt _ hq.1, ?_⟩
    have h1 := key (app y⁻¹ q)
    rw [app_app_inv] at h1
    exact app_injective y ((h1.trans hq.2).trans (app_app_inv y q).symm)
  · intro a _ b _ h
    have := congrArg (app y) h
    rwa [app_app_inv, app_app_inv] at this
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    refine ⟨app y q, ?_, app_inv_app y q⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨app_lt _ hq.1, ?_⟩
    rw [← key, hq.2]

theorem no_transporter_of_fixCard_ne {Gp : Subgroup (Perm (Fin 1980))} {g g2 : Perm (Fin 1980)}
    (e : Nat) (h : fixCard g e ≠ fixCard g2 e) : ¬ ∃ y ∈ Gp, y * g = g2 * y :=
  fun ⟨y, _, hyc⟩ => h (fixCard_eq hyc e).symm

/-- the kernel-computable fixed-point count of a table -/
@[expose] def fixCnt (T e : Nat) : Nat :=
  ((List.range 1980).filter fun q => iterT T e q == q).length

theorem fixCnt_eq {σ : Perm (Fin 1980)} {T : Nat} (hT : ∀ p < 1980, ap11 T p = app σ p) (e : Nat) :
    fixCnt T e = fixCard σ e := by
  classical
  unfold fixCnt fixCard
  have : ((List.range 1980).filter fun q => iterT T e q == q) =
      ((List.range 1980).filter fun q => decide (app (σ ^ e) q = q)) := by
    apply List.filter_congr
    intro q hq
    rw [List.mem_range] at hq
    rw [iterT_app hT e q hq]
    exact (beq_eq_decide (a := app (σ ^ e) q) (b := q))
  rw [this, ← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  congr 1
  ext q
  simp [List.mem_filter]

/-! ### centrality -/

/-- `σ` commutes with the generators `ρ c1`, `ρ c2` (table form) -/
@[expose] def cenChk (T : Nat) : Bool :=
  (List.range 1980).all fun p =>
    ap11 F1 (ap11 T p) == ap11 T (ap11 F1 p) && ap11 F2 (ap11 T p) == ap11 T (ap11 F2 p)

theorem central_of_gens {σ : Perm (Fin 1980)} {T : Nat} (hT : ∀ p < 1980, ap11 T p = app σ p)
    (h : cenChk T = true) : ∀ y ∈ Gp, y * σ = σ * y := by
  have hc : ∀ p < 1980, ap11 F1 (ap11 T p) = ap11 T (ap11 F1 p) ∧
      ap11 F2 (ap11 T p) = ap11 T (ap11 F2 p) := by
    intro p hp
    rw [cenChk, List.all_eq_true] at h
    have := h p (List.mem_range.2 hp)
    simpa using this
  have g1 : Commute (rho gam1) σ := by
    refine eq_of_app fun p hp => ?_
    have hp1 : ap11 F1 p < 1980 := tab_lt tab_c1 hp
    have hlt : ap11 T p < 1980 := by rw [hT p hp]; exact app_lt _ hp
    have eL : app (rho gam1) (app σ p) = ap11 F1 (ap11 T p) := by
      rw [← hT p hp]; exact app_rho_gam1 hlt
    have eR : app σ (app (rho gam1) p) = ap11 T (ap11 F1 p) := by
      rw [app_rho_gam1 hp, hT _ hp1]
    rw [app_mul, app_mul, eL, eR]
    exact (hc p hp).1
  have g2 : Commute (rho gam2) σ := by
    refine eq_of_app fun p hp => ?_
    have hp1 : ap11 F2 p < 1980 := tab_lt tab_c2 hp
    have hlt : ap11 T p < 1980 := by rw [hT p hp]; exact app_lt _ hp
    have eL : app (rho gam2) (app σ p) = ap11 F2 (ap11 T p) := by
      rw [← hT p hp]; exact app_rho_gam2 hlt
    have eR : app σ (app (rho gam2) p) = ap11 T (ap11 F2 p) := by
      rw [app_rho_gam2 hp, hT _ hp1]
    rw [app_mul, app_mul, eL, eR]
    exact (hc p hp).2
  have key : ∀ (g : J) (hg : g ∈ Gam), Commute (rho ⟨g, hg⟩) σ := by
    intro g hg
    refine Subgroup.closure_induction (p := fun x hx => Commute (rho ⟨x, hx⟩) σ) ?_ ?_ ?_ ?_ hg
    · intro x hx
      rcases hx with rfl | hx
      · exact g1
      · rw [Set.mem_singleton_iff] at hx; subst hx; exact g2
    · have : (⟨1, Subgroup.one_mem _⟩ : Gam) = 1 := rfl
      rw [this, map_one]; exact Commute.one_left _
    · intro x y hx hy ihx ihy
      have : (⟨x * y, Subgroup.mul_mem _ hx hy⟩ : Gam) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [this, map_mul]; exact ihx.mul_left ihy
    · intro x hx ihx
      have : (⟨x⁻¹, Subgroup.inv_mem _ hx⟩ : Gam) = (⟨x, hx⟩ : Gam)⁻¹ := rfl
      rw [this, map_inv]; exact ihx.inv_left
  intro y hy
  obtain ⟨γ, rfl⟩ := MonoidHom.mem_range.1 hy
  exact key γ.1 γ.2

end CFSG.LeanEval.Ore.J4C
