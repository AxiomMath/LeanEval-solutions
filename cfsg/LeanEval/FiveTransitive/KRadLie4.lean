module

public import LeanEval.FiveTransitive.KRadLie3

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

attribute [local instance] commutatorElement

namespace KRadData

variable {τ : Tag} (KD : KRadData τ)

open Classical in
/-- The neighbour of the weight `i` under the Levi root `lev a`. -/
@[expose] noncomputable def nbr (a : Fin KD.N) (i : Fin KD.D.n) : Option (Fin KD.D.n) :=
  if h : ∃ i', KD.D.rad i' = KD.D.rad i + KD.lev a then some h.choose else none

variable {KD}

theorem nbr_some_iff {a : Fin KD.N} {i j : Fin KD.D.n} :
    KD.nbr a i = some j ↔ KD.D.rad j = KD.D.rad i + KD.lev a := by
  classical
  unfold nbr
  by_cases h : ∃ i', KD.D.rad i' = KD.D.rad i + KD.lev a
  · rw [dif_pos h, Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · intro hj
      exact KD.D.rad_injective (h.choose_spec.trans hj.symm)
  · rw [dif_neg h]
    simp only [reduceCtorEq, false_iff]
    exact fun hj => h ⟨j, hj⟩

theorem nbr_none_iff {a : Fin KD.N} {i : Fin KD.D.n} :
    KD.nbr a i = none ↔ ¬ ∃ i', KD.D.rad i' = KD.D.rad i + KD.lev a := by
  classical
  unfold nbr
  by_cases h : ∃ i', KD.D.rad i' = KD.D.rad i + KD.lev a
  · rw [dif_pos h]; simp [h]
  · rw [dif_neg h]; simp [h]

theorem nbr_isSome_iff {a : Fin KD.N} {i : Fin KD.D.n} :
    (KD.nbr a i).isSome ↔ ∃ i', KD.D.rad i' = KD.D.rad i + KD.lev a := by
  rcases h : KD.nbr a i with _ | j
  · rw [nbr_none_iff] at h; simp [h]
  · simp only [Option.isSome_some, true_iff]; exact ⟨j, nbr_some_iff.1 h⟩

open Classical in
/-- The structure constants of `[x_{lev a}, x_{rad i}]`. -/
@[expose] noncomputable def Nc (F : Type) [Field F] (a : Fin KD.N) (i : Fin KD.D.n) : F :=
  if IsRoot τ (KD.lev a + KD.D.rad i) then (commConst τ (KD.lev a) (KD.D.rad i) (1, 1) : F) else 1

theorem Nc_ne_zero {F : Type} [Field F] (a : Fin KD.N) (i : Fin KD.D.n) : KD.Nc F a i ≠ 0 := by
  unfold Nc
  split_ifs with h
  · have hrad : KD.D.rad i ∈ KD.D.radSet := Or.inr ⟨i, rfl⟩
    rcases conj_rpx_cases (F := F) (KD := KD) (KD.lev_isRoot a) (KD.lev_k a) 0 hrad 0 with
      ⟨-, hu, -⟩ | ⟨hn, -⟩
    · rcases hu with hu | hu <;> rw [hu] <;> simp
    · exact (hn h).elim
  · exact one_ne_zero

variable {F : Type} [Field F]

theorem rpx_mem_L0 {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β) (hk : β KD.D.k = 0) (s : F) :
    rpx τ F β s ∈ KD.L0 F := by
  rw [L0_eq_closure]
  exact Subgroup.subset_closure ⟨β, hβ, by rw [KD.hk]; exact hk, s, rfl⟩

/-- The Levi elements `x_{lev a}(s)` inside `K`. -/
@[expose] noncomputable def uK (a : Fin KD.N) (s : F) : KD.K0 F :=
  ⟨rpx τ F (KD.lev a) s, L0_le_K0 (rpx_mem_L0 (KD.lev_isRoot a) (KD.lev_k a) s)⟩

variable [Fintype F]

theorem conjData : HR.ConjData (KD.hrK (F := F)) (fun a s => KD.uK a s) KD.nbr (KD.Nc F) where
  hz a s c := by
    refine Subtype.ext ?_
    exact (rpx_comm_rho (KD.lev_isRoot a) (KD.lev_k a) s c).eq
  hx a s i b := by
    have hrad : KD.D.rad i ∈ KD.D.radSet := Or.inr ⟨i, rfl⟩
    refine Subtype.ext ?_
    change rpx τ F (KD.lev a) s * rpx τ F (KD.D.rad i) b * (rpx τ F (KD.lev a) s)⁻¹ = _
    rcases h : KD.nbr a i with _ | j
    · rcases conj_rpx_cases (F := F) (KD := KD) (KD.lev_isRoot a) (KD.lev_k a) s hrad b with
        ⟨hr, -, -⟩ | ⟨-, e⟩
      · obtain ⟨j, hj⟩ := KD.rad_complete _ hr (by simp [KD.lev_k, KD.D.rad_k])
        exact absurd ⟨j, by rw [hj, add_comm]⟩ (nbr_none_iff.1 h)
      · rw [e]; simp [HR.X, hrK, xKK]; rfl
    · have hj := nbr_some_iff.1 h
      rcases conj_rpx_cases (F := F) (KD := KD) (KD.lev_isRoot a) (KD.lev_k a) s hrad b with
        ⟨hr, -, e⟩ | ⟨hn, -⟩
      · rw [e]
        have hNc : KD.Nc F a i = (commConst τ (KD.lev a) (KD.D.rad i) (1, 1) : F) := by
          unfold Nc; rw [if_pos hr]
        change _ = ((KD.xKK F j (Multiplicative.ofAdd (KD.Nc F a i * s * b)) :
          KD.K0 F) : adjointGroup τ F) * _
        rw [hNc]
        change _ = rpx τ F (KD.D.rad j) _ * rpx τ F (KD.D.rad i) b
        rw [hj, add_comm]
      · exfalso; apply hn
        rw [add_comm, ← hj]; exact KD.D.isRoot_rad j

end KRadData

end CFSG.Applications.LeanEval.FiveTransitive
