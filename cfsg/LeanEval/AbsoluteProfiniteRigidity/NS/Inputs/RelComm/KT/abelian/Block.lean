module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.abelian.Count
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftAb

/-! # One block of the abelian case of the fixed-generator Key Theorem

For a block `u : Fin L → G` (`L = k*m`, `r j = g (σ j)` with every fibre of `σ` of size `k`) whose
directions generate modulo the abelian chief factor `N`, and any `x ∈ N`, there is `a ∈ N^L` with
`c(a·u, r) = x · c(u, r)` and directions of `a·u` generating `G`. -/

@[expose] public section

namespace NikolovSegal.RelComm.AbelianKT

universe u

open NikolovSegal.KeyThm hiding tau
open NikolovSegal.KeyThm.Abelian
open scoped IsMulCommutative

variable {G : Type u} [Group G] (N Z : Subgroup G) [N.Normal] [Z.Normal] [IsMulCommutative N]

/-- the derivative `a ↦ ∏_j [a_j, r_j]^{τ_j}` -/
def Dhom {L : ℕ} (r u : Fin L → G) : (Fin L → N) →* N :=
  piProdHom N fun j => (cN N (tau r u j)).comp (commL N (r j))

theorem cProd_mul_Dhom {L : ℕ} (r u : Fin L → G) (a : Fin L → N) :
    cProd (fun j => (a j : G) * u j) r = ((Dhom N r u a : N) : G) * cProd u r := by
  have h := cProd_mul_left (fun j => (a j : G)) u r
  rw [Dhom, piProdHom_apply, coe_finprod]
  have : (prodFin fun j => ((((cN N (tau r u j)).comp (commL N (r j))) (a j) : N) : G)) =
      prodFin fun j => cj (tc (a j : G) (r j)) (tau r u j) := rfl
  rw [this, ← h]
  group

theorem Dhom_surjective {L : ℕ} (r u : Fin L → G)
    (hy : Subgroup.closure (Set.range fun j => cj (r j) (tau r u j)) ⊔ N = ⊤)
    (hN1 : ⁅N, (⊤ : Subgroup G)⁆ = N) : Function.Surjective (Dhom N r u) := by
  have := gen_comm N (fun j => cj (r j) (tau r u j)) hy hN1 ((Dhom N r u).range.map N.subtype) (by
    intro a ha i
    refine ⟨((cN N (tau r u i)).comp (commL N (r i))) ⟨pconj a (tau r u i)⁻¹, pconj_mem N ha _⟩,
      ⟨Pi.mulSingle i ⟨pconj a (tau r u i)⁻¹, pconj_mem N ha _⟩, piProdHom_mulSingle N _ i _⟩, ?_⟩
    simp only [MonoidHom.comp_apply, coe_cN, coe_commL, Subgroup.coe_subtype]
    simp only [pconj, pcomm, cj, tc]
    group)
  intro n
  obtain ⟨x, ⟨b, rfl⟩, hx⟩ := this n.2
  exact ⟨b, Subtype.ext hx⟩

theorem card_cent_conj [Finite G] (e r' : G) :
    Nat.card {n : N // (n : G)⁻¹ * (cj r' e)⁻¹ * (n : G) * cj r' e ∈ Z} =
      Nat.card {n : N // (n : G)⁻¹ * r'⁻¹ * (n : G) * r' ∈ Z} := by
  apply le_antisymm
  · refine Nat.card_le_card_of_injective (fun n => ⟨cN N e⁻¹ n.1, ?_⟩) ?_
    · have h := pconjZ (Z := Z) n.2 e⁻¹
      simp only [coe_cN, pconj]
      convert h using 1
      simp only [cj, pconj]; group
    · intro a b h
      exact Subtype.ext (cN_injective N _ (congrArg Subtype.val h))
  · refine Nat.card_le_card_of_injective (fun n => ⟨cN N e n.1, ?_⟩) ?_
    · have h := pconjZ (Z := Z) n.2 e
      simp only [coe_cN, pconj]
      convert h using 1
      simp only [cj, pconj]; group
    · intro a b h
      exact Subtype.ext (cN_injective N _ (congrArg Subtype.val h))

/-- the non-generating perturbations are few -/
theorem card_bad_le [Finite G] {L m k : ℕ} (g : Fin m → G) (hg : Subgroup.closure (Set.range g) = ⊤)
    (σ : Fin L → Fin m) (hσ : ∀ i, (Finset.univ.filter fun j => σ j = i).card = k)
    (hZN : Z ≤ N) (hZΦ : Z ≤ frattini G) (hNab : ⁅N, N⁆ ≤ Z)
    (hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N)
    (u : Fin L → G)
    (hy : Subgroup.closure (Set.range fun j => cj (g (σ j)) (tau (fun j => g (σ j)) u j)) ⊔ N = ⊤) :
    Nat.card {a : Fin L → N // Subgroup.closure (Set.range fun j =>
        cj (g (σ j)) (tau (fun j => g (σ j)) (fun j => (a j : G) * u j) j)) ≠ ⊤} ≤
      Nat.card (N ⧸ Z.subgroupOf N) ^ m *
        (∏ i, Nat.card {n : N // (n : G)⁻¹ * (g i)⁻¹ * (n : G) * g i ∈ Z}) ^ k := by
  classical
  set r : Fin L → G := fun j => g (σ j) with hr
  set e : Fin L → G := fun j => u j * hPre r j with he
  set y : Fin L → G := fun j => cj (r j) (e j) with hyd
  have hy' : Subgroup.closure (Set.range y) ⊔ N = ⊤ := by
    have := closure_tau_eq r u
    rw [← hy, this]
  have key := card_nongen_conj_lifts_le g hg N Z hZN hZΦ hNab hmin y hy'
  set B := {a : Fin L → N // Subgroup.closure (Set.range fun j =>
        cj (r j) (tau r (fun j => (a j : G) * u j) j)) ≠ ⊤}
  let ν : (Fin L → N) → Fin L → N := fun a j => cN N (e j) (a j)
  have hcl : ∀ a : Fin L → N, Subgroup.closure (Set.range fun j =>
        cj (r j) (tau r (fun j => (a j : G) * u j) j)) =
      Subgroup.closure (Set.range fun j => ((ν a j : N) : G)⁻¹ * y j * (ν a j : N)) := by
    intro a
    rw [closure_tau_eq]
    congr 2
    funext j
    simp only [ν, coe_cN, pconj, y, cj, e]
    group
  have inj : Function.Injective (fun a : B => (⟨ν a.1, by
      have := a.2
      rwa [hcl] at this⟩ : {n : Fin L → N //
        Subgroup.closure (Set.range fun j => ((n j : N) : G)⁻¹ * y j * (n j : N)) ≠ ⊤})) := by
    intro a b h
    apply Subtype.ext
    funext j
    exact cN_injective N _ (congrFun (congrArg Subtype.val h) j)
  have h1 := (Nat.card_le_card_of_injective _ inj).trans key
  refine h1.trans ?_
  refine Nat.mul_le_mul_left _ (le_of_eq ?_)
  calc ∏ j, Nat.card {n : N // (n : G)⁻¹ * (y j)⁻¹ * (n : G) * y j ∈ Z}
      = ∏ j, Nat.card {n : N // (n : G)⁻¹ * (g (σ j))⁻¹ * (n : G) * g (σ j) ∈ Z} :=
        Finset.prod_congr rfl fun j _ => card_cent_conj N Z (e j) (r j)
    _ = _ := by
        set f : Fin m → ℕ := fun i => Nat.card {n : N // (n : G)⁻¹ * (g i)⁻¹ * (n : G) * g i ∈ Z}
        show ∏ j, f (σ j) = (∏ i, f i) ^ k
        rw [Finset.prod_comp, ← Finset.prod_pow Finset.univ k f]
        calc ∏ b ∈ Finset.univ.image σ, f b ^ (Finset.univ.filter fun a => σ a = b).card
            = ∏ b ∈ Finset.univ.image σ, f b ^ k := Finset.prod_congr rfl fun b _ => by rw [hσ b]
          _ = ∏ b, f b ^ k := Finset.prod_subset (Finset.subset_univ _) fun b _ hb => by
            have h0 := hσ b
            have : (Finset.univ.filter fun j => σ j = b) = ∅ :=
              Finset.filter_eq_empty_iff.2 fun j _ hj =>
                hb (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)
            rw [this] at h0
            simp at h0
            subst h0
            simp

/-- **One block**: solve `c(a·u, r) = x · c(u, r)` with `a ∈ N^L` and directions generating `G`. -/
theorem block_solve [Finite G] {L m k : ℕ} (hk : 2 * m < k) (hL : L = k * m)
    (g : Fin m → G) (hg : Subgroup.closure (Set.range g) = ⊤)
    (σ : Fin L → Fin m) (hσ : ∀ i, (Finset.univ.filter fun j => σ j = i).card = k)
    (hZN : Z ≤ N) (hZΦ : Z ≤ frattini G) (hZne : Z ≠ N)
    (hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N)
    (hZc : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥) (hN1 : ⁅N, (⊤ : Subgroup G)⁆ = N)
    (u : Fin L → G)
    (hy : Subgroup.closure (Set.range fun j => cj (g (σ j)) (tau (fun j => g (σ j)) u j)) ⊔ N = ⊤)
    (x : N) :
    ∃ a : Fin L → N,
      cProd (fun j => (a j : G) * u j) (fun j => g (σ j)) = (x : G) * cProd u (fun j => g (σ j)) ∧
      Subgroup.closure (Set.range fun j =>
        cj (g (σ j)) (tau (fun j => g (σ j)) (fun j => (a j : G) * u j) j)) = ⊤ := by
  classical
  have hNab : ⁅N, N⁆ ≤ Z := by
    refine Subgroup.commutator_le.2 (fun a ha b hb => ?_)
    convert Z.one_mem using 1
    exact commutatorElement_eq_one_iff_mul_comm.2 (N_comm N ha hb)
  let B : Set (Fin L → N) := {a | Subgroup.closure (Set.range fun j =>
        cj (g (σ j)) (tau (fun j => g (σ j)) (fun j => (a j : G) * u j) j)) ≠ ⊤}
  have hBle : Nat.card B ≤ Nat.card (N ⧸ Z.subgroupOf N) ^ m *
      (∏ i, Nat.card {n : N // (n : G)⁻¹ * (g i)⁻¹ * (n : G) * g i ∈ Z}) ^ k :=
    card_bad_le N Z g hg σ hσ hZN hZΦ hNab hmin u hy
  have hG := card_le_card_quot_pow N g hg Z hZN hZc hN1
  have hP := card_prod_cent_le N Z g hg hZN hZne hmin hN1
  have hq2 : 2 ≤ Nat.card (N ⧸ Z.subgroupOf N) := by
    have h0 : (Z.subgroupOf N).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have h1 : (Z.subgroupOf N).index ≠ 1 := by
      intro h
      rw [Subgroup.index_eq_one, Subgroup.subgroupOf_eq_top] at h
      exact hZne (le_antisymm hZN h)
    have : (Z.subgroupOf N).index = Nat.card (N ⧸ Z.subgroupOf N) := rfl
    omega
  have hcount : Nat.card B * Nat.card N < Nat.card (Fin L → N) := by
    have hpi : Nat.card (Fin L → N) = Nat.card N ^ L := by simp [Nat.card_pi]
    rw [hpi]
    exact numeric_count hq2 hG hP hk hL Nat.card_pos hBle
  obtain ⟨a, hφ, hψ⟩ := exists_good_of_count (Dhom N (fun j => g (σ j)) u) (MonoidHom.id _)
    (Dhom_surjective N _ u hy hN1) Function.surjective_id B hcount x
  refine ⟨a, ?_, ?_⟩
  · rw [cProd_mul_Dhom, hφ]
  · by_contra hne
    exact hψ hne

theorem prodFin_head_mul {B : ℕ} (hB : 0 < B) (κ : G) (c : Fin B → G) :
    (prodFin fun b => (if b = ⟨0, hB⟩ then κ else 1) * c b) = κ * prodFin c := by
  obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  unfold prodFin
  rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
  have h0 : (⟨0, hB⟩ : Fin (B' + 1)) = 0 := rfl
  simp only [h0, if_true]
  have : ∀ i : Fin B', (if i.succ = (0 : Fin (B' + 1)) then κ else 1) = 1 := fun i => by
    rw [if_neg (Fin.succ_ne_zero i)]
  simp only [this, one_mul, mul_assoc]

theorem card_fiber_prodEquiv (k m : ℕ) (i : Fin m) :
    (Finset.univ.filter fun j : Fin (k * m) => (finProdFinEquiv.symm j).2 = i).card = k := by
  rw [Finset.card_filter]
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin k × Fin m ≃ Fin (k * m))]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

end NikolovSegal.RelComm.AbelianKT
