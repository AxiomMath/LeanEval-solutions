module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Lift

/-! # Lifting generation by conjugation at an abelian level (node `rc-liftab`; NS07 Prop 5.1(i))

`N/Z` an abelian chief factor, `Z ≤ Φ(G)`.  A conjugate-lift `(y_j^{a_j})` (`a_j ∈ N`) that does not
generate gives a complement `K` of `N/Z` (as in `card_nongen_lifts_le`); there are at most
`|N/Z|^d` of them (`card_complements_le`), and for fixed `K` the `a_j` with `y_j^{a_j} ∈ K` lie in one
coset of `{n ∈ N | [y_j, n] ∈ Z}` (since `K ∩ y_j N` is a single `Z`-coset). -/

public section

namespace NikolovSegal.RelComm

universe u

variable {G : Type u} [Group G]

open KeyThm

/-- A non-generating tuple that generates modulo `N` gives a complement of `N/Z`. -/
theorem complement_of_nongen [Finite G] {L : ℕ} (N Z : Subgroup G) [N.Normal] [Z.Normal]
    (hZN : Z ≤ N) (hZΦ : Z ≤ frattini G) (hNab : ⁅N, N⁆ ≤ Z)
    (hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N)
    (x : Fin L → G) (hx : Subgroup.closure (Set.range x) ⊔ N = ⊤)
    (hb : Subgroup.closure (Set.range x) ≠ ⊤) :
    Z ≤ Subgroup.closure (Set.range x) ⊔ Z ∧
    (Subgroup.closure (Set.range x) ⊔ Z) ⊓ N = Z ∧
    (Subgroup.closure (Set.range x) ⊔ Z) ⊔ N = ⊤ := by
  set H := Subgroup.closure (Set.range x) with hH
  set K := H ⊔ Z with hK
  have hKN : K ⊔ N = ⊤ := by
    rw [eq_top_iff, ← hx]
    exact sup_le_sup_right le_sup_left _
  have hKtop : K ≠ ⊤ := by
    intro h
    apply hb
    apply frattini_nongenerating
    rw [eq_top_iff, ← h]
    exact sup_le_sup_left hZΦ _
  have hZK : Z ≤ K := le_sup_right
  have hnorm : (K ⊓ N).Normal := by
    constructor
    intro t ht g
    have hg' : g ∈ K ⊔ N := by rw [hKN]; trivial
    obtain ⟨k, hk, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg'
    have hc : n * t * n⁻¹ * t⁻¹ ∈ Z := hNab (Subgroup.commutator_mem_commutator hn ht.2)
    have h3 : n * t * n⁻¹ ∈ K ⊓ N := by
      have := Subgroup.mul_mem _ (le_inf hZK hZN hc) ht
      simpa [mul_assoc] using this
    have e : k * n * t * (k * n)⁻¹ = k * (n * t * n⁻¹) * k⁻¹ := by group
    rw [e]
    exact ⟨K.mul_mem (K.mul_mem hk h3.1) (K.inv_mem hk), ‹N.Normal›.conj_mem _ h3.2 k⟩
  have hK2 : K ⊓ N = Z := by
    rcases hmin (K ⊓ N) hnorm (le_inf hZK hZN) inf_le_right with h | h
    · exact h
    · exfalso
      apply hKtop
      rw [← hKN]
      exact (sup_eq_left.mpr (inf_eq_right.mp h)).symm
  exact ⟨hZK, hK2, hKN⟩

theorem card_nongen_conj_lifts_le [Finite G] {d L : ℕ} (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (N Z : Subgroup G) [N.Normal] [Z.Normal]
    (hZN : Z ≤ N) (hZΦ : Z ≤ frattini G) (hNab : ⁅N, N⁆ ≤ Z)
    (hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N)
    (y : Fin L → G) (hy : Subgroup.closure (Set.range y) ⊔ N = ⊤) :
    Nat.card {a : Fin L → N //
        Subgroup.closure (Set.range fun j => ((a j : G))⁻¹ * y j * (a j : G)) ≠ ⊤} ≤
      Nat.card (N ⧸ Z.subgroupOf N) ^ d *
        ∏ j, Nat.card {n : N // (n : G)⁻¹ * (y j)⁻¹ * (n : G) * y j ∈ Z} := by
  classical
  set P := {K : Subgroup G // Z ≤ K ∧ K ⊓ N = Z ∧ K ⊔ N = ⊤} with hP
  set X : (Fin L → N) → Fin L → G := fun a j => ((a j : G))⁻¹ * y j * (a j : G) with hX
  have hm : ∀ (a : Fin L → N) j, (y j)⁻¹ * X a j ∈ N := by
    intro a j
    have h1 : (y j)⁻¹ * ((a j : G))⁻¹ * y j ∈ N := by
      have := ‹N.Normal›.conj_mem _ (N.inv_mem (a j).2) (y j)⁻¹
      simpa [mul_assoc] using this
    have := N.mul_mem h1 (a j).2
    simpa [hX, mul_assoc] using this
  have hXN : ∀ a : Fin L → N, Subgroup.closure (Set.range (X a)) ⊔ N = ⊤ := by
    intro a
    rw [eq_top_iff, ← hy, sup_le_iff, Subgroup.closure_le]
    refine ⟨?_, le_sup_right⟩
    rintro _ ⟨j, rfl⟩
    have h2 : y j = X a j * ((y j)⁻¹ * X a j)⁻¹ := by simp
    rw [SetLike.mem_coe, h2]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨j, rfl⟩))
      (Subgroup.mem_sup_right (N.inv_mem (hm a j)))
  have hC := fun (a : {a : Fin L → N // Subgroup.closure (Set.range (X a)) ≠ ⊤}) =>
    complement_of_nongen N Z hZN hZΦ hNab hmin (X a.1) (hXN a.1) a.2
  obtain ⟨Kof, hKof⟩ : ∃ Kof : {a : Fin L → N // Subgroup.closure (Set.range (X a)) ≠ ⊤} → P,
      ∀ a, (Kof a).1 = Subgroup.closure (Set.range (X a.1)) ⊔ Z :=
    ⟨fun a => ⟨_, hC a⟩, fun _ => rfl⟩
  let Q : P → Prop := fun K => ∃ a' : Fin L → N, ∀ j, X a' j ∈ K.1
  let a0 : P → Fin L → N := fun K => if h : Q K then h.choose else fun _ => 1
  have ha0 : ∀ K, Q K → ∀ j, X (a0 K) j ∈ K.1 := by
    intro K h
    simp only [a0, dif_pos h]
    exact h.choose_spec
  have hXK : ∀ a j, X a.1 j ∈ (Kof a).1 := by
    intro a j
    rw [hKof]
    exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨j, rfl⟩)
  have hQ : ∀ a, Q (Kof a) := fun a => ⟨a.1, hXK a⟩
  have hmem : ∀ a j, ((a.1 j : G) * ((a0 (Kof a) j : G))⁻¹)⁻¹ * (y j)⁻¹ *
      ((a.1 j : G) * ((a0 (Kof a) j : G))⁻¹) * y j ∈ Z := by
    intro a j
    set n : G := (a.1 j : G)
    set n0 : G := (a0 (Kof a) j : G)
    have h1 := ha0 _ (hQ a) j
    have h2 := hXK a j
    have h3 : (X (a0 (Kof a)) j)⁻¹ * X a.1 j ∈ (Kof a).1 ⊓ N := by
      refine ⟨(Kof a).1.mul_mem ((Kof a).1.inv_mem h1) h2, ?_⟩
      have := N.mul_mem (N.inv_mem (hm (a0 (Kof a)) j)) (hm a.1 j)
      simpa [mul_assoc] using this
    rw [(Kof a).2.2.1] at h3
    have h4 := ‹Z.Normal›.conj_mem _ h3 n0
    have e : (n * n0⁻¹)⁻¹ * (y j)⁻¹ * (n * n0⁻¹) * y j =
        (n0 * ((X (a0 (Kof a)) j)⁻¹ * X a.1 j) * n0⁻¹)⁻¹ := by
      simp only [hX, n, n0]; group
    rw [e]
    exact Z.inv_mem h4
  let C : Fin L → Type u := fun j => {n : N // (n : G)⁻¹ * (y j)⁻¹ * (n : G) * y j ∈ Z}
  let F : {a : Fin L → N // Subgroup.closure (Set.range (X a)) ≠ ⊤} → P × ((j : Fin L) → C j) :=
    fun a => (Kof a, fun j => ⟨a.1 j * (a0 (Kof a) j)⁻¹, hmem a j⟩)
  have inj : Function.Injective F := by
    intro a b h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    apply Subtype.ext
    funext j
    have h3 := congrArg Subtype.val (congrFun h2 j)
    simp only [h1] at h3
    exact mul_right_cancel h3
  have := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_prod, Nat.card_pi] at this
  exact this.trans (Nat.mul_le_mul_right _ (card_complements_le g hg N Z))

end NikolovSegal.RelComm
