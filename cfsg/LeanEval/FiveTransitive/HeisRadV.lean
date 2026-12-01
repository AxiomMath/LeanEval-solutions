module

public import LeanEval.FiveTransitive.HeisRadV1

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open MulAction

attribute [local instance] commutatorElement

namespace HRV

variable {K F I : Type} [Group K] [Field F] [DecidableEq I] {V : I → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] (D : HRV K F I V) [Fintype I]

/-- skew-symmetry of the pairings (`HEq` since `V (par (par i))` is not `V i` on the nose). -/
def Skew : Prop := ∀ i (v : V i) (w : V (D.par i)) (v' : V (D.par (D.par i))), HEq v v' →
  D.b i v w = - D.b (D.par i) w v'

/-- the pairings are automatically skew, since `⁅g, h⁆⁻¹ = ⁅h, g⁆`. -/
theorem skew : D.Skew := by
  intro i v w v' hv
  have hx : ∀ (j : I) (h : j = i) (v' : V j), HEq v v' →
      D.x j (Multiplicative.ofAdd v') = D.x i (Multiplicative.ofAdd v) := by
    intro j h; subst h; intro v' hv; rw [eq_of_heq hv]
  have h1 := D.hcomm i v w
  have h2 := D.hcomm (D.par i) w v'
  rw [hx (D.par (D.par i)) (D.hpar i) v' hv] at h2
  have h3 : ⁅D.x i (Multiplicative.ofAdd v), D.x (D.par i) (Multiplicative.ofAdd w)⁆⁻¹ =
      ⁅D.x (D.par i) (Multiplicative.ofAdd w), D.x i (Multiplicative.ofAdd v)⁆ :=
    commutatorElement_inv _ _
  rw [h1, h2, ← map_inv, ← ofAdd_neg] at h3
  have := Multiplicative.ofAdd.injective (D.hz h3)
  linear_combination -this

theorem B_antisymm (v w : ∀ i, V i) : D.B w v = - D.B v w := by
  unfold B
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (⟨D.par, D.par, D.hpar, D.hpar⟩ : I ≃ I) _ _ ?_
  intro i
  exact D.skew i (w i) (v (D.par i)) (w (D.par (D.par i))) (congr_arg_heq w (D.hpar i).symm)

/-- A nonzero functional `F → ZMod p` killing a proper subgroup gives a nondegenerate reflexive
biadditive form on `∏ V i`, killing the pairs whose `B`-value is in the subgroup. -/
theorem exists_form (hnd : ∀ i (v : V i), v ≠ 0 → ∃ w, D.b i v w ≠ 0)
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) F] (Z0' : AddSubgroup F) (hZ0' : Z0' ≠ ⊤) :
    ∃ β : (∀ i, V i) →+ (∀ i, V i) →+ ZMod p, (∀ v, (∀ w, β v w = 0) → v = 0) ∧
      (∀ v w, β v w = 0 → β w v = 0) ∧ ∀ v w, D.B v w ∈ Z0' → β v w = 0 := by
  classical
  have hlt : AddSubgroup.toZModSubmodule p Z0' < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    apply hZ0'
    rw [eq_top_iff]
    intro c _
    have : c ∈ AddSubgroup.toZModSubmodule p Z0' := by rw [h]; trivial
    exact this
  obtain ⟨l, hl0, hl⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  obtain ⟨u, hu⟩ : ∃ u, l u ≠ 0 := by
    by_contra h
    push Not at h
    exact hl0 (LinearMap.ext h)
  have hker : ∀ c ∈ Z0', l c = 0 := fun c hc => hl (show c ∈ AddSubgroup.toZModSubmodule p Z0' from hc)
  let β1 : (∀ i, V i) → ((∀ i, V i) →+ ZMod p) := fun v => AddMonoidHom.mk' (fun w => l (D.B v w)) (by
      intro w w'; rw [D.B_add_right, map_add])
  have hβ1 : ∀ v v', β1 (v + v') = β1 v + β1 v' := by
    intro v v'
    refine AddMonoidHom.ext fun w => ?_
    simp [β1, D.B_add_left]
  have hβ0 : β1 0 = 0 := by
    refine AddMonoidHom.ext fun w => ?_
    simp [β1, D.B_zero_left]
  let β : (∀ i, V i) →+ (∀ i, V i) →+ ZMod p :=
    { toFun := β1, map_zero' := hβ0, map_add' := hβ1 }
  have hβ : ∀ v w, β v w = l (D.B v w) := fun v w => rfl
  refine ⟨β, ?_, ?_, ?_⟩
  · intro v hv
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨w0, hw0⟩ := hnd i (v i) hi
    have := hv (Pi.single (D.par i) ((u / D.b i (v i) w0) • w0))
    rw [hβ] at this
    have hB : D.B v (Pi.single (D.par i) ((u / D.b i (v i) w0) • w0)) = u := by
      unfold B
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, map_smul, smul_eq_mul]
        field_simp
      · intro k _ hk
        rw [Pi.single_eq_of_ne (fun h => hk (D.par_inj h))]; simp
      · simp
    rw [hB] at this
    exact hu this
  · intro v w h
    rw [hβ] at h ⊢
    rw [D.B_antisymm, map_neg, h]; exact neg_zero
  · intro v w h
    rw [hβ]; exact hker _ h

variable [Fintype F] [Finite K] [∀ i, Finite (V i)]

/-- **Isotropic subgroups are small.** -/
theorem hiso_bound (hcard : Fintype.card F * ∏ i, Nat.card (V i) ≤ Nat.card D.E)
    (hnd : ∀ i (v : V i), v ≠ 0 → ∃ w, D.b i v w ≠ 0)
    (M : ℕ) (hM : M * M = ∏ i, Nat.card (V i))
    (Z0 A : Subgroup K) (hZ0 : Z0 ≤ D.Z) (hZ0ne : Z0 ≠ D.Z)
    (hA : A ≤ D.E) (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ Z0) :
    Nat.card A ≤ M * Nat.card ↥(A ⊓ D.Z) := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists F
  haveI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  let Z0' : AddSubgroup F :=
    { carrier := {c | D.Zc c ∈ Z0}
      zero_mem' := by show D.Zc 0 ∈ Z0; rw [D.Zc_zero]; exact Z0.one_mem
      add_mem' := by
        intro a b ha hb
        show D.Zc (a + b) ∈ Z0
        rw [D.Zc_add]; exact Z0.mul_mem ha hb
      neg_mem' := by
        intro a ha
        show D.Zc (-a) ∈ Z0
        rw [D.Zc_neg]; exact Z0.inv_mem ha }
  have hZ0' : Z0' ≠ ⊤ := by
    intro h
    apply hZ0ne
    refine le_antisymm hZ0 ?_
    intro g hg
    obtain ⟨c, rfl⟩ := D.mem_Z_iff.1 hg
    have : c ∈ Z0' := by rw [h]; trivial
    exact this
  obtain ⟨β, hnd', hrefl, hβ⟩ := D.exists_form hnd (p := p) Z0' hZ0'
  let S : AddSubgroup (∀ i, V i) :=
    { carrier := {v | ∃ a ∈ A, D.f hcard a = v}
      zero_mem' := ⟨1, A.one_mem, D.f_one hcard⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, A.mul_mem ha hb, D.f_mul hcard (hA ha) (hA hb)⟩
      neg_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, A.inv_mem ha, D.f_inv hcard (hA ha)⟩ }
  have hS : ∀ s ∈ S, ∀ s' ∈ S, β s s' = 0 := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    apply hβ
    have h1 := D.comm_formula hcard (hA ha) (hA hb)
    have h2 := hAc a ha b hb
    rw [← commutatorElement_def, h1] at h2
    exact h2
  haveI : Module (ZMod p) (∀ i, V i) := AddCommGroup.zmodModule (fun w => by
    funext k
    show p • w k = 0
    rw [← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul])
  have hiso := iso_card_bound β hnd' hrefl S hS
  have hV : Nat.card (∀ i, V i) = M * M := by
    rw [hM, Nat.card_pi]
  rw [hV] at hiso
  have hS_le : Nat.card S ≤ M := Nat.mul_self_le_mul_self_iff.1 hiso
  -- counting
  let ψ : A →* (∀ i, Multiplicative (V i)) := (D.phi hcard).comp (Subgroup.inclusion hA)
  have hψ : ∀ a : A, (fun i => Multiplicative.toAdd (ψ a i)) = D.f hcard a.1 := by
    intro a
    unfold f
    rw [dif_pos (hA a.2)]
    rfl
  have hcardA := Subgroup.card_ker_mul_card_range ψ
  have hker : Nat.card ψ.ker = Nat.card ↥(A ⊓ D.Z) := by
    have : ψ.ker = (A ⊓ D.Z).subgroupOf A := by
      ext a
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_inf, and_iff_right a.2,
        ← D.f_eq_zero_iff hcard (hA a.2), ← hψ]
      constructor
      · intro h
        funext i
        rw [h]; rfl
      · intro h
        funext i
        exact Multiplicative.toAdd.injective (congrFun h i)
    rw [this]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  have hrange : Nat.card ψ.range = Nat.card S := by
    refine Nat.card_congr (Equiv.subtypeEquiv
      (Equiv.piCongrRight (fun i => (Multiplicative.toAdd : Multiplicative (V i) ≃ V i))) ?_)
    intro u
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.1, a.2, (hψ a).symm⟩
    · rintro ⟨a, ha, h⟩
      refine ⟨⟨a, ha⟩, ?_⟩
      funext i
      apply Multiplicative.toAdd.injective
      have h' : D.f hcard a = (fun i => Multiplicative.toAdd (u i)) := h
      exact (congrFun (hψ ⟨a, ha⟩) i).trans (congrFun h' i)
  rw [hker, hrange] at hcardA
  rw [← hcardA, mul_comm]
  exact Nat.mul_le_mul_right _ hS_le

end HRV

/-- **Root-datum Heisenberg radical, twisted version.**  `E` is generated by a central root group
`Z = z(F)` and root groups `x i (V i)` (`V i` a finite-dimensional `F`-space: the root group of a
σ-orbit of roots, so `V i = F_{q^3}` etc.), with `⁅x i a, x (par i) c⁆ = z (b i a c)` for
`F`-bilinear pairings `b i` nondegenerate on the left, and all other commutators trivial
(skew-symmetry of the `b i` is automatic, `HRV.skew`; `|E| = q ∏ |V i|` is automatic from
nondegeneracy, `HRV.card_E_ge`).  If `∏ |V i| = M²`, `Z` is normal in the faithful finite
permutation group `K`, and each proper subgroup of `Z` has at least as many `K`-conjugates as
elements, then some `K`-orbit has size `≥ q M`. -/
theorem radical_orbit_bound_V {K Ω : Type} [Group K] [Finite K] [MulAction K Ω] [Finite Ω]
    {F : Type} [Field F] [Fintype F] {I : Type} [Fintype I] [DecidableEq I] (par : I → I)
    (hpar : ∀ i, par (par i) = i)
    {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Finite (V i)]
    (x : ∀ i, Multiplicative (V i) →* K) (z : Multiplicative F →* K)
    (hz : Function.Injective z) (b : ∀ i, V i →ₗ[F] V (par i) →ₗ[F] F)
    (hnd : ∀ i (v : V i), v ≠ 0 → ∃ w, b i v w ≠ 0)
    (hcomm : ∀ i (a : V i) (c : V (par i)),
      x i (Multiplicative.ofAdd a) * x (par i) (Multiplicative.ofAdd c) *
        (x i (Multiplicative.ofAdd a))⁻¹ * (x (par i) (Multiplicative.ofAdd c))⁻¹ =
      z (Multiplicative.ofAdd (b i a c)))
    (hcomm' : ∀ i j, j ≠ par i → ∀ (a : V i) (c : V j),
      x i (Multiplicative.ofAdd a) * x j (Multiplicative.ofAdd c) *
        (x i (Multiplicative.ofAdd a))⁻¹ * (x j (Multiplicative.ofAdd c))⁻¹ = 1)
    (hzc : ∀ i a c, Commute (x i a) (z c))
    (E : Subgroup K) (hE : E = Subgroup.closure (Set.range z ∪ ⋃ i, Set.range (x i)))
    [(MonoidHom.range z).Normal]
    (hfaith : ∀ g : K, (∀ y : Ω, g • y = y) → g = 1)
    (hconj : ∀ Z0 : Subgroup K, Z0 ≤ MonoidHom.range z → Z0 ≠ MonoidHom.range z →
      Nat.card Z0 ≤ Nat.card (Set.range fun k : K => Z0.map (MulAut.conj k).toMonoidHom))
    (M : ℕ) (hM : M * M = ∏ i, Nat.card (V i)) :
    ∃ y : Ω, Fintype.card F * M ≤ (MulAction.orbit K y).ncard := by
  classical
  let D : HRV K F I V := ⟨par, hpar, x, z, hz, b, hcomm, hcomm', hzc⟩
  have hED : E = D.E := hE
  subst hED
  have hcard := D.card_E_ge hnd
  have hZ : MonoidHom.range z = D.Z := rfl
  rw [hZ] at hconj
  haveI hN : D.Z.Normal := by rw [← hZ]; infer_instance
  have hZne : D.Z ≠ ⊥ := by
    intro h
    have hmem : z (Multiplicative.ofAdd 1) ∈ D.Z := ⟨_, rfl⟩
    rw [h, Subgroup.mem_bot] at hmem
    have := hz (hmem.trans (map_one z).symm)
    have h3 : (1 : F) = 0 := Multiplicative.ofAdd.injective this
    exact one_ne_zero h3
  have key := heis_orbit_bound (Ω := Ω) D.E D.Z D.Z_le_E (Fintype.card F) M hZne
    (fun g _ h => hfaith g h)
    (by
      rw [mul_assoc, hM]; exact hcard)
    D.hEZ
    (fun e he c hc => by
      have := (D.central e he c hc).eq
      rw [this]; group)
    (fun Z0 hZ0 hZ0ne A hA hAc => D.hiso_bound hcard hnd M hM Z0 A hZ0 hZ0ne hA hAc)
    hconj
  exact key

end CFSG.Applications.LeanEval.FiveTransitive
