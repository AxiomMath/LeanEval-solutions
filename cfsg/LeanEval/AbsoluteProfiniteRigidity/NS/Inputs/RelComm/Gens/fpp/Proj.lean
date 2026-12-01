module

public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.GroupTheory.Subgroup.Simple
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.Setup

/-! # Projections onto the factors of an internal direct product (for `onanScott_lite`)

For `N = T₁ × ⋯ × T_m` (internal, `ProdSetup`) we build the isomorphism
`projEquiv : (∀ i, T i) ≃* N` and prove its equivariance under conjugation
(`crd_conj`), used in `OnanScott.lean`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

variable {G : Type u} [Group G] {m : ℕ}

/-- `N` is the internal direct product of the pairwise commuting `T i`. -/
structure ProdSetup (N : Subgroup G) (T : Fin m → Subgroup G) : Prop where
  le : ∀ i, T i ≤ N
  comm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a
  sup : (⨆ i, T i) = N
  card : Nat.card N = ∏ i, Nat.card (T i)

theorem pairwise_commute (T : Fin m → Subgroup G)
    (hc : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a) :
    Pairwise fun i j => ∀ (x : T i) (y : T j), Commute ((T i).subtype x) ((T j).subtype y) :=
  fun i j hij x y => hc i j hij x x.2 y y.2

/-- The multiplication map `∏ T i → G`. -/
noncomputable def prodHom (T : Fin m → Subgroup G)
    (hc : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a) : (∀ i, T i) →* G :=
  MonoidHom.noncommPiCoprod (fun i => (T i).subtype) (pairwise_commute T hc)

theorem prodHom_mulSingle (T : Fin m → Subgroup G)
    (hc : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a) (i : Fin m) (t : T i) :
    prodHom T hc (Pi.mulSingle i t) = t :=
  MonoidHom.noncommPiCoprod_mulSingle (ϕ := fun i => (T i).subtype) (hcomm := pairwise_commute T hc) i t

theorem prodHom_mem (T : Fin m → Subgroup G)
    (hc : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a) (S : Fin m → Subgroup G)
    (x : ∀ i, T i) (hx : ∀ i, (x i : G) ∈ S i) : prodHom T hc x ∈ ⨆ i, S i := by
  rw [prodHom, MonoidHom.noncommPiCoprod_apply]
  exact Subgroup.noncommProd_mem _ _ (fun i _ => Subgroup.mem_iSup_of_mem i (hx i))

theorem prodHom_range (T : Fin m → Subgroup G)
    (hc : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a) :
    (prodHom T hc).range = ⨆ i, T i := by
  rw [prodHom, MonoidHom.noncommPiCoprod_range]
  simp [Subgroup.range_subtype]

variable {N : Subgroup G} {T : Fin m → Subgroup G}

section
variable [Finite G]

theorem ProdSetup.prodHom_mem_N (S : ProdSetup N T) (x : ∀ i, T i) : prodHom T S.comm x ∈ N := by
  have h : prodHom T S.comm x ∈ (prodHom T S.comm).range := ⟨x, rfl⟩
  rwa [prodHom_range, S.sup] at h

theorem ProdSetup.bijective (S : ProdSetup N T) :
    Function.Bijective ((prodHom T S.comm).codRestrict N S.prodHom_mem_N) := by
  have hs : Function.Surjective ((prodHom T S.comm).codRestrict N S.prodHom_mem_N) := by
    rintro ⟨n, hn⟩
    have hn' : n ∈ (prodHom T S.comm).range := by rw [prodHom_range, S.sup]; exact hn
    obtain ⟨x, hx⟩ := hn'

    exact ⟨x, Subtype.ext hx⟩
  refine hs.bijective_of_nat_card_le ?_
  rw [Nat.card_pi, S.card]

/-- `N ≃* ∏ T i`. -/
noncomputable def ProdSetup.equiv (S : ProdSetup N T) : (∀ i, T i) ≃* N :=
  MulEquiv.ofBijective _ S.bijective

theorem ProdSetup.equiv_apply (S : ProdSetup N T) (x : ∀ i, T i) :
    ((S.equiv x : N) : G) = prodHom T S.comm x := rfl

theorem ProdSetup.equiv_single (S : ProdSetup N T) (j : Fin m) (t : T j) :
    S.equiv (Pi.mulSingle j t) = ⟨t, S.le j t.2⟩ :=
  Subtype.ext (prodHom_mulSingle T S.comm j t)

theorem ProdSetup.symm_single (S : ProdSetup N T) (j : Fin m) (t : G) (ht : t ∈ T j) :
    S.equiv.symm ⟨t, S.le j ht⟩ = Pi.mulSingle j ⟨t, ht⟩ := by
  rw [MulEquiv.symm_apply_eq]; exact (S.equiv_single j ⟨t, ht⟩).symm

theorem ProdSetup.mem_iSup (S : ProdSetup N T) (Q : Fin m → Subgroup G) (x : ∀ i, T i)
    (hx : ∀ i, (x i : G) ∈ Q i) : ((S.equiv x : N) : G) ∈ ⨆ i, Q i :=
  prodHom_mem T S.comm Q x hx

theorem ProdSetup.crd_eq_one (S : ProdSetup N T) (i : Fin m) (n : N)
    (hn : (n : G) ∈ ⨆ (j : Fin m) (_ : j ≠ i), T j) : (S.equiv.symm n i : G) = 1 := by
  let Q : Subgroup N := (Pi.evalMonoidHom (fun i => T i) i |>.comp S.equiv.symm.toMonoidHom).ker
  have hle : (⨆ (j : Fin m) (_ : j ≠ i), T j) ≤ Q.map N.subtype := by
    refine iSup_le fun j => iSup_le fun hj t ht => ?_
    refine ⟨⟨t, S.le j ht⟩, ?_, rfl⟩
    refine MonoidHom.mem_ker.2 ?_
    simp [S.symm_single j t ht, Pi.mulSingle_eq_of_ne' hj]
  obtain ⟨q, hq, hqn⟩ := hle hn
  have : q = n := Subtype.ext hqn
  subst this
  have := (MonoidHom.mem_ker.1 hq)
  simpa using congrArg (fun z : T i => (z : G)) this

end

theorem conj_mem_of_map_eq {x : G} {i j : Fin m}
    (h : (T i).map (MulAut.conj x).toMonoidHom = T j) {t : G} (ht : t ∈ T i) :
    x * t * x⁻¹ ∈ T j := by
  rw [← h]; exact ⟨t, ht, by simp⟩

theorem conj_inv_mem_of_map_eq {x : G} {i j : Fin m}
    (h : (T i).map (MulAut.conj x).toMonoidHom = T j) {t : G} (ht : t ∈ T j) :
    x⁻¹ * t * x ∈ T i := by
  rw [← h] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  have : x⁻¹ * (MulEquiv.toMonoidHom (MulAut.conj x)) s * x = s := by
    simp [MulAut.conj_apply, mul_assoc]
  rw [this]; exact hs

theorem idx_iff (hT : Function.Injective T) {x : G} {i i' j j' : Fin m}
    (h1 : (T i).map (MulAut.conj x).toMonoidHom = T j)
    (h2 : (T i').map (MulAut.conj x).toMonoidHom = T j') : i = i' ↔ j = j' := by
  rw [← hT.eq_iff, ← hT.eq_iff, ← h1, ← h2]
  exact (Subgroup.map_injective (f := (MulAut.conj x).toMonoidHom)
    (MulAut.conj x).injective).eq_iff.symm

theorem injective_of_nonab (hnab : ∀ i, ¬ IsMulCommutative (T i))
    (hc : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a) : Function.Injective T := by
  intro i j hij
  by_contra hne
  apply hnab i
  refine ⟨⟨fun a b => ?_⟩⟩
  exact Subtype.ext (hc i j hne a a.2 b (by rw [← hij]; exact b.2))

section
variable [Finite G]

/-- Equivariance of the coordinates under conjugation: if `k` maps `T i` to `T j` then the
`j`-th coordinate of `k n k⁻¹` is the conjugate of the `i`-th coordinate of `n`. -/
theorem ProdSetup.crd_conj [N.Normal] (S : ProdSetup N T) (hT : Function.Injective T) {k : G}
    (hconj : ∀ l, ∃ l', (T l).map (MulAut.conj k).toMonoidHom = T l') {i j : Fin m}
    (hk : (T i).map (MulAut.conj k).toMonoidHom = T j) (x : G) (hx : x ∈ N)
    (hx' : k * x * k⁻¹ ∈ N) :
    (S.equiv.symm ⟨k * x * k⁻¹, hx'⟩ j : G) = k * (S.equiv.symm ⟨x, hx⟩ i : G) * k⁻¹ := by
  have hx0 : x ∈ ⨆ l, T l := S.sup ▸ hx
  revert hx hx'
  refine Subgroup.iSup_induction' T (C := fun x _ => ∀ (hx : x ∈ N) (hx' : k * x * k⁻¹ ∈ N),
    (S.equiv.symm ⟨k * x * k⁻¹, hx'⟩ j : G) = k * (S.equiv.symm ⟨x, hx⟩ i : G) * k⁻¹)
    ?_ ?_ ?_ hx0
  · intro l t ht hx hx'
    obtain ⟨l', hl'⟩ := hconj l
    have e1 := S.symm_single l t ht
    have e2 := S.symm_single l' (k * t * k⁻¹) (conj_mem_of_map_eq hl' ht)
    have e1' : S.equiv.symm ⟨t, hx⟩ = Pi.mulSingle l ⟨t, ht⟩ := e1
    have e2' : S.equiv.symm ⟨k * t * k⁻¹, hx'⟩ = Pi.mulSingle l' ⟨k * t * k⁻¹, _⟩ := e2
    rw [e1', e2']
    by_cases hil : i = l
    · have hjl : j = l' := (idx_iff hT hk hl').1 hil
      subst hil; subst hjl
      simp
    · have hjl : j ≠ l' := fun h => hil ((idx_iff hT hk hl').2 h)
      rw [Pi.mulSingle_eq_of_ne hjl, Pi.mulSingle_eq_of_ne hil]; simp
  · intro hx hx'
    have h1 : (⟨k * 1 * k⁻¹, hx'⟩ : N) = 1 := Subtype.ext (by simp)
    have h2 : (⟨1, hx⟩ : N) = 1 := rfl
    rw [h1, h2]; simp
  · intro x y hx hy ihx ihy hxy hxy'
    have hxN : x ∈ N := S.sup ▸ hx
    have hyN : y ∈ N := S.sup ▸ hy
    have hxN' : k * x * k⁻¹ ∈ N := Subgroup.Normal.conj_mem inferInstance x hxN k
    have hyN' : k * y * k⁻¹ ∈ N := Subgroup.Normal.conj_mem inferInstance y hyN k
    have h1 : (⟨k * (x * y) * k⁻¹, hxy'⟩ : N) = ⟨k * x * k⁻¹, hxN'⟩ * ⟨k * y * k⁻¹, hyN'⟩ :=
      Subtype.ext (by simp [mul_assoc])
    have h2 : (⟨x * y, hxy⟩ : N) = ⟨x, hxN⟩ * ⟨y, hyN⟩ := rfl
    rw [h1, h2, map_mul, map_mul]
    simp only [Pi.mul_apply, Subgroup.coe_mul]
    rw [ihx hxN hxN', ihy hyN hyN']
    group

end

end NikolovSegal.RelComm
