module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Chain
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.Group

/-! # GENS: abstract lemmas for `badProd_core`

* `badProd_of_local`: a normal subgroup `X` such that every nontrivial normal `Y ≤ X` contains a bad
  minimal normal subgroup on which `X` acts innerly is a bad product.
* `not_nonabBig_transport`: `¬ NonabBig` transfers along an equivariant isomorphism.
-/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

theorem normal_inf_centralizer {H : Type u} [Group H] (Y N : Subgroup H) [Y.Normal] [N.Normal] :
    (Y ⊓ Subgroup.centralizer (N : Set H)).Normal := by
  refine ⟨fun c hc g => ⟨Subgroup.Normal.conj_mem inferInstance c hc.1 g, ?_⟩⟩
  show g * c * g⁻¹ ∈ Subgroup.centralizer (N : Set H)
  rw [Subgroup.mem_centralizer_iff]
  intro n hn
  have h1 := Subgroup.mem_centralizer_iff.1 hc.2 (g⁻¹ * n * g) (by
    simpa using Subgroup.Normal.conj_mem inferInstance n hn g⁻¹)
  calc n * (g * c * g⁻¹) = g * ((g⁻¹ * n * g) * c) * g⁻¹ := by group
    _ = g * (c * (g⁻¹ * n * g)) * g⁻¹ := by rw [h1]
    _ = (g * c * g⁻¹) * n := by group

/-- A nonabelian minimal normal subgroup is centerless: two elements acting identically by
conjugation on `M` coincide. -/
theorem eq_of_conj_eq_of_minimal {Q : Type u} [Group Q] (M : Subgroup Q) [M.Normal]
    (hmin : ∀ P : Subgroup Q, P.Normal → P ≤ M → P = ⊥ ∨ P = M) (hnc : ¬ IsMulCommutative M)
    {m m' : Q} (hm : m ∈ M) (hm' : m' ∈ M) (h : ∀ x ∈ M, m * x * m⁻¹ = m' * x * m'⁻¹) :
    m = m' := by
  haveI := normal_inf_centralizer M M
  rcases hmin (M ⊓ Subgroup.centralizer (M : Set Q)) inferInstance inf_le_left with hZ | hZ
  · have hz : m'⁻¹ * m ∈ M ⊓ Subgroup.centralizer (M : Set Q) := by
      refine ⟨M.mul_mem (M.inv_mem hm') hm, ?_⟩
      show m'⁻¹ * m ∈ Subgroup.centralizer (M : Set Q)
      rw [Subgroup.mem_centralizer_iff]
      intro x hx
      have := h x hx
      calc x * (m'⁻¹ * m) = m'⁻¹ * (m' * x * m'⁻¹) * m := by group
        _ = m'⁻¹ * (m * x * m⁻¹) * m := by rw [this]
        _ = m'⁻¹ * m * x := by group
    rw [hZ] at hz
    have : m'⁻¹ * m = 1 := (Subgroup.mem_bot.1 hz)
    calc m = m' * (m'⁻¹ * m) := by group
      _ = m' := by rw [this, mul_one]
  · exfalso
    apply hnc
    refine isMulCommutative_iff.2 fun a b => Subtype.ext ?_
    have : (a : Q) ∈ M ⊓ Subgroup.centralizer (M : Set Q) := by rw [hZ]; exact a.2
    exact (Subgroup.mem_centralizer_iff.1 this.2 b b.2).symm

theorem exists_minimal_normal {H : Type u} [Group H] [Finite H] (Y : Subgroup H) (hY : Y ≠ ⊥)
    [Y.Normal] : ∃ N : Subgroup H, N.Normal ∧ N ≤ Y ∧ N ≠ ⊥ ∧
      ∀ P : Subgroup H, P.Normal → P ≤ N → P = ⊥ ∨ P = N := by
  haveI : Finite (Subgroup H) :=
    Finite.of_injective (fun S : Subgroup H => (S : Set H)) SetLike.coe_injective
  obtain ⟨N, ⟨hNn, hNY, hN0⟩, hmin⟩ := (wellFounded_lt (α := Subgroup H)).has_min
    {N | N.Normal ∧ N ≤ Y ∧ N ≠ ⊥} ⟨Y, inferInstance, le_rfl, hY⟩
  refine ⟨N, hNn, hNY, hN0, fun P hP hPN => ?_⟩
  by_cases hP0 : P = ⊥
  · exact Or.inl hP0
  · right
    by_contra hne
    exact hmin P ⟨hP, hPN.trans hNY, hP0⟩ (lt_of_le_of_ne hPN hne)

theorem badProd_of_local {H : Type u} [Group H] [Finite H] (X : Subgroup H) [X.Normal]
    (h : ∀ Y : Subgroup H, Y.Normal → Y ≤ X → Y ≠ ⊥ → ∃ N : Subgroup H, N.Normal ∧ N ≤ Y ∧
      N ≠ ⊥ ∧ (∀ P : Subgroup H, P.Normal → P ≤ N → P = ⊥ ∨ P = N) ∧ ¬ IsMulCommutative N ∧
      ¬ NonabBig N ∧ ∀ x ∈ X, ∃ m ∈ N, ∀ y ∈ N, x * y * x⁻¹ = m * y * m⁻¹) :
    BadProd X := by
  suffices key : ∀ Y : Subgroup H, Y.Normal → Y ≤ X → BadProd Y from key X inferInstance le_rfl
  haveI : Finite (Subgroup H) :=
    Finite.of_injective (fun S : Subgroup H => (S : Set H)) SetLike.coe_injective
  intro Y
  induction Y using WellFoundedLT.induction with
  | _ Y ih =>
    intro hYn hYX
    by_cases hY : Y = ⊥
    · subst hY
      refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
      simp
    obtain ⟨N, hNn, hNY, hN0, hNmin, hNab, hNbig, hact⟩ := h Y hYn hYX hY
    let C : Subgroup H := Y ⊓ Subgroup.centralizer (N : Set H)
    haveI := hNn
    have hCn : C.Normal := normal_inf_centralizer Y N
    have hCY : C < Y := by
      refine lt_of_le_of_ne inf_le_left fun hCY => hNab ?_
      refine isMulCommutative_iff.2 fun a b => Subtype.ext ?_
      have : (a : H) ∈ C := hCY ▸ hNY a.2
      exact (Subgroup.mem_centralizer_iff.1 this.2 b b.2).symm
    obtain ⟨n, M, hMn, hM0, hMmin, hMab, hMbig, hMinj, hMsup⟩ := ih C hCY hCn
      (inf_le_left.trans hYX)
    have hMC : ∀ i, M i ≤ C := fun i => hMsup ▸ le_iSup M i
    have hne : ∀ i, N ≠ M i := by
      intro i hi
      apply hNab
      refine isMulCommutative_iff.2 fun a b => Subtype.ext ?_
      have : (a : H) ∈ C := hMC i (hi ▸ a.2)
      exact (Subgroup.mem_centralizer_iff.1 this.2 b b.2).symm
    refine ⟨n + 1, Fin.cons N M, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hNn
      · simpa using hMn j
    · intro i; refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hN0
      · simpa using hM0 j
    · intro i; refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hNmin
      · simpa using hMmin j
    · intro i; refine Fin.cases ?_ (fun j => ?_) i
      · exact hNab
      · exact hMab j
    · intro i; refine Fin.cases ?_ (fun j => ?_) i
      · exact hNbig
      · exact hMbig j
    · rw [Fin.cons_injective_iff]
      exact ⟨by rintro ⟨i, hi⟩; exact hne i hi.symm, hMinj⟩
    · apply le_antisymm
      · intro y hy
        obtain ⟨m, hm, hmy⟩ := hact y (hYX hy) |>.imp fun m hm => hm
        have hmY : m ∈ Y := hNY hm
        have hc : m⁻¹ * y ∈ C := by
          refine ⟨Y.mul_mem (Y.inv_mem hmY) hy, ?_⟩
          show m⁻¹ * y ∈ Subgroup.centralizer (N : Set H)
          rw [Subgroup.mem_centralizer_iff]
          intro z hz
          have := hmy z hz
          calc z * (m⁻¹ * y) = m⁻¹ * (m * z * m⁻¹) * y := by group
            _ = m⁻¹ * (y * z * y⁻¹) * y := by rw [this]
            _ = (m⁻¹ * y) * z := by group
        have e : y = m * (m⁻¹ * y) := by group
        rw [e]
        refine Subgroup.mul_mem _ ?_ ?_
        · exact le_iSup (Fin.cons N M : Fin (n + 1) → Subgroup H) 0 (by simpa using hm)
        · have : C ≤ ⨆ i : Fin (n + 1), (Fin.cons N M : Fin (n + 1) → Subgroup H) i := by
            rw [hMsup]
            refine iSup_le fun i => ?_
            exact le_iSup (Fin.cons N M : Fin (n + 1) → Subgroup H) i.succ |>.trans' (by simp)
          exact this hc
      · refine iSup_le fun i => ?_
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hNY
        · simpa using (hMC j).trans inf_le_left

/-- `¬ NonabBig` transfers along an equivariant isomorphism of normal subgroups
(equivariant for two surjections from a common group `Γ`). -/
theorem not_nonabBig_transport {Γ H Q : Type u} [Group Γ] [Group H] [Group Q]
    (πH : Γ →* H) (πQ : Γ →* Q) (hH : Function.Surjective πH)
    (N : Subgroup H) [hNn : N.Normal] (M : Subgroup Q) (φ : N ≃* M)
    (hφ : ∀ (g : Γ) (n : N) (hn : πH g * n * (πH g)⁻¹ ∈ N),
      ((φ ⟨πH g * n * (πH g)⁻¹, hn⟩ : M) : Q) = πQ g * φ n * (πQ g)⁻¹) :
    ¬ NonabBig M → ¬ NonabBig N := by
  intro hM hN
  apply hM
  intro n T hTle hsimple hnonab hcomm hsup hcard hconj
  let θ : M →* H := N.subtype.comp φ.symm.toMonoidHom
  have hinj : Function.Injective θ := fun a b h =>
    φ.symm.injective (Subtype.ext h)
  let T' : Fin n → Subgroup H := fun i => ((T i).subgroupOf M).map θ
  have mem_T' : ∀ i y, y ∈ T' i ↔ ∃ h : y ∈ N, ((φ ⟨y, h⟩ : M) : Q) ∈ T i := by
    intro i y
    simp only [T', Subgroup.mem_map, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨m, hm, rfl⟩
      refine ⟨(φ.symm m).2, ?_⟩
      have : (⟨θ m, (φ.symm m).2⟩ : N) = φ.symm m := rfl
      simpa [this] using hm
    · rintro ⟨h, h2⟩
      refine ⟨φ ⟨y, h⟩, h2, ?_⟩
      simp [θ]
  have hT'N : ∀ i, T' i ≤ N := fun i y hy => ((mem_T' i y).1 hy).1
  let e : ∀ i, T' i ≃* T i := fun i =>
    (Subgroup.equivMapOfInjective ((T i).subgroupOf M) θ hinj).symm.trans
      (Subgroup.subgroupOfEquivOfLe (hTle i))
  refine hN n T' hT'N (fun i => (e i).isSimpleGroup) ?_ ?_ ?_ ?_ ?_
  · intro i hc
    apply hnonab i
    refine isMulCommutative_iff.2 fun a b => ?_
    have := isMulCommutative_iff.1 hc ((e i).symm a) ((e i).symm b)
    simpa using congrArg (e i) this
  · intro i j hij a ha b hb
    obtain ⟨haN, ha'⟩ := (mem_T' i a).1 ha
    obtain ⟨hbN, hb'⟩ := (mem_T' j b).1 hb
    have h1 := hcomm i j hij _ ha' _ hb'
    have h2 : φ (⟨a, haN⟩ * ⟨b, hbN⟩) = φ (⟨b, hbN⟩ * ⟨a, haN⟩) := by
      rw [map_mul, map_mul]; exact Subtype.ext h1
    exact congrArg Subtype.val (φ.injective h2)
  · have h1 : (⨆ i, ((T i).subgroupOf M)) = ⊤ := by
      apply Subgroup.map_injective M.subtype_injective
      rw [Subgroup.map_iSup, Subgroup.map_top, Subgroup.range_subtype]
      exact (iSup_congr fun i => Subgroup.map_subgroupOf_eq_of_le (hTle i)).trans hsup
    show (⨆ i, ((T i).subgroupOf M).map θ) = N
    rw [← Subgroup.map_iSup, h1]
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_top, true_and]
    constructor
    · rintro ⟨m, rfl⟩; exact (φ.symm m).2
    · intro hy; exact ⟨φ ⟨y, hy⟩, by simp [θ]⟩
  · calc Nat.card N = Nat.card M := Nat.card_congr φ.toEquiv
      _ = ∏ i, Nat.card (T i) := hcard
      _ = ∏ i, Nat.card (T' i) :=
          Finset.prod_congr rfl fun i _ => (Nat.card_congr (e i).symm.toEquiv)
  · intro x i
    obtain ⟨g, rfl⟩ := hH x
    obtain ⟨j, hj⟩ := hconj (πQ g) i
    refine ⟨j, ?_⟩
    ext y
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨haN, ha'⟩ := (mem_T' i a).1 ha
      have hyN : πH g * a * (πH g)⁻¹ ∈ N := hNn.conj_mem a haN _
      refine (mem_T' j _).2 ⟨hyN, ?_⟩
      rw [hφ g ⟨a, haN⟩ hyN, ← hj]
      exact ⟨_, ha', rfl⟩
    · intro hy
      obtain ⟨hyN, hy'⟩ := (mem_T' j y).1 hy
      rw [← hj] at hy'
      obtain ⟨t, ht, hty⟩ := hy'
      have haN : (πH g)⁻¹ * y * ((πH g)⁻¹)⁻¹ ∈ N := hNn.conj_mem y hyN _
      have hq := hφ g⁻¹ ⟨y, hyN⟩ (by simpa using haN)
      refine ⟨(πH g)⁻¹ * y * πH g, (mem_T' i _).2 ⟨by simpa using haN, ?_⟩, by group⟩
      have e1 : ((φ ⟨(πH g)⁻¹ * y * πH g, by simpa using haN⟩ : M) : Q) =
          (πQ g)⁻¹ * ((φ ⟨y, hyN⟩ : M) : Q) * πQ g := by
        simpa using hq
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hty
      have : (πQ g)⁻¹ * ((φ ⟨y, hyN⟩ : M) : Q) * πQ g = t := by rw [← hty]; group
      rw [e1, this]
      exact ht

end NikolovSegal.RelComm
