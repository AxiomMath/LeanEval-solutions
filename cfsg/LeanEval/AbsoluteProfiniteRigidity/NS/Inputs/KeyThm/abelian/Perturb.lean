module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Lift
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-! # The abelian case of KT*: perturbing `(u 0, z 0)` by elements of the abelian chief factor `N`

All perturbation maps are homomorphisms on `(Fin L → N)²` (`N` abelian), so the counting is
a statement about finite abelian groups (`exists_good_of_count`). -/

@[expose] public section

namespace NikolovSegal.KeyThm.Abelian

universe u v

open NikolovSegal.KeyThm
open scoped IsMulCommutative

section
variable {G : Type u} [Group G]

/-- entries with index `≥ j` replaced by `1` -/
@[expose] def padTo {α : Type*} [One α] {L : ℕ} (j : ℕ) (f : Fin L → α) : Fin L → α :=
  fun l => if l.val < j then f l else 1

/-- prefix product of the commutators -/
@[expose] def pfx {L : ℕ} (u z : Fin L → G) (k : ℕ) : G :=
  ((List.ofFn fun l => pcomm (u l) (z l)).take k).prod

theorem pcomm_one_one : pcomm (1 : G) 1 = 1 := by simp [pcomm]

theorem tau_eq {L : ℕ} (u z : Fin L → G) (j : Fin L) : tau u z j = u j * (pfx u z j)⁻¹ := rfl

theorem take_ofFn_padTo {α : Type*} [One α] {L : ℕ} (c : Fin L → α) {j k : ℕ} (hkj : k ≤ j) :
    (List.ofFn (padTo j c)).take k = (List.ofFn c).take k := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_ofFn, padTo]
    have : i < j := by
      have := h1; simp at this; omega
    simp [this]

theorem ofFn_padTo {α : Type*} [Monoid α] {L : ℕ} (c : Fin L → α) {k : ℕ} (hk : k ≤ L) :
    (List.ofFn (padTo k c)).prod = ((List.ofFn c).take k).prod := by
  have : List.ofFn (padTo k c) = (List.ofFn c).take k ++ List.replicate (L - k) 1 := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_ofFn, padTo]
      have hi : i < L := by simpa using h1
      by_cases h : i < k
      · simp [List.getElem_append, h, hi]
      · have h5 : ¬ i < min k L := by simp; omega
        simp [List.getElem_append, h, h5]
  rw [this, List.prod_append]; simp

theorem pfx_eq_mainProd {L : ℕ} (u z : Fin L → G) {k : ℕ} (hk : k ≤ L) :
    pfx u z k = mainProd (padTo k u) (padTo k z) := by
  unfold pfx mainProd prodFin
  rw [← ofFn_padTo _ hk]
  congr 1
  apply congrArg
  funext l
  simp only [padTo]
  split_ifs <;> simp [pcomm_one_one]

theorem pfx_padTo {L : ℕ} (u z : Fin L → G) {j k : ℕ} (hkj : k ≤ j) :
    pfx (padTo j u) (padTo j z) k = pfx u z k := by
  unfold pfx
  have : (fun l : Fin L => pcomm (padTo j u l) (padTo j z l)) = padTo j (fun l => pcomm (u l) (z l)) := by
    funext l; simp only [padTo]; split_ifs <;> simp [pcomm_one_one]
  rw [this, take_ofFn_padTo _ hkj]
end

section
section Basics

variable {G : Type u} [Group G]

theorem pcomm_mul_right (x b b' : G) : pcomm x (b * b') = pcomm x b' * pconj (pcomm x b) b' := by
  simp only [pcomm, pconj]; group

theorem pcomm_mul_left (a a' x : G) : pcomm (a * a') x = pconj (pcomm a x) a' * pcomm a' x := by
  simp only [pcomm, pconj]; group


variable (N : Subgroup G) [N.Normal] [IsMulCommutative N]

theorem pconj_mem {n : G} (hn : n ∈ N) (w : G) : pconj n w ∈ N := by
  have := Subgroup.Normal.conj_mem inferInstance n hn w⁻¹
  simpa [pconj] using this

theorem pcomm_mem_right {b : G} (hb : b ∈ N) (x : G) : pcomm x b ∈ N := by
  have h1 := pconj_mem N (N.inv_mem hb) x
  have := N.mul_mem h1 hb
  simpa [pcomm, pconj, mul_assoc] using this

theorem pcomm_mem_left {a : G} (ha : a ∈ N) (x : G) : pcomm a x ∈ N := by
  have h1 := pconj_mem N ha x
  have := N.mul_mem (N.inv_mem ha) h1
  simpa [pcomm, pconj, mul_assoc] using this

theorem N_comm {a b : G} (ha : a ∈ N) (hb : b ∈ N) : a * b = b * a :=
  congrArg Subtype.val (mul_comm (⟨a, ha⟩ : N) ⟨b, hb⟩)

theorem pconj_of_mem {m b : G} (hm : m ∈ N) (hb : b ∈ N) : pconj m b = m := by
  simp [pconj, N_comm N hm hb, mul_assoc]

/-- conjugation `n ↦ w⁻¹ n w` on `N`. -/
def cN (w : G) : N →* N where
  toFun n := ⟨pconj (n : G) w, pconj_mem N n.2 w⟩
  map_one' := by ext; simp [pconj]
  map_mul' a b := by ext; simp [pconj, mul_assoc]

@[simp] theorem coe_cN (w : G) (n : N) : ((cN N w n : N) : G) = pconj (n : G) w := rfl

/-- `b ↦ [x, b]` on `N`. -/
def commR (x : G) : N →* N where
  toFun b := ⟨pcomm x (b : G), pcomm_mem_right N b.2 x⟩
  map_one' := by ext; simp [pcomm]
  map_mul' a b := by
    ext
    simp only [Subgroup.coe_mul]
    rw [pcomm_mul_right, pconj_of_mem N (pcomm_mem_right N a.2 x) b.2]
    exact N_comm N (pcomm_mem_right N b.2 x) (pcomm_mem_right N a.2 x)

@[simp] theorem coe_commR (x : G) (n : N) : ((commR N x n : N) : G) = pcomm x (n : G) := rfl

/-- `a ↦ [a, x]` on `N`. -/
def commL (x : G) : N →* N where
  toFun a := ⟨pcomm (a : G) x, pcomm_mem_left N a.2 x⟩
  map_one' := by ext; simp [pcomm]
  map_mul' a b := by
    ext
    simp only [Subgroup.coe_mul]
    rw [pcomm_mul_left, pconj_of_mem N (pcomm_mem_left N a.2 x) b.2]

@[simp] theorem coe_commL (x : G) (n : N) : ((commL N x n : N) : G) = pcomm (n : G) x := rfl

theorem cN_injective (w : G) : Function.Injective (cN N w) := by
  intro a b h
  have := congrArg Subtype.val h
  simp only [coe_cN, pconj] at this
  exact Subtype.ext (by simpa using this)

end Basics
end

section
variable {G : Type u} [Group G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]

/-- `b ↦ ∏ j, h j (b j)` -/
def piProdHom {L : ℕ} (h : Fin L → (N →* N)) : (Fin L → N) →* N where
  toFun b := ∏ j, h j (b j)
  map_one' := by simp
  map_mul' a b := by simp [Finset.prod_mul_distrib]

theorem piProdHom_apply {L : ℕ} (h : Fin L → (N →* N)) (b : Fin L → N) :
    piProdHom N h b = ∏ j, h j (b j) := rfl

theorem coe_finprod {L : ℕ} (f : Fin L → N) : ((∏ j, f j : N) : G) = prodFin fun j => (f j : G) := by
  rw [← List.prod_ofFn]
  have := map_list_prod N.subtype (List.ofFn f)
  simpa [List.map_ofFn, prodFin, Function.comp_def] using this

/-- the trailing product after index `j` -/
def tailP {L : ℕ} (u z : Fin L → G) (j : Fin L) : G :=
  ((List.ofFn fun l => pcomm (u l) (z l)).drop (j + 1)).prod

/-- homomorphism describing the effect of `z ↦ z b` on `mainProd u z` -/
def PhiB {L : ℕ} (u z : Fin L → G) : (Fin L → N) →* N :=
  piProdHom N fun j => (cN N (tailP u z j)).comp (commR N (pconj (u j) (z j)))

theorem mainProd_zb {L : ℕ} (u z : Fin L → G) (b : Fin L → N) :
    mainProd u (fun j => z j * (b j : G)) = mainProd u z * ((PhiB N u z b : N) : G) := by
  rw [mainProd_mul_right, PhiB, piProdHom_apply, coe_finprod]
  rfl
end

section
variable {G : Type u} [Group G]

theorem dir_key (u z P ν b : G) (h : (u * ν⁻¹ * u⁻¹) * b = b * (u * ν⁻¹ * u⁻¹)) :
    pconj (z * b) (u * (P * ν)⁻¹) =
      pconj z (u * P⁻¹) * pconj (pconj (pconj (pconj ν u⁻¹) z) u * ν⁻¹ * pconj b u) P⁻¹ := by
  obtain ⟨e, he⟩ : ∃ e, e = u * ν⁻¹ * u⁻¹ := ⟨_, rfl⟩
  have hν : ν = u⁻¹ * e⁻¹ * u := by rw [he]; group
  rw [← he] at h
  rw [hν]
  have hL : pconj (z * b) (u * (P * (u⁻¹ * e⁻¹ * u))⁻¹) =
      (P * u⁻¹ * e⁻¹) * (z * (b * e)) * (u * P⁻¹) := by simp only [pconj]; group
  have hR : pconj z (u * P⁻¹) * pconj (pconj (pconj (pconj (u⁻¹ * e⁻¹ * u) u⁻¹) z) u * (u⁻¹ * e⁻¹ * u)⁻¹ * pconj b u) P⁻¹ =
      (P * u⁻¹ * e⁻¹) * (z * (e * b)) * (u * P⁻¹) := by simp only [pconj]; group
  rw [hL, hR, h]
end

section
variable {G : Type u} [Group G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]

/-- truncation of an `N`-tuple -/
def padHom {L : ℕ} (j : ℕ) : (Fin L → N) →* (Fin L → N) where
  toFun b := padTo j b
  map_one' := by funext l; simp [padTo]
  map_mul' a b := by funext l; simp only [padTo, Pi.mul_apply]; split_ifs <;> simp

/-- `b ↦ b j` -/
def evalHom {L : ℕ} (j : Fin L) : (Fin L → N) →* N := Pi.evalMonoidHom (fun _ => N) j

theorem evalHom_apply {L : ℕ} (j : Fin L) (b : Fin L → N) : evalHom N j b = b j := rfl

/-- the prefix correction `ν_j(b)` caused by `z ↦ z b` -/
def nuHom {L : ℕ} (u z : Fin L → G) (j : ℕ) : (Fin L → N) →* N :=
  (PhiB N (padTo j u) (padTo j z)).comp (padHom N j)

theorem pfx_zb {L : ℕ} (u z : Fin L → G) (b : Fin L → N) {j : ℕ} (hj : j ≤ L) :
    pfx u (fun l => z l * (b l : G)) j = pfx u z j * ((nuHom N u z j b : N) : G) := by
  rw [pfx_eq_mainProd _ _ hj, pfx_eq_mainProd _ _ hj]
  have : padTo j (fun l => z l * (b l : G)) = fun l => padTo j z l * ((padTo j b l : N) : G) := by
    funext l; simp only [padTo]; split_ifs <;> simp
  rw [this, mainProd_zb]
  rfl

/-- the effect of `z ↦ z b` on the `j`-th direction element -/
def PsiJ {L : ℕ} (u z : Fin L → G) (j : Fin L) : (Fin L → N) →* N :=
  (cN N (pfx u z j)⁻¹).comp
    (((cN N (u j)).comp ((cN N (z j)).comp ((cN N (u j)⁻¹).comp (nuHom N u z j)))) *
      (nuHom N u z j)⁻¹ * ((cN N (u j)).comp (evalHom N j)))

theorem dirElt_zb {L : ℕ} (u z : Fin L → G) (b : Fin L → N) (j : Fin L) :
    dirElt u (fun l => z l * (b l : G)) j = dirElt u z j * ((PsiJ N u z j b : N) : G) := by
  have hj : j.val ≤ L := j.2.le
  have h1 : pfx u (fun l => z l * (b l : G)) j = pfx u z j * ((nuHom N u z j b : N) : G) :=
    pfx_zb N u z b hj
  have hν : ((nuHom N u z j b : N) : G) ∈ N := (nuHom N u z j b).2
  have hb : (b j : G) ∈ N := (b j).2
  have hc : (u j * ((nuHom N u z j b : N) : G)⁻¹ * (u j)⁻¹) * (b j : G) =
      (b j : G) * (u j * ((nuHom N u z j b : N) : G)⁻¹ * (u j)⁻¹) := by
    apply N_comm N _ hb
    have := pconj_mem N (N.inv_mem hν) (u j)⁻¹
    simpa [pconj, mul_assoc] using this
  have := dir_key (u j) (z j) (pfx u z j) _ _ hc
  unfold dirElt
  rw [tau_eq, tau_eq, h1, this]
  congr 1

/-- the effect of `z ↦ z b` on all direction elements -/
def Psi {L : ℕ} (u z : Fin L → G) : (Fin L → N) →* (Fin L → N) :=
  Pi.monoidHom fun j => PsiJ N u z j

theorem Psi_apply {L : ℕ} (u z : Fin L → G) (b : Fin L → N) (j : Fin L) :
    Psi N u z b j = PsiJ N u z j b := rfl

theorem Psi_injective {L : ℕ} (u z : Fin L → G) : Function.Injective (Psi N u z) := by
  rw [injective_iff_map_eq_one]
  intro b hb
  have key : ∀ k : ℕ, ∀ j : Fin L, j.val = k → b j = 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j hjk
      have hpad : padHom N j.val b = 1 := by
        funext l
        simp only [padHom, MonoidHom.coe_mk, OneHom.coe_mk, padTo, Pi.one_apply]
        split_ifs with hl
        · exact ih l.val (by omega) l rfl
        · rfl
      have hnu : nuHom N u z j.val b = 1 := by
        simp only [nuHom, MonoidHom.comp_apply, hpad, map_one]
      have h := congrFun hb j
      rw [Psi_apply] at h
      simp only [PsiJ, MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, hnu,
        map_one, inv_one, one_mul, mul_one, evalHom_apply, Pi.one_apply] at h
      have h2 := (map_eq_one_iff _ (cN_injective N _)).1 h
      exact (map_eq_one_iff _ (cN_injective N _)).1 h2
  funext j
  exact key _ j rfl

theorem Psi_surjective [Finite G] {L : ℕ} (u z : Fin L → G) : Function.Surjective (Psi N u z) :=
  Finite.surjective_of_injective (Psi_injective N u z)
end

section
variable {G : Type u} [Group G]

theorem dir_key2 (z u P A ā : G) :
    pconj z (pconj ā (u * P⁻¹)⁻¹ * u * (A * P)⁻¹) =
      pconj z (u * P⁻¹) * pcomm (pconj z (u * P⁻¹)) (ā * A⁻¹) := by
  simp only [pconj, pcomm]; group

theorem tau_padTo {L : ℕ} (u z : Fin L → G) {j : ℕ} (l : Fin L) (hl : l.val < j) :
    tau (padTo j u) (padTo j z) l = tau u z l := by
  rw [tau_eq, tau_eq, pfx_padTo _ _ hl.le]
  simp [padTo, hl]

theorem dirElt_padTo {L : ℕ} (u z : Fin L → G) {j : ℕ} (l : Fin L) (hl : l.val < j) :
    dirElt (padTo j u) (padTo j z) l = dirElt u z l := by
  unfold dirElt
  rw [tau_padTo _ _ l hl]
  simp [padTo, hl]

variable (N : Subgroup G) [N.Normal] [IsMulCommutative N]

/-- the `N`-valued perturbation of `u` corresponding to `ā` -/
def aOf {L : ℕ} (u z : Fin L → G) (ā : Fin L → N) (j : Fin L) : G :=
  pconj (ā j : G) (tau u z j)⁻¹

theorem aOf_mem {L : ℕ} (u z : Fin L → G) (ā : Fin L → N) (j : Fin L) : aOf N u z ā j ∈ N :=
  pconj_mem N (ā j).2 _

/-- `ā ↦ ∏ [ā_j, y_j]` -/
def FF {L : ℕ} (u z : Fin L → G) : (Fin L → N) →* N :=
  piProdHom N fun j => commL N (dirElt u z j)

theorem mainProd_ustep {L : ℕ} (u z : Fin L → G) (ā : Fin L → N) :
    mainProd (fun j => aOf N u z ā j * u j) z = ((FF N u z ā : N) : G) * mainProd u z := by
  rw [mainProd_mul_left, FF, piProdHom_apply, coe_finprod]
  congr 2
  funext j
  simp [aOf, pconj, mul_assoc]

/-- effect of the `u`-perturbation on the `j`-th direction element -/
def ChiJ {L : ℕ} (u z : Fin L → G) (j : Fin L) : (Fin L → N) →* N :=
  (commR N (dirElt u z j)).comp (evalHom N j * ((FF N u z).comp (padHom N j))⁻¹)

theorem pfx_ustep {L : ℕ} (u z : Fin L → G) (ā : Fin L → N) {j : ℕ} (hj : j ≤ L) :
    pfx (fun l => aOf N u z ā l * u l) z j = ((FF N u z (padHom N j ā) : N) : G) * pfx u z j := by
  rw [pfx_eq_mainProd _ _ hj, pfx_eq_mainProd _ _ hj]
  have : padTo j (fun l => aOf N u z ā l * u l) = fun l => padTo j (aOf N u z ā) l * padTo j u l := by
    funext l; simp only [padTo]; split_ifs <;> simp
  rw [this, mainProd_mul_left, FF, piProdHom_apply, coe_finprod]
  congr 2
  funext l
  by_cases hl : l.val < j
  · simp only [padHom, MonoidHom.coe_mk, OneHom.coe_mk, padTo, hl, if_true, MonoidHom.coe_comp,
      Function.comp_apply, coe_commL]
    rw [tau_padTo _ _ l hl, dirElt_padTo _ _ l hl]
    simp only [aOf]
    congr 1
    simp only [pconj]; group
  · simp [padHom, padTo, hl, pcomm, pconj]

theorem dirElt_ustep {L : ℕ} (u z : Fin L → G) (ā : Fin L → N) (j : Fin L) :
    dirElt (fun l => aOf N u z ā l * u l) z j = dirElt u z j * ((ChiJ N u z j ā : N) : G) := by
  have hj : j.val ≤ L := j.2.le
  have h1 := pfx_ustep N u z ā hj
  have := dir_key2 (z j) (u j) (pfx u z j) ((FF N u z (padHom N j ā) : N) : G) (ā j : G)
  unfold dirElt
  rw [tau_eq, h1]
  unfold aOf
  rw [tau_eq u z j]
  rw [this]
  congr 1
end

section
variable {G : Type u} [Group G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]

theorem pcomm_eq_one_of_mem {a b : G} (ha : a ∈ N) (hb : b ∈ N) : pcomm a b = 1 := by
  have := N_comm N ha hb
  simp only [pcomm]
  calc a⁻¹ * b⁻¹ * a * b = a⁻¹ * b⁻¹ * (b * a) := by rw [mul_assoc (a⁻¹ * b⁻¹), ← this]
    _ = 1 := by group

theorem commL_mul_mem (y n : G) (hn : n ∈ N) : commL N (y * n) = commL N y := by
  ext a
  simp only [coe_commL]
  rw [pcomm_mul_right, pcomm_eq_one_of_mem N a.2 hn, one_mul,
    pconj_of_mem N (pcomm_mem_left N a.2 y) hn]

theorem commR_mul_mem (y n : G) (hn : n ∈ N) : commR N (y * n) = commR N y := by
  ext a
  simp only [coe_commR]
  rw [pcomm_mul_left, pcomm_eq_one_of_mem N hn a.2, mul_one,
    pconj_of_mem N (pcomm_mem_right N a.2 y) hn]

theorem FF_zb {L : ℕ} (u z : Fin L → G) (b : Fin L → N) :
    FF N u (fun j => z j * (b j : G)) = FF N u z := by
  unfold FF
  congr 1
  funext j
  rw [dirElt_zb N u z b j]
  exact commL_mul_mem N _ _ (PsiJ N u z j b).2

theorem ChiJ_zb {L : ℕ} (u z : Fin L → G) (b : Fin L → N) (j : Fin L) :
    ChiJ N u (fun j => z j * (b j : G)) j = ChiJ N u z j := by
  unfold ChiJ
  rw [FF_zb, dirElt_zb N u z b j, commR_mul_mem N _ _ (PsiJ N u z j b).2]

/-- the value map of the two-step perturbation -/
def phiHom {L : ℕ} (u z : Fin L → G) : ((Fin L → N) × (Fin L → N)) →* N :=
  (((cN N (mainProd u z)).comp (FF N u z)).comp (MonoidHom.fst _ _)) *
    (PhiB N u z).comp (MonoidHom.snd _ _)

/-- the direction map of the two-step perturbation -/
def psiHom {L : ℕ} (u z : Fin L → G) : ((Fin L → N) × (Fin L → N)) →* (Fin L → N) :=
  ((Psi N u z).comp (MonoidHom.snd _ _)) * ((Pi.monoidHom (ChiJ N u z)).comp (MonoidHom.fst _ _))

theorem twostep_val {L : ℕ} (u z : Fin L → G) (ā b : Fin L → N) :
    mainProd (fun j => aOf N u (fun j => z j * (b j : G)) ā j * u j) (fun j => z j * (b j : G)) =
      mainProd u z * ((phiHom N u z (ā, b) : N) : G) := by
  rw [mainProd_ustep, FF_zb, mainProd_zb]
  simp only [phiHom, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.coe_fst,
    MonoidHom.coe_snd, Subgroup.coe_mul, coe_cN, pconj]
  group

theorem twostep_dir {L : ℕ} (u z : Fin L → G) (ā b : Fin L → N) (j : Fin L) :
    dirElt (fun j => aOf N u (fun j => z j * (b j : G)) ā j * u j) (fun j => z j * (b j : G)) j =
      dirElt u z j * ((psiHom N u z (ā, b) j : N) : G) := by
  rw [dirElt_ustep, ChiJ_zb, dirElt_zb]
  simp only [psiHom, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.coe_fst,
    MonoidHom.coe_snd, Pi.mul_apply, Subgroup.coe_mul, Psi_apply, Pi.monoidHom_apply]
  rw [mul_assoc]; rfl
end

section
/-- counting lemma -/
theorem exists_good_of_count {Ω Y X : Type*} [Group Ω] [Group Y] [Group X] [Finite Ω] [Finite Y]
    [Finite X] (φ : Ω →* X) (ψ : Ω →* Y) (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (B : Set Y) (hB : Nat.card B * Nat.card X < Nat.card Y) (x : X) :
    ∃ ω, φ ω = x ∧ ψ ω ∉ B := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ω0, hω0⟩ := hφ x
  let K' := φ.ker.map ψ
  have hmem : ∀ κ : K', ψ ω0 * (κ : Y) ∈ B := by
    rintro ⟨κ, k, hk, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker] at hk
    have := hcon (ω0 * k) (by simp [hk, hω0])
    simpa using this
  have hinj : Function.Injective (fun κ : K' => (⟨ψ ω0 * κ, hmem κ⟩ : B)) := by
    intro a b h
    have := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel this)
  have h1 : Nat.card K' ≤ Nat.card B := Nat.card_le_card_of_injective _ hinj
  have h2 : K'.index ∣ φ.ker.index := Subgroup.index_map_dvd _ hψ
  have h3 : φ.ker.index = Nat.card X := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hφ]
    simp
  have hXpos : 0 < Nat.card X := Nat.card_pos
  have h4 : K'.index ≤ Nat.card X := by
    rw [h3] at h2
    exact Nat.le_of_dvd hXpos h2
  have h5 := Subgroup.index_mul_card K'
  have : Nat.card Y ≤ Nat.card X * Nat.card B := by
    rw [← h5]
    exact Nat.mul_le_mul h4 h1
  nlinarith
end

section
variable {G : Type u} [Group G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]

theorem pcomm_mul_mid (a v w : G) : pcomm a (v * w) = pcomm a v * pcomm (pconj a v) w := by
  simp only [pcomm, pconj]; group

theorem pcomm_inv_right (a w : G) : pcomm a w⁻¹ = (pcomm (pconj a w⁻¹) w)⁻¹ := by
  simp only [pcomm, pconj]; group

/-- if `s` generates `G` modulo `N` and `S` contains the commutators `[a, s i]`, then `N ≤ S` -/
theorem gen_comm {ι : Type*} (s : ι → G) (hs : Subgroup.closure (Set.range s) ⊔ N = ⊤)
    (hN1 : ⁅N, (⊤ : Subgroup G)⁆ = N) (S : Subgroup G)
    (hS : ∀ a ∈ N, ∀ i, pcomm a (s i) ∈ S) : N ≤ S := by
  let T : Subgroup G :=
    { carrier := {w | ∀ a ∈ N, pcomm a w ∈ S}
      one_mem' := by intro a ha; simpa [pcomm] using S.one_mem
      mul_mem' := by
        intro v w hv hw a ha
        rw [pcomm_mul_mid]
        exact S.mul_mem (hv a ha) (hw _ (pconj_mem N ha v))
      inv_mem' := by
        intro w hw a ha
        rw [pcomm_inv_right]
        exact S.inv_mem (hw _ (pconj_mem N ha _)) }
  have hT : T = ⊤ := by
    rw [eq_top_iff, ← hs]
    apply sup_le
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact fun a ha => hS a ha i
    · intro n hn a ha
      rw [pcomm_eq_one_of_mem N ha hn]
      exact S.one_mem
  rw [← hN1, Subgroup.commutator_def, Subgroup.closure_le]
  rintro _ ⟨g1, hg1, g2, hg2, rfl⟩
  have : g2⁻¹ ∈ T := by rw [hT]; trivial
  have h := this g1⁻¹ (N.inv_mem hg1)
  convert h using 1
  simp [pcomm, commutatorElement_def]

theorem FF_apply_mulSingle {L : ℕ} (u z : Fin L → G) (i : Fin L) (a : N) :
    FF N u z (Pi.mulSingle i a) = commL N (dirElt u z i) a := by
  rw [FF, piProdHom_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.mulSingle_eq_of_ne hj]
  · simp

theorem FF_surjective {L : ℕ} (u z : Fin L → G) (hy : Subgroup.closure (Set.range (dirElt u z)) ⊔ N = ⊤)
    (hN1 : ⁅N, (⊤ : Subgroup G)⁆ = N) : Function.Surjective (FF N u z) := by
  have := gen_comm N (dirElt u z) hy hN1 ((FF N u z).range.map N.subtype) (by
    intro a ha i
    refine ⟨commL N (dirElt u z i) ⟨a, ha⟩, ⟨Pi.mulSingle i ⟨a, ha⟩, FF_apply_mulSingle N u z i _⟩, rfl⟩)
  intro n
  obtain ⟨x, ⟨b, rfl⟩, hx⟩ := this n.2
  exact ⟨b, Subtype.ext hx⟩

theorem phiHom_surjective {L : ℕ} (u z : Fin L → G)
    (hy : Subgroup.closure (Set.range (dirElt u z)) ⊔ N = ⊤) (hN1 : ⁅N, (⊤ : Subgroup G)⁆ = N) :
    Function.Surjective (phiHom N u z) := by
  intro m
  obtain ⟨ā, hā⟩ := FF_surjective N u z hy hN1 (cN N (mainProd u z)⁻¹ m)
  refine ⟨(ā, 1), ?_⟩
  simp only [phiHom, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.coe_fst,
    MonoidHom.coe_snd, map_one, mul_one, hā]
  ext
  simp [pconj]
  group

theorem psiHom_surjective [Finite G] {L : ℕ} (u z : Fin L → G) :
    Function.Surjective (psiHom N u z) := by
  intro c
  obtain ⟨b, hb⟩ := Psi_surjective N u z c
  refine ⟨(1, b), ?_⟩
  simp [psiHom, hb]
end

section
variable {G : Type u} [Group G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]

theorem piProdHom_mulSingle {L : ℕ} (h : Fin L → (N →* N)) (i : Fin L) (a : N) :
    piProdHom N h (Pi.mulSingle i a) = h i a := by
  rw [piProdHom_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.mulSingle_eq_of_ne hj]
  · simp

/-- `N` is generated as a group by `d` commutator families: `|N| ≤ |N/Z|^d` -/
theorem card_le_card_quot_pow [Finite G] {d : ℕ} (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (Z : Subgroup G) [Z.Normal]
    (hZN : Z ≤ N) (hZc : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥) (hN1 : ⁅N, (⊤ : Subgroup G)⁆ = N) :
    Nat.card N ≤ Nat.card (N ⧸ Z.subgroupOf N) ^ d := by
  let Θ : (Fin d → N) →* N := piProdHom N fun i => commL N (g i)
  have hΘ : Function.Surjective Θ := by
    have := gen_comm N g (by rw [hg]; simp) hN1 (Θ.range.map N.subtype) (by
      intro a ha i
      exact ⟨commL N (g i) ⟨a, ha⟩, ⟨Pi.mulSingle i ⟨a, ha⟩, piProdHom_mulSingle N _ i _⟩, rfl⟩)
    intro n
    obtain ⟨x, ⟨b, rfl⟩, hx⟩ := this n.2
    exact ⟨b, Subtype.ext hx⟩
  have hinv : ∀ b c : Fin d → N, (∀ i, (b i)⁻¹ * c i ∈ Z.subgroupOf N) → Θ b = Θ c := by
    intro b c h
    have hc : c = b * (b⁻¹ * c) := by simp
    have hζ : Θ (b⁻¹ * c) = 1 := by
      rw [show Θ = piProdHom N fun i => commL N (g i) from rfl, piProdHom_apply]
      apply Finset.prod_eq_one
      intro i _
      have hzi : (((b⁻¹ * c) i : N) : G) ∈ Z := h i
      have := Subgroup.commutator_mem_commutator hzi (Subgroup.mem_top (g i))
      rw [hZc, Subgroup.mem_bot] at this
      have hcm := commutatorElement_eq_one_iff_mul_comm.1 this
      ext
      simp only [coe_commL, Subgroup.coe_one]
      simp only [pcomm]
      calc _ = (((b⁻¹ * c) i : N) : G)⁻¹ * (g i)⁻¹ * (((b⁻¹ * c) i : N) * g i) := by group
        _ = 1 := by rw [hcm]; group
    rw [hc, map_mul, hζ, mul_one]
  have hsurj : Function.Surjective (fun m : Fin d → N ⧸ Z.subgroupOf N =>
      Θ (fun i => (m i).out)) := by
    intro n
    obtain ⟨b, rfl⟩ := hΘ n
    refine ⟨fun i => (b i : N ⧸ Z.subgroupOf N), ?_⟩
    apply hinv
    intro i
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Z.subgroupOf N) (b i)
    simp [hh]
  calc Nat.card N ≤ Nat.card (Fin d → N ⧸ Z.subgroupOf N) := Nat.card_le_card_of_surjective _ hsurj
    _ = _ := by simp [Nat.card_pi]
end

section
variable {G : Type u} [Group G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]

theorem solve_tuple [Finite G] {d L : ℕ} (hL : 2 * d < L) (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (Z : Subgroup G) [Z.Normal]
    (hZN : Z ≤ N) (hZΦ : Z ≤ frattini G) (hZne : Z ≠ N)
    (hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N)
    (hZc : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥) (hN1 : ⁅N, (⊤ : Subgroup G)⁆ = N)
    (u z : Fin L → G) (hy : Subgroup.closure (Set.range (dirElt u z)) ⊔ N = ⊤) (m : N) :
    ∃ ā b : Fin L → N,
      mainProd (fun j => aOf N u (fun j => z j * (b j : G)) ā j * u j) (fun j => z j * (b j : G)) =
        mainProd u z * (m : G) ∧
      Subgroup.closure (Set.range (dirElt (fun j => aOf N u (fun j => z j * (b j : G)) ā j * u j)
        (fun j => z j * (b j : G)))) = ⊤ := by
  have hNab : ⁅N, N⁆ ≤ Z := by
    refine Subgroup.commutator_le.2 (fun a ha b hb => ?_)
    convert Z.one_mem using 1
    exact commutatorElement_eq_one_iff_mul_comm.2 (N_comm N ha hb)
  let B : Set (Fin L → N) :=
    {c | Subgroup.closure (Set.range fun j => dirElt u z j * (c j : G)) ≠ ⊤}
  have hBle : Nat.card B ≤ Nat.card (N ⧸ Z.subgroupOf N) ^ d * Nat.card Z ^ L :=
    card_nongen_lifts_le g hg N Z hZN hZΦ hNab hmin (dirElt u z) hy
  have hG := card_le_card_quot_pow N g hg Z hZN hZc hN1
  have hZcard : Nat.card (Z.subgroupOf N) = Nat.card Z :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZN).toEquiv
  have hcard : Nat.card N = Nat.card (N ⧸ Z.subgroupOf N) * Nat.card Z := by
    rw [← hZcard]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup (Z.subgroupOf N)
  have hq2 : 2 ≤ Nat.card (N ⧸ Z.subgroupOf N) := by
    have h0 : (Z.subgroupOf N).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have h1 : (Z.subgroupOf N).index ≠ 1 := by
      intro h
      rw [Subgroup.index_eq_one, Subgroup.subgroupOf_eq_top] at h
      exact hZne (le_antisymm hZN h)
    have : (Z.subgroupOf N).index = Nat.card (N ⧸ Z.subgroupOf N) := rfl
    omega
  have hZpos : 0 < Nat.card Z := Nat.card_pos
  have hcount : Nat.card B * Nat.card N < Nat.card (Fin L → N) := by
    have hpi : Nat.card (Fin L → N) = Nat.card N ^ L := by simp [Nat.card_pi]
    rw [hpi]
    set mq := Nat.card (N ⧸ Z.subgroupOf N)
    set zc := Nat.card Z
    calc Nat.card B * Nat.card N ≤ (mq ^ d * zc ^ L) * mq ^ d := Nat.mul_le_mul hBle hG
      _ = mq ^ (2 * d) * zc ^ L := by ring
      _ < mq ^ L * zc ^ L :=
          Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega) hL) (Nat.pow_pos hZpos)
      _ = Nat.card N ^ L := by rw [hcard, mul_pow]
  obtain ⟨⟨ā, b⟩, hφ, hψ⟩ := exists_good_of_count (phiHom N u z) (psiHom N u z)
    (phiHom_surjective N u z hy hN1) (psiHom_surjective N u z) B hcount m
  refine ⟨ā, b, ?_, ?_⟩
  · rw [twostep_val, hφ]
  · by_contra hne
    apply hψ
    show Subgroup.closure _ ≠ ⊤
    convert hne using 3
    funext j
    exact (twostep_dir N u z ā b j).symm
end

section
variable {G : Type u} [Group G]

theorem val_eq {D L : ℕ} (t : KTDatum G D L) :
    t.val = (prodFin fun i => pcomm (t.x i) (t.x' i)) *
      (mainProd (t.u 0) (t.z 0) * (mainProd (t.u 1) (t.z 1) * mainProd (t.u 2) (t.z 2))) := by
  simp [KTDatum.val, prodFin, List.ofFn_succ]

theorem exists_gen_of_le {d L : ℕ} (hd : d ≤ L) (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) : ∃ g' : Fin L → G, Subgroup.closure (Set.range g') = ⊤ := by
  refine ⟨fun j => if h : j.val < d then g ⟨j.val, h⟩ else 1, ?_⟩
  rw [eq_top_iff, ← hg, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  apply Subgroup.subset_closure
  exact ⟨⟨i.val, by omega⟩, by simp [i.2]⟩

variable (N : Subgroup G) [N.Normal] [IsMulCommutative N]

theorem solve_z [Finite G] {L : ℕ} (hgen : ∃ g : Fin L → G, Subgroup.closure (Set.range g) = ⊤)
    (u z : Fin L → G) (hy : Subgroup.closure (Set.range (dirElt u z)) ⊔ N = ⊤) :
    ∃ b : Fin L → N,
      Subgroup.closure (Set.range (dirElt u (fun j => z j * (b j : G)))) = ⊤ := by
  obtain ⟨c, hc⟩ := gaschutz N hgen (dirElt u z) hy
  obtain ⟨b, hb⟩ := Psi_surjective N u z c
  refine ⟨b, ?_⟩
  rw [← hc]
  congr 2
  funext j
  rw [dirElt_zb, ← Psi_apply, hb]
end

end NikolovSegal.KeyThm.Abelian
