module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Data.Finset.Image

/-!
# An action on a family of finite subsets

If `a, b` generate a finite group `G` acting on `X`, and `B : Fin N → Finset X` is an injective family
with `img a (B i) = B (tA i)`, `img b (B i) = B (tB i)`, then `G` acts on `Fin N`: `ρ : G →* Perm (Fin N)`.
-/

public section

namespace CFSG.LeanEval.Ore.HeC


/-- image of a finset under the action -/
@[expose] def img {G X : Type*} [Group G] [DecidableEq X] [MulAction G X] (g : G) (s : Finset X) :
    Finset X := s.image (fun x => g • x)

theorem img_mul {G X : Type*} [Group G] [DecidableEq X] [MulAction G X] (g h : G) (s : Finset X) :
    img (g * h) s = img g (img h s) := by
  unfold img
  rw [Finset.image_image]
  simp [mul_smul, Function.comp_def]

theorem img_one {G X : Type*} [Group G] [DecidableEq X] [MulAction G X] (s : Finset X) :
    img (1 : G) s = s := by
  unfold img; simp

section
variable {G X : Type*} [Group G] [Finite G] [DecidableEq X] [MulAction G X] {N : ℕ}
  (B : Fin N → Finset X)

theorem fam_closed {a b : G} (hcl : Subgroup.closure ({a, b} : Set G) = ⊤)
    (ha : ∀ i, ∃ j, img a (B i) = B j) (hb : ∀ i, ∃ j, img b (B i) = B j) :
    ∀ (g : G) (i : Fin N), ∃ j, img g (B i) = B j := by
  let P : Subgroup G :=
    { carrier := {g | ∀ i, ∃ j, img g (B i) = B j}
      one_mem' := fun i => ⟨i, img_one _⟩
      mul_mem' := by
        intro g h hg hh i
        obtain ⟨j, hj⟩ := hh i
        obtain ⟨k, hk⟩ := hg j
        exact ⟨k, by rw [img_mul, hj, hk]⟩
      inv_mem' := by
        intro g hg
        have hpow : ∀ k : ℕ, g ^ k ∈ {g | ∀ i, ∃ j, img g (B i) = B j} := by
          intro k
          induction k with
          | zero => exact fun i => ⟨i, by rw [pow_zero, img_one]⟩
          | succ k ih =>
            intro i
            obtain ⟨j, hj⟩ := ih i
            obtain ⟨l, hl⟩ := hg j
            exact ⟨l, by rw [pow_succ', img_mul, hj, hl]⟩
        have hpos : 0 < orderOf g := orderOf_pos g
        have : g⁻¹ = g ^ (orderOf g - 1) := by
          rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← pow_succ, Nat.sub_add_cancel hpos,
            pow_orderOf_eq_one]
        rw [this]
        exact hpow _ }
  have : (⊤ : Subgroup G) ≤ P := by
    rw [← hcl, Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl
    · exact ha
    · exact hb
  intro g i
  exact this (Subgroup.mem_top g) i

variable (hB : Function.Injective B)
include hB

/-- the permutation of `Fin N` induced by `g`, given closure -/
@[expose] noncomputable def famFun (hc : ∀ (g : G) (i : Fin N), ∃ j, img g (B i) = B j) (g : G) (i : Fin N) :
    Fin N :=
  (hc g i).choose

theorem famFun_spec (hc : ∀ (g : G) (i : Fin N), ∃ j, img g (B i) = B j) (g : G) (i : Fin N) :
    B (famFun B hc g i) = img g (B i) := ((hc g i).choose_spec).symm

theorem famFun_eq (hc : ∀ (g : G) (i : Fin N), ∃ j, img g (B i) = B j) (g : G) (i j : Fin N)
    (h : img g (B i) = B j) : famFun B hc g i = j :=
  hB ((famFun_spec B hB hc g i).trans h)

theorem famFun_mul (hc : ∀ (g : G) (i : Fin N), ∃ j, img g (B i) = B j) (g h : G) (i : Fin N) :
    famFun B hc (g * h) i = famFun B hc g (famFun B hc h i) := by
  apply famFun_eq B hB hc
  rw [img_mul, ← famFun_spec B hB hc h, ← famFun_spec B hB hc g]

theorem famFun_one (hc : ∀ (g : G) (i : Fin N), ∃ j, img g (B i) = B j) (i : Fin N) :
    famFun B hc 1 i = i := famFun_eq B hB hc 1 i i (img_one _)

/-- the homomorphism `G →* Perm (Fin N)` -/
@[expose] noncomputable def famHom (hc : ∀ (g : G) (i : Fin N), ∃ j, img g (B i) = B j) : G →* Equiv.Perm (Fin N) where
  toFun g :=
    { toFun := famFun B hc g
      invFun := famFun B hc g⁻¹
      left_inv := fun i => by
        rw [← famFun_mul B hB hc, inv_mul_cancel, famFun_one B hB hc]
      right_inv := fun i => by
        rw [← famFun_mul B hB hc, mul_inv_cancel, famFun_one B hB hc] }
  map_one' := by
    ext i; exact congrArg Fin.val (famFun_one B hB hc i)
  map_mul' g h := by
    ext i; exact congrArg Fin.val (famFun_mul B hB hc g h i)

theorem famHom_apply (hc : ∀ (g : G) (i : Fin N), ∃ j, img g (B i) = B j) (g : G) (i : Fin N) :
    famHom B hB hc g i = famFun B hc g i := rfl

theorem famHom_eq (hc : ∀ (g : G) (i : Fin N), ∃ j, img g (B i) = B j) (g : G) (i j : Fin N)
    (h : img g (B i) = B j) : famHom B hB hc g i = j := famFun_eq B hB hc g i j h

/-- faithful, from simplicity and one moved point of one nontrivial element -/
theorem famHom_injective [IsSimpleGroup G] (hc : ∀ (g : G) (i : Fin N), ∃ j, img g (B i) = B j)
    {g : G} (hg : g ≠ 1) (hmove : ∃ i, famHom B hB hc g i ≠ i) :
    Function.Injective (famHom B hB hc) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  rcases (famHom B hB hc).normal_ker.eq_bot_or_eq_top (G := G) with h | h
  · exact h
  · exfalso
    obtain ⟨i, hi⟩ := hmove
    have : g ∈ (famHom B hB hc).ker := by rw [h]; trivial
    exact hi (by
      have := (MonoidHom.mem_ker.1 this)
      rw [this]; rfl)

end

end CFSG.LeanEval.Ore.HeC
