module

public import LeanEval.Ore.Sporadic.Local.XData
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# B-A1: `XData` from an abstract "extraspecial with a basis" datum

A group `G`, a subgroup `E` with a homomorphism `ψ` to an `F₂`-space `V` of kernel `{1, z}` and elements
`s j ∈ E` mapping to a basis, together with elements `gH k` normalising `E` and centralising `z`,
yield `XData G n m`: the pairing `g`, the squares `q` and the images `img`, `imgInv` are obtained by
choice from the normal form.
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic.Local.BA

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc

theorem exists_bits : ∀ (n : ℕ) (f : Fin n → Bool), ∃ a : ℕ, ∀ j : Fin n, a.testBit j = f j
  | 0, _ => ⟨0, fun j => j.elim0⟩
  | n + 1, f => by
    obtain ⟨a', ha'⟩ := exists_bits n (fun j => f j.succ)
    refine ⟨2 * a' + (if f 0 then 1 else 0), fun j => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · cases h : f 0 <;> simp [Nat.testBit_zero, Nat.add_mod]
    · have : (2 * a' + (if f 0 then 1 else 0)) / 2 = a' := by split_ifs <;> omega
      have h2 := Nat.testBit_succ (2 * a' + (if f 0 then 1 else 0)) j
      rw [Fin.val_succ, h2, this]
      exact ha' j

/-- the abstract datum -/
structure Pre (G : Type*) [Group G] (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] (n m : ℕ) where
  E : Subgroup G
  ψ : E →* Multiplicative V
  b : Module.Basis (Fin n) (ZMod 2) V
  z : G
  hz : z ∈ E
  hz2 : z * z = 1
  hz1 : z ≠ 1
  hzc : ∀ e ∈ E, z * e = e * z
  hker : ∀ e : E, ψ e = 1 ↔ (e : G) = 1 ∨ (e : G) = z
  s : Fin n → E
  hs : ∀ j, ψ (s j) = Multiplicative.ofAdd (b j)
  gH : Fin m → G
  hn : ∀ k, ∀ e ∈ E, gH k * e * (gH k)⁻¹ ∈ E
  hni : ∀ k, ∀ e ∈ E, (gH k)⁻¹ * e * gH k ∈ E
  hgz : ∀ k, gH k * z = z * gH k

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {n m : ℕ}
  (P : Pre G V n m)

namespace Pre

theorem eq_zb {x y : P.E} (h : P.ψ x = P.ψ y) : ∃ c : Bool, (x : G) = y * zb P.z c := by
  have h1 : P.ψ (y⁻¹ * x) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
  rcases (P.hker _).1 h1 with h2 | h2
  · refine ⟨false, ?_⟩
    have : (y : G)⁻¹ * x = 1 := h2
    simp [zb]; exact Subtype.ext (inv_mul_eq_one.1 this).symm
  · refine ⟨true, ?_⟩
    have : (y : G)⁻¹ * x = P.z := h2
    simp [zb]; rw [← this]; simp

/-- the product of the `s j`, `j ∈ l`, with `a j` -/
def prodE : List (Fin n) → (Fin n → Bool) → P.E
  | [], _ => 1
  | j :: l, a => (if a j then P.s j else 1) * prodE l a

theorem coe_prodE (l : List (Fin n)) (a : Fin n → Bool) :
    ((P.prodE l a : P.E) : G) = sig (fun j => (P.s j : G)) l a := by
  induction l with
  | nil => simp [prodE, sig]
  | cons j l ih =>
    simp only [prodE, sig, List.map_cons, List.prod_cons, Subgroup.coe_mul] at ih ⊢
    rw [ih]; split_ifs <;> simp

theorem psi_prodE (l : List (Fin n)) (a : Fin n → Bool) :
    P.ψ (P.prodE l a) = Multiplicative.ofAdd (l.map fun j => if a j then P.b j else 0).sum := by
  induction l with
  | nil => simp [prodE]
  | cons j l ih =>
    simp only [prodE, map_mul, ih, List.map_cons, List.sum_cons, ofAdd_add]
    congr 1
    split_ifs <;> simp [P.hs]

theorem two_b (v : V) : v + v = 0 := by
  rw [← two_smul (ZMod 2) v]
  have : (2 : ZMod 2) = 0 := by decide
  rw [this, zero_smul]

theorem hnf (e : G) (he : e ∈ P.E) :
    ∃ p : ℕ × Bool, e = valN (fun j => (P.s j : G)) P.z p := by
  set e' : P.E := ⟨e, he⟩
  set v := Multiplicative.toAdd (P.ψ e')
  have hc : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  obtain ⟨a, ha⟩ := exists_bits n (fun j => decide (P.b.repr v j = 1))
  have hbits : (bits a : Fin n → Bool) = fun j => decide (P.b.repr v j = 1) := funext ha
  have hsum : (List.finRange n |>.map fun j =>
      if (bits a : Fin n → Bool) j then P.b j else 0).sum = v := by
    rw [← Fin.sum_univ_def, hbits]
    conv_rhs => rw [← P.b.sum_repr v]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hc (P.b.repr v j) with h | h <;> simp [h]
  have hψ : P.ψ e' = P.ψ (P.prodE (List.finRange n) (bits a)) := by
    rw [psi_prodE, hsum]; rfl
  obtain ⟨c, hcz⟩ := P.eq_zb hψ
  refine ⟨(a, c), ?_⟩
  rw [valN, ← coe_prodE]
  exact hcz

end Pre

/-- the interface data -/
@[expose] noncomputable def Pre.toXData : XData G n m := by
  classical
  have hg : ∀ i j, ∃ c : Bool, (P.s i : G) * P.s j = P.s j * P.s i * zb P.z c := fun i j => by
    obtain ⟨c, hc⟩ := P.eq_zb (x := P.s i * P.s j) (y := P.s j * P.s i)
      (by rw [map_mul, map_mul, mul_comm])
    exact ⟨c, hc⟩
  have hq : ∀ j, ∃ c : Bool, (P.s j : G) * P.s j = zb P.z c := fun j => by
    obtain ⟨c, hc⟩ := P.eq_zb (x := P.s j * P.s j) (y := 1)
      (by rw [map_mul, map_one, P.hs, ← ofAdd_add, Pre.two_b _]; rfl)
    exact ⟨c, by simpa using hc⟩
  have hi : ∀ k j, ∃ p : ℕ × Bool, P.gH k * P.s j * (P.gH k)⁻¹ = valN (fun j => (P.s j : G)) P.z p :=
    fun k j => P.hnf _ (P.hn k _ (P.s j).2)
  have hii : ∀ k j, ∃ p : ℕ × Bool,
      (P.gH k)⁻¹ * P.s j * P.gH k = valN (fun j => (P.s j : G)) P.z p :=
    fun k j => P.hnf _ (P.hni k _ (P.s j).2)
  choose g hg using hg
  choose q hq using hq
  choose img himg using hi
  choose imgInv himgInv using hii
  exact
    { E := P.E, z := P.z, s := fun j => P.s j, gH := P.gH, g := g, q := q, img := img,
      imgInv := imgInv, hz2 := P.hz2, hz1 := P.hz1, hzE := P.hz, hsE := fun j => (P.s j).2,
      hzc := fun j => P.hzc _ (P.s j).2, hg := hg, hq := hq, hnf := P.hnf, hgz := P.hgz,
      himg := himg, himgInv := himgInv }

end CFSG.LeanEval.Ore.Sporadic.Local.BA
