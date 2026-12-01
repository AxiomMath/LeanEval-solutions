module

public import LeanEval.Ore.Lie.ExcResidue.E6FpfMap
public import LeanEval.Ore.Lie.ExcResidue.WeylFlip

/-!
# E6(4): the source `S` as a word of transvections, and `π S = ∏ pinnedX`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  Matrix

/-- the product of transvection matrices along `e6idx` -/
@[expose] def e6mat (R : Type*) [CommRing R] (c : R) : Matrix (Fin 6) (Fin 6) R :=
  ((e6idx R c).map fun t => Matrix.transvection t.1 t.2.1 t.2.2).prod

theorem e6mat_gf4 : ∀ a : GF4, e6mat GF4 (a * a) = E6Smat a := by decide +kernel

theorem transvection_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i j : Fin 6)
    (c : R) : (Matrix.transvection i j c).map f = Matrix.transvection i j (f c) := by
  ext k l
  simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply, map_add, map_one, map_zero]
  split_ifs <;> simp_all

theorem e6mat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : R) :
    (e6mat R c).map f = e6mat S (f c) := by
  unfold e6mat
  have key : ∀ l : List (Fin 6 × Fin 6 × R),
      (((l.map fun t => Matrix.transvection t.1 t.2.1 t.2.2).prod).map f) =
        ((l.map fun t => Matrix.transvection t.1 t.2.1 (f t.2.2)).prod) := by
    intro l
    induction l with
    | nil => exact Matrix.map_one f (map_zero f) (map_one f)
    | cons t l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [Matrix.map_mul, ih, transvection_map]
  rw [key]
  congr 1
  simp [e6idx, map_one]

theorem E6Smat_map {R S : Type*} [Field R] [Field S] (f : R →+* S) (a : R) :
    (E6Smat a).map f = E6Smat (f a) := by
  ext i j
  simp only [E6Smat, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [map_pow]

/-- the product of the corresponding `SL₆` transvections -/
@[expose] def tvc6 {K : Type} [Field K] (i k : Fin 6) (x : K) : Matrix.SpecialLinearGroup (Fin 6) K :=
  if h : i = k then 1 else Matrix.SpecialLinearGroup.transvection h x

variable {K : Type} [Field K]

theorem tvc6_val {i k : Fin 6} (h : i ≠ k) (x : K) :
    ((tvc6 i k x : Matrix.SpecialLinearGroup (Fin 6) K) : Matrix (Fin 6) (Fin 6) K) =
      Matrix.transvection i k x := by
  simp [tvc6, h, Matrix.SpecialLinearGroup.transvection]

/-- the SL element -/
@[expose] def e6tw (K : Type) [Field K] (c : K) : Matrix.SpecialLinearGroup (Fin 6) K :=
  ((e6idx K c).map fun t => tvc6 t.1 t.2.1 t.2.2).prod

theorem e6tw_val (c : K) : ((e6tw K c : Matrix.SpecialLinearGroup (Fin 6) K) :
    Matrix (Fin 6) (Fin 6) K) = e6mat K c := by
  unfold e6tw e6mat
  have key : ∀ l : List (Fin 6 × Fin 6 × K), (∀ t ∈ l, t.1 ≠ t.2.1) →
      ((((l.map fun t => tvc6 t.1 t.2.1 t.2.2).prod : Matrix.SpecialLinearGroup (Fin 6) K)) :
        Matrix (Fin 6) (Fin 6) K) =
        (l.map fun t => Matrix.transvection t.1 t.2.1 t.2.2).prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons t l ih =>
      intro h
      simp only [List.map_cons, List.prod_cons, Matrix.SpecialLinearGroup.coe_mul]
      rw [ih (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')),
        tvc6_val (h t (List.mem_cons_self ..))]
  exact key _ fun t ht => e6idx_mem c ht

variable [CharP K 2]

theorem pi_e6tw {ε₀ : Fin 6 → Fin 6 → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin 6) K →* ModGL Tag.E6 K}
    (hπ : PathHomSpec nodeE6A5 ε₀ π) (c : K) :
    π (e6tw K c) = pinnedWordC Tag.E6 K (e6ds K c) := by
  unfold e6tw pinnedWordC e6ds
  rw [map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have hne := e6idx_mem c ht
  simp only [Function.comp, tvc6, hne, dif_neg, not_false_eq_true]
  rw [hπ.2 _ _ hne, cast_eq_one_of_sign (hπ.1 t.1 t.2.1), one_mul]

end CFSG.LeanEval.Ore.ExcResidue
