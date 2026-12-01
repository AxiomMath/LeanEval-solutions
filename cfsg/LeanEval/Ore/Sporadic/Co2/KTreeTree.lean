module

public import LeanEval.Ore.Sporadic.Co2.KTreeKids

/-!
# Recursive splitting of a refutation tree into kernel shards
-/

public section

namespace CFSG.LeanEval.Ore.Co2M

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix

/-- A node of the search tree: level, matrix, images of the base points. -/
abbrev St := ℕ × List ℕ × List ℕ

@[expose] def kidSt (Ts : List (List (List ℕ))) (bs : List ℕ) (st : St) (c : ℕ) : St :=
  ((st.1 + 1), mmL ((Ts.getD st.1 []).getD c []) st.2.1,
    st.2.2 ++ [vm st.2.1 (vm ((Ts.getD st.1 []).getD c []) (bs.getD st.1 0))])

@[expose] def pathSt (Ts : List (List (List ℕ))) (bs : List ℕ) (st : St) : List ℕ → St
  | [] => st
  | c :: p => pathSt Ts bs (kidSt Ts bs st c) p

@[expose] def refSt (d : ℕ) (Mt R R2 : List ℕ) (bs : List ℕ) (Ts : List (List (List ℕ)))
    (n m f : ℕ) (st : St) : Bool :=
  refute d Mt R R2 bs Ts n m f st.1 st.2.1 st.2.2

theorem pathSt_snoc (Ts : List (List (List ℕ))) (bs : List ℕ) (st : St) (p : List ℕ) (c : ℕ) :
    pathSt Ts bs st (p ++ [c]) = kidSt Ts bs (pathSt Ts bs st p) c := by
  induction p generalizing st with
  | nil => rfl
  | cons a p ih => exact ih _

theorem refSt_of_chunks {d : ℕ} {Mt R R2 : List ℕ} {bs : List ℕ} {Ts : List (List (List ℕ))}
    {n m : ℕ} (f : ℕ) (st : St) (hk : st.1 ≠ m) (cs : List ℕ)
    (h0 : cs.head? = some 0) (hN : cs.getLast? = some (Ts.getD st.1 []).length)
    (h : chunksAll (fun c => refSt d Mt R R2 bs Ts n m f (kidSt Ts bs st c)) cs = true) :
    refSt d Mt R R2 bs Ts n m (f + 1) st = true := by
  unfold refSt
  apply refute_of_kids f st.1 st.2.1 st.2.2 hk
  intro T hT
  have := all_mem_lvl (Ts := Ts) st.1 (fun T => refute d Mt R R2 bs Ts n m f (st.1 + 1)
    (mmL T st.2.1) (st.2.2 ++ [vm st.2.1 (vm T (bs.getD st.1 0))])) cs h0 hN h T hT
  exact this

theorem kRefOK_of_refSt {D : VecData} {cd : CData} {Mt : List ℕ} {kd : KData} {k i f : ℕ}
    (hf : kd.fuel = f) (hroot : ((kd.kr.getD k []).getD i 0 == i && i != 0) = true)
    (h : refSt D.d Mt (evalWL D kd.rw) (evalWL D kd.rw) cd.bs cd.Ts kd.n kd.m f
      (k + 1, (cd.Ts.getD k []).getD i [], imgs cd.bs (k + 1) ((cd.Ts.getD k []).getD i [])) = true) :
    kRefOK D cd Mt kd k i = true := by
  unfold kRefOK
  simp only [hroot, if_true]
  rw [hf]
  exact h

end CFSG.LeanEval.Ore.Co2M
