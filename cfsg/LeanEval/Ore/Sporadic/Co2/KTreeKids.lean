module

public import LeanEval.Ore.Sporadic.Co2.ClassCheck

/-!
# Splitting a heavy root refutation over its children
-/

public section

namespace CFSG.LeanEval.Ore.Co2M

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix

variable {D : VecData}

theorem refute_of_kids {d : ℕ} {Mt R R2 : List ℕ} {bs : List ℕ} {Ts : List (List (List ℕ))}
    {n m : ℕ} (f k : ℕ) (M ps : List ℕ) (hk : k ≠ m)
    (hall : ∀ T ∈ Ts.getD k [],
      refute d Mt R R2 bs Ts n m f (k + 1) (mmL T M) (ps ++ [vm M (vm T (bs.getD k 0))]) = true) :
    refute d Mt R R2 bs Ts n m (f + 1) k M ps = true := by
  simp only [refute, Bool.or_eq_true]
  right
  simp only [if_neg hk, List.all_eq_true]
  exact hall

theorem kRefOK_of_kids {cd : CData} {Mt : List ℕ} {kd : KData} {k i f' : ℕ}
    (hf : kd.fuel = f' + 1)
    (hroot : ((kd.kr.getD k []).getD i 0 == i && i != 0) = true) (hk : k + 1 ≠ kd.m)
    (hall : ∀ T ∈ cd.Ts.getD (k + 1) [],
      refute D.d Mt (evalWL D kd.rw) (evalWL D kd.rw) cd.bs cd.Ts kd.n kd.m f' (k + 1 + 1)
        (mmL T ((cd.Ts.getD k []).getD i []))
        (imgs cd.bs (k + 1) ((cd.Ts.getD k []).getD i []) ++
          [vm ((cd.Ts.getD k []).getD i []) (vm T (cd.bs.getD (k + 1) 0))]) = true) :
    kRefOK D cd Mt kd k i = true := by
  unfold kRefOK
  simp only [hroot, if_true]
  rw [hf]
  exact refute_of_kids f' (k + 1) _ _ hk hall

theorem all_mem_lvl {Ts : List (List (List ℕ))} (L : ℕ) (g : List ℕ → Bool) (cs : List ℕ)
    (h0 : cs.head? = some 0) (hN : cs.getLast? = some (Ts.getD L []).length)
    (h : chunksAll (fun i => g ((Ts.getD L []).getD i [])) cs = true) :
    ∀ T ∈ Ts.getD L [], g T = true := by
  intro T hT
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hT
  cases cs with
  | nil => simp at h0
  | cons a cs =>
    simp at h0
    subst h0
    have := chunksAll_sound _ cs 0 h
    rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)] at hN
    have h2 := this i (Nat.zero_le _) (by simpa using (Option.some.inj hN).symm ▸ hi)
    rw [List.getD_eq_getElem _ _ hi] at h2
    exact h2

end CFSG.LeanEval.Ore.Co2M
