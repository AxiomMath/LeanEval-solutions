module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.prop71.Eval

/-! # The telescoping lemma

For a word `w` in the letters `x j`, the elements `c⁻¹ c^w` are, modulo a "quadratic" central error,
a main-tuple product `∏ⱼ [aⱼ(c), xⱼ]` where each `aⱼ(c)` is a signed product of conjugates of `c`. -/

public section

namespace NikolovSegal.KeyThm.Prop71

universe u

variable {G : Type u} [Group G]

theorem ofFn_eq_take_cons_drop {m : ℕ} (f : Fin m → G) (j : Fin m) :
    List.ofFn f = (List.ofFn f).take j ++ f j :: (List.ofFn f).drop (j + 1) := by
  have hj : (j : ℕ) < (List.ofFn f).length := by simp
  conv_lhs => rw [← List.take_append_drop j (List.ofFn f)]
  rw [List.drop_eq_getElem_cons hj]
  simp

theorem prodFin_split {m : ℕ} (f : Fin m → G) (j : Fin m) :
    prodFin f = ((List.ofFn f).take j).prod * f j * ((List.ofFn f).drop (j + 1)).prod := by
  conv_lhs => rw [prodFin, ofFn_eq_take_cons_drop f j]
  simp [mul_assoc]

theorem take_ofFn_congr {m : ℕ} (f f' : Fin m → G) (j : Fin m) (h : ∀ i, i ≠ j → f' i = f i) :
    (List.ofFn f').take j = (List.ofFn f).take j := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_take, List.getElem_ofFn]
    apply h
    intro hij
    have : n < (j : ℕ) := by simpa using h1
    rw [Fin.ext_iff] at hij
    simp at hij
    omega

theorem drop_ofFn_congr {m : ℕ} (f f' : Fin m → G) (j : Fin m) (h : ∀ i, i ≠ j → f' i = f i) :
    (List.ofFn f').drop (j + 1) = (List.ofFn f).drop (j + 1) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_drop, List.getElem_ofFn]
    apply h
    intro hij
    rw [Fin.ext_iff] at hij
    simp at hij
    omega

theorem suffix_eval {m : ℕ} (L : Fin m → List (G × Bool)) (x : Fin m → G) (c : G) (j : Fin m) :
    ((List.ofFn fun i => pcomm (evalL (L i) c) (x i)).drop (j + 1)).prod =
      evalL ((List.ofFn fun i => pcommL (L i) (x i)).drop (j + 1)).flatten c := by
  rw [evalL_flatten, List.map_drop, List.map_ofFn]
  congr 2
  ext i
  simp [evalL_pcommL]

section Normal

variable (N : Subgroup G) [N.Normal] (hc : ⁅N, N⁆ ≤ Subgroup.center G)
include hc

theorem evalQ_central {c : G} (hc' : c ∈ N) (q : List (ℤ × G × G)) (g : G) :
    g * evalQ q c = evalQ q c * g := by
  have : evalQ q c ∈ Subgroup.center G := by
    unfold evalQ
    refine Subgroup.list_prod_mem _ ?_
    intro y hy
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hy
    exact zpow_mem (hc (pcomm_mem_commutator N (pconj_mem_normal N hc' _)
      (pconj_mem_normal N hc' _))) _
  exact Subgroup.mem_center_iff.mp this g

theorem prodFin_update_pcomm {m : ℕ} (x a : Fin m → G) (ha : ∀ i, a i ∈ N) (j : Fin m) {b : G}
    (hb : b ∈ N) :
    prodFin (fun i => pcomm (Function.update a j (a j * b) i) (x i)) =
      prodFin (fun i => pcomm (a i) (x i)) * pcomm b (x j) *
        (pcomm (pcomm (a j) (x j)) b *
          pcomm (pcomm b (x j)) (((List.ofFn fun i => pcomm (a i) (x i)).drop (j + 1)).prod)) := by
  set u : Fin m → G := fun i => pcomm (a i) (x i) with hu
  set u' : Fin m → G := fun i => pcomm (Function.update a j (a j * b) i) (x i) with hu'
  have hne : ∀ i, i ≠ j → u' i = u i := by
    intro i hi; simp [hu', hu, Function.update_of_ne hi]
  have hj : u' j = u j * pcomm (u j) b * pcomm b (x j) := by
    simp only [hu', hu, Function.update_self]
    rw [pcomm_mul_left, pconj_eq_mul_pcomm]
  have hpre := take_ofFn_congr u u' j hne
  have hsuf := drop_ofFn_congr u u' j hne
  rw [prodFin_split u' j, prodFin_split u j, hpre, hsuf, hj]
  set pre := ((List.ofFn u).take j).prod
  set suf := ((List.ofFn u).drop (j + 1)).prod
  have hUmem : u j ∈ N := pcomm_mem_normal N (ha j) _
  have hVmem : pcomm b (x j) ∈ N := pcomm_mem_normal N hb _
  have hsufmem : suf ∈ N := by
    refine Subgroup.list_prod_mem _ ?_
    intro y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop hy)
    exact pcomm_mem_normal N (ha i) _
  have hρ : ∀ g, g * pcomm (u j) b = pcomm (u j) b * g := fun g => pcomm_central N hc hUmem hb g
  have hσ : ∀ g, g * pcomm (pcomm b (x j)) suf = pcomm (pcomm b (x j)) suf * g :=
    fun g => pcomm_central N hc hVmem hsufmem g
  have hswap : pcomm b (x j) * suf = suf * pcomm b (x j) * pcomm (pcomm b (x j)) suf :=
    pcomm_mul_eq _ _
  calc pre * (u j * pcomm (u j) b * pcomm b (x j)) * suf
      = pre * u j * (pcomm (u j) b * (pcomm b (x j) * suf)) := by simp only [mul_assoc]
    _ = pre * u j * (pcomm (u j) b * (suf * pcomm b (x j) * pcomm (pcomm b (x j)) suf)) := by
        rw [hswap]
    _ = pre * u j * suf * pcomm b (x j) *
          (pcomm (u j) b * pcomm (pcomm b (x j)) suf) := by
        have h1 := hρ (suf * pcomm b (x j))
        calc pre * u j * (pcomm (u j) b * (suf * pcomm b (x j) * pcomm (pcomm b (x j)) suf))
            = pre * u j * (pcomm (u j) b * (suf * pcomm b (x j))) *
                pcomm (pcomm b (x j)) suf := by simp only [mul_assoc]
          _ = pre * u j * ((suf * pcomm b (x j)) * pcomm (u j) b) *
                pcomm (pcomm b (x j)) suf := by rw [← h1]
          _ = pre * u j * suf * pcomm b (x j) * (pcomm (u j) b * pcomm (pcomm b (x j)) suf) := by
                simp only [mul_assoc]


/-- **Telescoping lemma.** -/
theorem telescope {m : ℕ} (x : Fin m → G) (w : List (Fin m)) :
    ∃ (L : Fin m → List (G × Bool)) (Q : List (ℤ × G × G)), ∀ c : G, c ∈ N →
      prodFin (fun j => pcomm (evalL (L j) c) (x j)) = pcomm c ((w.map x).prod) * evalQ Q c := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨fun _ => [], [], fun c _ => by simp [pcomm_one_left, pcomm_one_right, evalQ_nil, prodFin]⟩
  | append_singleton w j ih =>
    obtain ⟨L, Q, hLQ⟩ := ih
    set g : G := (w.map x).prod with hg
    set sufL := (List.ofFn fun i => pcommL (L i) (x i)).drop (j + 1) with hsufL
    refine ⟨Function.update L j (L j ++ [(g, true)]),
      Q ++ crossQ (pcommL (L j) (x j)) [(g, true)] ++
        crossQ (pcommL [(g, true)] (x j)) sufL.flatten, ?_⟩
    intro c hcN
    have hev : ∀ i, evalL (Function.update L j (L j ++ [(g, true)]) i) c =
        Function.update (fun i => evalL (L i) c) j (evalL (L j) c * pconj c g) i := by
      intro i
      by_cases hi : i = j
      · subst hi; simp [Function.update_self, evalL_append, evalL_singleton_true]
      · simp [Function.update_of_ne hi]
    have hb : pconj c g ∈ N := pconj_mem_normal N hcN g
    have h1 := prodFin_update_pcomm N hc x (fun i => evalL (L i) c)
      (fun i => evalL_mem N hcN (L i)) j hb
    simp only [hev]
    rw [h1, hLQ c hcN]
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    rw [pcomm_mul_pconj_telescope]
    have hU : pcomm (evalL (L j) c) (x j) = evalL (pcommL (L j) (x j)) c := (evalL_pcommL _ _ _).symm
    have hb' : pconj c g = evalL [(g, true)] c := (evalL_singleton_true g c).symm
    have hV : pcomm (pconj c g) (x j) = evalL (pcommL [(g, true)] (x j)) c := by
      rw [evalL_pcommL, evalL_singleton_true]
    have hρ : pcomm (pcomm (evalL (L j) c) (x j)) (pconj c g) =
        evalQ (crossQ (pcommL (L j) (x j)) [(g, true)]) c := by
      rw [hU, hb']
      exact pcomm_evalL_evalL N hc hcN _ _
    have hσ : pcomm (pcomm (pconj c g) (x j))
        (((List.ofFn fun i => pcomm (evalL (L i) c) (x i)).drop (j + 1)).prod) =
        evalQ (crossQ (pcommL [(g, true)] (x j)) sufL.flatten) c := by
      rw [suffix_eval, hV]
      exact pcomm_evalL_evalL N hc hcN _ _
    rw [hρ, hσ]
    simp only [evalQ_append, mul_assoc]
    have := evalQ_central N hc hcN Q (pcomm (pconj c g) (x j))
    rw [← mul_assoc (evalQ Q c), ← this]
    simp only [mul_assoc]
    rfl

end Normal

end NikolovSegal.KeyThm.Prop71
