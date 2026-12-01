module

public import LeanEval.Ore.Sporadic.Cert
public import LeanEval.Ore.Sporadic.TransReach
public import LeanEval.Ore.Sporadic.TransGroup

/-!
# Ore's conjecture for highly transitive permutation groups (certificate)

See `METHOD.md` (section "Transitive method").  Permutations of `Fin n` are codes
(`cd`), group elements carry also the code of their inverse (`ℕ × ℕ`).
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic

open Equiv

attribute [local instance] commutatorElement

/-- The identity entry (code of the identity, code of its inverse). -/
@[expose] def eId (n : ℕ) : ℕ × ℕ := (codeL n (List.range n), codeL n (List.range n))
/-- Product of two entries (the inverse code is multiplied in the opposite order). -/
@[expose] def mulE (n : ℕ) (e f : ℕ × ℕ) : ℕ × ℕ := (mulC n e.1 f.1, mulC n f.2 e.2)
/-- Inverse of an entry: swap the pair. -/
@[expose] def invE (e : ℕ × ℕ) : ℕ × ℕ := (e.2, e.1)

/-- One step of the straight-line program: product or inverse of earlier entries. -/
@[expose] def stepE (n : ℕ) (st : List (ℕ × ℕ)) (o : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  if o.1 % 2 = 0 then mulE n (st.getD o.2.1 (eId n)) (st.getD o.2.2 (eId n))
  else invE (st.getD o.2.1 (eId n))

/-- Run a straight-line program, appending each new entry. -/
@[expose] def runE (n : ℕ) (init : List (ℕ × ℕ)) (ops : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  ops.foldl (fun st o => st ++ [stepE n st o]) init

/-- Product of the nodes indexed by the word `w`. -/
@[expose] def prodN (n : ℕ) (nd : List (ℕ × ℕ)) (w : List ℕ) : ℕ × ℕ :=
  w.foldl (fun acc i => mulE n acc (nd.getD i (eId n))) (eId n)

/-- All products obtained by picking one code from each list of `Ls` (transversal products). -/
@[expose] def prodC (n : ℕ) : List (List ℕ) → List ℕ
  | [] => [codeL n (List.range n)]
  | L :: Ls => L.flatMap fun u => (prodC n Ls).map (mulC n u)

/-- Data for one pattern of the transitive-case certificate: the point pattern `pi`, base element `g0`, class representatives `reps` and the coset-cover witnesses `cert`. -/
structure PatData where
  pi : List ℕ
  g0 : List ℕ
  reps : List (ℕ × List ℕ × List ℕ)
  cert : List (ℕ × ℕ)

/-- Data of the transitive-case certificate: codes of the two generators (and inverses), a straight-line program `ops` building group elements, the level lists, and the list of patterns `pats`; checked by `TData.Ok`. -/
structure TData where
  ga : ℕ
  gA : ℕ
  gb : ℕ
  gB : ℕ
  ops : List (ℕ × ℕ × ℕ)
  levels : List (List ℕ)
  pats : List PatData

/-- The nodes (group elements with inverses) built from the two generators by the program. -/
@[expose] def TData.nodes (n : ℕ) (D : TData) : List (ℕ × ℕ) :=
  runE n [(D.ga, D.gA), (D.gb, D.gB)] D.ops

/-- Codes of the nodes listed in each level. -/
@[expose] def TData.lvC (n : ℕ) (D : TData) : List (List ℕ) :=
  D.levels.map fun L => L.map fun i => ((D.nodes n).getD i (eId n)).1

/-- The codes of the coset representatives `S` of level `k` (product of the levels from `k - 1`). -/
@[expose] def TData.Sl (n k : ℕ) (D : TData) : List ℕ := prodC n ((D.lvC n).drop (k - 1))
/-- The codes of the stabiliser elements `K` of level `k` (product of the levels from `k`). -/
@[expose] def TData.Kl (n k : ℕ) (D : TData) : List ℕ := prodC n ((D.lvC n).drop k)

/-- The code of the commutator `[wa, wb]` of the two words evaluated in the nodes. -/
@[expose] def commC (n : ℕ) (nd : List (ℕ × ℕ)) (wa wb : List ℕ) : ℕ :=
  mulC n (mulC n (mulC n (prodN n nd wa).1 (prodN n nd wb).1) (prodN n nd wa).2) (prodN n nd wb).2

/-- Validity of a pattern: its representatives are commutators of node words conjugating into the coset space, and the coset-cover witnesses of `cert` are consistent. -/
@[expose] def PatOk (n M : ℕ) (nd : List (ℕ × ℕ)) (SP KP KL : ℕ) (P : PatData) : Prop :=
  (∀ i ∈ List.range (P.pi.length), digit n (prodN n nd P.g0).1 i = P.pi.getD i 0) ∧
  (∀ r ∈ P.reps, r.1 < M ∧
    mulC n (prodN n nd P.g0).1 (digit (n ^ n) SP r.1) = commC n nd r.2.1 r.2.2) ∧
  P.cert.length = M ∧
  ∀ jc ∈ (List.range M).zip P.cert, jc.2.1 < P.reps.length ∧ jc.2.2 < KL ∧
    mulC n (digit (n ^ n) KP jc.2.2) (mulC n (prodN n nd P.g0).1 (digit (n ^ n) SP jc.1)) =
      mulC n (mulC n (prodN n nd P.g0).1 (digit (n ^ n) SP (P.reps.getD jc.2.1 (0, [], [])).1))
        (digit (n ^ n) KP jc.2.2)

/-- The certificate predicate for the transitive method: orbit coverage per level, the right sizes of the coset spaces and one valid `PatOk` for each pattern of `reach k`. -/
@[expose] def TData.Ok (n k M : ℕ) (D : TData) : Prop :=
  (∀ l ∈ List.range k, ∀ p ∈ List.range n, l ≤ p →
    ∃ c ∈ (D.lvC n).getD l [], (∀ i ∈ List.range l, digit n c i = i) ∧ digit n c l = p) ∧
  (D.Sl n k).length = M ∧ (D.Sl n k).Nodup ∧
  (∀ c ∈ D.Sl n k, c < n ^ n ∧ ∀ i ∈ List.range (k - 1), digit n c i = i) ∧
  (∀ c ∈ D.Kl n k, c < n ^ n) ∧
  D.pats.map (·.pi) = reach k ∧
  ∀ P ∈ D.pats, P.pi.length = k - 1 ∧
    PatOk n M (D.nodes n) (codeL (n ^ n) (D.Sl n k)) (codeL (n ^ n) (D.Kl n k)) (D.Kl n k).length P

/-- `TData.Ok` is decidable (so the certificate is checked by `decide`). -/
instance (n k M : ℕ) (D : TData) : Decidable (D.Ok n k M) := by
  unfold TData.Ok PatOk
  infer_instance

/-! ### Soundness -/

section Sound

variable {n : ℕ} (G : Subgroup (Perm (Fin n)))

/-- The code `c` is the code of an element of `G`. -/
@[expose] def GoodC (c : ℕ) : Prop := ∃ g ∈ G, c = cd g
/-- The entry `e` is a pair of codes of an element of `G` and of its inverse. -/
@[expose] def GoodE (e : ℕ × ℕ) : Prop := ∃ g ∈ G, e.1 = cd g ∧ e.2 = cd g⁻¹

/-- The code of the identity permutation is that of `List.range n`. -/
theorem cd_one : cd (1 : Perm (Fin n)) = codeL n (List.range n) := by
  simp [cd, lp_one]

/-- The identity entry is good. -/
theorem goodE_id : GoodE G (eId n) := ⟨1, G.one_mem, by simp [eId, cd_one]⟩

/-- Goodness of entries is closed under `mulE`. -/
theorem goodE_mul {e f : ℕ × ℕ} (he : GoodE G e) (hf : GoodE G f) : GoodE G (mulE n e f) := by
  obtain ⟨g, hg, h1, h2⟩ := he
  obtain ⟨h, hh, h3, h4⟩ := hf
  refine ⟨g * h, G.mul_mem hg hh, ?_, ?_⟩
  · simp [mulE, h1, h3, cd_mul]
  · simp [mulE, h2, h4, cd_mul]

/-- Goodness of entries is closed under `invE`. -/
theorem goodE_inv {e : ℕ × ℕ} (he : GoodE G e) : GoodE G (invE e) := by
  obtain ⟨g, hg, h1, h2⟩ := he
  exact ⟨g⁻¹, G.inv_mem hg, by simpa [invE] using h2, by simpa [invE] using h1⟩

/-- `getD` of a list of good entries is good. -/
theorem goodE_getD {st : List (ℕ × ℕ)} (hst : ∀ e ∈ st, GoodE G e) (i : ℕ) :
    GoodE G (st.getD i (eId n)) := by
  by_cases hi : i < st.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact hst _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    exact goodE_id G

/-- Running a straight-line program on good entries yields good entries. -/
theorem goodE_runE (ops : List (ℕ × ℕ × ℕ)) :
    ∀ st : List (ℕ × ℕ), (∀ e ∈ st, GoodE G e) → ∀ e ∈ runE n st ops, GoodE G e := by
  induction ops with
  | nil => intro st hst e he; exact hst e he
  | cons o ops ih =>
    intro st hst e he
    refine ih (st ++ [stepE n st o]) ?_ e he
    intro e' he'
    rcases List.mem_append.1 he' with h | h
    · exact hst e' h
    · rw [List.mem_singleton] at h
      subst h
      unfold stepE
      split_ifs
      · exact goodE_mul G (goodE_getD G hst _) (goodE_getD G hst _)
      · exact goodE_inv G (goodE_getD G hst _)

/-- A word product of good nodes is good. -/
theorem goodE_prodN {nd : List (ℕ × ℕ)} (hnd : ∀ e ∈ nd, GoodE G e) (w : List ℕ) :
    GoodE G (prodN n nd w) := by
  unfold prodN
  suffices h : ∀ (acc : ℕ × ℕ), GoodE G acc →
      GoodE G (w.foldl (fun acc i => mulE n acc (nd.getD i (eId n))) acc) from h _ (goodE_id G)
  induction w with
  | nil => intro acc h; exact h
  | cons i w ih =>
    intro acc h
    exact ih _ (goodE_mul G h (goodE_getD G hnd i))

/-- Every code in `prodC n Ls` is good when all codes in the `Ls` are. -/
theorem goodC_prodC : ∀ Ls : List (List ℕ), (∀ L ∈ Ls, ∀ c ∈ L, GoodC G c) →
    ∀ c ∈ prodC n Ls, GoodC G c
  | [], _, c, hc => by
    simp only [prodC, List.mem_singleton] at hc
    exact ⟨1, G.one_mem, by rw [hc, cd_one]⟩
  | L :: Ls, h, c, hc => by
    simp only [prodC, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨u, hu, d, hd, rfl⟩ := hc
    obtain ⟨g, hg, rfl⟩ := h L (by simp) u hu
    obtain ⟨g', hg', rfl⟩ := goodC_prodC Ls (fun L' hL' => h L' (by simp [hL'])) d hd
    exact ⟨g * g', G.mul_mem hg hg', by rw [cd_mul]⟩

end Sound

end CFSG.LeanEval.Ore.Sporadic
