module

public import LeanEval.Ore.Lie.GLCore.S3Cfg

/-!
# GLCore: chunked kernel check over `𝔽₃` configurations

The list of configurations `cfgsF 5 5` is split into 16 chunks of at most 250 lists (`list_chunks`, `cfgs_length`, `mem_chunks`); the property "all `2 × 2` minors vanish" is verified per chunk by `decide +kernel` in the `S3ChunkB*` modules.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

@[expose] def digits256 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else (n % 256) :: digits256 f (n / 256)

@[expose] def parseBlocks : ℕ → List ℕ → List (List ℕ) × List ℕ
  | 0, ds => ([], ds)
  | _ + 1, [] => ([], [])
  | nb + 1, len :: ds =>
    let r := parseBlocks nb (ds.drop len)
    (ds.take len :: r.1, r.2)

@[expose] def parseEnts : ℕ → List ℕ → List S3Ent
  | 0, _ => []
  | k + 1, a :: b :: c :: d :: e :: f :: g :: h :: rest => (a, b, c, d, e, f, g, h) :: parseEnts k rest
  | _ + 1, _ => []

@[expose] def decodeClass (n : ℕ) : List (List ℕ) × List S3Ent :=
  match digits256 400 n with
  | [] => ([], [])
  | nb :: ds =>
    let r := parseBlocks nb ds
    match r.2 with
    | [] => (r.1, [])
    | k :: r' => (r.1, parseEnts k r')

@[expose] def certOf (L : List (List (ZMod 3))) : List S3Ent :=
  match (s3TabN.map decodeClass).find? (fun e => e.1 == L.map (·.map ZMod.val)) with
  | some e => e.2
  | none => []

/-- all `2 × 2` minors of `X` vanish -/
@[expose] def MZ (X : Matrix (Fin 5) (Fin 5) (ZMod 3)) : Prop :=
  ∀ i k j l, X i j * X k l - X i l * X k j = 0

instance (X : Matrix (Fin 5) (Fin 5) (ZMod 3)) : Decidable (MZ X) := by
  unfold MZ; infer_instance

@[expose] def Good5 (A : Matrix (Fin 5) (Fin 5) (ZMod 3)) : Prop :=
  A.det = 1 ∧ ¬ MZ (A - 1) ∧ ¬ MZ (A + 1)

instance (A : Matrix (Fin 5) (Fin 5) (ZMod 3)) : Decidable (Good5 A) := by
  unfold Good5; infer_instance

/-- the property checked for each block list -/
@[expose] def Chk5 (L : List (List (ZMod 3))) : Prop :=
  Good5 (CFSG.LeanEval.Ore.RCF.bdMat L 5) →
    (∀ t ∈ certOf L, ValidT5 (CFSG.LeanEval.Ore.RCF.bdMat L 5) t) ∧ cover5 (certOf L) = true

instance (L : List (List (ZMod 3))) : Decidable (Chk5 L) := by
  unfold Chk5; infer_instance

/-- the lists, in blocks of `250` -/
@[expose] def s3chunkB (i : ℕ) : List (List (List (ZMod 3))) :=
  ((cfgsF 5 5).drop (250 * i)).take 250

theorem list_chunks {α : Type*} (L : α) : ∀ (n : ℕ) (l : List α), L ∈ l → l.length ≤ 250 * n →
    ∃ i < n, L ∈ (l.drop (250 * i)).take 250 := by
  intro n
  induction n with
  | zero =>
    intro l hL hl
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simp at hL
  | succ n ih =>
    intro l hL hl
    have e := List.take_append_drop 250 l
    rw [← e] at hL
    rcases List.mem_append.1 hL with h | h
    · exact ⟨0, by omega, by simpa using h⟩
    · obtain ⟨i, hi, hmem⟩ := ih (l.drop 250) h (by rw [List.length_drop]; omega)
      refine ⟨i + 1, by omega, ?_⟩
      rw [List.drop_drop] at hmem
      have : 250 + 250 * i = 250 * (i + 1) := by ring
      rw [this] at hmem
      exact hmem

theorem cfgs_length : (cfgsF 5 5).length ≤ 250 * 16 := by decide +kernel

theorem mem_chunks (L : List (List (ZMod 3))) (h : L ∈ cfgsF 5 5) : ∃ i < 16, L ∈ s3chunkB i :=
  list_chunks L 16 _ h cfgs_length

end CFSG.LeanEval.Ore.GLCore
