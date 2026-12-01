module

public import LeanEval.Ore.Sporadic.B3B.NineCode

/-!
# 9-layer: generic orbit certificates on digit-list matrices

A certificate is a positional binary tree `PT` of records `(code, depth, parent, parent-gen, image indices)`.
`chkRec` checks one record (decode the code, apply each map, look up the image code at the claimed index,
check the parent edge); `sortedAt` checks the codes are strictly increasing.  `cert_sound` extracts
the orbit `X : ℕ → Dg`.
-/

public section

namespace CFSG.LeanEval.Ore.B3B

/-- positional base-`b` packing -/
@[expose] def packB (b : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => a + b * packB b l

@[expose] def unpackB (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => (x % b) :: unpackB b n (x / b)

theorem unpackB_packB (b : ℕ) (hb : 0 < b) (l : List ℕ) (hl : ∀ d ∈ l, d < b) :
    unpackB b l.length (packB b l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : a < b := hl a (by simp)
    have h0 : (a + b * packB b l) % b = a := by
      rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt ha
    have h1 : (a + b * packB b l) / b = packB b l := by
      rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt ha]; simp
    simp only [List.length_cons, unpackB, packB, h0, h1]
    rw [ih (fun d hd => hl d (by simp [hd]))]

theorem packB_unpackB (b : ℕ) (hb : 0 < b) (n x : ℕ) (hx : x < b ^ n) :
    packB b (unpackB b n x) = x := by
  induction n generalizing x with
  | zero => simp at hx; simp [unpackB, packB, hx]
  | succ n ih =>
    simp only [unpackB, packB]
    rw [ih (x / b) (by
      rw [Nat.div_lt_iff_lt_mul hb]
      calc x < b ^ (n + 1) := hx
        _ = b ^ n * b := by ring)]
    exact Nat.mod_add_div x b

theorem unpackB_length (b n x : ℕ) : (unpackB b n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [unpackB, ih]

theorem unpackB_lt (b n x : ℕ) (hb : 0 < b) : ∀ d ∈ unpackB b n x, d < b := by
  induction n generalizing x with
  | zero => simp [unpackB]
  | succ n ih =>
    intro d hd
    simp only [unpackB, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact Nat.mod_lt _ hb
    · exact ih _ d hd

/-- base-3 code of a digit-list matrix -/
@[expose] def enc3 (X : Dg) : Nat := packB 6561 (X.map (packB 3))
@[expose] def decode3 (c : Nat) : Dg := (unpackB 6561 8 c).map (unpackB 3 8)

theorem WF_decode3 (c : ℕ) : WF (decode3 c) := by
  refine ⟨by simp [decode3, unpackB_length], fun r hr => ?_⟩
  simp only [decode3, List.mem_map] at hr
  obtain ⟨a, _, rfl⟩ := hr
  exact ⟨unpackB_length _ _ _, fun d hd => by simpa using unpackB_lt 3 8 a (by norm_num) d hd⟩

theorem packB_lt (b : ℕ) (l : List ℕ) (hl : ∀ d ∈ l, d < b) : packB b l < b ^ l.length := by
  induction l with
  | nil => simp [packB]
  | cons a l ih =>
    have ha : a < b := hl a (by simp)
    have := ih (fun d hd => hl d (by simp [hd]))
    simp only [packB, List.length_cons]
    calc a + b * packB b l < b + b * packB b l := by omega
      _ = b * (packB b l + 1) := by ring
      _ ≤ b * b ^ l.length := Nat.mul_le_mul_left _ this
      _ = b ^ (l.length + 1) := by ring

theorem enc3_decode3 (c : ℕ) (hc : c < 3 ^ 64) : enc3 (decode3 c) = c := by
  unfold enc3 decode3
  rw [List.map_map]
  have h1 : List.map (packB 3 ∘ unpackB 3 8) (unpackB 6561 8 c) = unpackB 6561 8 c := by
    rw [List.map_congr_left (g := id)]
    · simp
    · intro r hr
      have hr' : r < 3 ^ 8 := by simpa using unpackB_lt 6561 8 c (by norm_num) r hr
      exact packB_unpackB 3 (by norm_num) 8 r hr'
  rw [h1]
  exact packB_unpackB 6561 (by norm_num) 8 c (by simpa using hc)

theorem decode3_enc3 {X : Dg} (hX : WF X) : decode3 (enc3 X) = X := by
  unfold enc3 decode3
  have hrow : ∀ r ∈ X, packB 3 r < 6561 := by
    intro r hr
    have := packB_lt 3 r (hX.2 r hr).2
    rw [(hX.2 r hr).1] at this
    simpa using this
  have hlen : (X.map (packB 3)).length = 8 := by simp [hX.1]
  have := unpackB_packB 6561 (by norm_num) (X.map (packB 3)) (by
    intro d hd; simp only [List.mem_map] at hd; obtain ⟨r, hr, rfl⟩ := hd; exact hrow r hr)
  rw [hlen] at this
  rw [this, List.map_map]
  conv_rhs => rw [← List.map_id X]
  refine List.map_congr_left fun r hr => ?_
  have := unpackB_packB 3 (by norm_num) r (hX.2 r hr).2
  rw [(hX.2 r hr).1] at this
  simpa using this

end CFSG.LeanEval.Ore.B3B
