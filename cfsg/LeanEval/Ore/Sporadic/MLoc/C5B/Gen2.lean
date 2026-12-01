module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gen1

/-!
# C(5B), generic group theory II: commutators in `Z`, fixed points, the product decomposition

Setting: `N` has odd order, `Z ≤ N` is central in `N`, `w` is an involution inverting `N/Z`, `V = {a, b, ab}` consists of
involutions fixing `Z` pointwise and normalising `N`.  Then `N = C_N(a) · C_N(b) · C_N(ab) · Z`.
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

variable {G : Type*} [Group G]

/-- `N/Z` is abelian -/
theorem comm_mem_of_inverted {w : G} (hw : w⁻¹ = w) {N Z : Subgroup G}
    (hodd : ∀ n ∈ N, Odd (orderOf n)) (hwN : ∀ n ∈ N, w * n * w⁻¹ ∈ N)
    (hZc : ∀ z ∈ Z, ∀ n ∈ N, z * n = n * z) (hC : ∀ n ∈ N, w * n = n * w → n ∈ Z)
    {n m : G} (hn : n ∈ N) (hm : m ∈ N) : n * m * n⁻¹ * m⁻¹ ∈ Z := by
  have key : ∀ n ∈ N, ∀ m ∈ N, ∃ z ∈ Z, n * m = m * n * z := by
    intro n hn m hm
    obtain ⟨z1, hz1, e1⟩ := inverted_mod_center hw hodd hwN hZc hC (N.inv_mem hn)
    obtain ⟨z2, hz2, e2⟩ := inverted_mod_center hw hodd hwN hZc hC (N.inv_mem hm)
    obtain ⟨z3, hz3, e3⟩ := inverted_mod_center hw hodd hwN hZc hC (N.mul_mem (N.inv_mem hn) (N.inv_mem hm))
    -- w(n⁻¹ m⁻¹) = w n⁻¹ * w m⁻¹
    have e4 : w * (n⁻¹ * m⁻¹) * w⁻¹ = (w * n⁻¹ * w⁻¹) * (w * m⁻¹ * w⁻¹) := by group
    rw [e4, e1, e2] at e3
    simp only [inv_inv] at e3
    -- e3 : n * z1 * (m * z2) = (n⁻¹ * m⁻¹)⁻¹ * z3 = m * n * z3
    have hz1m : z1 * m = m * z1 := hZc z1 hz1 m hm
    have e5 : n * m * (z1 * z2) = m * n * z3 := by
      calc n * m * (z1 * z2) = n * (z1 * m) * z2 := by rw [hz1m]; group
        _ = n * z1 * (m * z2) := by group
        _ = m * n * z3 := by rw [e3]; group
    refine ⟨z3 * (z1 * z2)⁻¹, Z.mul_mem hz3 (Z.inv_mem (Z.mul_mem hz1 hz2)), ?_⟩
    calc n * m = n * m * (z1 * z2) * (z1 * z2)⁻¹ := by group
      _ = m * n * z3 * (z1 * z2)⁻¹ := by rw [e5]
      _ = m * n * (z3 * (z1 * z2)⁻¹) := by group
  obtain ⟨z, hz, e⟩ := key n hn m hm
  have : n * m * n⁻¹ * m⁻¹ = z := by
    calc n * m * n⁻¹ * m⁻¹ = (m * n * z) * n⁻¹ * m⁻¹ := by rw [e]
      _ = m * (n * z * n⁻¹) * m⁻¹ := by group
      _ = m * (z * n * n⁻¹) * m⁻¹ := by rw [hZc z hz n hn]
      _ = m * z * m⁻¹ := by group
      _ = z := by rw [← hZc z hz m hm]; group
  rw [this]; exact hz

end CFSG.LeanEval.Ore.M.C5B
