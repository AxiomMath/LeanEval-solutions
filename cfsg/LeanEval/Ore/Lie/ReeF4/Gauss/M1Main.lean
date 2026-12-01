module

public import LeanEval.Ore.Lie.ReeF4.Gauss.M1RouteP
public import LeanEval.Ore.Lie.ReeF4.Assembly

/-!
# ²F₄(8): assembly of Route P  (all concrete inputs in `M1RouteP`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4

variable {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- Every element of `V · B` of `²F₄(8)` is a commutator. -/
theorem routeP_main (hK : Nat.card K = 2 ^ (2 * 1 + 1)) {v β : reeFixed ReeTag.F4 K 1}
    (hv : v ∈ reeF4V 1 K) (hβ : β ∈ reeBorelPart ReeTag.F4 K 1) :
    v * β ∈ commutatorSet (reeFixed ReeTag.F4 K 1) := by
  obtain ⟨hQn, hQmn⟩ := reeLp_normalizes hK
  obtain ⟨z, hzT, hz1, hodd, hzc, hw0, hzN, hzfQ, hzfQm, hdec⟩ := exists_central_z hK
  set w0 := reeLongRep ReeTag.F4 K 1 with hw0def
  -- the `V`-part
  obtain ⟨u0, hu0, rfl⟩ := Subgroup.mem_map.1 hv
  obtain ⟨b0, q, hq, hu0eq⟩ := unip_eq_X1_mul_Q hK hu0
  have hX0 : ucElt hK (Pi.single 0 b0) ∈ reeLp hK :=
    Subgroup.subset_closure (Or.inl ⟨b0, rfl⟩)
  have hq' : ucElt hK (Pi.single 0 b0) * q * (ucElt hK (Pi.single 0 b0))⁻¹ ∈ reeQ hK :=
    ((Subgroup.mem_normalizer_iff.1 (hQn _ hX0)) q).1 hq
  have hY : reeF4Y hK b0 ∈ reeLp hK := Subgroup.subset_closure (Or.inr ⟨b0, rfl⟩)
  -- the `B`-part
  obtain ⟨t, ht, u, hu, rfl⟩ := reeBorel_torus_mul_unip hβ
  obtain ⟨a, h, hh, rfl⟩ := hdec t ht
  obtain ⟨b1, q1, hq1, rfl⟩ := unip_eq_X1_mul_Q hK hu
  have hX1 : ucElt hK (Pi.single 0 b1) ∈ reeLp hK :=
    Subgroup.subset_closure (Or.inl ⟨b1, rfl⟩)
  have hℓ : reeF4Y hK b0 * h * ucElt hK (Pi.single 0 b1) ∈ reeLp hK :=
    mul_mem (mul_mem hY hh) hX1
  obtain ⟨i₁, i₂, hi₁, hi₂, h1, h2, hl, hA, hB⟩ := reeLp_strongly_real hK _ hℓ
  have hzpc : ∀ l ∈ reeLp hK, z ^ a * l = l * z ^ a := fun l hl =>
    (((show Commute z l from hzc l hl)).pow_left a).eq
  have key := Ree4P.routeP_abstract (reeQ hK) (reeQm hK) (reeLp hK) w0 z hQn hQmn
    (fun e he => (hzN e he).1) (fun e he => (hzN e he).2) hzc hodd hz1 hzfQ hzfQm hw0
    (w0 * (ucElt hK (Pi.single 0 b0) * q * (ucElt hK (Pi.single 0 b0))⁻¹) * w0⁻¹) q1
    (Subgroup.mem_map.2 ⟨_, hq', rfl⟩) hq1 a i₁ i₂ hi₁ hi₂ h1 h2 hA hB
  have hv' : (MulAut.conj w0).toMonoidHom u0 = w0 * (ucElt hK (Pi.single 0 b0) * q) * w0⁻¹ := by
    rw [hu0eq]; rfl
  have hYdef : reeF4Y hK b0 = w0 * ucElt hK (Pi.single 0 b0) * w0⁻¹ := rfl
  have hcomm : z ^ a * reeF4Y hK b0 = reeF4Y hK b0 * z ^ a := hzpc _ hY
  have heq : (MulAut.conj w0).toMonoidHom u0 * (z ^ a * h * (ucElt hK (Pi.single 0 b1) * q1)) =
      w0 * (ucElt hK (Pi.single 0 b0) * q * (ucElt hK (Pi.single 0 b0))⁻¹) * w0⁻¹ *
        (z ^ a * (i₁ * i₂)) * q1 := by
    rw [← hl, hv']
    calc w0 * (ucElt hK (Pi.single 0 b0) * q) * w0⁻¹ * (z ^ a * h * (ucElt hK (Pi.single 0 b1) * q1))
        = w0 * (ucElt hK (Pi.single 0 b0) * q * (ucElt hK (Pi.single 0 b0))⁻¹) * w0⁻¹ *
            (w0 * ucElt hK (Pi.single 0 b0) * w0⁻¹) *
            (z ^ a * h * ucElt hK (Pi.single 0 b1)) * q1 := by group
      _ = w0 * (ucElt hK (Pi.single 0 b0) * q * (ucElt hK (Pi.single 0 b0))⁻¹) * w0⁻¹ *
            (reeF4Y hK b0 * z ^ a * h * ucElt hK (Pi.single 0 b1)) * q1 := by
          rw [hYdef]; group
      _ = w0 * (ucElt hK (Pi.single 0 b0) * q * (ucElt hK (Pi.single 0 b0))⁻¹) * w0⁻¹ *
            (z ^ a * (reeF4Y hK b0 * h * ucElt hK (Pi.single 0 b1))) * q1 := by
          rw [← hcomm]; group
  rw [heq]
  exact key

/-- **`²F₄(8)`**: every element is a commutator (Route P). -/
theorem ore_reeFixed_F4_m1_routeP (hK : Nat.card K = 2 ^ (2 * 1 + 1)) :
    commutatorSet (reeFixed ReeTag.F4 K 1) = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  obtain ⟨w, hw, b₁, hb₁, hb₁F, b₂, hb₂, hb₂F, e⟩ := reeFixed_bruhat ReeTag.F4 K 1 g g.2
  have hg' : g = ⟨b₁, hb₁F⟩ * (nrepFixed ReeTag.F4 K 1 hw * ⟨b₂, hb₂F⟩) :=
    Subtype.ext (by rw [e]; simp [mul_assoc])
  have hbB : (⟨b₂, hb₂F⟩ * ⟨b₁, hb₁F⟩ : reeFixed ReeTag.F4 K 1) ∈ reeBorelPart ReeTag.F4 K 1 :=
    mul_mem hb₂ hb₁
  obtain ⟨c, v, β, hv, hβ, h⟩ := ree4_gauss_bigcell (m := 1) (K := K) hw _ hbB
  have hmain := routeP_main hK hv hβ
  have := conj_mem_commutatorSet_of_mem ((c * ⟨b₁, hb₁F⟩⁻¹)⁻¹) hmain
  convert this using 1
  rw [← h, hg']
  group

end CFSG.LeanEval.Ore
