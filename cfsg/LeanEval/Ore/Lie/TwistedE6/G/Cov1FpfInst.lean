module

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1FpfGen


public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Chk0

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit0N1

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit0N2

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit0N3

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Chk1

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit1P1

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit1P2

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit1P3

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Chk2

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit2P1

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit2P2

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit2P3

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Chk3

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit3N1

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit3N2

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit3N3

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Chk4

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit4P1

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit4P2

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit4P3

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Chk5

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit5N1

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit5N2

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit5N3

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Chk6

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit6P1

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit6P2

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit6P3

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Chk7

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit7N1

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit7N2

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit7N3

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Chk8

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit8P1

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit8P2

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit8P3

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Chk9

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit9N1

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit9N2

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit9N3

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Chk10

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit10P1

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit10P2

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Wit10P3

public noncomputable section

namespace CFSG.LeanEval.Ore.ThreeFpf

open CFSG.LeanEval.Ore.TwistedE6Core CFSG.LieType.Steinberg.TwistedE6 CFSG.Blueprint.Chevalley
  CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.CurtisTits
open scoped MatrixGroups

variable {k : Type} [Field k] {θ : k →+* k} (E : Emb k) (hFr : ∀ c, θ c = c ^ 3)
  [Finite k] [CharP k 3] (hθ : ∀ c, θ (θ c) = c) (f : ZMod 3 →+* Apar θ j3) (c1 : SL(2, ZMod 3))

include E hFr in
theorem cov1_fpfN0 (h2 : c1 = (cov1W2_0.map elem2Z).prod) : ∀ z ∈ NegRadN k θ (nf 1) 1,
    Node1Pi hθ (cov1F f c1, srcComp (0 : k) 2) * z = z * Node1Pi hθ (cov1F f c1, srcComp (0 : k) 2) → z = 1 :=
  fpfC_gen E hFr hθ f c1 cov1W2_0 (by decide +kernel) h2 cov1Word0_good
    cov1T0N1 cov1T0N2 cov1T0N3
    cov1T0N1_tabA cov1T0N1_tabB cov1T0N1_okS cov1T0N2_tabA cov1T0N2_tabB cov1T0N2_okS
    cov1T0N3_tabA cov1T0N3_tabB cov1T0N3_okS

include E hFr in
theorem cov1_fpfP1 (h2 : c1 = (cov1W2_1.map elem2Z).prod) : ∀ z ∈ RadN k θ (nf 1) 1,
    Node1Pi hθ (cov1F f c1, (srcComp (0 : k) 2)⁻¹) * z = z * Node1Pi hθ (cov1F f c1, (srcComp (0 : k) 2)⁻¹) → z = 1 :=
  fpfD_gen E hFr hθ f c1 cov1W2_1 (by decide +kernel) h2 cov1Word1_good
    cov1T1P1 cov1T1P2 cov1T1P3
    cov1T1P1_tabA cov1T1P1_tabB cov1T1P1_okS cov1T1P2_tabA cov1T1P2_tabB cov1T1P2_okS
    cov1T1P3_tabA cov1T1P3_tabB cov1T1P3_okS

include E hFr in
theorem cov1_fpfP2 (h2 : c1 = (cov1W2_2.map elem2Z).prod) : ∀ z ∈ RadN k θ (nf 1) 1,
    Node1Pi hθ (cov1F f c1, (srcComp (0 : k) 2)⁻¹) * z = z * Node1Pi hθ (cov1F f c1, (srcComp (0 : k) 2)⁻¹) → z = 1 :=
  fpfD_gen E hFr hθ f c1 cov1W2_2 (by decide +kernel) h2 cov1Word2_good
    cov1T2P1 cov1T2P2 cov1T2P3
    cov1T2P1_tabA cov1T2P1_tabB cov1T2P1_okS cov1T2P2_tabA cov1T2P2_tabB cov1T2P2_okS
    cov1T2P3_tabA cov1T2P3_tabB cov1T2P3_okS

include E hFr in
theorem cov1_fpfN3 (h2 : c1 = (cov1W2_3.map elem2Z).prod) : ∀ z ∈ NegRadN k θ (nf 1) 1,
    Node1Pi hθ (cov1F f c1, srcComp (0 : k) 2) * z = z * Node1Pi hθ (cov1F f c1, srcComp (0 : k) 2) → z = 1 :=
  fpfC_gen E hFr hθ f c1 cov1W2_3 (by decide +kernel) h2 cov1Word3_good
    cov1T3N1 cov1T3N2 cov1T3N3
    cov1T3N1_tabA cov1T3N1_tabB cov1T3N1_okS cov1T3N2_tabA cov1T3N2_tabB cov1T3N2_okS
    cov1T3N3_tabA cov1T3N3_tabB cov1T3N3_okS

include E hFr in
theorem cov1_fpfP4 (h2 : c1 = (cov1W2_4.map elem2Z).prod) : ∀ z ∈ RadN k θ (nf 1) 1,
    Node1Pi hθ (cov1F f c1, (srcComp (0 : k) 2)⁻¹) * z = z * Node1Pi hθ (cov1F f c1, (srcComp (0 : k) 2)⁻¹) → z = 1 :=
  fpfD_gen E hFr hθ f c1 cov1W2_4 (by decide +kernel) h2 cov1Word4_good
    cov1T4P1 cov1T4P2 cov1T4P3
    cov1T4P1_tabA cov1T4P1_tabB cov1T4P1_okS cov1T4P2_tabA cov1T4P2_tabB cov1T4P2_okS
    cov1T4P3_tabA cov1T4P3_tabB cov1T4P3_okS

include E hFr in
theorem cov1_fpfN5 (h2 : c1 = (cov1W2_5.map elem2Z).prod) : ∀ z ∈ NegRadN k θ (nf 1) 1,
    Node1Pi hθ (cov1F f c1, srcComp (0 : k) 2) * z = z * Node1Pi hθ (cov1F f c1, srcComp (0 : k) 2) → z = 1 :=
  fpfC_gen E hFr hθ f c1 cov1W2_5 (by decide +kernel) h2 cov1Word5_good
    cov1T5N1 cov1T5N2 cov1T5N3
    cov1T5N1_tabA cov1T5N1_tabB cov1T5N1_okS cov1T5N2_tabA cov1T5N2_tabB cov1T5N2_okS
    cov1T5N3_tabA cov1T5N3_tabB cov1T5N3_okS

include E hFr in
theorem cov1_fpfP6 (h2 : c1 = (cov1W2_6.map elem2Z).prod) : ∀ z ∈ RadN k θ (nf 1) 1,
    Node1Pi hθ (cov1F f c1, (srcComp (0 : k) 2)⁻¹) * z = z * Node1Pi hθ (cov1F f c1, (srcComp (0 : k) 2)⁻¹) → z = 1 :=
  fpfD_gen E hFr hθ f c1 cov1W2_6 (by decide +kernel) h2 cov1Word6_good
    cov1T6P1 cov1T6P2 cov1T6P3
    cov1T6P1_tabA cov1T6P1_tabB cov1T6P1_okS cov1T6P2_tabA cov1T6P2_tabB cov1T6P2_okS
    cov1T6P3_tabA cov1T6P3_tabB cov1T6P3_okS

include E hFr in
theorem cov1_fpfN7 (h2 : c1 = (cov1W2_7.map elem2Z).prod) : ∀ z ∈ NegRadN k θ (nf 1) 1,
    Node1Pi hθ (cov1F f c1, srcComp (0 : k) 2) * z = z * Node1Pi hθ (cov1F f c1, srcComp (0 : k) 2) → z = 1 :=
  fpfC_gen E hFr hθ f c1 cov1W2_7 (by decide +kernel) h2 cov1Word7_good
    cov1T7N1 cov1T7N2 cov1T7N3
    cov1T7N1_tabA cov1T7N1_tabB cov1T7N1_okS cov1T7N2_tabA cov1T7N2_tabB cov1T7N2_okS
    cov1T7N3_tabA cov1T7N3_tabB cov1T7N3_okS

include E hFr in
theorem cov1_fpfP8 (h2 : c1 = (cov1W2_8.map elem2Z).prod) : ∀ z ∈ RadN k θ (nf 1) 1,
    Node1Pi hθ (cov1F f c1, (srcComp (0 : k) 2)⁻¹) * z = z * Node1Pi hθ (cov1F f c1, (srcComp (0 : k) 2)⁻¹) → z = 1 :=
  fpfD_gen E hFr hθ f c1 cov1W2_8 (by decide +kernel) h2 cov1Word8_good
    cov1T8P1 cov1T8P2 cov1T8P3
    cov1T8P1_tabA cov1T8P1_tabB cov1T8P1_okS cov1T8P2_tabA cov1T8P2_tabB cov1T8P2_okS
    cov1T8P3_tabA cov1T8P3_tabB cov1T8P3_okS

include E hFr in
theorem cov1_fpfN9 (h2 : c1 = (cov1W2_9.map elem2Z).prod) : ∀ z ∈ NegRadN k θ (nf 1) 1,
    Node1Pi hθ (cov1F f c1, srcComp (0 : k) 2) * z = z * Node1Pi hθ (cov1F f c1, srcComp (0 : k) 2) → z = 1 :=
  fpfC_gen E hFr hθ f c1 cov1W2_9 (by decide +kernel) h2 cov1Word9_good
    cov1T9N1 cov1T9N2 cov1T9N3
    cov1T9N1_tabA cov1T9N1_tabB cov1T9N1_okS cov1T9N2_tabA cov1T9N2_tabB cov1T9N2_okS
    cov1T9N3_tabA cov1T9N3_tabB cov1T9N3_okS

include E hFr in
theorem cov1_fpfP10 (h2 : c1 = (cov1W2_10.map elem2Z).prod) : ∀ z ∈ RadN k θ (nf 1) 1,
    Node1Pi hθ (cov1F f c1, (srcComp (0 : k) 2)⁻¹) * z = z * Node1Pi hθ (cov1F f c1, (srcComp (0 : k) 2)⁻¹) → z = 1 :=
  fpfD_gen E hFr hθ f c1 cov1W2_10 (by decide +kernel) h2 cov1Word10_good
    cov1T10P1 cov1T10P2 cov1T10P3
    cov1T10P1_tabA cov1T10P1_tabB cov1T10P1_okS cov1T10P2_tabA cov1T10P2_tabB cov1T10P2_okS
    cov1T10P3_tabA cov1T10P3_tabB cov1T10P3_okS

end CFSG.LeanEval.Ore.ThreeFpf
