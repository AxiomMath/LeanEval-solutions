module

public import LeanEval.Ore.Sporadic.D3D42.Data
public import LeanEval.Ore.Sporadic.D3D42.LabRow
public import LeanEval.Ore.Sporadic.D3D42.CheckLab0
public import LeanEval.Ore.Sporadic.D3D42.CheckLab1
public import LeanEval.Ore.Sporadic.D3D42.CheckLab2
public import LeanEval.Ore.Sporadic.D3D42.CheckLab3
public import LeanEval.Ore.Sporadic.D3D42.CheckLab4
public import LeanEval.Ore.Sporadic.D3D42.CheckLab5
public import LeanEval.Ore.Sporadic.D3D42.CheckLab6
public import LeanEval.Ore.Sporadic.D3D42.CheckLab7
public import LeanEval.Ore.Sporadic.D3D42.CheckLab8
public import LeanEval.Ore.Sporadic.D3D42.CheckLab9
public import LeanEval.Ore.Sporadic.D3D42.CheckLab10
public import LeanEval.Ore.Sporadic.D3D42.CheckLab11
public import LeanEval.Ore.Sporadic.D3D42.CheckLab12
public import LeanEval.Ore.Sporadic.D3D42.CheckLab13
public import LeanEval.Ore.Sporadic.D3D42.CheckLab14
public import LeanEval.Ore.Sporadic.D3D42.CheckLab15
public import LeanEval.Ore.Sporadic.D3D42.CheckLab16
public import LeanEval.Ore.Sporadic.D3D42.CheckLab17
public import LeanEval.Ore.Sporadic.D3D42.CheckLab18
public import LeanEval.Ore.Sporadic.D3D42.CheckLab19
public import LeanEval.Ore.Sporadic.D3D42.CheckLab20
public import LeanEval.Ore.Sporadic.D3D42.CheckLab21
public import LeanEval.Ore.Sporadic.D3D42.CheckLab22
public import LeanEval.Ore.Sporadic.D3D42.CheckLab23
public import LeanEval.Ore.Sporadic.D3D42.CheckLab24
public import LeanEval.Ore.Sporadic.D3D42.CheckLab25
public import LeanEval.Ore.Sporadic.D3D42.CheckLab26
public import LeanEval.Ore.Sporadic.D3D42.CheckLab27
public import LeanEval.Ore.Sporadic.D3D42.CheckLab28
public import LeanEval.Ore.Sporadic.D3D42.CheckLab29
public import LeanEval.Ore.Sporadic.D3D42.CheckLab30
public import LeanEval.Ore.Sporadic.D3D42.CheckLab31
public import LeanEval.Ore.Sporadic.D3D42.CheckLab32
public import LeanEval.Ore.Sporadic.D3D42.CheckLab33
public import LeanEval.Ore.Sporadic.D3D42.CheckLab34
public import LeanEval.Ore.Sporadic.D3D42.CheckLab35
public import LeanEval.Ore.Sporadic.D3D42.CheckLab36
public import LeanEval.Ore.Sporadic.D3D42.CheckLab37
public import LeanEval.Ore.Sporadic.D3D42.CheckLab38
public import LeanEval.Ore.Sporadic.D3D42.CheckLab39
public import LeanEval.Ore.Sporadic.D3D42.CheckLab40
public import LeanEval.Ore.Sporadic.D3D42.CheckLab41
public import LeanEval.Ore.Sporadic.D3D42.CheckLab42
public import LeanEval.Ore.Sporadic.D3D42.CheckLab43
public import LeanEval.Ore.Sporadic.D3D42.CheckLab44
public import LeanEval.Ore.Sporadic.D3D42.CheckLab45
public import LeanEval.Ore.Sporadic.D3D42.CheckLab46
public import LeanEval.Ore.Sporadic.D3D42.CheckLab47
public import LeanEval.Ore.Sporadic.D3D42.CheckLab48
public import LeanEval.Ore.Sporadic.D3D42.CheckLab49
public import LeanEval.Ore.Sporadic.D3D42.CheckLab50
public import LeanEval.Ore.Sporadic.D3D42.CheckLab51
public import LeanEval.Ore.Sporadic.CertKit.Decomp

public section

namespace CFSG.LeanEval.Ore.CertKit.D3D42

theorem labInvOK_true : data.labInvOK = true := by
  have h : List.range 819 = List.range' 0 16 ++ List.range' 16 16 ++ List.range' 32 16 ++ List.range' 48 16 ++ List.range' 64 16 ++ List.range' 80 16 ++ List.range' 96 16 ++ List.range' 112 16 ++ List.range' 128 16 ++ List.range' 144 16 ++ List.range' 160 16 ++ List.range' 176 16 ++ List.range' 192 16 ++ List.range' 208 16 ++ List.range' 224 16 ++ List.range' 240 16 ++ List.range' 256 16 ++ List.range' 272 16 ++ List.range' 288 16 ++ List.range' 304 16 ++ List.range' 320 16 ++ List.range' 336 16 ++ List.range' 352 16 ++ List.range' 368 16 ++ List.range' 384 16 ++ List.range' 400 16 ++ List.range' 416 16 ++ List.range' 432 16 ++ List.range' 448 16 ++ List.range' 464 16 ++ List.range' 480 16 ++ List.range' 496 16 ++ List.range' 512 16 ++ List.range' 528 16 ++ List.range' 544 16 ++ List.range' 560 16 ++ List.range' 576 16 ++ List.range' 592 16 ++ List.range' 608 16 ++ List.range' 624 16 ++ List.range' 640 16 ++ List.range' 656 16 ++ List.range' 672 16 ++ List.range' 688 16 ++ List.range' 704 16 ++ List.range' 720 16 ++ List.range' 736 16 ++ List.range' 752 16 ++ List.range' 768 16 ++ List.range' 784 16 ++ List.range' 800 16 ++ List.range' 816 3 := by decide +kernel
  have e : data.labInvOK = (List.range 819).all labRow := rfl
  rw [e, h]
  simp only [List.all_append, Bool.and_eq_true, and_assoc]
  exact ⟨labChunk_0, labChunk_1, labChunk_2, labChunk_3, labChunk_4, labChunk_5, labChunk_6, labChunk_7, labChunk_8, labChunk_9, labChunk_10, labChunk_11, labChunk_12, labChunk_13, labChunk_14, labChunk_15, labChunk_16, labChunk_17, labChunk_18, labChunk_19, labChunk_20, labChunk_21, labChunk_22, labChunk_23, labChunk_24, labChunk_25, labChunk_26, labChunk_27, labChunk_28, labChunk_29, labChunk_30, labChunk_31, labChunk_32, labChunk_33, labChunk_34, labChunk_35, labChunk_36, labChunk_37, labChunk_38, labChunk_39, labChunk_40, labChunk_41, labChunk_42, labChunk_43, labChunk_44, labChunk_45, labChunk_46, labChunk_47, labChunk_48, labChunk_49, labChunk_50, labChunk_51⟩

end CFSG.LeanEval.Ore.CertKit.D3D42
