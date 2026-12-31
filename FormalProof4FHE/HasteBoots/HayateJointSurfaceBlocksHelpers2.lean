module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceHelpers2
public import FormalProof4FHE.HasteBoots.HayateRustMir

@[expose] public section
-- Generated from the normal ULLBC blocks by scripts/check-hayate-joint-surface.py.
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

set_option maxRecDepth 52000
set_option maxHeartbeats 18000000

namespace startProducts
def blocks : HayateRustMir.Method :=
  ⟨false,0x1,
   [⟨0,12,0,[.live 0,.live 23,.live 3,.live 4,.other 4,.live 5,.live 6,.live 7,.live 27,.other 27,.live 28,.other 28,.use 7 28,.other 6,.other 5,.live 8,.live 9,.other 9,.other 8],.invoke 3 (.visit ⟨1,0,0⟩) 2⟩,
    ⟨2,13,0,[.live 10,.live 11,.other 11,.live 12,.live 13,.live 14,.live 29,.other 29,.live 30,.other 30,.use 14 30,.other 13,.other 12],.invoke 10 (.visit ⟨2,0,4⟩) 4⟩,
    ⟨4,13,0,[.live 24,.live 25,.live 26,.other 26,.other 25,.use 24 25,.live 15,.live 16,.use 16 10,.live 17,.live 18,.live 19,.use 23 24,.other 19,.other 18,.other 17],.invoke 15 .other 6⟩,
    ⟨6,13,0,[.live 20,.live 21,.other 21,.live 22,.use 22 10],.invoke 20 .other 8⟩,
    ⟨8,13,0,[.other 0],.ret (some ⟨3,0,16⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end startProducts

namespace productLayers
def blocks : HayateRustMir.Method :=
  ⟨true,0x60002000180001,
   [⟨0,44,0,[.live 0,.live 26,.live 27,.live 37,.live 50,.live 51,.live 52,.live 53,.live 54,.live 55,.other 52,.other 51,.other 50,.live 5,.other 5,.live 6,.other 6,.live 7,.live 8,.live 9,.other 9],.invoke 8 .other 2⟩,
    ⟨2,47,0,[],.invoke 7 .other 5⟩,
    ⟨5,47,0,[.live 10,.other 10],.jump 8⟩,
    ⟨8,47,0,[.live 11,.live 12,.use 12 10,.live 13,.live 14,.other 14],.invoke 13 .other 10⟩,
    ⟨10,47,11,[.other 11],.bool 11 12 13 none⟩,
    ⟨12,47,0,[.live 18,.live 19,.live 20,.live 21,.other 21,.live 22,.use 22 10,.live 23,.live 24,.live 25,.use 25 10,.other 26,.other 27],.assertOk 14⟩,
    ⟨13,48,0,[.live 46,.live 47,.use 47 7,.live 48,.use 48 5,.live 49,.use 49 6,.other 46,.result 0 0],.ret (some ⟨2,0,26⟩)⟩,
    ⟨14,50,0,[.other 24,.other 23,.live 28,.live 29,.live 30,.live 31,.other 31,.other 30],.invoke 29 .other 15⟩,
    ⟨15,50,0,[.other 28,.live 32,.live 33,.live 34,.live 35,.other 35,.other 34],.invoke 33 .other 16⟩,
    ⟨16,50,0,[.other 32,.live 36,.use 36 4],.invoke 20 (.result ⟨1,0,32⟩) 17⟩,
    ⟨17,50,0,[],.invoke 19 (.branch 20) 18⟩,
    ⟨18,50,50,[.discriminant 37 19],.switchInt 37 [(0, 19), (1, 20)] 21⟩,
    ⟨19,51,51,[.live 40,.other 40,.use 18 40,.live 15,.other 52,.other 15,.live 16,.other 51,.other 16,.live 17,.other 50,.other 17,.discriminant 54 19],.switchInt 54 [(0, 22)] 22⟩,
    ⟨20,52,0,[.live 38,.other 38,.live 39,.use 39 38],.invoke 0 .residual 24⟩,
    ⟨21,52,0,[],.abort⟩,
    ⟨22,52,0,[.live 41,.other 52,.use 41 15],.drop 25⟩,
    ⟨24,52,52,[.discriminant 53 19],.switchInt 53 [(0, 27)] 27⟩,
    ⟨25,53,0,[.use 5 41,.live 42,.other 51,.use 42 16],.drop 28⟩,
    ⟨27,53,0,[],.drop 31⟩,
    ⟨28,53,0,[.use 6 42,.live 43,.live 44,.other 44,.live 45,.other 50,.use 45 17],.invoke 43 .other 32⟩,
    ⟨31,53,0,[],.drop 35⟩,
    ⟨32,53,0,[.other 10,.other 50,.other 51,.other 52],.jump 8⟩,
    ⟨35,53,0,[],.drop 39⟩,
    ⟨39,53,0,[],.ret (some ⟨2,0,78⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end productLayers

namespace lookupFinish
def blocks : HayateRustMir.Method :=
  ⟨false,0x41,
   [⟨0,14,0,[.live 0,.other 0,.live 3,.live 4,.other 4],.invoke 3 (.visit ⟨1,0,0⟩) 2⟩,
    ⟨2,16,3,[],.bool 3 3 4 none⟩,
    ⟨3,16,0,[.live 5,.live 6,.live 7,.other 7,.live 8,.other 8],.invoke 6 (.result ⟨2,0,6⟩) 6⟩,
    ⟨4,17,0,[.live 11,.other 11,.live 12,.live 13,.other 13,.live 14,.live 15,.live 16,.live 27,.other 27,.live 28,.other 28,.use 16 28,.other 15,.other 14,.live 17,.live 18,.live 19,.other 19,.other 18,.other 17],.invoke 12 (.visit ⟨3,0,8⟩) 8⟩,
    ⟨6,17,0,[.live 9,.live 10,.other 10,.other 9],.invoke 5 (.unwrap 6) 10⟩,
    ⟨8,17,0,[.live 20,.live 21,.other 21,.live 22,.live 23,.live 24,.live 29,.other 29,.live 30,.other 30,.use 24 30,.other 23,.other 22,.live 25,.live 26,.other 26,.other 25],.invoke 20 (.visit ⟨4,0,16⟩) 12⟩,
    ⟨10,17,0,[.other 0],.ret (some ⟨5,0,20⟩)⟩,
    ⟨12,18,0,[.other 0],.ret (some ⟨5,0,24⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end lookupFinish

namespace directUsed
def blocks : HayateRustMir.Method :=
  ⟨true,0x180000000000005c00001,
   [⟨0,55,0,[.live 0,.live 14,.live 19,.live 20,.live 26,.live 30,.live 47,.live 55,.live 56,.live 62,.live 63,.live 77,.live 78,.live 79,.live 80,.live 81,.live 4],.invoke 4 .other 2⟩,
    ⟨2,58,0,[.live 5,.other 5,.live 6,.live 7,.live 8,.live 9,.other 9],.invoke 8 .other 4⟩,
    ⟨4,58,0,[],.invoke 7 .other 7⟩,
    ⟨7,58,0,[],.invoke 6 .other 8⟩,
    ⟨8,58,0,[.live 10,.use 10 6],.jump 9⟩,
    ⟨9,58,0,[.live 11,.live 12,.live 13,.other 13,.other 12],.invoke 11 .other 10⟩,
    ⟨10,58,11,[.discriminant 14 11],.switchInt 14 [(0, 11), (1, 12)] 13⟩,
    ⟨11,58,0,[.live 70,.live 71,.live 72,.other 72],.invoke 71 .other 14⟩,
    ⟨12,58,0,[.live 15,.other 15,.live 16,.other 16,.live 17,.live 18,.use 18 15,.other 19,.other 20],.assertOk 15⟩,
    ⟨13,58,0,[],.abort⟩,
    ⟨14,58,15,[.other 70],.bool 70 16 17 none⟩,
    ⟨15,58,16,[.other 17],.bool 17 18 19 none⟩,
    ⟨16,58,0,[.live 73,.live 74,.live 75,.other 75,.other 74],.invoke 73 .other 20⟩,
    ⟨17,58,0,[.live 76,.use 76 4,.result 0 0],.ret (some ⟨2,0,34⟩)⟩,
    ⟨18,60,0,[.live 21,.live 22,.live 23,.live 24,.live 25,.other 77,.other 25],.invoke 24 (.result ⟨1,0,36⟩) 21⟩,
    ⟨19,63,0,[],.jump 9⟩,
    ⟨20,63,0,[.result 0 1],.jump 22⟩,
    ⟨21,63,0,[],.invoke 23 (.map 24) 23⟩,
    ⟨22,63,0,[],.drop 24⟩,
    ⟨23,63,0,[],.invoke 22 (.branch 23) 25⟩,
    ⟨24,63,0,[],.ret (some ⟨2,0,48⟩)⟩,
    ⟨25,64,64,[.discriminant 26 22],.switchInt 26 [(0, 26), (1, 27)] 13⟩,
    ⟨26,65,65,[.live 29,.other 29,.use 21 29,.discriminant 79 22],.switchInt 79 [(1, 28)] 28⟩,
    ⟨27,66,0,[.live 27,.other 27,.live 28,.use 28 27],.invoke 0 .residual 30⟩,
    ⟨28,66,29,[.discriminant 30 5],.switchInt 30 [(1, 31)] 32⟩,
    ⟨30,66,66,[.discriminant 80 22],.switchInt 80 [(1, 33)] 33⟩,
    ⟨31,67,0,[.live 31,.other 31,.live 32,.live 33,.other 33,.live 34,.other 34],.invoke 32 .other 34⟩,
    ⟨32,67,0,[.live 38,.live 39,.use 39 21,.other 38,.use 5 38],.jump 35⟩,
    ⟨33,67,0,[],.jump 36⟩,
    ⟨34,67,35,[],.bool 32 37 38 none⟩,
    ⟨35,67,0,[.live 40,.live 41,.other 41,.live 42,.live 43,.live 44,.live 45,.other 45,.other 44],.invoke 43 .other 39⟩,
    ⟨36,67,0,[],.jump 22⟩,
    ⟨37,67,0,[.live 35,.live 36,.live 37,.other 37,.other 36],.invoke 35 .other 40⟩,
    ⟨38,67,0,[],.jump 35⟩,
    ⟨39,67,0,[.other 42,.live 46,.other 78,.other 46],.invoke 40 .other 41⟩,
    ⟨40,67,0,[.result 0 1],.jump 36⟩,
    ⟨41,67,42,[.discriminant 47 40],.switchInt 47 [(1, 42)] 43⟩,
    ⟨42,67,0,[.live 48,.other 48,.live 49,.live 50,.live 51,.live 52,.live 53,.live 54,.use 54 48,.other 55,.other 56],.assertOk 44⟩,
    ⟨43,67,0,[.live 67,.live 68,.other 68,.live 69,.use 69 15],.invoke 67 .other 45⟩,
    ⟨44,67,0,[.other 53,.other 52],.invoke 51 .other 46⟩,
    ⟨45,67,0,[],.jump 47⟩,
    ⟨46,67,0,[.other 50,.live 57,.live 58,.live 59,.live 60,.live 61,.use 61 15,.other 62,.other 63],.assertOk 48⟩,
    ⟨47,67,0,[],.jump 9⟩,
    ⟨48,67,0,[.other 60,.other 59],.invoke 58 .other 49⟩,
    ⟨49,67,0,[.other 57],.invoke 49 .other 50⟩,
    ⟨50,67,51,[],.bool 49 51 52 none⟩,
    ⟨51,67,0,[],.jump 47⟩,
    ⟨52,67,0,[.live 64,.live 65,.live 66,.other 66,.other 65],.invoke 64 .other 53⟩,
    ⟨53,67,0,[.result 0 1],.jump 36⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end directUsed

namespace helper36
def blocks : HayateRustMir.Method :=
  ⟨true,0x1,
   [⟨0,34,0,[.live 0,.live 7,.live 22,.live 33,.live 34,.live 35,.live 36,.live 37,.live 38,.live 3,.live 4,.live 5,.live 6,.other 6],.invoke 5 .other 2⟩,
    ⟨2,34,0,[],.invoke 4 (.branch 5) 4⟩,
    ⟨4,34,5,[.discriminant 7 4],.switchInt 7 [(0, 5), (1, 6)] 7⟩,
    ⟨5,34,6,[.live 10,.other 10,.use 3 10,.discriminant 33 4],.switchInt 33 [(1, 8)] 8⟩,
    ⟨6,34,0,[.live 8,.other 8,.live 9,.use 9 8],.invoke 0 .residual 10⟩,
    ⟨7,34,0,[],.abort⟩,
    ⟨8,34,9,[.live 11,.live 12,.other 12,.other 11],.bool 11 11 12 none⟩,
    ⟨10,34,11,[.discriminant 36 4],.switchInt 36 [(1, 13)] 13⟩,
    ⟨11,34,0,[.live 13,.live 14,.live 15,.other 15,.other 14],.invoke 13 .other 15⟩,
    ⟨12,34,0,[.live 16,.live 17,.live 18,.live 19,.live 20,.live 21,.other 21],.invoke 20 .other 17⟩,
    ⟨13,34,0,[],.jump 18⟩,
    ⟨15,34,0,[.result 0 1],.jump 18⟩,
    ⟨17,34,0,[.other 19],.invoke 18 .other 20⟩,
    ⟨18,34,0,[],.ret (some ⟨2,0,36⟩)⟩,
    ⟨20,35,0,[],.invoke 17 (.branch 18) 22⟩,
    ⟨22,35,23,[.discriminant 22 17],.switchInt 22 [(0, 23), (1, 24)] 7⟩,
    ⟨23,35,24,[.live 25,.other 25,.use 16 25,.discriminant 34 17],.switchInt 34 [(1, 25)] 25⟩,
    ⟨24,35,0,[.live 23,.other 23,.live 24,.use 24 23],.invoke 0 .residual 27⟩,
    ⟨25,35,0,[],.drop 28⟩,
    ⟨27,35,28,[.discriminant 35 17],.switchInt 35 [(1, 29)] 29⟩,
    ⟨28,35,0,[.live 26,.live 27,.other 27,.live 28,.live 29,.live 30,.live 39,.other 39,.live 40,.other 40,.use 30 40,.other 29,.other 28,.live 31,.other 31],.invoke 26 (.visit ⟨1,0,56⟩) 31⟩,
    ⟨29,35,0,[],.drop 32⟩,
    ⟨31,35,0,[.live 32,.use 32 3,.result 0 0],.ret (some ⟨2,0,62⟩)⟩,
    ⟨32,37,0,[],.jump 18⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper36

namespace helper37
def blocks : HayateRustMir.Method :=
  ⟨false,0x1,
   [⟨0,30,0,[.live 0,.live 34,.live 3,.live 4,.other 4],.invoke 3 .other 2⟩,
    ⟨2,30,3,[],.bool 3 3 4 none⟩,
    ⟨3,30,0,[.live 5,.live 6,.other 6,.other 5,.live 7,.live 8,.live 9,.other 9,.live 10,.use 10 5],.invoke 8 .other 6⟩,
    ⟨4,30,0,[.live 25,.live 26,.other 26],.invoke 25 .other 8⟩,
    ⟨6,30,0,[.live 11,.live 12,.other 12,.other 11],.invoke 7 .other 10⟩,
    ⟨8,30,0,[.live 27,.live 28,.live 29,.other 29,.other 28],.invoke 27 .other 12⟩,
    ⟨10,30,0,[.live 13,.live 14,.other 14,.live 15,.live 16,.live 17,.live 44,.other 44,.live 45,.other 45,.use 17 45,.other 16,.other 15,.live 18,.use 18 7],.invoke 13 (.visit ⟨1,0,20⟩) 14⟩,
    ⟨12,30,0,[.live 30,.use 30 27],.jump 17⟩,
    ⟨14,30,0,[.live 19,.live 20,.live 21,.live 22,.other 22,.other 21],.invoke 20 .other 19⟩,
    ⟨17,30,0,[.live 31,.live 32,.live 33,.other 33,.other 32],.invoke 31 .other 20⟩,
    ⟨19,30,0,[.other 19,.live 23,.other 23,.live 24,.use 24 5],.invoke 0 .other 22⟩,
    ⟨20,30,21,[.discriminant 34 31],.switchInt 34 [(0, 23), (1, 24)] 25⟩,
    ⟨22,30,0,[],.drop 26⟩,
    ⟨23,30,0,[.use 0 25],.ret (some ⟨3,0,46⟩)⟩,
    ⟨24,31,0,[.live 35,.live 36,.other 36,.live 37,.live 38,.other 38,.live 39,.live 40,.live 41,.live 46,.other 46,.live 47,.other 47,.use 41 47,.other 40,.other 39,.live 42,.live 43,.other 43,.other 42],.invoke 37 (.visit ⟨2,0,48⟩) 27⟩,
    ⟨25,31,0,[],.abort⟩,
    ⟨26,31,0,[],.ret (some ⟨3,0,52⟩)⟩,
    ⟨27,31,0,[],.invoke 35 .other 28⟩,
    ⟨28,31,0,[],.jump 17⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper37

namespace helper38
def blocks : HayateRustMir.Method :=
  ⟨true,0x1,
   [⟨0,31,0,[.live 0,.live 25,.live 44,.live 45,.live 46,.live 47,.other 44,.live 4,.other 4,.live 5,.live 6,.other 6,.live 7,.live 8,.live 9,.live 48,.other 48,.live 49,.other 49,.use 9 49,.other 8,.other 7,.live 10,.live 11,.other 11,.other 10],.invoke 5 (.visit ⟨1,0,0⟩) 2⟩,
    ⟨2,32,0,[.live 14,.live 15,.other 15,.live 16,.use 16 4],.invoke 14 (.visit ⟨2,0,4⟩) 4⟩,
    ⟨4,32,0,[.live 12,.other 44,.other 12,.live 13,.other 13,.live 17,.live 18,.live 19,.live 20,.live 21,.live 22,.live 23,.live 24,.other 24,.other 23],.invoke 22 .other 6⟩,
    ⟨6,32,0,[.other 21],.invoke 20 .other 9⟩,
    ⟨9,32,0,[],.invoke 19 (.map 20) 12⟩,
    ⟨12,32,0,[],.invoke 18 (.branch 19) 14⟩,
    ⟨14,32,15,[.discriminant 25 18],.switchInt 25 [(0, 15), (1, 16)] 17⟩,
    ⟨15,32,16,[.live 28,.other 28,.use 17 28,.discriminant 45 18],.switchInt 45 [(0, 18)] 18⟩,
    ⟨16,32,0,[.live 26,.other 26,.live 27,.use 27 26],.invoke 0 .residual 20⟩,
    ⟨17,32,0,[],.abort⟩,
    ⟨18,32,0,[.live 29,.live 30,.use 30 4,.live 31,.other 31,.live 32,.live 33,.live 34,.live 35,.other 35,.other 34],.invoke 33 .other 22⟩,
    ⟨20,32,21,[.discriminant 46 18],.switchInt 46 [(0, 23)] 23⟩,
    ⟨22,32,0,[.other 32,.live 36,.live 37,.live 38,.live 39,.other 39,.other 38],.invoke 37 .other 25⟩,
    ⟨23,32,0,[],.drop 26⟩,
    ⟨25,32,0,[.other 36],.invoke 29 .other 27⟩,
    ⟨26,32,0,[],.drop 28⟩,
    ⟨27,32,0,[.live 40,.live 41,.use 41 17,.live 42,.other 44,.use 42 12,.live 43,.use 43 29,.other 40,.result 0 0],.drop 29⟩,
    ⟨28,32,0,[.other 44],.ret (some ⟨3,0,56⟩)⟩,
    ⟨29,33,0,[.other 44],.ret (some ⟨3,0,58⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper38

namespace stackedPreflight
def blocks : HayateRustMir.Method :=
  ⟨true,0x1,
   [⟨0,31,0,[.live 0,.live 5,.live 6,.other 6],.invoke 5 .other 2⟩,
    ⟨2,31,3,[],.bool 5 3 4 none⟩,
    ⟨3,31,0,[],.jump 5⟩,
    ⟨4,31,0,[.live 7,.live 8,.other 8],.invoke 7 .other 7⟩,
    ⟨5,31,0,[.live 15,.live 16,.live 17,.other 17,.other 16],.invoke 15 .other 9⟩,
    ⟨7,31,8,[],.bool 7 10 11 none⟩,
    ⟨9,31,0,[.result 0 1],.ret (some ⟨3,0,18⟩)⟩,
    ⟨10,33,0,[],.jump 5⟩,
    ⟨11,33,0,[.live 9,.live 10,.live 11,.live 12,.other 12],.invoke 11 .other 13⟩,
    ⟨13,33,0,[.other 10,.live 13,.live 14,.other 14,.other 13],.invoke 9 .other 15⟩,
    ⟨15,33,16,[],.bool 9 16 17 none⟩,
    ⟨16,33,0,[],.jump 5⟩,
    ⟨17,33,0,[.live 18,.live 19,.live 20,.live 21,.other 21],.invoke 20 .other 19⟩,
    ⟨19,33,0,[.other 19,.live 22,.live 23,.other 23,.other 22],.invoke 18 .other 21⟩,
    ⟨21,33,22,[],.bool 18 22 23 none⟩,
    ⟨22,33,0,[.live 24,.live 25,.live 26,.other 26,.other 25],.invoke 24 .other 25⟩,
    ⟨23,33,0,[.live 27,.live 28,.other 28,.live 29,.live 30,.live 31,.live 38,.other 38,.live 39,.other 39,.use 31 39,.other 30,.other 29,.live 32,.live 33,.other 33,.other 32],.invoke 27 (.visit ⟨1,0,46⟩) 27⟩,
    ⟨25,33,0,[.result 0 1],.ret (some ⟨3,0,50⟩)⟩,
    ⟨27,35,0,[.live 34,.other 34,.live 35,.other 35,.live 36,.other 36,.live 37,.other 37],.invoke 0 (.result ⟨2,0,54⟩) 29⟩,
    ⟨29,35,0,[],.ret (some ⟨3,0,58⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end stackedPreflight

namespace stackedUsed
def blocks : HayateRustMir.Method :=
  ⟨true,0x180000000000005c00001,
   [⟨0,55,0,[.live 0,.live 14,.live 19,.live 20,.live 26,.live 30,.live 47,.live 55,.live 56,.live 62,.live 63,.live 77,.live 78,.live 79,.live 80,.live 81,.live 4],.invoke 4 .other 2⟩,
    ⟨2,58,0,[.live 5,.other 5,.live 6,.live 7,.live 8,.live 9,.other 9],.invoke 8 .other 4⟩,
    ⟨4,58,0,[],.invoke 7 .other 7⟩,
    ⟨7,58,0,[],.invoke 6 .other 8⟩,
    ⟨8,58,0,[.live 10,.use 10 6],.jump 9⟩,
    ⟨9,58,0,[.live 11,.live 12,.live 13,.other 13,.other 12],.invoke 11 .other 10⟩,
    ⟨10,58,11,[.discriminant 14 11],.switchInt 14 [(0, 11), (1, 12)] 13⟩,
    ⟨11,58,0,[.live 70,.live 71,.live 72,.other 72],.invoke 71 .other 14⟩,
    ⟨12,58,0,[.live 15,.other 15,.live 16,.other 16,.live 17,.live 18,.use 18 15,.other 19,.other 20],.assertOk 15⟩,
    ⟨13,58,0,[],.abort⟩,
    ⟨14,58,15,[.other 70],.bool 70 16 17 none⟩,
    ⟨15,58,16,[.other 17],.bool 17 18 19 none⟩,
    ⟨16,58,0,[.live 73,.live 74,.live 75,.other 75,.other 74],.invoke 73 .other 20⟩,
    ⟨17,58,0,[.live 76,.use 76 4,.result 0 0],.ret (some ⟨2,0,34⟩)⟩,
    ⟨18,60,0,[.live 21,.live 22,.live 23,.live 24,.live 25,.other 77,.other 25],.invoke 24 (.result ⟨1,0,36⟩) 21⟩,
    ⟨19,63,0,[],.jump 9⟩,
    ⟨20,63,0,[.result 0 1],.jump 22⟩,
    ⟨21,63,0,[],.invoke 23 (.map 24) 23⟩,
    ⟨22,63,0,[],.drop 24⟩,
    ⟨23,63,0,[],.invoke 22 (.branch 23) 25⟩,
    ⟨24,63,0,[],.ret (some ⟨2,0,48⟩)⟩,
    ⟨25,64,64,[.discriminant 26 22],.switchInt 26 [(0, 26), (1, 27)] 13⟩,
    ⟨26,65,65,[.live 29,.other 29,.use 21 29,.discriminant 79 22],.switchInt 79 [(1, 28)] 28⟩,
    ⟨27,66,0,[.live 27,.other 27,.live 28,.use 28 27],.invoke 0 .residual 30⟩,
    ⟨28,66,29,[.discriminant 30 5],.switchInt 30 [(1, 31)] 32⟩,
    ⟨30,66,66,[.discriminant 80 22],.switchInt 80 [(1, 33)] 33⟩,
    ⟨31,67,0,[.live 31,.other 31,.live 32,.live 33,.other 33,.live 34,.other 34],.invoke 32 .other 34⟩,
    ⟨32,67,0,[.live 38,.live 39,.use 39 21,.other 38,.use 5 38],.jump 35⟩,
    ⟨33,67,0,[],.jump 36⟩,
    ⟨34,67,35,[],.bool 32 37 38 none⟩,
    ⟨35,67,0,[.live 40,.live 41,.other 41,.live 42,.live 43,.live 44,.live 45,.other 45,.other 44],.invoke 43 .other 39⟩,
    ⟨36,67,0,[],.jump 22⟩,
    ⟨37,67,0,[.live 35,.live 36,.live 37,.other 37,.other 36],.invoke 35 .other 40⟩,
    ⟨38,67,0,[],.jump 35⟩,
    ⟨39,67,0,[.other 42,.live 46,.other 78,.other 46],.invoke 40 .other 41⟩,
    ⟨40,67,0,[.result 0 1],.jump 36⟩,
    ⟨41,67,42,[.discriminant 47 40],.switchInt 47 [(1, 42)] 43⟩,
    ⟨42,67,0,[.live 48,.other 48,.live 49,.live 50,.live 51,.live 52,.live 53,.live 54,.use 54 48,.other 55,.other 56],.assertOk 44⟩,
    ⟨43,67,0,[.live 67,.live 68,.other 68,.live 69,.use 69 15],.invoke 67 .other 45⟩,
    ⟨44,67,0,[.other 53,.other 52],.invoke 51 .other 46⟩,
    ⟨45,67,0,[],.jump 47⟩,
    ⟨46,67,0,[.other 50,.live 57,.live 58,.live 59,.live 60,.live 61,.use 61 15,.other 62,.other 63],.assertOk 48⟩,
    ⟨47,67,0,[],.jump 9⟩,
    ⟨48,67,0,[.other 60,.other 59],.invoke 58 .other 49⟩,
    ⟨49,67,0,[.other 57],.invoke 49 .other 50⟩,
    ⟨50,67,51,[],.bool 49 51 52 none⟩,
    ⟨51,67,0,[],.jump 47⟩,
    ⟨52,67,0,[.live 64,.live 65,.live 66,.other 66,.other 65],.invoke 64 .other 53⟩,
    ⟨53,67,0,[.result 0 1],.jump 36⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end stackedUsed

namespace knownStep
def blocks : HayateRustMir.Method :=
  ⟨true,0x1,
   [⟨0,6,0,[.live 0,.live 3,.live 4,.live 5,.live 13,.other 3,.other 4,.other 5,.live 6,.other 13,.other 6,.live 7,.other 7,.live 8,.live 9,.live 10,.live 11,.other 11,.live 12,.use 12 3],.invoke 10 .other 2⟩,
    ⟨2,6,0,[.other 9,.other 8],.invoke 0 (.result ⟨1,0,4⟩) 4⟩,
    ⟨4,6,0,[],.ret (some ⟨2,0,8⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end knownStep

namespace extractStep
def blocks : HayateRustMir.Method :=
  ⟨true,0x1f801038800000006101c01,
   [⟨0,58,0,[.live 0,.live 3,.live 4,.live 5,.live 20,.live 59,.live 72,.live 77,.live 78,.live 79,.live 80,.live 81,.live 82,.live 83,.live 84,.live 85,.live 86,.live 87,.live 88,.live 89,.live 90,.live 91,.other 3,.other 4,.other 5,.other 82,.live 6,.other 6,.live 7,.other 7,.live 8,.other 8,.live 9,.live 10,.live 11,.live 12,.live 13,.other 77,.other 13,.live 14,.other 14,.live 15,.live 16,.live 17,.live 18,.other 18,.live 19,.use 19 3],.invoke 17 .other 2⟩,
    ⟨2,70,0,[.other 16,.other 15],.invoke 12 (.result ⟨1,0,4⟩) 4⟩,
    ⟨4,70,0,[],.invoke 11 (.map 12) 6⟩,
    ⟨6,70,0,[],.invoke 10 (.branch 11) 7⟩,
    ⟨7,70,70,[.discriminant 20 10],.switchInt 20 [(0, 8), (1, 9)] 10⟩,
    ⟨8,71,71,[.live 23,.other 23,.other 82,.use 9 23,.discriminant 83 10],.switchInt 83 [(0, 11)] 11⟩,
    ⟨9,72,0,[.live 21,.other 21,.live 22,.use 22 21],.invoke 0 .residual 13⟩,
    ⟨10,72,0,[],.abort⟩,
    ⟨11,72,0,[.live 24,.live 25,.live 26,.live 27,.other 78,.other 27,.live 28,.other 28,.live 29,.other 29,.live 30,.live 31,.live 32,.live 33,.live 34,.live 35,.other 79,.other 35,.live 36,.use 36 3],.invoke 34 .other 15⟩,
    ⟨13,73,73,[.discriminant 88 10],.switchInt 88 [(0, 16)] 16⟩,
    ⟨15,74,0,[.other 33,.other 32],.invoke 31 .other 19⟩,
    ⟨16,74,0,[],.jump 20⟩,
    ⟨19,74,0,[.other 30,.live 37,.live 38,.live 39,.live 40,.live 41,.live 42,.other 80,.other 42,.live 43,.use 43 3],.invoke 41 .other 24⟩,
    ⟨20,74,0,[.other 82],.ret (some ⟨4,0,40⟩)⟩,
    ⟨24,75,0,[.other 40,.other 39],.invoke 38 .other 26⟩,
    ⟨26,75,0,[.other 37,.live 44,.live 45,.live 46,.other 81,.other 46,.live 47,.use 47 3],.invoke 45 .other 27⟩,
    ⟨27,75,0,[.other 44,.live 48,.live 49,.live 50,.live 51,.other 51,.other 50],.invoke 49 .other 28⟩,
    ⟨28,75,0,[.other 48,.live 52,.live 53,.live 54,.live 55,.live 56,.live 57,.other 57,.live 58,.use 58 3],.invoke 56 .other 29⟩,
    ⟨29,75,0,[.other 55,.other 54],.invoke 53 .other 30⟩,
    ⟨30,75,0,[.other 52],.invoke 26 (.result ⟨3,0,60⟩) 31⟩,
    ⟨31,75,0,[],.invoke 25 (.branch 26) 32⟩,
    ⟨32,75,75,[.discriminant 59 25],.switchInt 59 [(0, 33), (1, 34)] 10⟩,
    ⟨33,76,76,[.live 62,.other 62,.use 24 62,.discriminant 84 25],.switchInt 84 [(0, 35)] 35⟩,
    ⟨34,77,0,[.live 60,.other 60,.live 61,.use 61 60],.invoke 0 .residual 37⟩,
    ⟨35,77,0,[.live 63,.live 64,.live 65,.live 66,.other 66,.live 67,.other 67,.live 68,.live 69,.live 70,.live 71,.other 71,.other 70],.invoke 69 .other 39⟩,
    ⟨37,79,79,[.discriminant 87 25],.switchInt 87 [(0, 40)] 40⟩,
    ⟨39,80,0,[.other 68],.invoke 65 (.result ⟨2,0,78⟩) 42⟩,
    ⟨40,80,0,[],.jump 43⟩,
    ⟨42,80,0,[],.invoke 64 (.map 65) 44⟩,
    ⟨43,80,0,[],.drop 20⟩,
    ⟨44,80,0,[],.invoke 63 (.branch 64) 45⟩,
    ⟨45,80,80,[.discriminant 72 63],.switchInt 72 [(0, 46), (1, 47)] 10⟩,
    ⟨46,81,81,[.live 75,.other 75,.discriminant 85 63],.switchInt 85 [(1, 48)] 48⟩,
    ⟨47,82,0,[.live 73,.other 73,.live 74,.use 74 73],.invoke 0 .residual 50⟩,
    ⟨48,82,0,[.live 76,.other 82,.other 76,.result 0 0],.drop 51⟩,
    ⟨50,82,82,[.discriminant 86 63],.switchInt 86 [(1, 52)] 52⟩,
    ⟨51,83,0,[],.drop 53⟩,
    ⟨52,83,0,[],.drop 43⟩,
    ⟨53,83,0,[],.drop 55⟩,
    ⟨55,83,0,[.other 82],.ret (some ⟨4,0,110⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end extractStep

namespace directIssue
def blocks : HayateRustMir.Method :=
  ⟨true,0x6000000000806000001,
   [⟨0,44,0,[.live 0,.live 14,.live 15,.live 35,.live 39,.live 73,.live 74,.live 75,.live 5,.other 5,.live 6,.other 6,.live 7,.other 7],.jump 1⟩,
    ⟨1,47,0,[.live 8,.live 9,.use 9 7,.live 10,.live 11,.other 11],.invoke 10 .other 3⟩,
    ⟨3,47,4,[.other 8],.bool 8 4 5 none⟩,
    ⟨4,47,0,[.live 12,.live 13,.use 13 7,.other 14,.other 15],.assertOk 7⟩,
    ⟨5,47,0,[.live 67,.live 68,.use 68 5],.invoke 67 .other 9⟩,
    ⟨7,47,0,[.other 12,.live 16,.live 17,.other 17,.live 18,.live 19,.live 20,.live 21,.other 21,.other 20],.invoke 19 .other 11⟩,
    ⟨9,47,0,[.live 65,.other 65,.live 66,.other 66,.live 69,.live 70,.use 70 65,.live 71,.use 71 66,.live 72,.use 72 6,.other 69,.result 0 0],.ret (some ⟨2,0,18⟩)⟩,
    ⟨11,49,0,[.other 18],.invoke 16 .other 13⟩,
    ⟨13,49,0,[.live 24,.live 25,.live 26,.live 27,.other 27,.live 28,.live 29,.other 29,.other 28,.live 30,.other 30,.live 31,.live 32,.live 33,.live 34,.other 34,.other 33],.invoke 32 .other 15⟩,
    ⟨15,50,0,[.other 31],.invoke 26 (.result ⟨1,0,30⟩) 18⟩,
    ⟨18,50,0,[],.invoke 25 (.branch 26) 19⟩,
    ⟨19,50,50,[.discriminant 35 25],.switchInt 35 [(0, 20), (1, 21)] 22⟩,
    ⟨20,51,51,[.live 38,.other 38,.use 24 38,.live 22,.other 22,.live 23,.other 23,.discriminant 73 25],.switchInt 73 [(1, 23)] 23⟩,
    ⟨21,52,0,[.live 36,.other 36,.live 37,.use 37 36],.invoke 0 .residual 25⟩,
    ⟨22,52,0,[],.abort⟩,
    ⟨23,52,24,[.discriminant 39 5],.switchInt 39 [(1, 26)] 30⟩,
    ⟨25,52,52,[.discriminant 74 25],.switchInt 74 [(1, 27)] 27⟩,
    ⟨26,53,27,[.live 40,.other 40,.live 41,.other 41,.live 42,.live 43,.use 43 40,.live 44,.use 44 22,.other 42],.bool 42 28 29 none⟩,
    ⟨27,53,0,[],.jump 31⟩,
    ⟨28,53,0,[],.jump 32⟩,
    ⟨29,53,30,[.live 45,.live 46,.use 46 41,.live 47,.use 47 23,.other 45],.bool 45 33 34 none⟩,
    ⟨30,53,0,[.live 51,.live 52,.live 53,.use 53 22,.live 54,.use 54 23,.other 52,.other 51,.use 5 51,.live 55,.live 56,.other 56],.invoke 55 .other 35⟩,
    ⟨31,53,0,[],.drop 36⟩,
    ⟨32,53,0,[.live 48,.live 49,.live 50,.other 50,.other 49],.invoke 48 .other 37⟩,
    ⟨33,53,0,[],.jump 32⟩,
    ⟨34,53,0,[],.jump 30⟩,
    ⟨35,53,36,[.live 57,.live 58,.use 58 6,.live 59,.live 60,.use 60 55,.other 59,.other 57],.bool 57 38 39 none⟩,
    ⟨36,53,0,[],.ret (some ⟨2,0,72⟩)⟩,
    ⟨37,54,0,[.result 0 1],.jump 40⟩,
    ⟨38,54,0,[.live 61,.live 62,.live 63,.other 63,.other 62],.invoke 61 .other 41⟩,
    ⟨39,54,0,[.live 64,.use 64 55,.other 6,.other 7],.drop 42⟩,
    ⟨40,54,0,[],.jump 31⟩,
    ⟨41,54,0,[.result 0 1],.jump 40⟩,
    ⟨42,54,0,[],.jump 1⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end directIssue

namespace lookupChild
def blocks : HayateRustMir.Method :=
  ⟨false,0x1001,
   [⟨0,20,0,[.live 0,.live 3,.live 4,.other 4,.live 5,.live 6,.live 7,.live 41,.other 41,.live 42,.other 42,.use 7 42,.other 6,.other 5,.live 8,.live 9,.other 9,.other 8],.invoke 3 (.visit ⟨1,0,0⟩) 2⟩,
    ⟨2,21,0,[.live 10,.live 11,.other 11],.invoke 10 (.visit ⟨2,0,4⟩) 4⟩,
    ⟨4,21,5,[],.bool 10 5 6 none⟩,
    ⟨5,21,0,[.live 12,.live 13,.other 13,.live 14,.live 15,.live 16,.live 43,.other 43,.live 44,.other 44,.use 16 44,.other 15,.other 14,.live 17,.live 18,.live 19,.live 45,.other 45,.live 46,.other 46,.use 19 46,.other 18,.other 17],.invoke 12 (.result ⟨3,0,10⟩) 8⟩,
    ⟨6,22,0,[.live 22,.other 22,.live 23,.live 24,.other 24,.live 25,.live 26,.live 27,.live 47,.other 47,.live 48,.other 48,.use 27 48,.other 26,.other 25,.live 28,.live 29,.live 30,.other 30,.other 29,.other 28],.invoke 23 (.visit ⟨4,0,12⟩) 10⟩,
    ⟨8,22,0,[.live 20,.live 21,.other 21,.other 20],.invoke 0 (.unwrap 12) 12⟩,
    ⟨10,23,0,[.live 31],.invoke 31 (.visit ⟨5,0,20⟩) 14⟩,
    ⟨12,23,0,[],.ret (some ⟨7,0,24⟩)⟩,
    ⟨14,23,0,[.live 32,.live 33,.other 33,.live 34,.live 35,.live 36,.live 49,.other 49,.live 50,.other 50,.use 36 50,.other 35,.other 34,.live 37,.live 38,.live 39,.live 40,.other 40],.invoke 39 .other 16⟩,
    ⟨16,23,0,[.other 38,.other 37],.invoke 32 (.visit ⟨6,0,32⟩) 18⟩,
    ⟨18,23,0,[.use 0 31],.ret (some ⟨7,0,36⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end lookupChild

namespace repeatProducts
def blocks : HayateRustMir.Method :=
  ⟨true,0x1,
   [⟨0,30,0,[.live 0,.live 26,.live 27,.live 50,.other 50,.live 7,.other 7],.jump 1⟩,
    ⟨1,30,0,[.live 8,.live 9,.use 9 7,.live 10,.live 11,.other 11],.invoke 10 .other 3⟩,
    ⟨3,30,4,[.other 8],.bool 8 6 7 none⟩,
    ⟨6,30,0,[.live 15,.live 16,.other 16,.live 17,.live 18,.other 18],.invoke 17 .other 8⟩,
    ⟨7,30,0,[.live 49,.use 49 6,.result 0 0],.ret (some ⟨2,0,14⟩)⟩,
    ⟨8,32,0,[.live 19,.live 20,.live 21,.other 21],.invoke 20 .other 9⟩,
    ⟨9,32,0,[.other 19],.invoke 15 (.visit ⟨1,0,18⟩) 10⟩,
    ⟨10,32,0,[.live 12,.other 50,.other 12,.live 13,.other 13,.live 14,.other 14,.live 24,.live 25,.other 25],.invoke 24 .other 12⟩,
    ⟨12,32,0,[.other 26,.other 27],.assertOk 15⟩,
    ⟨15,32,0,[.live 22,.other 22,.live 23,.other 23,.live 28,.live 29,.live 30,.live 31,.use 31 22,.live 32,.use 32 23],.invoke 30 .other 17⟩,
    ⟨17,32,0,[.other 29,.live 33,.live 34,.live 35,.live 36,.live 37,.live 38,.other 38,.other 37],.invoke 36 .other 19⟩,
    ⟨19,32,0,[.other 35,.live 39,.use 39 14,.live 40,.other 40],.invoke 34 .other 20⟩,
    ⟨20,32,0,[.other 33],.invoke 28 .other 21⟩,
    ⟨21,32,22,[],.bool 28 22 23 none⟩,
    ⟨22,32,0,[.live 41,.other 41,.result 0 1],.drop 24⟩,
    ⟨23,32,0,[.live 42,.live 43,.other 43,.live 44,.live 45,.use 45 2,.live 46,.live 47,.other 50,.use 47 12,.live 48,.use 48 14,.other 46,.other 44],.invoke 42 .other 25⟩,
    ⟨24,32,0,[],.drop 26⟩,
    ⟨25,32,0,[.other 7],.drop 27⟩,
    ⟨26,32,0,[.other 50],.drop 28⟩,
    ⟨27,32,0,[.other 50],.jump 1⟩,
    ⟨28,32,0,[],.ret (some ⟨2,0,56⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end repeatProducts

namespace productLayer
def blocks : HayateRustMir.Method :=
  ⟨true,0x6000000000000000101800000000001,
   [⟨0,68,0,[.live 0,.live 33,.live 42,.live 43,.live 56,.live 76,.live 85,.live 86,.live 121,.live 122,.live 123,.live 7,.live 8,.use 8 2,.other 7,.live 9,.live 10,.live 11,.other 11],.invoke 10 .other 2⟩,
    ⟨2,71,3,[.live 12,.use 12 7,.other 9],.bool 9 3 4 none⟩,
    ⟨3,71,0,[],.jump 5⟩,
    ⟨4,71,0,[.live 13,.live 14,.live 15,.other 15],.invoke 14 .other 7⟩,
    ⟨5,71,0,[.live 22,.other 22,.result 0 1],.jump 8⟩,
    ⟨7,71,8,[.live 16,.use 16 7,.other 13],.bool 13 9 10 none⟩,
    ⟨8,71,0,[],.ret (some ⟨5,0,16⟩)⟩,
    ⟨9,72,0,[],.jump 5⟩,
    ⟨10,72,0,[.live 17,.live 18,.live 19,.other 19],.invoke 18 .other 12⟩,
    ⟨12,72,0,[.live 20,.live 21,.other 21],.invoke 20 .other 14⟩,
    ⟨14,72,15,[.other 17],.bool 17 15 16 none⟩,
    ⟨15,72,0,[],.jump 5⟩,
    ⟨16,72,0,[.live 23,.live 24,.other 24,.live 25,.live 26,.live 27,.live 124,.other 124,.live 125,.other 125,.use 27 125,.other 26,.other 25],.invoke 23 (.visit ⟨1,0,32⟩) 18⟩,
    ⟨18,72,0,[.live 30,.live 31,.other 31,.live 32,.use 32 23],.invoke 30 .other 20⟩,
    ⟨20,72,21,[.live 28,.other 28,.live 29,.other 29,.discriminant 33 6],.switchInt 33 [(1, 21)] 24⟩,
    ⟨21,72,0,[.live 34,.other 34,.live 35,.other 35,.live 36,.live 37,.use 37 29,.live 38,.live 39,.use 39 34,.live 40,.live 41,.use 41 2,.other 42,.other 43],.assertOk 23⟩,
    ⟨23,72,0,[.other 40],.invoke 38 .other 27⟩,
    ⟨24,72,0,[.live 46,.live 47,.live 48,.live 49,.other 49,.live 50,.use 50 7,.live 51,.live 52,.live 53,.live 54,.other 54,.other 53],.invoke 52 .other 28⟩,
    ⟨27,73,0,[],.invoke 36 .other 29⟩,
    ⟨28,73,0,[.other 51,.live 55,.use 55 29],.invoke 48 (.result ⟨2,0,56⟩) 30⟩,
    ⟨29,73,0,[.use 29 36],.jump 24⟩,
    ⟨30,73,0,[],.invoke 47 (.branch 48) 31⟩,
    ⟨31,73,73,[.discriminant 56 47],.switchInt 56 [(0, 32), (1, 33)] 34⟩,
    ⟨32,74,74,[.live 59,.other 59,.use 46 59,.live 44,.other 44,.live 45,.other 45,.discriminant 122 47],.switchInt 122 [(0, 35)] 35⟩,
    ⟨33,75,0,[.live 57,.other 57,.live 58,.use 58 57],.invoke 0 .residual 37⟩,
    ⟨34,75,0,[],.abort⟩,
    ⟨35,75,0,[.live 60,.live 61,.live 62,.other 62,.live 63,.live 64,.live 65,.live 66,.other 66,.other 65],.invoke 64 .other 39⟩,
    ⟨37,75,75,[.discriminant 121 47],.switchInt 121 [(0, 40)] 40⟩,
    ⟨39,76,0,[.other 63],.invoke 61 .other 42⟩,
    ⟨40,76,0,[],.jump 43⟩,
    ⟨42,76,0,[.live 67,.live 68,.live 69,.live 70,.live 71,.other 71,.other 70],.invoke 69 .other 44⟩,
    ⟨43,76,0,[],.drop 45⟩,
    ⟨44,76,0,[.other 68,.live 72,.live 73,.live 74,.live 75,.other 75,.other 74],.invoke 73 .other 46⟩,
    ⟨45,76,0,[],.jump 8⟩,
    ⟨46,76,0,[.other 72],.invoke 67 .other 47⟩,
    ⟨47,76,0,[],.invoke 60 .other 48⟩,
    ⟨48,76,49,[.discriminant 76 6],.switchInt 76 [(1, 49)] 51⟩,
    ⟨49,76,0,[.live 77,.other 77,.live 78,.other 78,.live 79,.live 80,.use 80 60,.live 81,.live 82,.use 82 77,.live 83,.live 84,.use 84 2,.other 85,.other 86],.assertOk 50⟩,
    ⟨50,76,0,[.other 83],.invoke 81 .other 52⟩,
    ⟨51,76,0,[.live 87,.live 88,.other 88,.live 89,.other 89],.invoke 87 .other 53⟩,
    ⟨52,76,0,[],.invoke 79 .other 54⟩,
    ⟨53,76,54,[],.bool 87 55 56 none⟩,
    ⟨54,76,0,[.use 60 79],.jump 51⟩,
    ⟨55,76,0,[.live 90,.other 90,.result 0 1],.drop 57⟩,
    ⟨56,76,0,[.live 91,.live 92,.other 92,.live 93,.live 94,.live 95,.live 126,.other 126,.live 127,.other 127,.use 95 127,.other 94,.other 93,.live 96,.live 97,.live 98,.live 99,.live 100,.use 100 7,.other 99,.live 101,.other 101,.other 98,.other 97,.other 96],.invoke 91 (.visit ⟨3,0,112⟩) 58⟩,
    ⟨57,76,0,[],.jump 43⟩,
    ⟨58,76,0,[.live 102,.live 103,.other 103,.live 104,.live 105,.live 106,.live 128,.other 128,.live 129,.other 129,.use 106 129,.other 105,.other 104],.invoke 102 (.visit ⟨4,0,116⟩) 59⟩,
    ⟨59,76,0,[.live 107,.live 108,.live 109,.use 109 102,.live 110,.live 111,.live 112,.live 113,.other 113,.other 112],.invoke 111 .other 60⟩,
    ⟨60,76,0,[.other 110],.invoke 108 .other 61⟩,
    ⟨61,76,0,[.live 114,.live 115,.live 116,.live 117,.live 118,.other 118,.other 117],.invoke 116 .other 63⟩,
    ⟨63,76,0,[.other 115,.live 119,.use 119 102],.invoke 114 .other 65⟩,
    ⟨65,76,0,[.live 120,.use 120 44,.other 107,.result 0 0],.drop 66⟩,
    ⟨66,76,0,[],.ret (some ⟨5,0,132⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end productLayer

namespace helper47
def blocks : HayateRustMir.Method :=
  ⟨false,0x1,
   [⟨0,44,0,[.live 0,.live 4,.live 5,.other 5],.invoke 4 .other 2⟩,
    ⟨2,44,3,[],.bool 4 3 4 none⟩,
    ⟨3,44,0,[.live 6,.live 7,.live 8,.use 8 2,.live 9,.use 9 2],.invoke 7 .other 6⟩,
    ⟨4,44,5,[.live 43,.use 43 3],.bool 43 7 8 none⟩,
    ⟨6,44,0,[.live 10,.live 11,.other 11,.other 10],.invoke 6 .other 10⟩,
    ⟨7,44,0,[.live 44,.live 45,.other 45,.live 46,.live 47,.live 48,.live 72,.other 72,.live 73,.other 73,.use 48 73,.other 47,.other 46,.live 49,.live 50,.use 50 2,.live 51,.use 51 2,.other 49],.invoke 44 (.visit ⟨1,0,14⟩) 12⟩,
    ⟨8,44,0,[.live 58,.live 59,.other 59,.live 60,.live 61,.live 62,.live 74,.other 74,.live 75,.other 75,.use 62 75,.other 61,.other 60,.live 63,.live 64,.use 64 2,.live 65,.use 65 2,.other 63],.invoke 58 (.visit ⟨2,0,16⟩) 14⟩,
    ⟨10,44,0,[.live 12,.live 13,.live 14,.use 14 6,.live 15,.use 15 2],.invoke 13 .other 16⟩,
    ⟨12,44,0,[.live 52,.live 53,.other 53,.live 54,.live 55,.live 56,.live 76,.other 76,.live 77,.other 77,.use 56 77,.other 55,.other 54,.live 57,.use 57 2],.invoke 52 (.visit ⟨3,0,24⟩) 18⟩,
    ⟨14,44,0,[.live 66,.live 67,.other 67,.live 68,.live 69,.live 70,.live 78,.other 78,.live 79,.other 79,.use 70 79,.other 69,.other 68,.live 71,.use 71 2],.invoke 66 (.visit ⟨4,0,28⟩) 20⟩,
    ⟨16,44,0,[.live 16,.live 17,.other 17,.other 16],.invoke 12 .other 22⟩,
    ⟨18,44,0,[.other 0],.jump 25⟩,
    ⟨20,44,0,[.other 0],.jump 25⟩,
    ⟨22,44,23,[.live 18,.live 19,.use 19 3],.bool 19 27 28 none⟩,
    ⟨25,44,0,[],.ret (some ⟨7,0,50⟩)⟩,
    ⟨27,44,0,[.live 20,.other 20,.live 21,.live 22,.live 23,.live 80,.other 80,.live 81,.other 81,.use 23 81,.other 22,.other 21,.live 24,.use 24 12],.invoke 18 (.visit ⟨5,0,54⟩) 30⟩,
    ⟨28,44,0,[.live 25,.other 25,.live 26,.live 27,.live 28,.live 82,.other 82,.live 83,.other 83,.use 28 83,.other 27,.other 26,.live 29,.use 29 12],.invoke 18 (.visit ⟨6,0,56⟩) 32⟩,
    ⟨30,44,0,[],.jump 33⟩,
    ⟨32,44,0,[],.jump 33⟩,
    ⟨33,44,0,[.live 30,.live 31,.live 32,.live 33,.live 34,.other 34,.other 33],.invoke 32 .other 35⟩,
    ⟨35,44,0,[.other 31,.live 35,.use 35 6],.invoke 30 .other 37⟩,
    ⟨37,44,0,[.live 36,.live 37,.live 38,.live 39,.live 40,.other 40,.other 39],.invoke 38 .other 39⟩,
    ⟨39,44,0,[.other 37,.live 41,.use 41 6,.live 42,.use 42 2],.invoke 36 .other 41⟩,
    ⟨41,44,0,[.other 0],.drop 42⟩,
    ⟨42,44,0,[],.ret (some ⟨7,0,84⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper47


end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
