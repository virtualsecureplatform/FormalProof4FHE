module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Assist2
public import FormalProof4FHE.HasteBoots.HayateRustMir

@[expose] public section
-- Generated from the normal ULLBC blocks by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 52000
set_option maxHeartbeats 18000000

namespace multChild
def blocks : HayateRustMir.Method :=
  ⟨false,0x1,
   [⟨0,18,0,[.live 0,.live 3,.live 4,.other 4,.live 5,.live 6,.live 7,.live 21,.other 21,.live 22,.other 22,.use 7 22,.other 6,.other 5,.live 8,.live 9,.other 9,.other 8],.invoke 3 (.visit ⟨1,0,0⟩) 2⟩,
    ⟨2,19,0,[.live 10,.live 11,.live 12,.live 13,.live 14,.other 14],.invoke 13 .other 4⟩,
    ⟨4,19,0,[],.invoke 12 .other 6⟩,
    ⟨6,19,0,[.live 15,.other 15],.invoke 11 .other 8⟩,
    ⟨8,19,0,[],.invoke 10 .other 10⟩,
    ⟨10,19,0,[.live 16,.other 16,.live 17,.live 18,.live 19,.live 20,.other 20,.other 19],.invoke 18 .other 12⟩,
    ⟨12,19,0,[.other 17],.invoke 0 (.visit ⟨2,0,24⟩) 15⟩,
    ⟨15,20,0,[],.drop 16⟩,
    ⟨16,20,0,[],.ret (some ⟨3,0,32⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end multChild

namespace topProducts
def blocks : HayateRustMir.Method :=
  ⟨true,0x608000600001,
   [⟨0,27,0,[.live 0,.live 28,.live 29,.live 35,.live 36,.live 39,.live 44,.live 45,.live 46,.live 47,.other 44,.live 5,.live 6,.live 7,.other 7],.invoke 6 .other 2⟩,
    ⟨2,30,0,[.other 44],.invoke 5 .other 4⟩,
    ⟨4,30,0,[.live 8,.other 8],.jump 5⟩,
    ⟨5,30,0,[.live 9,.live 10,.use 10 8,.live 11,.live 12,.other 12],.invoke 11 .other 7⟩,
    ⟨7,30,8,[.other 9],.bool 9 10 11 none⟩,
    ⟨10,30,0,[.live 13,.live 14,.other 14,.live 15,.live 16,.live 17,.live 48,.other 48,.live 49,.other 49,.use 17 49,.other 16,.other 15,.live 18,.live 19,.other 19,.other 18],.invoke 13 (.visit ⟨1,0,20⟩) 13⟩,
    ⟨11,30,0,[.live 43,.other 44,.use 43 5,.result 0 0,.other 44],.ret (some ⟨3,0,22⟩)⟩,
    ⟨13,32,0,[.live 20,.live 21,.live 22,.live 23,.other 23,.live 24,.use 24 8,.live 25,.live 26,.live 27,.use 27 8,.other 28,.other 29],.assertOk 14⟩,
    ⟨14,33,0,[.other 26,.other 25,.live 30,.live 31,.live 32,.live 33,.live 34,.use 34 8,.other 35,.other 36],.assertOk 15⟩,
    ⟨15,33,0,[.other 33,.other 32],.invoke 31 .other 16⟩,
    ⟨16,33,0,[.other 30,.live 37,.other 37,.live 38,.other 44,.use 38 5],.invoke 22 (.result ⟨2,0,32⟩) 17⟩,
    ⟨17,33,0,[],.invoke 21 (.branch 22) 18⟩,
    ⟨18,33,33,[.discriminant 39 21],.switchInt 39 [(0, 19), (1, 20)] 21⟩,
    ⟨19,34,34,[.live 42,.other 42,.use 20 42,.other 44,.use 5 20,.discriminant 46 21],.switchInt 46 [(0, 22)] 22⟩,
    ⟨20,35,0,[.live 40,.other 40,.live 41,.use 41 40],.invoke 0 .residual 24⟩,
    ⟨21,35,0,[],.abort⟩,
    ⟨22,35,0,[.other 8],.jump 5⟩,
    ⟨24,35,35,[.discriminant 45 21],.switchInt 45 [(0, 25)] 25⟩,
    ⟨25,36,0,[.other 44],.ret (some ⟨3,0,50⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end topProducts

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

namespace helper38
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
end helper38

namespace helper39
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
end helper39

namespace helper40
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
end helper40

namespace beginDeferred
def blocks : HayateRustMir.Method :=
  ⟨false,0x800001,
   [⟨0,19,0,[.live 0,.live 8,.live 9,.other 9,.live 10,.live 11,.live 12,.live 57,.other 57,.live 58,.other 58,.use 12 58,.other 11,.other 10,.live 13,.live 14,.live 15,.live 16,.use 16 7,.live 17,.use 17 3,.live 18,.use 18 4,.live 19,.use 19 5,.live 20,.use 20 6,.other 15,.other 14,.other 13],.invoke 8 (.visit ⟨1,0,0⟩) 2⟩,
    ⟨2,20,0,[.live 21,.live 22,.other 22],.invoke 21 (.visit ⟨2,0,4⟩) 4⟩,
    ⟨4,20,5,[],.bool 21 5 6 none⟩,
    ⟨5,20,0,[.live 23,.live 24,.other 24,.live 25,.live 26,.live 27,.live 59,.other 59,.live 60,.other 60,.use 27 60,.other 26,.other 25,.live 28,.live 29,.live 30,.live 61,.other 61,.live 62,.other 62,.use 30 62,.other 29,.other 28],.invoke 23 (.result ⟨3,0,10⟩) 8⟩,
    ⟨6,21,0,[.live 33,.other 33,.live 34,.live 35,.other 35,.live 36,.live 37,.live 38,.live 63,.other 63,.live 64,.other 64,.use 38 64,.other 37,.other 36,.live 39,.live 40,.live 41,.other 41,.other 40,.other 39],.invoke 34 (.visit ⟨4,0,12⟩) 10⟩,
    ⟨8,21,0,[.live 31,.live 32,.other 32,.other 31],.invoke 0 (.unwrap 23) 12⟩,
    ⟨10,22,0,[.live 42],.invoke 42 (.visit ⟨5,0,20⟩) 14⟩,
    ⟨12,22,0,[],.ret (some ⟨7,0,24⟩)⟩,
    ⟨14,22,0,[.live 43,.live 44,.other 44,.live 45,.live 46,.live 47,.live 65,.other 65,.live 66,.other 66,.use 47 66,.other 46,.other 45,.live 48,.live 49,.live 50,.live 51,.use 51 7,.live 52,.use 52 3,.live 53,.use 53 4,.live 54,.use 54 5,.live 55,.use 55 6,.live 56,.use 56 33,.other 50,.other 49,.other 48],.invoke 43 (.visit ⟨6,0,28⟩) 16⟩,
    ⟨16,22,0,[.use 0 42],.ret (some ⟨7,0,32⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end beginDeferred

namespace plainGamma
def blocks : HayateRustMir.Method :=
  ⟨false,0x1,
   [⟨0,17,0,[.live 0,.live 5,.live 18,.live 19,.live 20,.live 3,.live 4,.other 4],.invoke 3 (.visit ⟨3,0,0⟩) 2⟩,
    ⟨2,18,3,[.discriminant 5 3],.switchInt 5 [(1, 3)] 4⟩,
    ⟨3,18,0,[.live 6,.other 6,.live 7,.live 8,.other 8,.live 9,.live 10,.live 11,.live 21,.other 21,.live 22,.other 22,.use 11 22,.other 10,.other 9,.live 12,.live 13,.other 13,.other 12],.invoke 7 (.visit ⟨1,0,6⟩) 6⟩,
    ⟨4,18,5,[.discriminant 18 3],.switchInt 18 [(1, 7)] 7⟩,
    ⟨6,18,0,[],.drop 10⟩,
    ⟨7,18,0,[],.jump 11⟩,
    ⟨10,18,11,[.discriminant 19 3],.switchInt 19 [(1, 13)] 13⟩,
    ⟨11,18,0,[.live 14,.other 14,.live 15,.live 16,.live 17,.live 23,.other 23,.live 24,.other 24,.use 17 24,.other 16,.other 15],.invoke 0 (.visit ⟨2,0,22⟩) 15⟩,
    ⟨13,19,0,[],.jump 11⟩,
    ⟨15,19,0,[],.ret (some ⟨4,0,30⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end plainGamma

namespace liftGamma
def blocks : HayateRustMir.Method :=
  ⟨false,0x1,
   [⟨0,23,23,[.live 0,.live 16,.live 36,.live 37,.live 38,.live 6,.use 6 3],.bool 6 1 4 none⟩,
    ⟨1,24,0,[.live 7,.live 8,.other 8,.live 9,.live 10,.live 11,.live 39,.other 39,.live 40,.other 40,.use 11 40,.other 10,.other 9,.live 12,.live 13,.other 13,.other 12],.invoke 7 (.visit ⟨1,0,2⟩) 3⟩,
    ⟨3,24,0,[],.jump 4⟩,
    ⟨4,24,0,[.live 14,.live 15,.other 15],.invoke 14 (.visit ⟨5,0,8⟩) 6⟩,
    ⟨6,24,7,[.discriminant 16 14],.switchInt 16 [(1, 7)] 8⟩,
    ⟨7,24,0,[.live 17,.other 17,.live 18,.live 19,.other 19,.live 20,.live 21,.live 22,.live 41,.other 41,.live 42,.other 42,.use 22 42,.other 21,.other 20,.live 23,.live 24,.other 24,.other 23],.invoke 18 (.visit ⟨2,0,14⟩) 10⟩,
    ⟨8,24,9,[.discriminant 36 14],.switchInt 36 [(1, 11)] 11⟩,
    ⟨10,24,0,[],.drop 14⟩,
    ⟨11,24,0,[],.jump 15⟩,
    ⟨14,24,15,[.discriminant 37 14],.switchInt 37 [(1, 17)] 17⟩,
    ⟨15,24,0,[.live 25,.live 26,.other 26,.live 27,.live 28,.live 29,.live 43,.other 43,.live 44,.other 44,.use 29 44,.other 28,.other 27,.live 30,.live 31,.other 31,.other 30],.invoke 25 (.visit ⟨3,0,30⟩) 19⟩,
    ⟨17,24,0,[],.jump 15⟩,
    ⟨19,24,0,[.live 32,.other 32,.live 33,.live 34,.live 35,.live 45,.other 45,.live 46,.other 46,.use 35 46,.other 34,.other 33],.invoke 0 (.visit ⟨4,0,38⟩) 21⟩,
    ⟨21,25,0,[],.ret (some ⟨6,0,42⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end liftGamma

namespace helper44
def blocks : HayateRustMir.Method :=
  ⟨true,0x400600000000000000000000000000000000000000000000000001,
   [⟨0,128,0,[.live 0,.live 92,.live 102,.live 103,.live 126,.live 127,.live 128,.live 190,.live 195,.live 214,.live 230,.live 231,.live 232,.live 233,.live 234,.live 235,.live 236,.live 237,.live 238,.live 239,.live 240,.live 241,.live 242,.other 233,.other 232,.other 231,.other 230,.live 11,.other 11,.live 12,.live 13,.live 14,.other 14],.invoke 13 .other 2⟩,
    ⟨2,129,3,[.live 15,.use 15 11,.other 12],.bool 12 3 4 none⟩,
    ⟨3,129,0,[],.jump 5⟩,
    ⟨4,129,0,[.live 16,.live 17,.live 18,.other 18],.invoke 17 .other 7⟩,
    ⟨5,129,0,[.live 30,.other 30,.result 0 1],.jump 8⟩,
    ⟨7,129,0,[.live 19,.live 20,.other 20],.invoke 19 .other 10⟩,
    ⟨8,129,0,[],.ret (some ⟨9,0,16⟩)⟩,
    ⟨10,130,11,[.other 16],.bool 16 11 12 none⟩,
    ⟨11,130,0,[],.jump 5⟩,
    ⟨12,130,0,[.live 21,.live 22,.live 23,.live 24,.live 25,.live 26,.live 27,.other 27],.invoke 26 .other 14⟩,
    ⟨14,130,0,[.other 25],.invoke 24 .other 16⟩,
    ⟨16,130,0,[.live 28,.use 28 6],.invoke 23 .other 18⟩,
    ⟨18,130,0,[.other 22,.live 29,.other 29],.invoke 21 .other 20⟩,
    ⟨20,130,21,[],.bool 21 21 22 none⟩,
    ⟨21,130,0,[],.jump 5⟩,
    ⟨22,130,0,[.live 31,.live 32,.other 32,.live 33,.live 34,.live 35,.live 243,.other 243,.live 244,.other 244,.use 35 244,.other 34,.other 33],.invoke 31 (.visit ⟨1,0,44⟩) 24⟩,
    ⟨24,130,0,[.live 38,.live 39,.other 39,.live 40,.other 40,.live 41,.other 41,.live 42,.other 42,.live 43,.use 43 9,.live 44,.use 44 31],.invoke 38 .other 26⟩,
    ⟨26,130,0,[.live 36,.other 36,.live 37,.other 37,.live 45,.live 46,.use 46 11],.invoke 45 .other 28⟩,
    ⟨28,130,0,[.live 47,.live 48,.other 48,.live 49,.live 50,.live 51,.live 245,.other 245,.live 246,.other 246,.use 51 246,.other 50,.other 49,.live 52,.live 53,.live 54,.live 55,.other 55,.live 56,.other 56,.live 57,.live 58,.use 58 45,.other 57,.other 54,.other 53,.other 52],.invoke 47 (.visit ⟨2,0,56⟩) 31⟩,
    ⟨31,130,0,[.live 59,.live 60,.other 60,.live 61,.live 62,.live 63,.live 247,.other 247,.live 248,.other 248,.use 63 248,.other 62,.other 61],.invoke 59 (.visit ⟨3,0,62⟩) 32⟩,
    ⟨32,130,0,[.live 64,.live 65,.use 65 37,.live 66,.live 67,.use 67 59,.live 68,.other 68],.invoke 66 .other 33⟩,
    ⟨33,130,0,[],.invoke 64 .other 34⟩,
    ⟨34,130,0,[.live 71,.live 72,.other 72,.live 73,.use 73 64,.live 74,.live 75,.live 76,.live 77,.other 77,.other 76],.invoke 75 .other 35⟩,
    ⟨35,130,0,[.other 74],.invoke 71 (.visit ⟨4,0,70⟩) 36⟩,
    ⟨36,130,0,[.live 69,.other 69,.live 70,.other 70,.live 78,.live 79,.other 79,.live 80,.other 80,.other 78,.live 81],.invoke 81 .other 38⟩,
    ⟨38,130,0,[.live 82,.live 83,.live 84,.live 85,.live 86,.live 87,.other 87],.invoke 86 .other 40⟩,
    ⟨40,130,0,[.other 85],.invoke 84 .other 41⟩,
    ⟨41,130,0,[],.invoke 83 .other 42⟩,
    ⟨42,130,0,[],.invoke 82 .other 43⟩,
    ⟨43,130,0,[.live 88,.use 88 82],.jump 44⟩,
    ⟨44,130,0,[.live 89,.live 90,.live 91,.other 91,.other 90],.invoke 89 .other 45⟩,
    ⟨45,130,46,[.discriminant 92 89],.switchInt 92 [(0, 46), (1, 47)] 48⟩,
    ⟨46,130,0,[.live 145,.live 146,.live 147,.live 148,.use 148 81,.live 149,.live 150,.use 150 59,.live 151,.other 151],.invoke 149 .other 49⟩,
    ⟨47,130,0,[.live 93,.other 93,.live 94,.other 94,.live 95,.live 96,.live 97,.live 98,.live 99,.live 100,.live 101,.use 101 93,.other 102,.other 103],.assertOk 50⟩,
    ⟨48,130,0,[],.abort⟩,
    ⟨49,130,0,[],.invoke 147 .other 51⟩,
    ⟨50,130,0,[.other 100],.invoke 99 .other 52⟩,
    ⟨51,130,0,[.other 146,.live 152,.other 152],.invoke 145 .other 53⟩,
    ⟨52,130,0,[.other 98],.invoke 97 .other 54⟩,
    ⟨53,130,54,[],.bool 145 55 56 none⟩,
    ⟨54,130,0,[.live 104,.live 105,.other 105,.other 104],.invoke 96 .other 57⟩,
    ⟨55,130,0,[.live 153,.other 153,.result 0 1],.jump 58⟩,
    ⟨56,130,0,[.live 154,.live 155,.other 155,.live 156,.live 157,.live 158,.live 249,.other 249,.live 250,.other 250,.use 158 250,.other 157,.other 156,.live 159,.live 160,.other 160,.other 159],.invoke 154 (.visit ⟨5,0,112⟩) 59⟩,
    ⟨57,130,0,[],.invoke 95 .other 60⟩,
    ⟨58,130,0,[],.drop 61⟩,
    ⟨59,130,0,[.live 161,.live 162,.other 162,.live 163,.live 164,.live 165,.live 251,.other 251,.live 252,.other 252,.use 165 252,.other 164,.other 163],.invoke 161 (.visit ⟨6,0,118⟩) 62⟩,
    ⟨60,130,0,[.live 106,.live 107,.live 108,.live 109,.live 110,.live 111,.live 112,.other 112,.live 113,.use 113 78,.live 114,.use 114 11,.live 115,.live 116,.live 117,.live 118,.other 118,.other 117],.invoke 116 .other 64⟩,
    ⟨61,130,0,[],.drop 65⟩,
    ⟨62,130,0,[.live 166,.live 167,.live 168,.live 169,.live 170,.other 170,.other 169],.invoke 168 .other 66⟩,
    ⟨64,130,0,[.other 115,.live 119,.use 119 9,.live 120,.live 121,.live 122,.live 123,.other 123,.other 122],.invoke 121 .other 68⟩,
    ⟨65,130,0,[],.jump 8⟩,
    ⟨66,130,0,[.other 167,.live 171,.use 171 161,.live 172,.use 172 45],.invoke 166 .other 69⟩,
    ⟨68,130,0,[.other 120,.live 124,.live 125,.use 125 93,.other 126,.other 127],.assertOk 70⟩,
    ⟨69,130,0,[.live 173,.live 174,.other 174,.live 175,.live 176,.use 176 161,.live 177,.other 177],.invoke 175 .other 72⟩,
    ⟨70,130,0,[.other 124],.invoke 111 .other 73⟩,
    ⟨72,130,0,[],.invoke 173 .other 75⟩,
    ⟨73,130,0,[],.invoke 110 (.branch 111) 76⟩,
    ⟨75,130,0,[.live 178,.live 179,.live 180,.live 181,.live 182,.live 183,.live 184,.use 184 45,.live 185,.other 185,.live 186,.live 187,.live 188,.other 188],.invoke 187 .other 77⟩,
    ⟨76,130,77,[.other 232,.other 233,.discriminant 128 110],.switchInt 128 [(0, 78), (1, 79)] 48⟩,
    ⟨77,130,0,[.other 186,.live 189,.other 189],.invoke 183 .other 80⟩,
    ⟨78,130,0,[.live 131,.other 131,.use 109 131,.other 108],.invoke 107 .other 82⟩,
    ⟨79,130,0,[.live 129,.other 129,.live 130,.use 130 129],.invoke 0 .residual 84⟩,
    ⟨80,130,0,[],.invoke 182 (.branch 183) 85⟩,
    ⟨82,130,0,[.other 106],.drop 87⟩,
    ⟨84,130,85,[.discriminant 234 110],.switchInt 234 [(0, 88)] 88⟩,
    ⟨85,130,86,[.other 230,.other 231,.discriminant 190 182],.switchInt 190 [(0, 89), (1, 90)] 48⟩,
    ⟨87,130,88,[.discriminant 235 110],.switchInt 235 [(0, 91)] 91⟩,
    ⟨88,130,0,[.other 232,.other 233],.drop 92⟩,
    ⟨89,130,0,[.live 193,.other 193,.use 181 193,.live 194,.other 194],.invoke 180 .other 94⟩,
    ⟨90,130,0,[.live 191,.other 191,.live 192,.use 192 191],.invoke 0 .residual 95⟩,
    ⟨91,130,0,[.other 232,.other 233,.live 132,.live 133,.live 134,.live 135,.live 136,.other 136],.invoke 135 .other 96⟩,
    ⟨92,130,0,[],.jump 58⟩,
    ⟨94,130,0,[],.invoke 179 (.branch 180) 97⟩,
    ⟨95,130,0,[],.jump 98⟩,
    ⟨96,130,0,[.other 134],.invoke 133 .other 99⟩,
    ⟨97,130,98,[.discriminant 195 179],.switchInt 195 [(0, 100), (1, 101)] 48⟩,
    ⟨98,130,99,[.discriminant 239 182],.switchInt 239 [(0, 102)] 102⟩,
    ⟨99,130,0,[.live 137],.invoke 137 .other 103⟩,
    ⟨100,130,101,[.live 198,.other 198,.use 178 198,.discriminant 237 179],.switchInt 237 [(0, 104)] 104⟩,
    ⟨101,130,0,[.live 196,.other 196,.live 197,.use 197 196],.invoke 0 .residual 106⟩,
    ⟨102,130,0,[.other 230,.other 231],.jump 107⟩,
    ⟨103,130,0,[.live 138,.live 139,.other 139,.other 138],.invoke 132 .other 108⟩,
    ⟨104,130,105,[.discriminant 238 182],.switchInt 238 [(0, 109)] 109⟩,
    ⟨106,130,107,[.discriminant 236 179],.switchInt 236 [(0, 98)] 98⟩,
    ⟨107,130,0,[],.drop 110⟩,
    ⟨108,130,0,[.live 140,.live 141,.other 141,.live 142,.live 143,.use 143 106,.live 144,.use 144 132],.invoke 142 .other 111⟩,
    ⟨109,130,0,[.other 230,.other 231,.live 199,.live 200,.other 200,.other 199,.live 201,.live 202,.live 203,.live 204,.other 204,.other 203,.live 205,.other 205,.live 206,.live 207,.other 207,.other 206,.live 208,.use 208 45,.live 209,.use 209 173,.live 210,.live 211,.other 211,.other 210,.live 212,.live 213,.other 213,.other 212],.invoke 202 (.result ⟨7,0,218⟩) 113⟩,
    ⟨110,132,0,[],.jump 58⟩,
    ⟨111,132,0,[],.invoke 140 .other 114⟩,
    ⟨113,132,0,[],.invoke 201 (.branch 202) 116⟩,
    ⟨114,132,0,[],.drop 117⟩,
    ⟨116,132,132,[.discriminant 214 201],.switchInt 214 [(0, 118), (1, 119)] 48⟩,
    ⟨117,133,0,[],.jump 44⟩,
    ⟨118,133,0,[.live 217,.other 217,.live 218,.other 218,.live 219,.other 219,.live 220,.other 220,.live 221,.live 222,.live 223,.live 224,.other 224,.other 223],.invoke 222 .other 120⟩,
    ⟨119,133,0,[.live 215,.other 215,.live 216,.use 216 215],.invoke 0 .residual 121⟩,
    ⟨120,133,0,[.other 221,.live 225,.live 226,.other 226,.other 225,.live 227,.live 228,.other 228,.live 229,.other 229,.other 227],.invoke 0 (.result ⟨8,0,240⟩) 122⟩,
    ⟨121,133,0,[],.drop 107⟩,
    ⟨122,133,0,[],.drop 123⟩,
    ⟨123,133,0,[],.drop 124⟩,
    ⟨124,133,0,[],.drop 125⟩,
    ⟨125,133,0,[],.drop 126⟩,
    ⟨126,133,0,[],.ret (some ⟨9,0,252⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper44

namespace helper45
def blocks : HayateRustMir.Method :=
  ⟨true,0x81,
   [⟨0,5,0,[.live 0,.live 7,.live 8,.other 8,.live 9,.other 9,.live 10,.other 10,.live 11,.other 11,.live 12,.other 12,.live 13,.other 13,.live 14,.use 14 6],.invoke 7 (.result ⟨1,0,0⟩) 2⟩,
    ⟨2,7,0,[.live 15,.other 15],.invoke 0 (.map 7) 3⟩,
    ⟨3,7,0,[],.ret (some ⟨2,0,6⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper45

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


end FormalProof4FHE.HasteBoots.HayateRustSource
