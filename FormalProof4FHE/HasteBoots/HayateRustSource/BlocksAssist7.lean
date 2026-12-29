module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Assist7
public import FormalProof4FHE.HasteBoots.HayateRustMir

@[expose] public section
-- Generated from the normal ULLBC blocks by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 52000
set_option maxHeartbeats 18000000

namespace helper112
def blocks : HayateRustMir.Method :=
  ⟨false,0x1,
   [⟨0,28,0,[.live 0,.live 12,.live 2,.other 2,.live 3],.invoke 3 (.visit ⟨1,0,0⟩) 2⟩,
    ⟨2,29,0,[.live 4,.live 5],.invoke 5 .other 4⟩,
    ⟨4,29,0,[],.invoke 4 .other 7⟩,
    ⟨7,29,0,[.live 6,.live 7,.use 7 1,.live 8,.live 9,.live 10,.other 10,.other 9,.other 8,.live 11,.use 11 4],.invoke 6 .other 8⟩,
    ⟨8,29,9,[.discriminant 12 6],.switchInt 12 [(0, 9)] 10⟩,
    ⟨9,29,0,[.live 13,.other 13,.live 14,.live 15,.other 15,.live 16,.live 17,.live 18,.live 19,.other 19,.live 20,.live 21,.use 21 13,.other 20],.invoke 18 .other 12⟩,
    ⟨10,29,0,[],.drop 13⟩,
    ⟨12,29,0,[.other 17,.other 16],.invoke 14 (.visit ⟨2,0,24⟩) 15⟩,
    ⟨13,29,0,[.live 22,.live 23,.live 24,.use 24 1,.live 25,.use 25 4],.invoke 23 .other 16⟩,
    ⟨15,29,0,[],.drop 17⟩,
    ⟨16,29,0,[.live 26,.live 27,.other 27,.other 26],.invoke 22 (.unwrap 23) 18⟩,
    ⟨17,29,0,[],.jump 19⟩,
    ⟨18,29,0,[.live 28,.live 29,.other 29,.live 30,.live 31,.live 32,.live 33,.other 33,.other 32],.invoke 31 .other 21⟩,
    ⟨19,29,0,[.live 34,.other 34],.invoke 0 (.visit ⟨3,0,38⟩) 22⟩,
    ⟨21,30,0,[.other 30],.invoke 28 (.visit ⟨4,0,42⟩) 24⟩,
    ⟨22,30,0,[],.drop 26⟩,
    ⟨24,30,0,[],.drop 25⟩,
    ⟨25,30,0,[],.jump 19⟩,
    ⟨26,30,0,[],.ret (some ⟨5,0,52⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper112

namespace helper113
def blocks : HayateRustMir.Method :=
  ⟨false,0x1,
   [⟨0,4,0,[.live 0,.live 3,.other 3,.live 4,.live 5,.other 5,.other 4],.invoke 0 (.visit ⟨1,0,0⟩) 2⟩,
    ⟨2,6,0,[],.ret (some ⟨2,0,4⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper113

namespace helper114
def blocks : HayateRustMir.Method :=
  ⟨false,0x1,
   [⟨0,4,0,[.live 0,.live 3,.other 3,.live 4,.live 5,.other 5,.other 4],.invoke 0 (.visit ⟨1,0,0⟩) 2⟩,
    ⟨2,6,0,[],.ret (some ⟨2,0,4⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper114

namespace tableWorker
def blocks : HayateRustMir.Method :=
  ⟨true,0xc000002200c001,
   [⟨0,29,0,[.live 0,.live 10,.live 11,.live 12,.live 25,.live 40,.live 41,.live 42,.live 47,.live 48,.live 49,.live 50,.live 51,.live 52,.live 53,.live 54,.live 55,.live 56,.live 8,.live 9,.use 9 5,.other 47,.other 10,.other 11,.other 12],.assertOk 2⟩,
    ⟨2,32,0,[.other 48,.other 8,.live 6,.other 6,.live 7,.other 7,.live 13,.live 14,.live 15,.live 16,.other 49,.other 16,.live 17,.other 50,.other 17,.live 18,.other 51,.other 18,.live 19,.other 19,.live 20,.other 20,.live 21,.use 21 4,.live 22,.live 23,.live 24,.other 24],.invoke 23 .other 4⟩,
    ⟨4,33,0,[.other 22],.invoke 15 (.result ⟨1,0,8⟩) 6⟩,
    ⟨6,33,0,[],.invoke 14 (.branch 15) 8⟩,
    ⟨8,33,33,[.discriminant 25 14],.switchInt 25 [(0, 9), (1, 10)] 11⟩,
    ⟨9,34,34,[.live 28,.other 28,.use 13 28,.discriminant 55 14],.switchInt 55 [(0, 12)] 12⟩,
    ⟨10,35,0,[.live 26,.other 26,.live 27,.use 27 26],.invoke 0 .residual 14⟩,
    ⟨11,35,0,[],.abort⟩,
    ⟨12,35,0,[.live 29,.live 30,.other 30,.live 31,.use 31 3,.live 32,.other 32,.live 33,.live 34,.live 35,.live 36,.other 36,.other 35],.invoke 34 .other 16⟩,
    ⟨14,35,35,[.discriminant 54 14],.switchInt 54 [(0, 17)] 17⟩,
    ⟨16,36,0,[.other 33,.live 37,.live 38,.live 39,.use 39 5,.other 52,.other 40,.other 41,.other 42],.assertOk 19⟩,
    ⟨17,36,0,[],.jump 20⟩,
    ⟨19,36,0,[.other 53,.other 38,.other 37],.invoke 29 (.expectTrue ⟨2,0,38⟩) 21⟩,
    ⟨20,36,0,[],.ret (some ⟨3,0,40⟩)⟩,
    ⟨21,37,22,[],.bool 29 22 23 none⟩,
    ⟨22,37,0,[.live 46,.other 46,.result 0 0],.drop 24⟩,
    ⟨23,37,24,[.live 43,.live 44,.live 45,.other 45],.bool 45 25 26 none⟩,
    ⟨24,37,0,[],.ret (some ⟨3,0,48⟩)⟩,
    ⟨25,38,0,[.other 44],.jump 27⟩,
    ⟨26,38,0,[.other 44],.jump 27⟩,
    ⟨27,38,0,[.other 43,.result 0 1],.drop 20⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end tableWorker

namespace helper116
def blocks : HayateRustMir.Method :=
  ⟨false,0x1,
   [⟨0,28,0,[.live 0,.live 12,.live 2,.other 2,.live 3],.invoke 3 (.visit ⟨1,0,0⟩) 2⟩,
    ⟨2,29,0,[.live 4,.live 5],.invoke 5 .other 4⟩,
    ⟨4,29,0,[],.invoke 4 .other 7⟩,
    ⟨7,29,0,[.live 6,.live 7,.use 7 1,.live 8,.live 9,.live 10,.other 10,.other 9,.other 8,.live 11,.use 11 4],.invoke 6 .other 8⟩,
    ⟨8,29,9,[.discriminant 12 6],.switchInt 12 [(0, 9)] 10⟩,
    ⟨9,29,0,[.live 13,.other 13,.live 14,.live 15,.other 15,.live 16,.live 17,.live 18,.live 19,.other 19,.live 20,.live 21,.use 21 13,.other 20],.invoke 18 .other 12⟩,
    ⟨10,29,0,[],.drop 13⟩,
    ⟨12,29,0,[.other 17,.other 16],.invoke 14 (.visit ⟨2,0,24⟩) 15⟩,
    ⟨13,29,0,[.live 22,.live 23,.live 24,.use 24 1,.live 25,.use 25 4],.invoke 23 .other 16⟩,
    ⟨15,29,0,[],.drop 17⟩,
    ⟨16,29,0,[.live 26,.live 27,.other 27,.other 26],.invoke 22 (.unwrap 23) 18⟩,
    ⟨17,29,0,[],.jump 19⟩,
    ⟨18,29,0,[.live 28,.live 29,.other 29,.live 30,.live 31,.live 32,.live 33,.other 33,.other 32],.invoke 31 .other 21⟩,
    ⟨19,29,0,[.live 34,.other 34],.invoke 0 (.visit ⟨3,0,38⟩) 22⟩,
    ⟨21,30,0,[.other 30],.invoke 28 (.visit ⟨4,0,42⟩) 24⟩,
    ⟨22,30,0,[],.drop 26⟩,
    ⟨24,30,0,[],.drop 25⟩,
    ⟨25,30,0,[],.jump 19⟩,
    ⟨26,30,0,[],.ret (some ⟨5,0,52⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper116

namespace helper117
def blocks : HayateRustMir.Method :=
  ⟨false,0x1,
   [⟨0,28,0,[.live 0,.live 12,.live 2,.other 2,.live 3],.invoke 3 (.visit ⟨1,0,0⟩) 2⟩,
    ⟨2,29,0,[.live 4,.live 5],.invoke 5 .other 4⟩,
    ⟨4,29,0,[],.invoke 4 .other 7⟩,
    ⟨7,29,0,[.live 6,.live 7,.use 7 1,.live 8,.live 9,.live 10,.other 10,.other 9,.other 8,.live 11,.use 11 4],.invoke 6 .other 8⟩,
    ⟨8,29,9,[.discriminant 12 6],.switchInt 12 [(0, 9)] 10⟩,
    ⟨9,29,0,[.live 13,.other 13,.live 14,.live 15,.other 15,.live 16,.live 17,.live 18,.live 19,.other 19,.live 20,.live 21,.use 21 13,.other 20],.invoke 18 .other 12⟩,
    ⟨10,29,0,[],.drop 13⟩,
    ⟨12,29,0,[.other 17,.other 16],.invoke 14 (.visit ⟨2,0,24⟩) 15⟩,
    ⟨13,29,0,[.live 22,.live 23,.live 24,.use 24 1,.live 25,.use 25 4],.invoke 23 .other 16⟩,
    ⟨15,29,0,[],.drop 17⟩,
    ⟨16,29,0,[.live 26,.live 27,.other 27,.other 26],.invoke 22 (.unwrap 23) 18⟩,
    ⟨17,29,0,[],.jump 19⟩,
    ⟨18,29,0,[.live 28,.live 29,.other 29,.live 30,.live 31,.live 32,.live 33,.other 33,.other 32],.invoke 31 .other 21⟩,
    ⟨19,29,0,[.live 34,.other 34],.invoke 0 (.visit ⟨3,0,38⟩) 22⟩,
    ⟨21,30,0,[.other 30],.invoke 28 (.visit ⟨4,0,42⟩) 24⟩,
    ⟨22,30,0,[],.drop 26⟩,
    ⟨24,30,0,[],.drop 25⟩,
    ⟨25,30,0,[],.jump 19⟩,
    ⟨26,30,0,[],.ret (some ⟨5,0,52⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper117

namespace tableLeaves
def blocks : HayateRustMir.Method :=
  ⟨true,0x1,
   [⟨0,44,0,[.live 0,.live 15,.live 38,.live 49,.live 50,.live 58,.live 59,.live 60,.live 61,.live 62,.other 59,.other 58,.live 8,.live 9,.live 10,.other 10,.live 11,.use 11 4,.live 12,.other 12,.live 13,.live 14,.other 14],.invoke 13 .other 2⟩,
    ⟨2,44,0,[],.invoke 9 .other 4⟩,
    ⟨4,44,0,[],.invoke 8 (.branch 9) 6⟩,
    ⟨6,44,7,[.discriminant 15 8],.switchInt 15 [(0, 7), (1, 8)] 9⟩,
    ⟨7,44,0,[.live 18,.other 18,.live 19,.live 20,.live 21,.other 21],.invoke 20 .other 11⟩,
    ⟨8,44,0,[.live 16,.other 16,.live 17,.use 17 16],.invoke 0 .residual 13⟩,
    ⟨9,44,0,[],.abort⟩,
    ⟨11,44,0,[.other 59],.invoke 19 .other 15⟩,
    ⟨13,44,0,[],.ret (some ⟨2,0,26⟩)⟩,
    ⟨15,45,0,[.live 22],.invoke 22 .other 17⟩,
    ⟨17,45,0,[.other 58,.live 23,.other 23],.jump 20⟩,
    ⟨20,45,0,[.live 24,.live 25,.use 25 23,.live 26,.live 27,.other 27],.invoke 26 .other 23⟩,
    ⟨23,45,24,[.other 24],.bool 24 25 26 none⟩,
    ⟨25,45,0,[.live 28,.live 29,.live 30,.live 31,.other 31,.live 32,.other 32,.live 33,.use 33 4,.live 34,.other 34,.live 35,.use 35 23,.live 36,.use 36 6,.live 37,.other 58,.use 37 22],.invoke 30 .other 28⟩,
    ⟨26,45,0,[.live 57,.other 59,.use 57 19,.result 0 0],.drop 29⟩,
    ⟨28,45,0,[],.invoke 29 (.branch 30) 30⟩,
    ⟨29,45,0,[.other 58,.other 59],.ret (some ⟨2,0,58⟩)⟩,
    ⟨30,46,31,[.discriminant 38 29],.switchInt 38 [(0, 31), (1, 32)] 9⟩,
    ⟨31,46,32,[.live 41,.other 41,.use 28 41,.other 58,.use 22 28,.discriminant 61 29],.switchInt 61 [(0, 33)] 33⟩,
    ⟨32,46,0,[.live 39,.other 39,.live 40,.use 40 39],.invoke 0 .residual 35⟩,
    ⟨33,46,0,[.live 42,.live 43,.other 43,.live 44,.live 45,.use 45 4,.live 46,.other 46,.live 47,.live 48,.use 48 23,.other 49,.other 50],.assertOk 36⟩,
    ⟨35,46,36,[.discriminant 60 29],.switchInt 60 [(0, 37)] 37⟩,
    ⟨36,46,0,[.other 47,.live 51,.live 52,.other 52],.invoke 51 .other 38⟩,
    ⟨37,46,0,[.other 58],.drop 39⟩,
    ⟨38,46,0,[.live 53,.live 54,.live 55,.live 56,.other 56,.other 55],.invoke 54 .other 40⟩,
    ⟨39,46,0,[.other 59],.ret (some ⟨2,0,78⟩)⟩,
    ⟨40,47,0,[.other 53],.invoke 44 (.visit ⟨1,0,80⟩) 41⟩,
    ⟨41,47,0,[],.invoke 42 .other 42⟩,
    ⟨42,47,0,[.other 23],.jump 20⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end tableLeaves

namespace tableBlock
def blocks : HayateRustMir.Method :=
  ⟨false,0x1,
   [⟨0,13,13,[.live 0,.live 6,.use 6 1],.bool 6 1 2 none⟩,
    ⟨1,14,0,[.live 7,.other 7,.live 8,.use 8 3,.live 9,.other 9],.invoke 0 (.visit ⟨1,0,2⟩) 4⟩,
    ⟨2,15,3,[.live 10,.live 11,.use 11 4,.other 10],.bool 10 5 6 none⟩,
    ⟨4,15,0,[],.ret (some ⟨4,0,8⟩)⟩,
    ⟨5,15,0,[.live 12,.other 12,.live 13,.use 13 3,.live 14,.other 14],.invoke 0 (.visit ⟨2,0,10⟩) 8⟩,
    ⟨6,16,0,[.live 15,.live 16,.live 17,.live 18,.use 18 2,.live 19,.live 20,.use 20 3,.other 19,.live 21,.use 21 5,.live 22,.other 22,.live 23,.other 23,.other 17,.other 16,.other 15],.invoke 0 (.visit ⟨3,0,12⟩) 10⟩,
    ⟨8,17,0,[],.jump 11⟩,
    ⟨10,17,0,[],.jump 11⟩,
    ⟨11,17,0,[],.ret (some ⟨4,0,22⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end tableBlock


end FormalProof4FHE.HasteBoots.HayateRustSource
