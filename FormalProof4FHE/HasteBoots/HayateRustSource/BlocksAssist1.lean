module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Assist1
public import FormalProof4FHE.HasteBoots.HayateRustMir

@[expose] public section
-- Generated from the normal ULLBC blocks by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 52000
set_option maxHeartbeats 18000000

namespace matrixDigest
def blocks : HayateRustMir.Method :=
  ⟨false,0x1,
   [⟨0,20,0,[.live 0,.live 2,.live 3,.live 4,.live 5,.live 6,.live 7,.live 8,.live 21,.other 21,.live 22,.other 22,.use 8 22,.other 7],.invoke 6 .other 2⟩,
    ⟨2,20,0,[.live 9,.use 9 1,.other 5,.other 4,.live 10],.invoke 10 .other 4⟩,
    ⟨4,20,0,[],.invoke 3 .other 6⟩,
    ⟨6,20,0,[.live 11,.live 12,.other 12,.other 11],.invoke 2 (.unwrap 3) 8⟩,
    ⟨8,20,0,[.live 13],.invoke 13 (.visit ⟨1,0,16⟩) 10⟩,
    ⟨10,20,0,[.live 14,.live 15,.other 15,.live 16,.live 17,.live 18,.live 19,.other 19,.other 18],.invoke 17 .other 13⟩,
    ⟨13,20,0,[.other 16],.invoke 14 (.visit ⟨2,0,26⟩) 15⟩,
    ⟨15,20,0,[.live 20,.other 20],.invoke 0 (.visit ⟨3,0,30⟩) 16⟩,
    ⟨16,21,0,[],.drop 17⟩,
    ⟨17,21,0,[],.drop 18⟩,
    ⟨18,21,0,[],.ret (some ⟨4,0,36⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end matrixDigest

namespace helper17
def blocks : HayateRustMir.Method :=
  ⟨true,0x600b80000000000001,
   [⟨0,55,0,[.live 0,.live 10,.live 28,.live 36,.live 59,.live 64,.live 65,.live 66,.live 67,.live 68,.live 69,.live 70,.live 71,.live 72,.live 73,.live 3,.live 4,.other 64,.other 4],.invoke 3 .other 2⟩,
    ⟨2,58,0,[.live 5,.live 6,.live 7,.live 8,.other 8,.live 9,.use 9 3],.invoke 7 .other 4⟩,
    ⟨4,58,0,[],.invoke 6 (.branch 7) 6⟩,
    ⟨6,58,7,[.discriminant 10 6],.switchInt 10 [(0, 7), (1, 8)] 9⟩,
    ⟨7,58,8,[.live 13,.other 13,.use 5 13,.discriminant 68 6],.switchInt 68 [(1, 10)] 10⟩,
    ⟨8,58,0,[.live 11,.other 11,.live 12,.use 12 11],.invoke 0 .residual 12⟩,
    ⟨9,58,0,[],.abort⟩,
    ⟨10,58,0,[.live 14,.live 15,.live 16,.live 17,.live 18,.live 19,.other 19,.live 20,.other 65,.other 20,.live 21,.other 66,.other 21,.live 22,.other 67,.other 22,.other 18],.invoke 17 .other 14⟩,
    ⟨12,58,13,[.discriminant 71 6],.switchInt 71 [(1, 15)] 15⟩,
    ⟨14,58,0,[.live 23,.use 23 5],.invoke 16 .other 16⟩,
    ⟨15,58,0,[],.jump 17⟩,
    ⟨16,58,0,[],.invoke 15 .other 18⟩,
    ⟨17,58,0,[],.ret (some ⟨2,0,34⟩)⟩,
    ⟨18,59,0,[],.invoke 14 .other 19⟩,
    ⟨19,59,0,[.live 24,.use 24 14],.jump 20⟩,
    ⟨20,59,0,[.live 25,.live 26,.live 27,.other 27,.other 26],.invoke 25 .other 22⟩,
    ⟨22,59,23,[.discriminant 28 25],.switchInt 28 [(0, 24), (1, 25)] 9⟩,
    ⟨24,59,0,[],.drop 26⟩,
    ⟨25,59,0,[.live 29,.other 29,.live 30,.other 30,.live 31,.other 31,.live 32,.live 33,.live 34,.live 35,.use 35 29,.other 36],.assertOk 27⟩,
    ⟨26,59,0,[.live 63,.other 63,.result 0 0],.ret (some ⟨2,0,52⟩)⟩,
    ⟨27,61,28,[.other 34,.other 33],.bool 33 28 29 none⟩,
    ⟨28,61,0,[.live 37,.live 38,.other 38],.invoke 37 .other 30⟩,
    ⟨29,61,0,[.live 40,.live 41,.live 42,.other 42],.invoke 41 .other 31⟩,
    ⟨30,61,0,[.live 39,.use 39 3,.other 32],.jump 32⟩,
    ⟨31,61,32,[.other 40],.bool 40 33 34 none⟩,
    ⟨32,61,33,[.live 46,.use 46 32],.bool 46 35 36 none⟩,
    ⟨33,61,0,[.live 43,.live 44,.other 44],.invoke 43 .other 37⟩,
    ⟨34,61,0,[.other 32],.jump 38⟩,
    ⟨35,61,0,[.live 47,.live 48,.live 49,.other 49],.invoke 48 .other 39⟩,
    ⟨36,61,0,[.live 51,.live 52,.live 53,.other 53,.other 52],.invoke 51 .other 40⟩,
    ⟨37,61,0,[.live 45,.use 45 3,.other 32],.jump 38⟩,
    ⟨38,61,0,[],.jump 32⟩,
    ⟨39,61,40,[.live 50,.use 50 31,.other 47],.bool 47 41 42 none⟩,
    ⟨40,61,0,[.result 0 1],.jump 43⟩,
    ⟨41,61,0,[],.jump 36⟩,
    ⟨42,61,0,[.live 54,.live 55,.live 56,.live 57,.live 58,.other 58],.invoke 57 (.result ⟨1,0,84⟩) 44⟩,
    ⟨43,64,0,[],.drop 45⟩,
    ⟨44,64,0,[],.invoke 56 (.map 57) 46⟩,
    ⟨45,64,0,[],.jump 17⟩,
    ⟨46,64,0,[],.invoke 55 (.branch 56) 47⟩,
    ⟨47,64,64,[.discriminant 59 55],.switchInt 59 [(0, 48), (1, 49)] 9⟩,
    ⟨48,65,65,[.live 62,.other 62,.use 54 62,.discriminant 69 55],.switchInt 69 [(1, 50)] 50⟩,
    ⟨49,66,0,[.live 60,.other 60,.live 61,.use 61 60],.invoke 0 .residual 52⟩,
    ⟨50,66,0,[],.jump 20⟩,
    ⟨52,66,66,[.discriminant 70 55],.switchInt 70 [(1, 53)] 53⟩,
    ⟨53,67,0,[],.jump 43⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper17

namespace helper18
def blocks : HayateRustMir.Method :=
  ⟨true,0x9,
   [⟨0,6,0,[.live 0,.live 3,.live 4,.other 4,.live 5,.live 6,.other 6,.other 5],.invoke 3 (.result ⟨1,0,0⟩) 2⟩,
    ⟨2,8,0,[],.invoke 0 (.map 3) 4⟩,
    ⟨4,8,0,[],.ret (some ⟨2,0,8⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper18

namespace helper19
def blocks : HayateRustMir.Method :=
  ⟨true,0x9,
   [⟨0,6,0,[.live 0,.live 3,.live 4,.other 4,.live 5,.live 6,.other 6,.other 5],.invoke 3 (.result ⟨1,0,0⟩) 2⟩,
    ⟨2,8,0,[],.invoke 0 (.map 3) 4⟩,
    ⟨4,8,0,[],.ret (some ⟨2,0,8⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper19

namespace helper20
def blocks : HayateRustMir.Method :=
  ⟨true,0xc00017000000000000001,
   [⟨0,73,0,[.live 0,.live 10,.live 55,.live 64,.live 77,.live 78,.live 79,.live 80,.live 81,.live 82,.live 83,.live 84,.live 85,.live 86,.other 80,.other 79,.other 78,.live 5,.live 6,.live 7,.live 8,.live 9,.other 9],.invoke 8 .other 2⟩,
    ⟨2,76,0,[],.invoke 7 (.map 8) 4⟩,
    ⟨4,76,0,[],.invoke 6 (.branch 7) 5⟩,
    ⟨5,76,6,[.discriminant 10 6],.switchInt 10 [(0, 6), (1, 7)] 8⟩,
    ⟨6,76,7,[.live 13,.other 13,.use 5 13,.discriminant 81 6],.switchInt 81 [(1, 9)] 9⟩,
    ⟨7,76,0,[.live 11,.other 11,.live 12,.use 12 11],.invoke 0 .residual 11⟩,
    ⟨8,76,0,[],.abort⟩,
    ⟨9,76,0,[.live 14,.live 15,.live 16,.other 16],.invoke 15 .other 13⟩,
    ⟨11,76,12,[.discriminant 84 6],.switchInt 84 [(1, 14)] 14⟩,
    ⟨13,76,14,[.live 17,.other 17,.other 14],.bool 14 15 16 none⟩,
    ⟨14,76,0,[],.ret (some ⟨4,0,28⟩)⟩,
    ⟨15,77,0,[],.jump 17⟩,
    ⟨16,77,0,[.live 18,.live 19,.other 19],.invoke 18 .other 19⟩,
    ⟨17,77,0,[.live 26,.live 27,.live 28,.live 29,.other 29,.other 28],.invoke 27 .other 21⟩,
    ⟨19,77,20,[],.bool 18 22 23 none⟩,
    ⟨21,77,0,[.other 26,.result 0 1],.ret (some ⟨4,0,42⟩)⟩,
    ⟨22,79,0,[],.jump 17⟩,
    ⟨23,79,0,[.live 20,.live 21,.live 22,.live 23,.other 23],.invoke 22 .other 25⟩,
    ⟨25,79,0,[.other 21,.live 24,.live 25,.other 25,.other 24],.invoke 20 .other 27⟩,
    ⟨27,79,28,[],.bool 20 28 29 none⟩,
    ⟨28,79,0,[],.jump 17⟩,
    ⟨29,79,0,[.live 30,.live 31,.live 32,.live 33,.other 33],.invoke 32 .other 31⟩,
    ⟨31,79,0,[.live 34,.other 34],.invoke 31 .other 33⟩,
    ⟨33,79,0,[.other 80],.invoke 30 .other 35⟩,
    ⟨35,79,36,[.live 35,.use 35 4],.bool 35 36 37 none⟩,
    ⟨36,79,0,[.live 36,.live 37,.other 37,.live 38,.live 39,.live 40,.live 87,.other 87,.live 88,.other 88,.use 40 88,.other 39,.other 38,.live 41,.live 42,.live 43,.live 44,.use 44 2,.live 45,.other 80,.use 45 30,.other 43,.other 42,.other 41],.invoke 36 (.visit ⟨1,0,72⟩) 39⟩,
    ⟨37,79,0,[.live 46,.live 47,.live 48,.other 48],.invoke 47 .other 41⟩,
    ⟨39,79,0,[],.drop 43⟩,
    ⟨41,79,0,[],.invoke 46 .other 45⟩,
    ⟨43,79,0,[],.jump 46⟩,
    ⟨45,79,0,[.other 79,.live 49,.live 50,.use 50 3],.invoke 49 .other 49⟩,
    ⟨46,79,0,[.live 76,.other 76,.result 0 0,.other 80],.ret (some ⟨4,0,92⟩)⟩,
    ⟨49,81,0,[.live 51,.use 51 49],.jump 51⟩,
    ⟨51,81,0,[.live 52,.live 53,.live 54,.other 54,.other 53],.invoke 52 .other 53⟩,
    ⟨53,81,54,[.discriminant 55 52],.switchInt 55 [(0, 54), (1, 55)] 8⟩,
    ⟨54,81,0,[.live 68,.live 69,.other 69,.live 70,.live 71,.live 72,.live 73,.use 73 2,.live 74,.other 79,.use 74 46,.live 75,.other 80,.use 75 30,.other 72,.other 71,.other 70],.invoke 68 (.visit ⟨2,0,108⟩) 57⟩,
    ⟨55,81,0,[.live 56,.other 56,.live 57,.live 58,.other 58,.live 59,.live 60,.live 61,.live 62,.live 63,.other 77,.other 63],.invoke 62 (.result ⟨3,0,110⟩) 58⟩,
    ⟨57,84,0,[],.drop 60⟩,
    ⟨58,84,0,[],.invoke 61 (.map 62) 61⟩,
    ⟨60,84,0,[.other 79],.jump 46⟩,
    ⟨61,84,0,[],.invoke 60 (.branch 61) 62⟩,
    ⟨62,84,84,[.other 78,.discriminant 64 60],.switchInt 64 [(0, 63), (1, 64)] 8⟩,
    ⟨63,85,0,[.live 67,.other 67,.use 59 67],.invoke 57 .other 66⟩,
    ⟨64,85,0,[.live 65,.other 65,.live 66,.use 66 65],.invoke 0 .residual 67⟩,
    ⟨66,85,85,[.discriminant 82 60],.switchInt 82 [(1, 68)] 68⟩,
    ⟨67,86,86,[.discriminant 83 60],.switchInt 83 [(1, 69)] 69⟩,
    ⟨68,87,0,[.other 78],.jump 51⟩,
    ⟨69,87,0,[.other 78],.drop 70⟩,
    ⟨70,87,0,[.other 79],.drop 71⟩,
    ⟨71,87,0,[.other 80],.ret (some ⟨4,0,142⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper20

namespace helper21
def blocks : HayateRustMir.Method :=
  ⟨true,0x30160001,
   [⟨0,25,0,[.live 0,.live 11,.live 20,.live 26,.live 27,.live 28,.live 29,.live 30,.other 27,.live 2,.live 3,.live 4,.other 4],.invoke 3 .other 2⟩,
    ⟨2,28,0,[],.invoke 2 .other 4⟩,
    ⟨4,28,0,[.live 5,.live 6,.use 6 1],.invoke 5 .other 6⟩,
    ⟨6,28,0,[.live 7,.use 7 5],.jump 9⟩,
    ⟨9,28,0,[.live 8,.live 9,.live 10,.other 10,.other 9],.invoke 8 .other 10⟩,
    ⟨10,28,11,[.discriminant 11 8],.switchInt 11 [(0, 11), (1, 12)] 13⟩,
    ⟨11,28,0,[.live 25,.use 25 2,.result 0 0],.ret (some ⟨2,0,22⟩)⟩,
    ⟨12,30,0,[.live 12,.other 12,.live 13,.live 14,.other 14,.live 15,.live 16,.live 17,.live 18,.live 19,.other 26,.other 19],.invoke 18 (.result ⟨1,0,24⟩) 14⟩,
    ⟨13,32,0,[],.abort⟩,
    ⟨14,32,0,[],.invoke 17 (.branch 18) 15⟩,
    ⟨15,32,32,[.other 27,.discriminant 20 17],.switchInt 20 [(0, 16), (1, 17)] 13⟩,
    ⟨16,33,0,[.live 23,.other 23,.use 16 23,.live 24,.other 24,.other 15],.invoke 13 .other 19⟩,
    ⟨17,33,0,[.live 21,.other 21,.live 22,.use 22 21],.invoke 0 .residual 20⟩,
    ⟨19,33,33,[.discriminant 28 17],.switchInt 28 [(1, 21)] 21⟩,
    ⟨20,34,34,[.discriminant 29 17],.switchInt 29 [(1, 22)] 22⟩,
    ⟨21,35,0,[.other 27],.jump 9⟩,
    ⟨22,35,0,[.other 27],.drop 23⟩,
    ⟨23,35,0,[],.ret (some ⟨2,0,46⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper21

namespace helper22
def blocks : HayateRustMir.Method :=
  ⟨true,0x1f0005c0000b9,
   [⟨0,40,0,[.live 0,.live 7,.live 21,.live 30,.live 39,.live 40,.live 41,.live 42,.live 43,.live 44,.live 45,.live 46,.live 47,.live 48,.live 49,.live 50,.other 43,.live 2,.live 3,.live 4,.live 5,.live 6,.other 39,.other 6],.invoke 5 (.result ⟨1,0,0⟩) 2⟩,
    ⟨2,51,0,[],.invoke 4 (.map 5) 4⟩,
    ⟨4,51,0,[],.invoke 3 (.branch 4) 5⟩,
    ⟨5,51,51,[.discriminant 7 3],.switchInt 7 [(0, 6), (1, 7)] 8⟩,
    ⟨6,52,52,[.live 10,.other 10,.use 2 10,.discriminant 44 3],.switchInt 44 [(1, 9)] 9⟩,
    ⟨7,53,0,[.live 8,.other 8,.live 9,.use 9 8],.invoke 0 .residual 11⟩,
    ⟨8,53,0,[],.abort⟩,
    ⟨9,53,0,[.live 11,.live 12,.live 13,.other 13,.live 14,.other 40,.other 14,.live 15,.other 41,.other 15,.live 16,.other 42,.other 16,.other 12],.invoke 11 .other 13⟩,
    ⟨11,53,53,[.discriminant 48 3],.switchInt 48 [(1, 14)] 14⟩,
    ⟨13,54,0,[.live 17,.use 17 11],.jump 15⟩,
    ⟨14,54,0,[],.jump 16⟩,
    ⟨15,54,0,[.live 18,.live 19,.live 20,.other 20,.other 19],.invoke 18 .other 18⟩,
    ⟨16,54,0,[],.ret (some ⟨3,0,32⟩)⟩,
    ⟨18,55,19,[.discriminant 21 18],.switchInt 21 [(0, 20), (1, 21)] 8⟩,
    ⟨20,55,0,[],.drop 22⟩,
    ⟨21,55,0,[.live 22,.other 22,.live 23,.live 24,.live 25,.live 26,.live 27,.live 28,.live 29,.other 29],.invoke 28 (.result ⟨2,0,42⟩) 23⟩,
    ⟨22,58,0,[.live 38,.other 38,.result 0 0],.ret (some ⟨3,0,44⟩)⟩,
    ⟨23,60,0,[],.invoke 27 (.map 28) 24⟩,
    ⟨24,60,0,[],.invoke 26 (.branch 27) 25⟩,
    ⟨25,60,60,[.other 43,.discriminant 30 26],.switchInt 30 [(0, 26), (1, 27)] 8⟩,
    ⟨26,61,0,[.live 33,.other 33,.use 25 33,.other 24,.live 34,.other 34],.invoke 23 .other 29⟩,
    ⟨27,61,0,[.live 31,.other 31,.live 32,.use 32 31],.invoke 0 .residual 30⟩,
    ⟨29,61,30,[],.bool 23 31 32 none⟩,
    ⟨30,61,61,[.discriminant 47 26],.switchInt 47 [(1, 33)] 33⟩,
    ⟨31,62,62,[.discriminant 45 26],.switchInt 45 [(1, 34)] 34⟩,
    ⟨32,63,63,[.discriminant 46 26],.switchInt 46 [(1, 35)] 35⟩,
    ⟨33,64,0,[.other 43],.jump 36⟩,
    ⟨34,64,0,[.other 43,.live 35,.live 36,.live 37,.other 37,.other 36],.invoke 35 .other 37⟩,
    ⟨35,64,0,[.other 43],.jump 15⟩,
    ⟨36,64,0,[],.drop 38⟩,
    ⟨37,64,0,[.result 0 1],.jump 36⟩,
    ⟨38,64,0,[],.jump 16⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper22

namespace inputBind
def blocks : HayateRustMir.Method :=
  ⟨true,0xb4000001003800004301,
   [⟨0,46,0,[.live 0,.live 14,.live 22,.live 48,.live 67,.live 68,.live 69,.live 70,.live 71,.live 72,.live 73,.live 74,.live 75,.live 76,.live 77,.live 78,.live 79,.live 80,.live 81,.live 82,.other 73,.live 8,.live 9,.live 10,.other 10,.live 11,.other 11,.live 12,.other 12,.live 13,.other 13],.invoke 9 (.result ⟨1,0,0⟩) 2⟩,
    ⟨2,55,0,[],.invoke 8 (.branch 9) 4⟩,
    ⟨4,55,55,[.discriminant 14 8],.switchInt 14 [(0, 5), (1, 6)] 7⟩,
    ⟨5,56,56,[.live 17,.other 17,.discriminant 74 8],.switchInt 74 [(1, 8)] 8⟩,
    ⟨6,57,0,[.live 15,.other 15,.live 16,.use 16 15],.invoke 0 .residual 10⟩,
    ⟨7,57,0,[],.abort⟩,
    ⟨8,57,0,[.live 18,.live 19,.live 20,.live 21,.other 21],.invoke 20 .other 12⟩,
    ⟨10,57,57,[.discriminant 79 8],.switchInt 79 [(1, 13)] 13⟩,
    ⟨12,58,0,[],.invoke 19 (.branch 20) 14⟩,
    ⟨13,58,0,[],.ret (some ⟨4,0,26⟩)⟩,
    ⟨14,59,15,[.discriminant 22 19],.switchInt 22 [(0, 15), (1, 16)] 7⟩,
    ⟨15,59,16,[.live 25,.other 25,.use 18 25,.discriminant 75 19],.switchInt 75 [(1, 17)] 17⟩,
    ⟨16,59,0,[.live 23,.other 23,.live 24,.use 24 23],.invoke 0 .residual 19⟩,
    ⟨17,59,0,[.live 26,.live 27,.live 28,.other 28],.invoke 27 .other 21⟩,
    ⟨19,59,20,[.discriminant 78 19],.switchInt 78 [(1, 22)] 22⟩,
    ⟨21,59,22,[.live 29,.live 30,.use 30 18,.other 29,.other 26],.bool 26 23 24 none⟩,
    ⟨22,59,0,[],.jump 25⟩,
    ⟨23,59,0,[.live 31,.live 32,.live 33,.other 33,.other 32],.invoke 31 .other 27⟩,
    ⟨24,59,0,[.live 34,.live 35,.live 36,.live 37,.live 38,.live 39,.live 40,.live 41,.live 42,.other 67,.other 42,.live 43,.other 68,.other 43,.live 44,.other 69,.other 44,.live 45,.other 70,.other 45,.live 46,.other 71,.other 46,.live 47,.other 72,.other 47,.other 41,.other 40,.other 39,.other 38],.invoke 37 (.result ⟨2,0,48⟩) 29⟩,
    ⟨25,62,0,[],.ret (some ⟨4,0,50⟩)⟩,
    ⟨27,63,0,[.result 0 1],.jump 25⟩,
    ⟨29,63,0,[],.invoke 36 (.map 37) 30⟩,
    ⟨30,63,0,[],.invoke 35 (.branch 36) 31⟩,
    ⟨31,63,63,[.discriminant 48 35],.switchInt 48 [(0, 32), (1, 33)] 7⟩,
    ⟨32,64,64,[.live 51,.other 51,.other 73,.use 34 51,.discriminant 76 35],.switchInt 76 [(0, 34)] 34⟩,
    ⟨33,65,0,[.live 49,.other 49,.live 50,.use 50 49],.invoke 0 .residual 36⟩,
    ⟨34,65,0,[.live 52,.live 53,.other 53,.live 54,.live 55,.live 56,.live 83,.other 83,.live 84,.other 84,.use 56 84,.other 55,.other 54,.live 57,.live 58,.live 59,.live 60,.use 60 3,.live 61,.other 73,.use 61 34,.live 62,.use 62 4,.live 63,.use 63 5,.live 64,.use 64 6,.live 65,.use 65 7,.other 59,.other 58,.other 57],.invoke 52 (.visit ⟨3,0,68⟩) 38⟩,
    ⟨36,65,65,[.discriminant 77 35],.switchInt 77 [(0, 39)] 39⟩,
    ⟨38,66,0,[],.drop 42⟩,
    ⟨39,66,0,[.other 73],.jump 25⟩,
    ⟨42,66,0,[.live 66,.other 66,.result 0 0,.other 73],.ret (some ⟨4,0,84⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end inputBind

namespace knownPoint
def blocks : HayateRustMir.Method :=
  ⟨true,0x600802e001,
   [⟨0,28,0,[.live 0,.live 17,.live 36,.live 37,.live 38,.live 39,.other 36,.live 4,.live 5,.other 5,.live 6,.live 7,.live 8,.live 40,.other 40,.live 41,.other 41,.use 8 41,.other 7,.other 6,.live 9,.live 10,.live 11,.live 12,.live 13,.live 14,.live 15,.live 16,.other 16],.invoke 15 (.result ⟨1,0,0⟩) 2⟩,
    ⟨2,35,0,[],.invoke 14 (.map 15) 4⟩,
    ⟨4,35,0,[],.invoke 13 (.branch 14) 5⟩,
    ⟨5,35,35,[.other 36,.discriminant 17 13],.switchInt 17 [(0, 6), (1, 7)] 8⟩,
    ⟨6,36,0,[.live 20,.other 20,.use 12 20,.live 21,.live 22,.other 22,.live 23,.live 24,.live 25,.live 26,.other 26],.invoke 25 .other 10⟩,
    ⟨7,36,0,[.live 18,.other 18,.live 19,.use 19 18],.invoke 0 .residual 11⟩,
    ⟨8,36,0,[],.abort⟩,
    ⟨10,36,0,[.other 24],.invoke 23 .other 12⟩,
    ⟨11,36,36,[.discriminant 38 13],.switchInt 38 [(1, 13)] 13⟩,
    ⟨12,37,0,[],.invoke 21 .other 14⟩,
    ⟨13,37,0,[.other 36],.ret (some ⟨4,0,26⟩)⟩,
    ⟨14,38,0,[.other 11,.other 10,.other 9],.invoke 4 (.visit ⟨2,0,28⟩) 16⟩,
    ⟨16,38,0,[],.drop 18⟩,
    ⟨18,38,38,[.discriminant 37 13],.switchInt 37 [(1, 19)] 19⟩,
    ⟨19,39,0,[.other 36,.live 27,.live 28,.other 28,.live 29,.live 30,.other 30],.invoke 29 .other 21⟩,
    ⟨21,39,0,[.live 31,.live 32,.other 32],.invoke 31 .other 23⟩,
    ⟨23,39,0,[.live 33,.live 34,.live 35,.live 42,.other 42,.live 43,.other 43,.use 35 43,.other 34,.other 33],.invoke 27 (.result ⟨3,0,46⟩) 25⟩,
    ⟨25,39,0,[],.invoke 0 (.map 27) 26⟩,
    ⟨26,39,0,[],.ret (some ⟨4,0,52⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end knownPoint

namespace switchOracles
def blocks : HayateRustMir.Method :=
  ⟨true,0xe0005c1,
   [⟨0,25,0,[.live 0,.live 10,.live 24,.live 25,.live 26,.live 27,.live 28,.other 24,.live 3,.live 4,.live 5,.live 6,.live 7,.live 8,.live 9,.other 9],.invoke 8 (.result ⟨1,0,0⟩) 2⟩,
    ⟨2,33,0,[],.invoke 7 (.map 8) 4⟩,
    ⟨4,33,0,[],.invoke 6 (.branch 7) 5⟩,
    ⟨5,33,33,[.other 24,.discriminant 10 6],.switchInt 10 [(0, 6), (1, 7)] 8⟩,
    ⟨6,34,0,[.live 13,.other 13,.use 5 13,.other 4,.live 14,.other 14],.invoke 3 .other 10⟩,
    ⟨7,34,0,[.live 11,.other 11,.live 12,.use 12 11],.invoke 0 .residual 11⟩,
    ⟨8,34,0,[],.abort⟩,
    ⟨10,34,11,[],.bool 3 12 13 none⟩,
    ⟨11,34,34,[.discriminant 27 6],.switchInt 27 [(1, 14)] 14⟩,
    ⟨12,35,35,[.discriminant 25 6],.switchInt 25 [(1, 15)] 15⟩,
    ⟨13,36,36,[.discriminant 26 6],.switchInt 26 [(1, 16)] 16⟩,
    ⟨14,37,0,[.other 24],.jump 17⟩,
    ⟨15,37,0,[.other 24,.live 15,.live 16,.live 17,.other 17,.other 16],.invoke 15 .other 19⟩,
    ⟨16,37,0,[.other 24,.live 18,.live 19,.other 19,.live 20,.live 21,.live 22,.live 23,.other 23,.other 22],.invoke 21 .other 21⟩,
    ⟨17,37,0,[],.ret (some ⟨3,0,34⟩)⟩,
    ⟨19,38,0,[.result 0 1],.jump 17⟩,
    ⟨21,38,0,[.other 20],.invoke 18 (.visit ⟨2,0,42⟩) 23⟩,
    ⟨23,38,0,[.result 0 0],.ret (some ⟨3,0,46⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end switchOracles

namespace stackDigest
def blocks : HayateRustMir.Method :=
  ⟨true,0x600000000b9,
   [⟨0,27,0,[.live 0,.live 7,.live 40,.live 41,.live 42,.live 43,.live 2,.live 3,.live 4,.live 5,.live 6,.other 40,.other 6],.invoke 5 (.result ⟨1,0,0⟩) 2⟩,
    ⟨2,34,0,[],.invoke 4 (.map 5) 4⟩,
    ⟨4,34,0,[],.invoke 3 (.branch 4) 5⟩,
    ⟨5,34,34,[.discriminant 7 3],.switchInt 7 [(0, 6), (1, 7)] 8⟩,
    ⟨6,35,35,[.live 10,.other 10,.use 2 10,.discriminant 41 3],.switchInt 41 [(1, 9)] 9⟩,
    ⟨7,36,0,[.live 8,.other 8,.live 9,.use 9 8],.invoke 0 .residual 11⟩,
    ⟨8,36,0,[],.abort⟩,
    ⟨9,36,0,[.live 11],.invoke 11 (.visit ⟨2,0,18⟩) 13⟩,
    ⟨11,36,36,[.discriminant 42 3],.switchInt 42 [(1, 14)] 14⟩,
    ⟨13,37,0,[.live 12,.live 13,.other 13,.live 14,.live 15,.live 16,.live 44,.other 44,.live 45,.other 45,.use 16 45,.other 15,.other 14],.invoke 12 (.visit ⟨3,0,26⟩) 16⟩,
    ⟨14,37,0,[],.ret (some ⟨8,0,28⟩)⟩,
    ⟨16,38,0,[.live 17,.live 18,.other 18,.live 19,.live 20,.live 21,.other 21],.invoke 20 .other 18⟩,
    ⟨18,38,0,[.other 19],.invoke 17 (.visit ⟨4,0,36⟩) 19⟩,
    ⟨19,38,0,[.live 22,.live 23,.other 23,.live 24,.live 25,.live 26,.live 27,.live 28,.live 29,.other 29,.other 28],.invoke 27 .other 20⟩,
    ⟨20,38,0,[.other 26,.other 25,.other 24],.invoke 22 (.visit ⟨5,0,40⟩) 21⟩,
    ⟨21,38,0,[.live 30,.live 31,.other 31,.live 32,.live 33,.live 34,.live 35,.live 36,.live 37,.other 37,.other 36],.invoke 35 .other 22⟩,
    ⟨22,38,0,[.other 34,.other 33,.other 32],.invoke 30 (.visit ⟨6,0,44⟩) 23⟩,
    ⟨23,38,0,[.live 38,.live 39,.other 39],.invoke 38 (.visit ⟨7,0,46⟩) 24⟩,
    ⟨24,38,0,[.result 0 0],.drop 25⟩,
    ⟨25,38,0,[],.ret (some ⟨8,0,50⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end stackDigest

namespace slotDigests
def blocks : HayateRustMir.Method :=
  ⟨false,0x1,
   [⟨0,24,0,[.live 0,.live 12,.live 3,.live 4,.use 4 2],.invoke 3 .other 2⟩,
    ⟨2,24,0,[.live 5,.live 6,.live 7,.use 7 2,.other 6],.invoke 5 .other 4⟩,
    ⟨4,24,0,[.live 8,.use 8 5],.jump 7⟩,
    ⟨7,24,0,[.live 9,.live 10,.live 11,.other 11,.other 10],.invoke 9 .other 8⟩,
    ⟨8,24,9,[.discriminant 12 9],.switchInt 12 [(0, 9), (1, 10)] 11⟩,
    ⟨9,24,0,[.use 0 3],.ret (some ⟨6,0,18⟩)⟩,
    ⟨10,25,0,[.live 13,.other 13,.live 14],.invoke 14 (.visit ⟨1,0,20⟩) 12⟩,
    ⟨11,25,0,[],.abort⟩,
    ⟨12,25,0,[.live 15,.live 16,.other 16,.live 17,.live 18,.live 19,.live 38,.other 38,.live 39,.other 39,.use 19 39,.other 18,.other 17],.invoke 15 (.visit ⟨2,0,24⟩) 14⟩,
    ⟨14,25,0,[.live 20,.live 21,.other 21,.live 22,.live 23,.live 24,.other 24],.invoke 23 .other 16⟩,
    ⟨16,25,0,[.other 22],.invoke 20 (.visit ⟨3,0,32⟩) 17⟩,
    ⟨17,25,0,[.live 25,.live 26,.other 26,.live 27,.live 28,.live 29,.live 30,.live 31,.live 32,.use 32 13,.other 31],.invoke 30 .other 18⟩,
    ⟨18,25,0,[.other 29,.other 28,.other 27],.invoke 25 (.visit ⟨4,0,36⟩) 19⟩,
    ⟨19,25,0,[.live 33,.live 34,.other 34,.live 35,.live 36,.live 37,.other 37],.invoke 36 (.visit ⟨5,0,38⟩) 20⟩,
    ⟨20,25,0,[.other 35],.invoke 33 .other 21⟩,
    ⟨21,25,0,[],.drop 22⟩,
    ⟨22,25,0,[],.jump 7⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end slotDigests

namespace helper28
def blocks : HayateRustMir.Method :=
  ⟨true,0xbc8000170980000000000170000000001,
   [⟨0,107,0,[.live 0,.live 19,.live 28,.live 44,.live 74,.live 95,.live 104,.live 109,.live 110,.live 111,.live 112,.live 113,.live 114,.live 115,.live 116,.live 117,.live 118,.live 119,.live 120,.live 121,.live 122,.live 123,.live 124,.live 125,.live 126,.live 127,.live 128,.live 129,.live 130,.live 131,.live 132,.live 133,.live 134,.live 135,.live 136,.live 137,.other 121,.other 120,.live 5,.other 5,.live 6,.live 7,.other 109,.other 7],.invoke 6 .other 2⟩,
    ⟨2,116,0,[.live 8,.live 9,.live 10,.other 10,.live 11,.other 110,.other 11,.live 12,.other 111,.other 12,.live 13,.other 112,.other 13,.live 14,.other 113,.other 14,.other 9],.invoke 8 .other 4⟩,
    ⟨4,116,0,[.live 15,.use 15 8],.jump 5⟩,
    ⟨5,116,0,[.live 16,.live 17,.live 18,.other 18,.other 17],.invoke 16 .other 7⟩,
    ⟨7,116,8,[.discriminant 19 16],.switchInt 19 [(0, 10), (1, 11)] 12⟩,
    ⟨10,116,0,[],.drop 13⟩,
    ⟨11,116,0,[.live 20,.other 20,.live 21,.live 22,.live 23,.other 23,.live 24,.live 25,.other 25],.invoke 24 .other 14⟩,
    ⟨12,116,0,[],.abort⟩,
    ⟨13,116,14,[.live 48,.live 49,.use 49 6,.other 48],.bool 48 15 16 none⟩,
    ⟨14,116,0,[.live 26,.live 27,.other 27],.invoke 26 .other 17⟩,
    ⟨15,116,0,[],.jump 18⟩,
    ⟨16,116,17,[.live 50,.other 50],.bool 50 18 19 none⟩,
    ⟨17,116,0,[],.invoke 22 .other 20⟩,
    ⟨18,116,0,[.live 87,.live 88,.live 89,.other 89,.other 88],.invoke 87 .other 22⟩,
    ⟨19,116,0,[.live 51,.live 52,.live 53,.other 114,.other 53],.invoke 52 .other 24⟩,
    ⟨20,116,0,[],.invoke 21 (.branch 22) 25⟩,
    ⟨22,116,0,[.result 0 1],.jump 26⟩,
    ⟨24,116,25,[.live 54,.use 54 6,.other 51],.bool 51 27 28 none⟩,
    ⟨25,116,26,[.discriminant 28 21],.switchInt 28 [(0, 29), (1, 30)] 12⟩,
    ⟨26,116,0,[],.jump 31⟩,
    ⟨27,116,0,[.live 55,.live 56,.live 57,.other 115,.other 57],.invoke 56 .other 33⟩,
    ⟨28,116,0,[],.jump 34⟩,
    ⟨29,116,30,[.live 31,.other 31,.discriminant 122 21],.switchInt 122 [(1, 35)] 35⟩,
    ⟨30,116,0,[.live 29,.other 29,.live 30,.use 30 29],.invoke 0 .residual 37⟩,
    ⟨31,116,0,[],.ret (some ⟨4,0,62⟩)⟩,
    ⟨33,117,34,[.other 55],.bool 55 38 39 none⟩,
    ⟨34,117,0,[.live 58,.live 59,.live 60,.other 116,.other 60],.invoke 59 .other 41⟩,
    ⟨35,117,0,[.live 32,.live 33,.live 34,.other 34],.invoke 33 .other 42⟩,
    ⟨37,117,38,[.discriminant 132 21],.switchInt 132 [(1, 43)] 43⟩,
    ⟨38,117,0,[],.jump 18⟩,
    ⟨39,117,0,[],.jump 34⟩,
    ⟨41,117,0,[.live 61,.live 62,.live 63,.other 117,.other 63],.invoke 62 .other 45⟩,
    ⟨42,117,43,[.live 35,.use 35 6,.other 32],.bool 32 46 47 none⟩,
    ⟨43,117,0,[],.jump 48⟩,
    ⟨45,117,0,[.live 64,.live 65,.live 66,.use 66 6],.invoke 65 .other 50⟩,
    ⟨46,117,0,[.live 36,.live 37,.live 38,.other 38,.other 37],.invoke 36 .other 51⟩,
    ⟨47,117,0,[.live 39,.live 40,.live 41,.live 42,.live 43,.other 43],.invoke 42 (.result ⟨1,0,94⟩) 52⟩,
    ⟨48,120,0,[],.drop 53⟩,
    ⟨50,120,51,[.other 64,.other 61,.other 58],.bool 58 54 55 none⟩,
    ⟨51,120,0,[.result 0 1],.jump 48⟩,
    ⟨52,120,0,[],.invoke 41 (.map 42) 56⟩,
    ⟨53,120,0,[],.jump 31⟩,
    ⟨54,120,0,[],.jump 18⟩,
    ⟨55,120,0,[.live 67,.live 68,.live 69,.other 69],.invoke 68 .other 58⟩,
    ⟨56,120,0,[],.invoke 40 (.branch 41) 59⟩,
    ⟨58,120,0,[.live 70,.live 71,.live 72,.live 73,.other 73],.invoke 72 .other 61⟩,
    ⟨59,120,120,[.discriminant 44 40],.switchInt 44 [(0, 62), (1, 63)] 12⟩,
    ⟨61,121,0,[],.invoke 71 (.branch 72) 64⟩,
    ⟨62,121,121,[.live 47,.other 47,.use 39 47,.discriminant 123 40],.switchInt 123 [(1, 65)] 65⟩,
    ⟨63,122,0,[.live 45,.other 45,.live 46,.use 46 45],.invoke 0 .residual 67⟩,
    ⟨64,122,65,[.discriminant 74 71],.switchInt 74 [(0, 68), (1, 69)] 12⟩,
    ⟨65,122,0,[],.jump 5⟩,
    ⟨67,122,122,[.discriminant 131 40],.switchInt 131 [(1, 70)] 70⟩,
    ⟨68,123,69,[.live 77,.other 77,.use 70 77,.other 67],.bool 67 71 72 none⟩,
    ⟨69,123,0,[.live 75,.other 75,.live 76,.use 76 75],.invoke 0 .residual 74⟩,
    ⟨70,123,0,[],.jump 48⟩,
    ⟨71,123,72,[.discriminant 124 71],.switchInt 124 [(1, 75)] 75⟩,
    ⟨72,123,73,[.discriminant 125 71],.switchInt 125 [(1, 76)] 76⟩,
    ⟨74,123,75,[.discriminant 130 71],.switchInt 130 [(1, 77)] 77⟩,
    ⟨75,123,0,[],.jump 18⟩,
    ⟨76,123,0,[.live 78,.live 79,.live 80,.other 80],.invoke 79 .other 79⟩,
    ⟨77,123,0,[],.jump 26⟩,
    ⟨79,123,80,[.live 81,.live 82,.other 82,.other 81,.other 78],.bool 78 80 81 none⟩,
    ⟨80,123,0,[],.jump 18⟩,
    ⟨81,123,0,[.live 83,.live 84,.live 85,.other 85],.invoke 84 .other 83⟩,
    ⟨83,123,84,[.live 86,.other 86,.other 83],.bool 83 84 85 none⟩,
    ⟨84,123,0,[],.jump 18⟩,
    ⟨85,123,0,[.live 90,.live 91,.live 92,.live 93,.other 118,.other 93,.live 94,.other 94],.invoke 92 (.result ⟨2,0,170⟩) 87⟩,
    ⟨87,125,0,[],.invoke 91 (.branch 92) 88⟩,
    ⟨88,125,125,[.other 120,.other 121,.discriminant 95 91],.switchInt 95 [(0, 89), (1, 90)] 12⟩,
    ⟨89,126,0,[.live 98,.other 98,.use 90 98],.drop 91⟩,
    ⟨90,126,0,[.live 96,.other 96,.live 97,.use 97 96],.invoke 0 .residual 93⟩,
    ⟨91,126,126,[.discriminant 126 91],.switchInt 126 [(0, 94)] 94⟩,
    ⟨93,127,127,[.discriminant 129 91],.switchInt 129 [(0, 95)] 95⟩,
    ⟨94,128,0,[.other 120,.other 121,.live 99,.live 100,.live 101,.live 102,.live 103,.other 119,.other 103],.invoke 102 (.result ⟨3,0,188⟩) 97⟩,
    ⟨95,131,0,[.other 120,.other 121],.jump 31⟩,
    ⟨97,131,0,[],.invoke 101 (.map 102) 98⟩,
    ⟨98,131,0,[],.invoke 100 (.branch 101) 99⟩,
    ⟨99,131,131,[.discriminant 104 100],.switchInt 104 [(0, 100), (1, 101)] 12⟩,
    ⟨100,132,132,[.live 107,.other 107,.use 99 107,.discriminant 127 100],.switchInt 127 [(1, 102)] 102⟩,
    ⟨101,133,0,[.live 105,.other 105,.live 106,.use 106 105],.invoke 0 .residual 104⟩,
    ⟨102,133,0,[.live 108,.other 108,.result 0 0],.ret (some ⟨4,0,204⟩)⟩,
    ⟨104,135,135,[.discriminant 128 100],.switchInt 128 [(1, 105)] 105⟩,
    ⟨105,136,0,[],.jump 31⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper28

namespace knownLoop
def blocks : HayateRustMir.Method :=
  ⟨true,0x3020c001,
   [⟨0,21,0,[.live 0,.live 21,.live 26,.live 27,.live 28,.live 29,.live 30,.other 27,.other 26,.live 5,.live 6,.use 6 1],.invoke 5 .other 2⟩,
    ⟨2,24,0,[.live 7,.other 7],.jump 3⟩,
    ⟨3,24,4,[.live 8,.live 9,.use 9 7,.live 10,.use 10 1,.other 8],.bool 8 4 5 none⟩,
    ⟨4,24,0,[.live 11,.live 12,.other 12,.live 13,.live 14,.live 15,.live 16,.other 16,.live 17,.live 18,.use 18 7,.live 19,.other 19,.live 20,.other 20,.other 17],.invoke 15 (.result ⟨1,0,8⟩) 7⟩,
    ⟨5,26,0,[.live 25,.use 25 5,.result 0 0],.ret (some ⟨2,0,10⟩)⟩,
    ⟨7,28,0,[],.invoke 14 (.branch 15) 10⟩,
    ⟨10,28,28,[.other 26,.other 27,.discriminant 21 14],.switchInt 21 [(0, 11), (1, 12)] 13⟩,
    ⟨11,29,0,[.live 24,.other 24,.use 13 24],.invoke 11 .other 15⟩,
    ⟨12,29,0,[.live 22,.other 22,.live 23,.use 23 22],.invoke 0 .residual 16⟩,
    ⟨13,29,0,[],.abort⟩,
    ⟨15,29,29,[.discriminant 28 14],.switchInt 28 [(0, 17)] 17⟩,
    ⟨16,30,30,[.discriminant 29 14],.switchInt 29 [(0, 18)] 18⟩,
    ⟨17,31,0,[.other 26,.other 27,.other 7],.jump 3⟩,
    ⟨18,31,0,[.other 26,.other 27],.drop 19⟩,
    ⟨19,31,0,[],.ret (some ⟨2,0,38⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end knownLoop

namespace extractLoop
def blocks : HayateRustMir.Method :=
  ⟨true,0x3020c001,
   [⟨0,21,0,[.live 0,.live 21,.live 26,.live 27,.live 28,.live 29,.live 30,.other 27,.other 26,.live 5,.live 6,.use 6 1],.invoke 5 .other 2⟩,
    ⟨2,24,0,[.live 7,.other 7],.jump 3⟩,
    ⟨3,24,4,[.live 8,.live 9,.use 9 7,.live 10,.use 10 1,.other 8],.bool 8 4 5 none⟩,
    ⟨4,24,0,[.live 11,.live 12,.other 12,.live 13,.live 14,.live 15,.live 16,.other 16,.live 17,.live 18,.use 18 7,.live 19,.other 19,.live 20,.other 20,.other 17],.invoke 15 (.result ⟨1,0,8⟩) 7⟩,
    ⟨5,26,0,[.live 25,.use 25 5,.result 0 0],.ret (some ⟨2,0,10⟩)⟩,
    ⟨7,28,0,[],.invoke 14 (.branch 15) 10⟩,
    ⟨10,28,28,[.other 26,.other 27,.discriminant 21 14],.switchInt 21 [(0, 11), (1, 12)] 13⟩,
    ⟨11,29,0,[.live 24,.other 24,.use 13 24],.invoke 11 .other 15⟩,
    ⟨12,29,0,[.live 22,.other 22,.live 23,.use 23 22],.invoke 0 .residual 16⟩,
    ⟨13,29,0,[],.abort⟩,
    ⟨15,29,29,[.discriminant 28 14],.switchInt 28 [(0, 17)] 17⟩,
    ⟨16,30,30,[.discriminant 29 14],.switchInt 29 [(0, 18)] 18⟩,
    ⟨17,31,0,[.other 26,.other 27,.other 7],.jump 3⟩,
    ⟨18,31,0,[.other 26,.other 27],.drop 19⟩,
    ⟨19,31,0,[],.ret (some ⟨2,0,38⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end extractLoop

namespace directPreflight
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
end directPreflight


end FormalProof4FHE.HasteBoots.HayateRustSource
