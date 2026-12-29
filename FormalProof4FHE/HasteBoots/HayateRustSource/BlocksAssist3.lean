module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Assist3
public import FormalProof4FHE.HasteBoots.HayateRustMir

@[expose] public section
-- Generated from the normal ULLBC blocks by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 52000
set_option maxHeartbeats 18000000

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

namespace helper54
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
end helper54

namespace helper55
def blocks : HayateRustMir.Method :=
  ⟨true,0x1,
   [⟨0,12,0,[.live 0,.live 4,.live 5,.live 6,.other 6],.invoke 5 .other 2⟩,
    ⟨2,12,3,[.live 7,.other 7,.other 4],.bool 4 3 4 none⟩,
    ⟨3,12,0,[.live 8,.live 9,.live 10,.other 10,.other 9],.invoke 8 .other 6⟩,
    ⟨4,12,0,[.live 11,.live 12,.other 12,.live 13,.live 14,.live 15,.live 25,.other 25,.live 26,.other 26,.use 15 26,.other 14,.other 13,.live 16,.other 16],.invoke 11 (.visit ⟨1,0,8⟩) 8⟩,
    ⟨6,12,0,[.result 0 1],.ret (some ⟨3,0,12⟩)⟩,
    ⟨8,14,0,[.live 17,.live 18,.other 18,.live 19,.live 20,.live 21,.live 27,.other 27,.live 28,.other 28,.use 21 28,.other 20,.other 19,.live 22,.live 23,.other 23,.other 22],.invoke 17 (.visit ⟨2,0,16⟩) 10⟩,
    ⟨10,14,0,[.live 24,.other 24,.result 0 0],.ret (some ⟨3,0,20⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper55

namespace variablePoint
def blocks : HayateRustMir.Method :=
  ⟨false,0x1,
   [⟨0,19,0,[.live 0,.live 15,.live 28,.live 4,.live 5,.live 6,.other 6],.invoke 5 .other 2⟩,
    ⟨2,19,0,[],.invoke 4 .other 4⟩,
    ⟨4,19,0,[.live 7,.live 8,.live 9,.live 10,.other 10],.invoke 9 .other 6⟩,
    ⟨6,19,0,[],.invoke 8 .other 9⟩,
    ⟨9,19,0,[],.invoke 7 .other 10⟩,
    ⟨10,19,0,[.live 11,.use 11 7],.jump 11⟩,
    ⟨11,19,0,[.live 12,.live 13,.live 14,.other 14,.other 13],.invoke 12 .other 12⟩,
    ⟨12,19,13,[.discriminant 15 12],.switchInt 15 [(0, 13), (1, 14)] 15⟩,
    ⟨13,19,0,[.live 26,.use 26 4,.live 27,.use 27 2,.other 0],.ret (some ⟨2,0,26⟩)⟩,
    ⟨14,20,0,[.live 16,.other 16,.live 17,.other 28,.other 17,.live 18,.live 19,.other 19,.live 20,.live 21,.other 21,.live 22,.live 23,.other 23,.other 22,.live 24,.use 24 16,.live 25,.use 25 17],.invoke 20 (.visit ⟨1,0,28⟩) 16⟩,
    ⟨15,20,0,[],.abort⟩,
    ⟨16,20,0,[],.invoke 18 .other 17⟩,
    ⟨17,20,0,[],.jump 11⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end variablePoint

namespace stageWeights
def blocks : HayateRustMir.Method :=
  ⟨true,0x78000000000000000000080604030000001,
   [⟨0,99,105,[.live 0,.live 25,.live 38,.live 55,.live 65,.live 98,.live 99,.live 119,.live 120,.live 121,.live 129,.live 130,.live 131,.live 132,.live 133,.live 134,.live 135,.live 136,.live 137,.live 138,.live 139,.live 140,.live 141,.live 142,.live 143,.other 134,.other 133,.other 132,.other 131,.live 8,.live 9,.other 9,.other 8],.bool 8 1 2 none⟩,
    ⟨1,106,2,[.live 10,.live 11,.other 11,.other 10],.bool 10 3 4 none⟩,
    ⟨2,106,0,[],.jump 6⟩,
    ⟨3,106,4,[.live 12,.other 12],.bool 12 6 5 none⟩,
    ⟨4,106,0,[],.jump 6⟩,
    ⟨5,106,0,[.live 13,.live 14,.live 15,.other 15],.invoke 14 .other 8⟩,
    ⟨6,106,0,[.live 83,.live 84,.live 85,.other 85],.invoke 84 .other 10⟩,
    ⟨8,106,9,[.live 16,.use 16 7,.other 13],.bool 13 11 12 none⟩,
    ⟨10,106,0,[],.invoke 83 .other 14⟩,
    ⟨11,106,12,[.live 17,.live 18,.use 18 7,.live 19,.live 20,.use 20 6,.other 19,.other 17],.bool 17 15 16 none⟩,
    ⟨12,106,0,[],.jump 6⟩,
    ⟨14,106,0,[.live 86,.other 86],.jump 17⟩,
    ⟨15,106,16,[.live 21,.live 22,.use 22 7,.other 21],.bool 21 18 19 none⟩,
    ⟨16,106,0,[],.jump 6⟩,
    ⟨17,106,0,[.live 87,.live 88,.use 88 86,.live 89,.live 90,.other 90],.invoke 89 .other 21⟩,
    ⟨18,106,0,[.live 23,.live 24,.other 24],.invoke 23 .other 23⟩,
    ⟨19,106,0,[],.jump 6⟩,
    ⟨21,106,22,[.other 87],.bool 87 26 27 none⟩,
    ⟨23,106,24,[.discriminant 25 23],.switchInt 25 [(1, 28)] 29⟩,
    ⟨26,106,0,[.live 91,.live 92,.live 93,.live 94,.live 95,.live 96,.live 97,.use 97 86,.other 98,.other 99],.assertOk 30⟩,
    ⟨27,106,0,[.live 128,.use 128 83,.result 0 0],.ret (some ⟨3,0,54⟩)⟩,
    ⟨28,108,0,[.live 26,.other 26,.live 27,.live 28,.live 29,.live 30,.live 31,.live 32,.live 33,.other 33,.live 34,.other 34],.invoke 32 .other 32⟩,
    ⟨29,109,0,[],.jump 6⟩,
    ⟨30,109,0,[.other 96],.invoke 95 .other 33⟩,
    ⟨32,109,0,[.live 144,.live 146,.live 147,.other 147,.other 146,.use 144 146,.other 31,.other 30,.live 35,.live 36,.live 37,.use 130 144,.other 37,.other 36,.other 35],.invoke 29 (.result ⟨1,0,64⟩) 35⟩,
    ⟨33,109,0,[.other 94],.invoke 93 .other 36⟩,
    ⟨35,109,0,[],.invoke 28 (.branch 29) 37⟩,
    ⟨36,109,0,[.live 100,.live 101,.other 101,.other 100],.invoke 92 .other 38⟩,
    ⟨37,109,109,[.discriminant 38 28],.switchInt 38 [(0, 39), (1, 40)] 41⟩,
    ⟨38,110,0,[],.invoke 91 .other 42⟩,
    ⟨39,110,110,[.live 41,.other 41,.use 27 41,.discriminant 136 28],.switchInt 136 [(0, 43)] 43⟩,
    ⟨40,111,0,[.live 39,.other 39,.live 40,.use 40 39],.invoke 0 .residual 45⟩,
    ⟨41,111,0,[],.abort⟩,
    ⟨42,111,0,[.live 102,.live 103,.live 104,.live 105,.live 106,.live 107,.live 108,.other 108,.live 109,.use 109 6,.live 110,.use 110 7,.live 111,.live 112,.live 113,.live 114,.other 114,.other 113],.invoke 112 .other 47⟩,
    ⟨43,111,0,[.live 42],.invoke 42 .other 49⟩,
    ⟨45,111,111,[.discriminant 135 28],.switchInt 135 [(0, 50)] 50⟩,
    ⟨47,112,0,[.other 111,.live 115,.use 115 4,.live 116,.other 116,.live 117,.live 118,.use 118 86,.other 119,.other 120],.assertOk 52⟩,
    ⟨49,112,50,[.live 43,.use 43 26],.bool 43 54 59 none⟩,
    ⟨50,112,0,[],.jump 55⟩,
    ⟨52,112,0,[.other 117],.invoke 107 .other 56⟩,
    ⟨54,112,0,[.live 44,.live 45,.live 46,.live 47,.live 48,.live 49,.live 50,.other 50,.live 51,.other 51],.invoke 49 .other 58⟩,
    ⟨55,113,0,[],.ret (some ⟨3,0,110⟩)⟩,
    ⟨56,114,0,[],.invoke 106 (.branch 107) 60⟩,
    ⟨58,114,0,[.live 145,.live 148,.live 149,.other 149,.other 148,.use 145 148,.other 48,.other 47,.live 52,.live 53,.live 54,.use 129 145,.other 54,.other 53,.other 52],.invoke 46 (.result ⟨2,0,116⟩) 62⟩,
    ⟨59,114,0,[.live 69,.live 70,.other 70,.live 71,.other 71,.live 72,.live 73,.live 74,.live 75,.other 75,.other 74],.invoke 73 .other 63⟩,
    ⟨60,114,61,[.other 131,.other 132,.discriminant 121 106],.switchInt 121 [(0, 64), (1, 65)] 41⟩,
    ⟨62,114,0,[],.invoke 45 (.branch 46) 66⟩,
    ⟨63,114,0,[.other 72,.live 76,.live 77,.live 78,.live 79,.other 79,.other 78],.invoke 77 .other 67⟩,
    ⟨64,114,0,[.live 124,.other 124,.use 105 124,.other 104],.invoke 103 .other 69⟩,
    ⟨65,114,0,[.live 122,.other 122,.live 123,.use 123 122],.invoke 0 .residual 71⟩,
    ⟨66,114,114,[.other 133,.other 134,.discriminant 55 45],.switchInt 55 [(0, 72), (1, 73)] 41⟩,
    ⟨67,115,0,[.other 76,.live 80,.use 80 4,.live 81,.other 81,.live 82,.use 82 6],.invoke 69 .other 74⟩,
    ⟨69,115,0,[.other 102],.drop 76⟩,
    ⟨71,115,72,[.discriminant 139 106],.switchInt 139 [(0, 77)] 77⟩,
    ⟨72,115,0,[.live 58,.other 58,.use 44 58],.drop 78⟩,
    ⟨73,115,0,[.live 56,.other 56,.live 57,.use 57 56],.invoke 0 .residual 81⟩,
    ⟨74,115,0,[.result 0 0],.jump 82⟩,
    ⟨76,115,77,[.discriminant 140 106],.switchInt 140 [(0, 83)] 83⟩,
    ⟨77,115,0,[.other 131,.other 132],.drop 84⟩,
    ⟨78,115,115,[.use 42 44,.discriminant 138 45],.switchInt 138 [(0, 85)] 85⟩,
    ⟨81,116,116,[.discriminant 137 45],.switchInt 137 [(0, 86)] 86⟩,
    ⟨82,117,0,[],.drop 87⟩,
    ⟨83,117,0,[.other 131,.other 132,.live 125,.live 126,.other 126,.live 127,.use 127 102],.invoke 125 .other 88⟩,
    ⟨84,117,0,[],.drop 89⟩,
    ⟨85,117,0,[.other 133,.other 134,.live 59,.live 60,.live 61,.live 62,.live 63,.live 64,.other 64,.other 63],.invoke 62 .other 90⟩,
    ⟨86,117,0,[.other 133,.other 134],.jump 91⟩,
    ⟨87,117,0,[],.drop 55⟩,
    ⟨88,117,0,[.other 86],.drop 92⟩,
    ⟨89,117,0,[],.ret (some ⟨3,0,178⟩)⟩,
    ⟨90,118,0,[.other 61],.invoke 60 .other 93⟩,
    ⟨91,118,0,[],.jump 82⟩,
    ⟨92,118,0,[],.jump 17⟩,
    ⟨93,118,0,[],.invoke 59 (.branch 60) 94⟩,
    ⟨94,118,95,[.discriminant 65 59],.switchInt 65 [(0, 95), (1, 96)] 41⟩,
    ⟨95,118,0,[.live 68,.other 68],.jump 59⟩,
    ⟨96,118,0,[.live 66,.other 66,.live 67,.use 67 66],.invoke 0 .residual 97⟩,
    ⟨97,118,0,[],.jump 91⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end stageWeights

namespace helper58
def blocks : HayateRustMir.Method :=
  ⟨true,0x1,
   [⟨0,21,21,[.live 0,.live 8,.live 9,.other 9,.other 8,.live 10,.live 11,.use 11 8,.live 12,.use 12 4,.other 10],.bool 10 1 2 none⟩,
    ⟨1,22,0,[],.jump 3⟩,
    ⟨2,22,3,[.live 13,.live 14,.use 14 8,.live 15,.other 15,.other 13],.bool 13 4 5 none⟩,
    ⟨3,22,0,[.live 16,.other 16,.result 0 1],.jump 6⟩,
    ⟨4,22,0,[],.jump 3⟩,
    ⟨5,22,0,[.live 17,.live 18,.other 18,.other 17,.live 19,.live 20,.use 20 8,.other 19,.live 21,.live 22,.live 23,.live 24,.other 24],.invoke 23 .other 8⟩,
    ⟨6,22,0,[],.drop 18⟩,
    ⟨8,22,0,[.other 22,.live 25,.live 26,.live 27,.live 28,.other 28],.invoke 27 .other 11⟩,
    ⟨11,22,12,[.other 26,.other 25,.other 21,.live 29,.live 30,.live 31,.use 31 17,.live 32,.use 32 19,.other 30,.live 33,.live 34,.use 34 21,.other 33,.other 29],.bool 29 12 13 none⟩,
    ⟨12,22,0,[.live 35,.other 35,.result 0 1],.jump 6⟩,
    ⟨13,22,0,[.live 36,.live 37,.other 37,.live 38,.live 39,.live 40,.live 71,.other 71,.live 72,.other 72,.use 40 72,.other 39,.other 38,.live 41,.live 42,.live 43,.live 44,.live 45,.other 45],.invoke 44 (.visit ⟨1,0,26⟩) 14⟩,
    ⟨14,22,0,[.live 46,.live 47,.use 47 8,.other 46,.live 48,.use 48 5,.other 43,.other 42,.other 41],.invoke 36 (.visit ⟨2,0,28⟩) 15⟩,
    ⟨15,22,0,[.live 49,.other 49,.live 50,.other 50,.live 51,.other 51,.live 52,.other 52,.live 53,.live 54,.live 55,.live 56,.live 57,.live 58,.other 58],.invoke 57 .other 16⟩,
    ⟨16,22,0,[.other 56,.other 55,.other 54,.other 53,.live 59,.live 60,.live 61,.live 62,.live 63,.use 63 5,.other 62,.other 61,.other 60,.other 59,.live 64,.live 65,.other 65,.other 64,.live 66,.live 67,.other 67,.live 68,.other 68,.live 69,.other 69,.live 70,.other 70,.other 66],.invoke 0 (.result ⟨3,0,32⟩) 17⟩,
    ⟨17,22,0,[],.drop 19⟩,
    ⟨18,22,0,[],.ret (some ⟨4,0,36⟩)⟩,
    ⟨19,23,0,[],.ret (some ⟨4,0,38⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper58

namespace helper59
def blocks : HayateRustMir.Method :=
  ⟨true,0x81,
   [⟨0,5,0,[.live 0,.live 7,.live 8,.other 8,.live 9,.other 9,.live 10,.other 10,.live 11,.other 11,.live 12,.other 12,.live 13,.other 13,.live 14,.use 14 6],.invoke 7 (.result ⟨1,0,0⟩) 2⟩,
    ⟨2,7,0,[.live 15,.other 15],.invoke 0 (.map 7) 3⟩,
    ⟨3,7,0,[],.ret (some ⟨2,0,6⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end helper59

namespace stackedIssue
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
end stackedIssue

namespace directBind
def blocks : HayateRustMir.Method :=
  ⟨true,0x78002e000b8000000000000000000001,
   [⟨0,119,0,[.live 0,.live 15,.live 16,.live 37,.live 50,.live 55,.live 91,.live 109,.live 117,.live 118,.live 119,.live 120,.live 121,.live 122,.live 123,.live 124,.live 125,.live 126,.live 127,.live 128,.live 129,.live 130,.live 131,.live 132,.live 133,.live 134,.other 119,.other 117,.other 118,.live 5,.live 6,.live 7,.other 7],.invoke 6 .other 2⟩,
    ⟨2,125,0,[.live 8,.live 9,.other 9],.invoke 8 .other 4⟩,
    ⟨4,125,5,[.other 5],.bool 5 5 6 none⟩,
    ⟨5,125,0,[.live 10,.live 11,.live 12,.other 12,.other 11],.invoke 10 .other 8⟩,
    ⟨6,125,0,[.live 13,.live 14,.other 14,.other 15,.other 16],.assertOk 10⟩,
    ⟨8,125,0,[.result 0 1],.ret (some ⟨4,0,16⟩)⟩,
    ⟨10,127,0,[.other 13,.live 17,.live 18,.other 18],.invoke 17 .other 12⟩,
    ⟨12,127,13,[.live 19,.other 19],.bool 19 13 14 none⟩,
    ⟨13,127,0,[.live 24,.live 25,.live 26,.other 26,.other 25],.invoke 24 .other 16⟩,
    ⟨14,127,15,[.live 20,.live 21,.use 21 17,.other 20],.bool 20 17 18 none⟩,
    ⟨16,127,0,[.result 0 1],.jump 19⟩,
    ⟨17,127,0,[],.jump 13⟩,
    ⟨18,127,0,[.live 22,.live 23,.use 23 17],.invoke 22 .other 21⟩,
    ⟨19,127,0,[],.ret (some ⟨4,0,38⟩)⟩,
    ⟨21,128,22,[],.bool 22 22 23 none⟩,
    ⟨22,128,0,[.live 27,.live 28,.live 29,.live 30,.live 31,.live 32,.other 32],.invoke 31 .other 25⟩,
    ⟨23,128,0,[],.jump 13⟩,
    ⟨25,128,0,[.live 33,.live 34,.live 35,.use 35 17],.invoke 34 .other 27⟩,
    ⟨27,128,0,[.other 33],.invoke 30 .other 29⟩,
    ⟨29,128,0,[.live 36,.other 36],.invoke 29 .other 31⟩,
    ⟨31,128,0,[],.invoke 28 (.branch 29) 33⟩,
    ⟨33,128,34,[.discriminant 37 28],.switchInt 37 [(0, 34), (1, 35)] 36⟩,
    ⟨34,128,35,[.live 40,.other 40,.use 27 40,.discriminant 120 28],.switchInt 120 [(1, 37)] 37⟩,
    ⟨35,128,0,[.live 38,.other 38,.live 39,.use 39 38],.invoke 0 .residual 39⟩,
    ⟨36,128,0,[],.abort⟩,
    ⟨37,128,0,[.live 41,.live 42,.live 43,.live 44,.live 45,.live 46,.live 47,.live 48,.live 49,.use 49 27],.invoke 48 .other 41⟩,
    ⟨39,128,40,[.discriminant 129 28],.switchInt 129 [(1, 42)] 42⟩,
    ⟨41,128,0,[],.invoke 47 (.map 48) 44⟩,
    ⟨42,128,0,[],.jump 45⟩,
    ⟨44,128,0,[],.invoke 46 (.branch 47) 46⟩,
    ⟨45,128,0,[],.jump 19⟩,
    ⟨46,128,47,[.other 117,.discriminant 50 46],.switchInt 50 [(0, 47), (1, 48)] 36⟩,
    ⟨47,128,0,[.live 53,.other 53,.use 45 53],.invoke 44 .other 50⟩,
    ⟨48,128,0,[.live 51,.other 51,.live 52,.use 52 51],.invoke 0 .residual 51⟩,
    ⟨50,128,0,[.live 54,.other 54],.invoke 43 .other 52⟩,
    ⟨51,128,0,[],.jump 53⟩,
    ⟨52,128,0,[],.invoke 42 (.branch 43) 54⟩,
    ⟨53,128,54,[.discriminant 128 46],.switchInt 128 [(1, 55)] 55⟩,
    ⟨54,128,55,[.discriminant 55 42],.switchInt 55 [(0, 56), (1, 57)] 36⟩,
    ⟨55,128,0,[.other 117],.jump 58⟩,
    ⟨56,128,57,[.live 58,.other 58,.use 41 58,.discriminant 121 42],.switchInt 121 [(1, 59)] 59⟩,
    ⟨57,128,0,[.live 56,.other 56,.live 57,.use 57 56],.invoke 0 .residual 61⟩,
    ⟨58,128,0,[],.jump 45⟩,
    ⟨59,128,60,[.discriminant 122 46],.switchInt 122 [(1, 62)] 62⟩,
    ⟨61,128,62,[.discriminant 127 42],.switchInt 127 [(1, 53)] 53⟩,
    ⟨62,128,63,[.other 117,.live 59,.live 60,.use 60 27,.other 59],.bool 59 63 64 none⟩,
    ⟨63,128,0,[],.jump 65⟩,
    ⟨64,128,0,[.live 61,.live 62,.live 63,.other 63],.invoke 62 .other 67⟩,
    ⟨65,128,0,[.live 83,.live 84,.live 85,.other 85,.other 84],.invoke 83 .other 69⟩,
    ⟨67,128,68,[.live 64,.use 64 27,.other 61],.bool 61 70 71 none⟩,
    ⟨69,128,0,[.result 0 1],.jump 58⟩,
    ⟨70,128,0,[],.jump 65⟩,
    ⟨71,128,0,[.live 65,.live 66,.live 67,.other 67],.invoke 66 .other 73⟩,
    ⟨73,128,74,[.live 68,.use 68 17,.other 65],.bool 65 74 75 none⟩,
    ⟨74,128,0,[.live 69,.live 70,.live 71,.other 71],.invoke 70 .other 77⟩,
    ⟨75,128,0,[],.jump 78⟩,
    ⟨77,128,78,[.other 69],.bool 69 79 80 none⟩,
    ⟨78,128,0,[.live 72,.live 73,.live 74,.other 74],.invoke 73 .other 82⟩,
    ⟨79,128,0,[],.jump 65⟩,
    ⟨80,128,0,[],.jump 78⟩,
    ⟨82,128,83,[.live 75,.use 75 41,.other 72],.bool 72 83 84 none⟩,
    ⟨83,128,0,[],.jump 65⟩,
    ⟨84,128,0,[.live 76,.live 77,.live 78,.live 79,.other 79],.invoke 78 .other 86⟩,
    ⟨86,128,0,[.other 77,.live 80,.live 81,.other 81,.live 82,.other 82,.other 80],.invoke 76 .other 88⟩,
    ⟨88,128,89,[],.bool 76 89 90 none⟩,
    ⟨89,128,0,[],.jump 65⟩,
    ⟨90,128,0,[.live 86,.live 87,.live 88,.live 89,.live 90,.other 90],.invoke 89 (.result ⟨1,0,180⟩) 92⟩,
    ⟨92,131,0,[],.invoke 88 (.map 89) 93⟩,
    ⟨93,131,0,[],.invoke 87 (.branch 88) 94⟩,
    ⟨94,131,131,[.discriminant 91 87],.switchInt 91 [(0, 95), (1, 96)] 36⟩,
    ⟨95,132,132,[.live 94,.other 94,.other 119,.use 86 94,.discriminant 123 87],.switchInt 123 [(0, 97)] 97⟩,
    ⟨96,133,0,[.live 92,.other 92,.live 93,.use 93 92],.invoke 0 .residual 99⟩,
    ⟨97,133,0,[.live 95,.live 96,.other 96,.live 97,.live 98,.live 99,.live 135,.other 135,.live 136,.other 136,.use 99 136,.other 98,.other 97,.live 100,.live 101,.live 102,.live 103,.use 103 2,.live 104,.live 105,.live 106,.live 107,.live 108,.other 108],.invoke 107 (.result ⟨2,0,194⟩) 101⟩,
    ⟨99,136,136,[.discriminant 126 87],.switchInt 126 [(0, 102)] 102⟩,
    ⟨101,137,0,[],.invoke 106 (.map 107) 104⟩,
    ⟨102,137,0,[],.jump 105⟩,
    ⟨104,137,0,[],.invoke 105 (.branch 106) 107⟩,
    ⟨105,137,0,[.other 119],.jump 58⟩,
    ⟨107,137,137,[.other 118,.discriminant 109 105],.switchInt 109 [(0, 108), (1, 109)] 36⟩,
    ⟨108,138,0,[.live 112,.other 112,.use 104 112,.live 113,.other 119,.use 113 86,.other 102,.other 101,.other 100],.invoke 95 (.visit ⟨3,0,216⟩) 111⟩,
    ⟨109,138,0,[.live 110,.other 110,.live 111,.use 111 110],.invoke 0 .residual 113⟩,
    ⟨111,138,0,[],.drop 115⟩,
    ⟨113,138,138,[.discriminant 125 105],.switchInt 125 [(1, 116)] 116⟩,
    ⟨115,139,139,[.discriminant 124 105],.switchInt 124 [(1, 117)] 117⟩,
    ⟨116,140,0,[.other 118],.drop 105⟩,
    ⟨117,140,0,[.other 118,.live 114,.live 115,.use 115 27,.live 116,.use 116 17,.other 114,.result 0 0,.other 119],.ret (some ⟨4,0,234⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end directBind

namespace tupleDraw
def blocks : HayateRustMir.Method :=
  ⟨false,0x1,
   [⟨0,20,0,[.live 0,.live 4,.live 5,.other 5,.live 6,.live 7,.live 8,.live 37,.other 37,.live 38,.other 38,.use 8 38,.other 7,.other 6],.invoke 4 (.visit ⟨1,0,0⟩) 2⟩,
    ⟨2,21,0,[.live 9,.live 10,.use 10 2,.live 11,.use 11 4],.invoke 9 .other 4⟩,
    ⟨4,21,0,[.live 12,.live 13,.other 13,.live 14,.live 15,.live 16,.live 17,.other 17,.other 16],.invoke 15 .other 6⟩,
    ⟨6,21,0,[.other 14],.invoke 12 .other 9⟩,
    ⟨9,21,0,[.live 18,.live 19,.other 19,.live 20,.live 21,.live 22,.live 39,.other 39,.live 40,.other 40,.use 22 40,.other 21,.other 20],.invoke 18 (.visit ⟨2,0,18⟩) 11⟩,
    ⟨11,21,0,[],.jump 13⟩,
    ⟨13,21,0,[.live 23,.live 24,.live 25,.live 26,.live 27,.other 27,.other 26],.invoke 25 .other 14⟩,
    ⟨14,21,0,[.other 24,.live 28,.use 28 18],.invoke 23 .other 15⟩,
    ⟨15,21,16,[],.bool 23 16 17 none⟩,
    ⟨16,21,0,[.live 29,.live 30,.other 30,.live 31,.live 32,.live 33,.live 41,.other 41,.live 42,.other 42,.use 33 42,.other 32,.other 31],.invoke 29 (.visit ⟨3,0,32⟩) 18⟩,
    ⟨17,21,0,[.live 34,.use 34 9,.live 35,.use 35 12,.live 36,.use 36 18,.other 0],.ret (some ⟨4,0,34⟩)⟩,
    ⟨18,22,0,[.use 18 29],.jump 13⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end tupleDraw

namespace productCubics
def blocks : HayateRustMir.Method :=
  ⟨true,0x1,
   [⟨0,21,0,[.live 0,.live 14,.live 15,.live 5,.live 6,.use 6 2],.invoke 5 .other 2⟩,
    ⟨2,21,0,[.live 7,.other 7],.jump 3⟩,
    ⟨3,21,0,[.live 8,.live 9,.use 9 7,.live 10,.live 11,.other 11],.invoke 10 .other 5⟩,
    ⟨5,21,6,[.other 8],.bool 8 8 9 none⟩,
    ⟨8,21,0,[.live 12,.live 13,.use 13 7,.other 14,.other 15],.assertOk 10⟩,
    ⟨9,21,0,[.live 46,.live 47,.use 47 5,.live 48,.use 48 4,.other 46,.result 0 0],.ret (some ⟨3,0,18⟩)⟩,
    ⟨10,23,0,[.other 12,.live 16,.live 17,.live 18,.live 19,.other 19],.invoke 18 .other 11⟩,
    ⟨11,23,0,[.other 17,.live 20,.other 20],.invoke 16 .other 12⟩,
    ⟨12,23,13,[],.bool 16 13 14 none⟩,
    ⟨13,23,0,[.live 21,.other 21,.result 0 1],.drop 15⟩,
    ⟨14,23,0,[.live 22,.live 23,.other 23,.live 24,.live 25,.live 26,.live 49,.other 49,.live 50,.other 50,.use 26 50,.other 25,.other 24,.live 27,.live 28,.live 29,.live 30,.live 31,.use 31 2,.other 30,.live 32,.live 33,.use 33 7,.other 32,.live 34,.use 34 12,.other 29,.other 28,.other 27],.invoke 22 (.visit ⟨1,0,28⟩) 16⟩,
    ⟨15,23,0,[],.ret (some ⟨3,0,30⟩)⟩,
    ⟨16,24,0,[.live 35,.live 36,.other 36,.live 37,.live 38,.live 39,.live 51,.other 51,.live 52,.other 52,.use 39 52,.other 38,.other 37],.invoke 35 (.visit ⟨2,0,32⟩) 17⟩,
    ⟨17,24,0,[.live 40,.live 41,.other 41,.live 42,.use 42 35],.invoke 40 .other 18⟩,
    ⟨18,24,0,[.use 4 40,.live 43,.live 44,.other 44,.live 45,.use 45 35],.invoke 43 .other 19⟩,
    ⟨19,24,0,[.other 7],.jump 3⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end productCubics


end FormalProof4FHE.HasteBoots.HayateRustSource
