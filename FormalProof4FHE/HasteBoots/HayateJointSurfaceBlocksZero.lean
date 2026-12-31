module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceZero
public import FormalProof4FHE.HasteBoots.HayateRustMir

@[expose] public section
-- Generated from the normal ULLBC blocks by scripts/check-hayate-joint-surface.py.
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

set_option maxRecDepth 52000
set_option maxHeartbeats 18000000

namespace zero
def blocks : HayateRustMir.Method :=
  ⟨true,0x1,
   [⟨0,4,0,[.live 0,.live 4,.other 4,.live 5,.other 5,.live 6,.other 6,.live 7,.other 7],.invoke 0 (.result ⟨1,0,0⟩) 2⟩,
    ⟨2,5,0,[],.ret none⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end zero

namespace packedRounds
def blocks : HayateRustMir.Method :=
  ⟨true,0xf00023004581,
   [⟨0,36,0,[.live 0,.live 10,.live 29,.live 42,.live 43,.live 44,.live 45,.live 46,.live 47,.live 48,.live 49,.other 43,.other 42,.other 43,.live 6,.live 7,.live 8,.live 9,.other 9],.invoke 8 (.result ⟨1,0,0⟩) 2⟩,
    ⟨2,45,0,[],.invoke 7 (.branch 8) 5⟩,
    ⟨5,45,45,[.discriminant 10 7],.switchInt 10 [(0, 7), (1, 8)] 9⟩,
    ⟨7,46,46,[.live 13,.other 13,.use 6 13,.discriminant 44 7],.switchInt 44 [(1, 10)] 10⟩,
    ⟨8,47,0,[.live 11,.other 11,.live 12,.use 12 11],.invoke 0 .residual 12⟩,
    ⟨9,47,0,[],.abort⟩,
    ⟨10,47,0,[.live 14,.live 15,.other 15,.live 16,.use 16 6,.live 17,.live 18,.live 19,.live 20,.other 20,.other 19],.invoke 18 .other 13⟩,
    ⟨12,47,47,[.discriminant 47 7],.switchInt 47 [(1, 14)] 14⟩,
    ⟨13,48,0,[.other 17],.invoke 14 (.expectTrue ⟨2,0,26⟩) 15⟩,
    ⟨14,48,0,[],.jump 16⟩,
    ⟨15,48,16,[],.bool 14 17 18 none⟩,
    ⟨16,48,0,[],.drop 34⟩,
    ⟨17,48,0,[.live 24,.live 25,.live 26,.other 26,.live 27,.other 27,.live 28,.other 28],.invoke 25 (.result ⟨3,0,34⟩) 19⟩,
    ⟨18,50,0,[.live 21,.live 22,.live 23,.other 23,.other 22],.invoke 21 .other 20⟩,
    ⟨19,50,0,[],.invoke 24 (.branch 25) 21⟩,
    ⟨20,50,0,[.result 0 1],.jump 16⟩,
    ⟨21,50,50,[.discriminant 29 24],.switchInt 29 [(0, 22), (1, 23)] 9⟩,
    ⟨22,51,51,[.live 32,.other 32,.discriminant 45 24],.switchInt 45 [(1, 24)] 24⟩,
    ⟨23,52,0,[.live 30,.other 30,.live 31,.use 31 30],.invoke 0 .residual 26⟩,
    ⟨24,52,0,[.live 33,.other 33,.live 34,.other 34,.live 35,.live 36,.other 36],.invoke 35 .other 27⟩,
    ⟨26,52,52,[.discriminant 46 24],.switchInt 46 [(1, 28)] 28⟩,
    ⟨27,53,0,[.other 42,.live 37,.live 38,.live 39,.live 40,.other 40,.other 39],.invoke 38 .other 30⟩,
    ⟨28,53,0,[],.jump 16⟩,
    ⟨30,53,0,[.other 37,.live 41,.other 43,.use 41 5,.other 42],.invoke 0 (.result ⟨4,0,60⟩) 32⟩,
    ⟨32,53,0,[.other 42],.ret none⟩,
    ⟨34,53,0,[],.ret none⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end packedRounds

namespace packedVisits
def blocks : HayateRustMir.Method :=
  ⟨true,0x330000010e00000100c0001,
   [⟨0,67,0,[.live 0,.live 16,.live 17,.live 28,.live 60,.live 72,.live 82,.live 83,.live 84,.live 85,.live 86,.live 87,.live 88,.live 89,.live 90,.live 91,.live 92,.other 83,.other 82,.other 83,.live 6,.live 7,.live 8,.other 8],.invoke 7 .other 2⟩,
    ⟨2,73,0,[],.invoke 6 .other 5⟩,
    ⟨5,73,0,[.live 9,.other 9],.jump 8⟩,
    ⟨8,73,0,[.live 10,.live 11,.use 11 9,.live 12,.live 13,.other 13],.invoke 12 .other 11⟩,
    ⟨11,73,12,[.other 10],.bool 10 13 14 none⟩,
    ⟨13,73,0,[.live 14,.live 15,.use 15 9,.other 16,.other 17],.assertOk 15⟩,
    ⟨14,73,0,[.live 79,.live 80,.use 80 6,.live 81,.other 83,.use 81 3,.other 79,.result 0 0],.drop 64⟩,
    ⟨15,73,0,[.other 14,.live 18,.live 19,.live 20,.use 20 2,.live 21,.live 22,.live 23,.other 23],.invoke 22 .other 16⟩,
    ⟨16,74,0,[.other 21,.live 24,.live 25,.live 26,.live 27,.other 27,.other 26],.invoke 25 .other 17⟩,
    ⟨17,74,0,[.other 24],.invoke 19 (.result ⟨1,0,34⟩) 18⟩,
    ⟨18,74,0,[],.invoke 18 (.branch 19) 19⟩,
    ⟨19,74,74,[.discriminant 28 18],.switchInt 28 [(0, 20), (1, 21)] 22⟩,
    ⟨20,75,75,[.live 31,.other 31,.discriminant 84 18],.switchInt 84 [(1, 23)] 23⟩,
    ⟨21,76,0,[.live 29,.other 29,.live 30,.use 30 29],.invoke 0 .residual 25⟩,
    ⟨22,76,0,[],.abort⟩,
    ⟨23,76,0,[.live 32,.live 33,.other 33,.live 34,.live 35,.live 36,.live 93,.other 93,.live 94,.other 94,.use 36 94,.other 35,.other 34,.live 37,.other 37],.invoke 32 (.visit ⟨2,0,46⟩) 26⟩,
    ⟨25,76,76,[.discriminant 89 18],.switchInt 89 [(1, 27)] 27⟩,
    ⟨26,77,0,[.live 38,.live 39,.other 39,.live 40,.live 41,.live 42,.live 95,.other 95,.live 96,.other 96,.use 42 96,.other 41,.other 40,.live 43,.use 43 2],.invoke 38 (.visit ⟨3,0,52⟩) 28⟩,
    ⟨27,77,0,[],.jump 29⟩,
    ⟨28,77,0,[.live 44,.live 45,.live 46,.live 47,.other 47],.invoke 46 .other 31⟩,
    ⟨29,77,0,[],.drop 32⟩,
    ⟨31,77,0,[.other 45,.live 48,.live 49,.live 50,.live 51,.other 51,.other 50],.invoke 49 .other 34⟩,
    ⟨32,77,0,[],.drop 35⟩,
    ⟨34,77,0,[.other 48],.invoke 44 (.visit ⟨4,0,68⟩) 36⟩,
    ⟨35,77,0,[],.drop 65⟩,
    ⟨36,77,0,[],.drop 37⟩,
    ⟨37,77,0,[.other 83,.use 3 44,.live 52,.live 53,.live 54,.live 55,.live 56,.live 57,.live 58,.live 59,.other 59,.other 58],.invoke 57 .other 39⟩,
    ⟨39,79,0,[.other 56],.invoke 55 (.result ⟨5,0,78⟩) 40⟩,
    ⟨40,79,0,[],.invoke 54 (.map 55) 41⟩,
    ⟨41,79,0,[],.invoke 53 (.branch 54) 42⟩,
    ⟨42,79,79,[.discriminant 60 53],.switchInt 60 [(0, 43), (1, 44)] 22⟩,
    ⟨43,80,80,[.live 63,.other 63,.other 82,.use 52 63,.discriminant 85 53],.switchInt 85 [(0, 45)] 45⟩,
    ⟨44,81,0,[.live 61,.other 61,.live 62,.use 62 61],.invoke 0 .residual 47⟩,
    ⟨45,81,0,[.live 64,.live 65,.live 66,.other 66,.live 67,.live 68,.other 68,.live 69,.use 69 9,.live 70,.live 71,.other 71,.other 70,.other 67],.invoke 65 .other 49⟩,
    ⟨47,81,81,[.discriminant 88 53],.switchInt 88 [(0, 50)] 50⟩,
    ⟨49,82,0,[],.invoke 64 (.branch 65) 52⟩,
    ⟨50,82,0,[],.jump 53⟩,
    ⟨52,82,53,[.discriminant 72 64],.switchInt 72 [(0, 55), (1, 56)] 22⟩,
    ⟨53,82,0,[.other 82],.drop 57⟩,
    ⟨55,82,56,[.live 75,.other 75,.discriminant 86 64],.switchInt 86 [(1, 58)] 58⟩,
    ⟨56,82,0,[.live 73,.other 73,.live 74,.use 74 73],.invoke 0 .residual 60⟩,
    ⟨57,82,0,[],.jump 29⟩,
    ⟨58,82,0,[.live 76,.live 77,.other 77,.live 78,.other 82,.use 78 52],.invoke 76 .other 61⟩,
    ⟨60,82,61,[.discriminant 87 64],.switchInt 87 [(1, 62)] 62⟩,
    ⟨61,82,0,[.other 9,.other 82],.drop 63⟩,
    ⟨62,82,0,[],.drop 53⟩,
    ⟨63,82,0,[],.jump 8⟩,
    ⟨64,82,0,[],.ret (some ⟨6,0,128⟩)⟩,
    ⟨65,83,0,[],.ret (some ⟨6,0,130⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end packedVisits

namespace round
def blocks : HayateRustMir.Method :=
  ⟨true,0x101,
   [⟨0,19,0,[.live 0,.live 14,.live 15,.live 20,.live 21,.live 24,.live 25,.live 4,.other 4],.jump 1⟩,
    ⟨1,19,2,[.live 5,.live 6,.use 6 4,.live 7,.use 7 1,.other 5],.bool 5 2 3 none⟩,
    ⟨2,19,0,[.live 8,.live 9,.live 10,.live 11,.live 12,.live 13,.use 13 4,.other 12,.other 14,.other 15],.assertOk 5⟩,
    ⟨3,19,0,[.live 29,.other 29,.result 0 0],.ret (some ⟨2,0,6⟩)⟩,
    ⟨5,21,0,[.other 11,.live 16,.live 17,.live 18,.live 19,.use 19 4,.other 18,.other 17,.other 20,.other 21],.assertOk 7⟩,
    ⟨7,21,0,[.other 16],.invoke 10 .other 9⟩,
    ⟨9,21,0,[.other 9,.live 22,.live 23,.use 23 4,.other 24,.other 25],.assertOk 11⟩,
    ⟨11,21,0,[.other 22],.invoke 8 (.expectTrue ⟨1,0,22⟩) 13⟩,
    ⟨13,21,14,[],.bool 8 14 15 none⟩,
    ⟨14,21,0,[.other 4],.jump 1⟩,
    ⟨15,21,0,[.live 26,.live 27,.live 28,.other 28,.other 27],.invoke 26 .other 17⟩,
    ⟨17,21,0,[.result 0 1],.ret (some ⟨2,0,34⟩)⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end round

namespace zeroRounds
def blocks : HayateRustMir.Method :=
  ⟨true,0x1db8000000100060002060040c4c1,
   [⟨0,92,0,[.live 0,.live 10,.live 22,.live 41,.live 52,.live 72,.live 101,.live 102,.live 103,.live 104,.live 105,.live 106,.live 107,.live 108,.live 109,.live 110,.live 111,.live 112,.live 113,.live 114,.live 115,.live 116,.live 117,.live 118,.other 102,.other 101,.live 5,.live 6,.live 7,.live 8,.other 8,.live 9,.other 9],.invoke 7 (.result ⟨1,0,0⟩) 2⟩,
    ⟨2,107,0,[],.invoke 6 (.branch 7) 5⟩,
    ⟨5,107,107,[.discriminant 10 6],.switchInt 10 [(0, 6), (1, 7)] 8⟩,
    ⟨6,108,108,[.live 13,.other 13,.use 5 13,.discriminant 103 6],.switchInt 103 [(1, 9)] 9⟩,
    ⟨7,109,0,[.live 11,.other 11,.live 12,.use 12 11],.invoke 0 .residual 11⟩,
    ⟨8,109,0,[],.abort⟩,
    ⟨9,109,0,[.live 14,.live 15,.live 16,.other 16,.live 17,.use 17 5,.live 18,.live 19,.live 20,.live 21,.other 21,.other 20],.invoke 19 .other 12⟩,
    ⟨11,110,110,[.discriminant 112 6],.switchInt 112 [(1, 13)] 13⟩,
    ⟨12,111,0,[.other 18],.invoke 15 (.result ⟨2,0,24⟩) 14⟩,
    ⟨13,111,0,[],.jump 15⟩,
    ⟨14,111,0,[],.invoke 14 (.branch 15) 16⟩,
    ⟨15,111,0,[],.drop 89⟩,
    ⟨16,111,111,[.discriminant 22 14],.switchInt 22 [(0, 17), (1, 18)] 8⟩,
    ⟨17,112,112,[.live 25,.other 25,.discriminant 104 14],.switchInt 104 [(1, 19)] 19⟩,
    ⟨18,113,0,[.live 23,.other 23,.live 24,.use 24 23],.invoke 0 .residual 21⟩,
    ⟨19,113,0,[.live 26,.live 27,.other 27,.live 28,.other 28],.invoke 26 (.visit ⟨3,0,38⟩) 22⟩,
    ⟨21,113,113,[.discriminant 111 14],.switchInt 111 [(1, 23)] 23⟩,
    ⟨22,114,0,[.live 32,.live 33,.live 34,.live 35,.other 35,.live 36,.other 36,.live 37,.live 38,.live 39,.live 40,.other 40,.other 39],.invoke 38 .other 25⟩,
    ⟨23,115,0,[],.jump 15⟩,
    ⟨25,115,0,[.other 37],.invoke 34 (.result ⟨4,0,50⟩) 27⟩,
    ⟨27,115,0,[],.invoke 33 (.branch 34) 28⟩,
    ⟨28,115,115,[.discriminant 41 33],.switchInt 41 [(0, 29), (1, 30)] 8⟩,
    ⟨29,116,116,[.live 44,.other 44,.use 32 44,.live 29,.other 102,.other 29,.live 30,.other 30,.live 31,.other 31,.discriminant 105 33],.switchInt 105 [(0, 31)] 31⟩,
    ⟨30,117,0,[.live 42,.other 42,.live 43,.use 43 42],.invoke 0 .residual 33⟩,
    ⟨31,117,0,[.live 45,.live 46,.live 47,.other 47,.live 48,.live 49,.other 49,.live 50,.live 51,.other 51,.other 50,.other 48],.invoke 46 .other 35⟩,
    ⟨33,117,117,[.discriminant 110 33],.switchInt 110 [(0, 36)] 36⟩,
    ⟨35,118,0,[],.invoke 45 (.branch 46) 39⟩,
    ⟨36,118,0,[],.jump 40⟩,
    ⟨39,118,40,[.discriminant 52 45],.switchInt 52 [(0, 43), (1, 44)] 8⟩,
    ⟨40,118,0,[],.drop 45⟩,
    ⟨43,118,44,[.live 55,.other 55,.discriminant 106 45],.switchInt 106 [(1, 47)] 47⟩,
    ⟨44,118,0,[.live 53,.other 53,.live 54,.use 54 53],.invoke 0 .residual 49⟩,
    ⟨45,118,0,[],.jump 15⟩,
    ⟨47,118,0,[.live 56,.live 57,.live 58,.live 59,.other 59,.live 60,.live 61,.live 62,.live 63,.other 63],.invoke 62 .other 51⟩,
    ⟨49,119,50,[.discriminant 109 45],.switchInt 109 [(1, 52)] 52⟩,
    ⟨51,119,0,[.other 61,.other 60,.live 64,.live 65,.live 66,.live 67,.other 67,.other 66],.invoke 65 .other 54⟩,
    ⟨52,119,0,[],.jump 55⟩,
    ⟨54,119,0,[.other 64,.live 68,.live 69,.other 69,.other 68,.live 70,.live 71,.other 71,.other 70],.invoke 58 (.result ⟨5,0,108⟩) 57⟩,
    ⟨55,119,0,[],.drop 58⟩,
    ⟨57,119,0,[],.invoke 57 (.branch 58) 59⟩,
    ⟨58,119,0,[],.drop 60⟩,
    ⟨59,119,119,[.discriminant 72 57],.switchInt 72 [(0, 61), (1, 62)] 8⟩,
    ⟨60,120,0,[],.drop 63⟩,
    ⟨61,120,120,[.live 75,.other 75,.other 101,.use 56 75,.discriminant 107 57],.switchInt 107 [(0, 64)] 64⟩,
    ⟨62,121,0,[.live 73,.other 73,.live 74,.use 74 73],.invoke 0 .residual 66⟩,
    ⟨63,121,0,[.other 102],.jump 40⟩,
    ⟨64,121,0,[],.drop 67⟩,
    ⟨66,121,121,[.discriminant 108 57],.switchInt 108 [(0, 69)] 69⟩,
    ⟨67,122,0,[.live 76,.live 77,.other 77,.live 78,.live 79,.live 80,.live 81,.other 81,.other 80],.invoke 79 .other 70⟩,
    ⟨69,122,0,[],.drop 73⟩,
    ⟨70,122,0,[.other 78,.live 82,.live 83,.live 84,.live 85,.other 85,.other 84],.invoke 83 .other 74⟩,
    ⟨73,122,0,[.other 101],.jump 55⟩,
    ⟨74,122,0,[.other 82,.live 86,.live 87,.live 88,.live 89,.other 89,.other 88],.invoke 87 .other 77⟩,
    ⟨77,122,0,[.other 86],.invoke 76 (.visit ⟨6,0,154⟩) 78⟩,
    ⟨78,122,0,[.live 90,.live 91,.live 92],.invoke 92 .other 80⟩,
    ⟨80,122,0,[.live 93,.other 102,.use 93 29,.other 118,.other 118,.use 91 92],.invoke 90 .other 82⟩,
    ⟨82,122,0,[.live 94,.live 95,.other 95,.live 96,.other 101,.other 96],.invoke 94 .other 84⟩,
    ⟨84,122,0,[.live 97,.live 98,.use 98 90,.live 99,.other 99,.live 100,.use 100 76,.other 97,.result 0 0,.other 101],.drop 86⟩,
    ⟨86,122,0,[],.drop 87⟩,
    ⟨87,122,0,[.other 102],.drop 88⟩,
    ⟨88,122,0,[],.drop 90⟩,
    ⟨89,122,0,[],.ret none⟩,
    ⟨90,122,0,[],.ret none⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end zeroRounds

namespace checks
def blocks : HayateRustMir.Method :=
  ⟨true,0x78040c0002030001,
   [⟨0,53,0,[.live 0,.live 25,.live 38,.live 39,.live 50,.live 58,.live 59,.live 60,.live 61,.live 62,.live 63,.live 64,.other 58,.live 7,.live 8,.live 9,.other 9],.invoke 8 .other 2⟩,
    ⟨2,59,0,[],.invoke 7 .other 4⟩,
    ⟨4,59,0,[.live 10,.other 10],.jump 5⟩,
    ⟨5,59,0,[.live 11,.live 12,.use 12 10,.live 13,.live 14,.other 14],.invoke 13 .other 7⟩,
    ⟨7,59,8,[.other 11],.bool 11 10 11 none⟩,
    ⟨10,59,0,[.live 15,.live 16,.live 17,.live 18,.other 18,.live 19,.other 19,.live 20,.live 21,.live 22,.live 23,.other 23,.live 24,.use 24 10],.invoke 22 .other 12⟩,
    ⟨11,60,0,[.live 57,.use 57 7,.result 0 0],.ret (some ⟨3,0,22⟩)⟩,
    ⟨12,62,0,[.other 21,.other 20],.invoke 17 (.result ⟨1,0,24⟩) 13⟩,
    ⟨13,62,0,[],.invoke 16 (.branch 17) 14⟩,
    ⟨14,62,62,[.discriminant 25 16],.switchInt 25 [(0, 15), (1, 16)] 17⟩,
    ⟨15,63,63,[.live 28,.other 28,.other 58,.use 15 28,.discriminant 59 16],.switchInt 59 [(0, 18)] 18⟩,
    ⟨16,64,0,[.live 26,.other 26,.live 27,.use 27 26],.invoke 0 .residual 20⟩,
    ⟨17,64,0,[],.abort⟩,
    ⟨18,64,0,[.live 29,.live 30,.other 30,.live 31,.other 31,.live 32,.other 32,.live 33,.live 34,.live 35,.live 36,.live 37,.use 37 10,.other 38,.other 39],.assertOk 22⟩,
    ⟨20,64,64,[.discriminant 62 16],.switchInt 62 [(0, 23)] 23⟩,
    ⟨22,65,0,[.other 36,.other 35],.invoke 34 .other 26⟩,
    ⟨23,65,0,[],.jump 27⟩,
    ⟨26,65,0,[.other 33,.live 40,.use 40 6,.live 41,.use 41 10],.invoke 29 .other 31⟩,
    ⟨27,65,0,[.other 58],.drop 32⟩,
    ⟨31,65,0,[.live 42,.live 43,.live 44,.other 44,.live 45,.other 45,.live 46,.live 47,.live 48,.live 49,.other 49,.other 48],.invoke 47 .other 35⟩,
    ⟨32,66,0,[],.ret (some ⟨3,0,64⟩)⟩,
    ⟨35,67,0,[.other 46],.invoke 43 (.result ⟨2,0,70⟩) 37⟩,
    ⟨37,67,0,[],.invoke 42 (.branch 43) 38⟩,
    ⟨38,67,67,[.discriminant 50 42],.switchInt 50 [(0, 39), (1, 40)] 17⟩,
    ⟨39,68,68,[.live 53,.other 53,.discriminant 60 42],.switchInt 60 [(1, 41)] 41⟩,
    ⟨40,69,0,[.live 51,.other 51,.live 52,.use 52 51],.invoke 0 .residual 43⟩,
    ⟨41,69,0,[.live 54,.live 55,.other 55,.live 56,.other 58,.other 56],.invoke 54 .other 44⟩,
    ⟨43,69,69,[.discriminant 61 42],.switchInt 61 [(1, 45)] 45⟩,
    ⟨44,70,0,[.other 10],.drop 46⟩,
    ⟨45,70,0,[],.drop 47⟩,
    ⟨46,70,0,[],.drop 48⟩,
    ⟨47,70,0,[],.drop 27⟩,
    ⟨48,70,0,[],.drop 50⟩,
    ⟨50,70,0,[.other 58],.jump 5⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end checks


end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
