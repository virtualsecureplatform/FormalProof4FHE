module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceHelpers3
public import FormalProof4FHE.HasteBoots.HayateRustMir

@[expose] public section
-- Generated from the normal ULLBC blocks by scripts/check-hayate-joint-surface.py.
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

set_option maxRecDepth 52000
set_option maxHeartbeats 18000000

namespace helper48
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
end helper48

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

namespace stackedBind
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
end stackedBind

namespace helper54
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
end helper54


end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
