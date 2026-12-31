module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceUllbcLayout
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBlocksHelpers3

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-joint-surface.py.
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

namespace helper48
def ullbc : Body :=
  ⟨2059,3,[20361,6378,19370,18435,1848,533,18436,533,11264,4670,4875,603,19379,17040,67463,67464,48793,603,21490,16680,67465,67466,67468,67469,603,26252,98597,26252,98598],
  [⟨0,[.live 0,.live 4,.live 5,.live 6,.assign (.slot 6 18436) (.ref .shared (.deref (.slot 3 18435) 1371) (.copy (.metadata (.slot 3 18435) 533)))],.call ⟨(.slot 5 533),(.direct 236 "core::slice::impl::len"),[(.move (.slot 6 18436))]⟩ 2 1⟩,
   ⟨2,[.dead 6,.live 7,.assign (.slot 7 533) (.use (.copy (.field (.deref (.slot 2 19370) 7558) (.adt 153 none) 1 533)) true),.assign (.slot 4 1848) (.binary .ne (.move (.slot 5 533)) (.move (.slot 7 533)))],.bool (.move (.slot 4 1848)) 3 4⟩,
   ⟨3,[.dead 7,.dead 5,.live 8,.live 9,.live 10,.assign (.slot 10 4875) (.use (.lit (.text "incorrect packed claim width") 1865) true),.assign (.slot 9 4670) (.ref .shared (.deref (.slot 10 4875) 1340) (.copy (.metadata (.slot 10 4875) 533)))],.call ⟨(.slot 8 11264),(.direct 858 "sumcheck::packed::reject"),[(.move (.slot 9 4670))]⟩ 6 5⟩,
   ⟨4,[.dead 7,.dead 5,.dead 4,.live 11,.live 12,.assign (.slot 12 19379) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 13,.live 14,.live 15,.live 25,.assign (.slot 25 26252) (.aggregate (.array 1335 18) [(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 109) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 49) 1335)]),.live 26,.assign (.slot 26 98597) (.ref .shared (.slot 25 26252) (.lit (.unit) 603)),.assign (.slot 15 67464) (.use (.move (.slot 26 98597)) true),.assign (.slot 14 67463) (.ref .shared (.deref (.slot 15 67464) 26252) (.lit (.unit) 603)),.assign (.slot 13 17040) (.cast (.unsize 67463 18713 18) (.move (.slot 14 67463))),.dead 14,.live 16,.assign (.slot 16 48793) (.ref .shared (.deref (.slot 2 19370) 7558) (.lit (.unit) 603))],.call ⟨(.slot 11 603),(.direct 2042 "helper::transcript::impl::append_message"),[(.move (.slot 12 19379)),(.move (.slot 13 17040)),(.move (.slot 16 48793))]⟩ 8 7⟩,
   ⟨6,[.dead 9,.assign (.slot 0 20361) (.aggregate (.data 339 (some 1)) [(.move (.slot 8 11264))]),.dead 8,.dead 10,.dead 4,.dead 3,.dead 2,.dead 1,.dead 28,.dead 27,.dead 26,.dead 25],.ret⟩,
   ⟨8,[.dead 16,.dead 13,.dead 12,.dead 15,.dead 11,.live 17,.live 18,.assign (.slot 18 21490) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 19,.live 20,.live 21,.live 27,.assign (.slot 27 26252) (.aggregate (.array 1335 18) [(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 109) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 109) 1335)]),.live 28,.assign (.slot 28 98598) (.ref .shared (.slot 27 26252) (.lit (.unit) 603)),.assign (.slot 21 67466) (.use (.move (.slot 28 98598)) true),.assign (.slot 20 67465) (.ref .shared (.deref (.slot 21 67466) 26252) (.lit (.unit) 603)),.assign (.slot 19 16680) (.cast (.unsize 67465 16952 18) (.move (.slot 20 67465))),.dead 20,.live 22,.live 23,.assign (.slot 23 67469) (.ref .shared (.slot 3 18435) (.lit (.unit) 603)),.assign (.slot 22 67468) (.ref .shared (.deref (.slot 23 67469) 18490) (.lit (.unit) 603))],.call ⟨(.slot 17 603),(.direct 2538 "helper::transcript::impl::append_message"),[(.move (.slot 18 21490)),(.move (.slot 19 16680)),(.move (.slot 22 67468))]⟩ 10 9⟩,
   ⟨10,[.dead 22,.dead 19,.dead 18,.dead 23,.dead 21,.dead 17,.live 24,.assign (.slot 24 603) (.aggregate (.tuple) []),.assign (.slot 0 20361) (.aggregate (.data 339 (some 0)) [(.move (.slot 24 603))]),.dead 24,.dead 3,.dead 2,.dead 1,.dead 28,.dead 27,.dead 26,.dead 25],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 4 => .visit ⟨1,0,8⟩
  | 6 => .result ⟨3,0,12⟩
  | 8 => .visit ⟨2,0,16⟩
  | 10 => .result ⟨3,0,20⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end helper48

namespace stackedIssue
def ullbc : Body :=
  ⟨2372,4,[46805,6378,54340,54342,29056,66668,533,533,1848,533,533,66669,57039,533,533,1848,40762,72085,53099,53100,53101,53102,533,533,44408,66674,66678,32127,57624,57625,72086,72087,64577,72089,72090,1295,29092,29092,44408,1295,533,533,1848,533,533,1848,533,533,19631,1865,16220,66668,44408,533,533,533,66683,1848,533,533,533,19631,6416,6889,533,533,533,44408,66668,46791,533,533,533,1295,1295,1295],
  [⟨0,[.live 0,.live 14,.live 15,.live 35,.live 39,.live 73,.live 74,.live 75,.live 5,.assign (.slot 5 66668) (.aggregate (.data 1115 (some 0)) []),.live 6,.assign (.slot 6 533) (.use (.lit (.uint .usize 0) 533) true),.live 7,.assign (.slot 7 533) (.use (.lit (.uint .usize 0) 533) true)],.jump 1⟩,
   ⟨1,[.live 8,.live 9,.assign (.slot 9 533) (.use (.copy (.slot 7 533)) true),.live 10,.live 11,.assign (.slot 11 66669) (.ref .shared (.deref (.slot 4 29056) 19642) (.copy (.metadata (.slot 4 29056) 533)))],.call ⟨(.slot 10 533),(.direct 1335 "core::slice::impl::len"),[(.move (.slot 11 66669))]⟩ 3 2⟩,
   ⟨3,[.dead 11,.assign (.slot 8 1848) (.binary .lt (.move (.slot 9 533)) (.move (.slot 10 533)))],.bool (.move (.slot 8 1848)) 4 5⟩,
   ⟨4,[.dead 10,.dead 9,.live 12,.live 13,.assign (.slot 13 533) (.use (.copy (.slot 7 533)) true),.assign (.slot 14 533) (.use (.copy (.metadata (.slot 4 29056) 533)) false),.assign (.slot 15 1848) (.binary .lt (.copy (.slot 13 533)) (.copy (.slot 14 533)))],.check (.move (.slot 15 1848)) true (.bounds (.move (.slot 16 533)) (.copy (.slot 15 533))) 7 6⟩,
   ⟨5,[.dead 10,.dead 9,.dead 8,.live 67,.live 68,.assign (.slot 68 66668) (.use (.copy (.slot 5 66668)) true)],.call ⟨(.slot 67 44408),(.direct 2524 "core::option::impl::unwrap"),[(.move (.slot 68 66668))]⟩ 9 8⟩,
   ⟨7,[.assign (.slot 12 57039) (.ref .shared (.index (.deref (.slot 4 29056) 19642) (.copy 13 533) 19499) (.lit (.unit) 603)),.dead 13,.live 16,.live 17,.assign (.slot 17 72085) (.ref .shared (.deref (.slot 3 54342) 40771) (.copy (.metadata (.slot 3 54342) 533))),.live 18,.live 19,.live 20,.live 21,.assign (.slot 21 53102) (.ref .shared (.field (.deref (.slot 12 57039) 19499) (.adt 310 none) 1 2827) (.lit (.unit) 603)),.assign (.slot 20 53101) (.ref .shared (.deref (.slot 21 53102) 2827) (.lit (.unit) 603))],.call ⟨(.slot 19 53100),(.direct 865 "alloc::vec::impl::deref"),[(.move (.slot 20 53101))]⟩ 11 10⟩,
   ⟨9,[.dead 68,.live 65,.assign (.slot 65 533) (.use (.copy (.field (.slot 67 44408) (.tuple 2) 0 533)) true),.live 66,.assign (.slot 66 533) (.use (.copy (.field (.slot 67 44408) (.tuple 2) 1 533)) true),.dead 67,.live 69,.live 70,.assign (.slot 70 533) (.use (.copy (.slot 65 533)) true),.live 71,.assign (.slot 71 533) (.use (.copy (.slot 66 533)) true),.live 72,.assign (.slot 72 533) (.use (.copy (.slot 6 533)) true),.assign (.slot 69 46791) (.aggregate (.tuple) [(.move (.slot 70 533)),(.move (.slot 71 533)),(.move (.slot 72 533))]),.dead 72,.dead 71,.dead 70,.assign (.slot 0 46805) (.aggregate (.data 761 (some 0)) [(.move (.slot 69 46791))]),.dead 69,.dead 66,.dead 65,.dead 7,.dead 6,.dead 5,.dead 75,.dead 74,.dead 73,.dead 39,.dead 35,.dead 15,.dead 14,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨11,[.assign (.slot 18 53099) (.ref .shared (.deref (.slot 19 53100) 30552) (.copy (.metadata (.slot 19 53100) 533))),.dead 20],.call ⟨(.slot 16 40762),(.direct 2845 "snarks::packed_extension_lookup::canonical::mult_gkr::ordinal_sources"),[(.move (.slot 17 72085)),(.move (.slot 18 53099))]⟩ 13 12⟩,
   ⟨13,[.dead 18,.dead 17,.dead 21,.dead 19,.live 24,.live 25,.live 26,.live 27,.assign (.slot 27 32127) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 28,.live 29,.assign (.slot 29 57625) (.ref .shared (.field (.deref (.slot 12 57039) 19499) (.adt 310 none) 0 28406) (.lit (.unit) 603)),.assign (.slot 28 57624) (.ref .shared (.deref (.slot 29 57625) 28406) (.lit (.unit) 603)),.live 30,.assign (.slot 30 72086) (.ref .shared (.deref (.slot 2 54340) 40730) (.lit (.unit) 603)),.live 31,.live 32,.live 33,.live 34,.assign (.slot 34 72090) (.ref .shared (.slot 16 40762) (.lit (.unit) 603)),.assign (.slot 33 72089) (.ref .shared (.deref (.slot 34 72090) 40762) (.lit (.unit) 603))],.call ⟨(.slot 32 64577),(.direct 1041 "alloc::vec::impl::deref"),[(.move (.slot 33 72089))]⟩ 15 14⟩,
   ⟨15,[.assign (.slot 31 72087) (.ref .shared (.deref (.slot 32 64577) 40771) (.copy (.metadata (.slot 32 64577) 533))),.dead 33],.call ⟨(.slot 26 66678),(.direct 2846 "snarks::packed_extension_lookup::canonical::bind"),[(.move (.slot 27 32127)),(.move (.slot 28 57624)),(.move (.slot 30 72086)),(.move (.slot 31 72087))]⟩ 18 14⟩,
   ⟨18,[.dead 31,.dead 30,.dead 28,.dead 27],.call ⟨(.slot 25 66674),(.direct 2527 "core::result::impl::branch"),[(.move (.slot 26 66678))]⟩ 19 14⟩,
   ⟨19,[.dead 26,.assign (.slot 35 1295) (.discriminant (.slot 25 66674))],.switchInt (.move (.slot 35 1295)) [(0,20),(1,21)] 22⟩,
   ⟨20,[.live 38,.assign (.slot 38 44408) (.use (.copy (.field (.slot 25 66674) (.adt 1116 (some 0)) 0 44408)) true),.assign (.slot 24 44408) (.use (.copy (.slot 38 44408)) true),.dead 38,.live 22,.assign (.slot 22 533) (.use (.copy (.field (.slot 24 44408) (.tuple 2) 0 533)) true),.live 23,.assign (.slot 23 533) (.use (.copy (.field (.slot 24 44408) (.tuple 2) 1 533)) true),.assign (.slot 73 1295) (.discriminant (.slot 25 66674))],.switchInt (.move (.slot 73 1295)) [(1,23)] 23⟩,
   ⟨21,[.live 36,.assign (.slot 36 29092) (.use (.move (.field (.slot 25 66674) (.adt 1116 (some 1)) 0 29092)) true),.live 37,.assign (.slot 37 29092) (.use (.move (.slot 36 29092)) true)],.call ⟨(.slot 0 46805),(.direct 2528 "core::result::impl::from_residual"),[(.move (.slot 37 29092))]⟩ 25 24⟩,
   ⟨22,[.dead 75,.dead 74,.dead 73,.dead 39,.dead 35,.dead 15,.dead 14,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨23,[.dead 34,.dead 32,.dead 29,.dead 25,.dead 24,.assign (.slot 39 1295) (.discriminant (.slot 5 66668))],.switchInt (.move (.slot 39 1295)) [(1,26)] 30⟩,
   ⟨25,[.dead 37,.dead 36,.assign (.slot 74 1295) (.discriminant (.slot 25 66674))],.switchInt (.move (.slot 74 1295)) [(1,27)] 27⟩,
   ⟨26,[.live 40,.assign (.slot 40 533) (.use (.copy (.field (.field (.slot 5 66668) (.adt 1115 (some 1)) 0 44408) (.tuple 2) 0 533)) true),.live 41,.assign (.slot 41 533) (.use (.copy (.field (.field (.slot 5 66668) (.adt 1115 (some 1)) 0 44408) (.tuple 2) 1 533)) true),.live 42,.live 43,.assign (.slot 43 533) (.use (.copy (.slot 40 533)) true),.live 44,.assign (.slot 44 533) (.use (.copy (.slot 22 533)) true),.assign (.slot 42 1848) (.binary .ne (.move (.slot 43 533)) (.move (.slot 44 533)))],.bool (.move (.slot 42 1848)) 28 29⟩,
   ⟨27,[.dead 34,.dead 32,.dead 29,.dead 25,.dead 24],.jump 31⟩,
   ⟨28,[.dead 44,.dead 43],.jump 32⟩,
   ⟨29,[.dead 44,.dead 43,.live 45,.live 46,.assign (.slot 46 533) (.use (.copy (.slot 41 533)) true),.live 47,.assign (.slot 47 533) (.use (.copy (.slot 23 533)) true),.assign (.slot 45 1848) (.binary .ne (.move (.slot 46 533)) (.move (.slot 47 533)))],.bool (.move (.slot 45 1848)) 33 34⟩,
   ⟨30,[.live 51,.live 52,.live 53,.assign (.slot 53 533) (.use (.copy (.slot 22 533)) true),.live 54,.assign (.slot 54 533) (.use (.copy (.slot 23 533)) true),.assign (.slot 52 44408) (.aggregate (.tuple) [(.move (.slot 53 533)),(.move (.slot 54 533))]),.dead 54,.dead 53,.assign (.slot 51 66668) (.aggregate (.data 1115 (some 1)) [(.move (.slot 52 44408))]),.dead 52,.assign (.slot 5 66668) (.use (.move (.slot 51 66668)) true),.dead 51,.live 55,.live 56,.assign (.slot 56 66683) (.ref .shared (.field (.deref (.slot 12 57039) 19499) (.adt 310 none) 0 28406) (.lit (.unit) 603))],.call ⟨(.slot 55 533),(.direct 2514 "snarks::packed_tuple_lookup::impl::repetitions"),[(.move (.slot 56 66683))]⟩ 35 14⟩,
   ⟨31,[],.drop (.slot 16 40762) 1707 36 16⟩,
   ⟨32,[.live 48,.live 49,.live 50,.assign (.slot 50 16220) (.use (.lit (.text "mult-gkr lookup geometry") 18736) true),.assign (.slot 49 1865) (.ref .shared (.deref (.slot 50 16220) 1340) (.copy (.metadata (.slot 50 16220) 533)))],.call ⟨(.slot 48 19631),(.direct 1337 "snarks::packed_extension_lookup::error"),[(.move (.slot 49 1865))]⟩ 37 14⟩,
   ⟨33,[.dead 47,.dead 46],.jump 32⟩,
   ⟨34,[.dead 47,.dead 46,.dead 45,.dead 42,.dead 41,.dead 40],.jump 30⟩,
   ⟨35,[.dead 56,.live 57,.live 58,.assign (.slot 58 533) (.use (.copy (.slot 6 533)) true),.live 59,.live 60,.assign (.slot 60 533) (.use (.copy (.slot 55 533)) true),.assign (.slot 59 533) (.binary .wrapSub (.copy (.global 279 533)) (.move (.slot 60 533))),.dead 60,.assign (.slot 57 1848) (.binary .gt (.move (.slot 58 533)) (.move (.slot 59 533)))],.bool (.move (.slot 57 1848)) 38 39⟩,
   ⟨36,[.dead 16,.dead 12,.dead 8,.dead 7,.dead 6,.dead 5,.dead 75,.dead 74,.dead 73,.dead 39,.dead 35,.dead 15,.dead 14,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨37,[.dead 49,.assign (.slot 0 46805) (.aggregate (.data 761 (some 1)) [(.move (.slot 48 19631))]),.dead 48,.dead 50,.dead 45,.dead 42,.dead 41,.dead 40],.jump 40⟩,
   ⟨38,[.dead 59,.dead 58,.live 61,.live 62,.live 63,.assign (.slot 63 6889) (.use (.lit (.text "mult-gkr lookup repetitions overflow") 23670) true),.assign (.slot 62 6416) (.ref .shared (.deref (.slot 63 6889) 1340) (.copy (.metadata (.slot 63 6889) 533)))],.call ⟨(.slot 61 19631),(.direct 1337 "snarks::packed_extension_lookup::error"),[(.move (.slot 62 6416))]⟩ 41 14⟩,
   ⟨39,[.dead 59,.dead 58,.dead 57,.live 64,.assign (.slot 64 533) (.use (.copy (.slot 55 533)) true),.assign (.slot 6 533) (.binary .wrapAdd (.copy (.slot 6 533)) (.move (.slot 64 533))),.dead 64,.assign (.slot 7 533) (.binary .wrapAdd (.copy (.slot 7 533)) (.lit (.uint .usize 1) 533)),.dead 55,.dead 23,.dead 22],.drop (.slot 16 40762) 1707 42 16⟩,
   ⟨40,[.dead 23,.dead 22],.jump 31⟩,
   ⟨41,[.dead 62,.assign (.slot 0 46805) (.aggregate (.data 761 (some 1)) [(.move (.slot 61 19631))]),.dead 61,.dead 63,.dead 57,.dead 55],.jump 40⟩,
   ⟨42,[.dead 16,.dead 12,.dead 8],.jump 1⟩]⟩

def labels : Nat → Hook := fun
  | 9 => .result ⟨2,0,18⟩
  | 15 => .call ⟨1,0,30⟩
  | 36 => .result ⟨2,0,72⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end stackedIssue

namespace directBind
def ullbc : Body :=
  ⟨2526,4,[66678,6378,56840,6485,19439,1848,533,19440,533,66595,19631,3963,3964,6493,533,533,1848,533,6494,1848,1848,533,1848,533,19631,6396,6398,533,72902,72906,7779,533,6497,533,3061,533,72915,1295,29092,29092,533,533,72902,72906,7779,3061,40708,40712,28488,533,1295,29092,29092,3061,72924,1295,29092,29092,533,1848,533,1848,533,6498,533,1848,533,6500,533,1848,533,6502,1848,533,57625,533,1848,72926,28044,29842,72939,6511,29863,19631,6416,6889,28534,72943,72947,28551,45524,1295,29092,29092,28534,603,67432,21957,72949,72950,72967,72970,72972,72973,393,40734,40738,17543,18146,1295,29092,29092,393,28534,44408,533,533,1848,1848,1848,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,32195,73037],
  [⟨0,[.live 0,.live 15,.live 16,.live 37,.live 50,.live 55,.live 91,.live 109,.live 117,.live 118,.live 119,.live 120,.live 121,.live 122,.live 123,.live 124,.live 125,.live 126,.live 127,.live 128,.live 129,.live 130,.live 131,.live 132,.live 133,.live 134,.assign (.slot 119 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 117 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 118 1848) (.use (.lit (.bool false) 1848) true),.live 5,.live 6,.live 7,.assign (.slot 7 19440) (.ref .shared (.deref (.slot 4 19439) 7566) (.copy (.metadata (.slot 4 19439) 533)))],.call ⟨(.slot 6 533),(.direct 399 "core::slice::impl::len"),[(.move (.slot 7 19440))]⟩ 2 1⟩,
   ⟨2,[.dead 7,.live 8,.live 9,.assign (.slot 9 66595) (.ref .shared (.deref (.slot 2 56840) 28406) (.lit (.unit) 603))],.call ⟨(.slot 8 533),(.direct 1345 "snarks::packed_tuple_lookup::impl::num_columns"),[(.move (.slot 9 66595))]⟩ 4 3⟩,
   ⟨4,[.dead 9,.assign (.slot 5 1848) (.binary .ne (.move (.slot 6 533)) (.move (.slot 8 533)))],.bool (.move (.slot 5 1848)) 5 6⟩,
   ⟨5,[.dead 8,.dead 6,.live 10,.live 11,.live 12,.assign (.slot 12 3964) (.use (.lit (.text "source column count") 26636) true),.assign (.slot 11 3963) (.ref .shared (.deref (.slot 12 3964) 1340) (.copy (.metadata (.slot 12 3964) 533)))],.call ⟨(.slot 10 19631),(.direct 1337 "snarks::packed_extension_lookup::error"),[(.move (.slot 11 3963))]⟩ 8 7⟩,
   ⟨6,[.dead 8,.dead 6,.dead 5,.live 13,.live 14,.assign (.slot 14 533) (.use (.lit (.uint .usize 0) 533) true),.assign (.slot 15 533) (.use (.copy (.metadata (.slot 4 19439) 533)) false),.assign (.slot 16 1848) (.binary .lt (.copy (.slot 14 533)) (.copy (.slot 15 533)))],.check (.move (.slot 16 1848)) true (.bounds (.move (.slot 17 533)) (.copy (.slot 16 533))) 10 9⟩,
   ⟨8,[.dead 11,.assign (.slot 0 66678) (.aggregate (.data 1117 (some 1)) [(.move (.slot 10 19631))]),.dead 10,.dead 12,.dead 5,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 118,.dead 117,.dead 109,.dead 91,.dead 55,.dead 50,.dead 37,.dead 16,.dead 15,.dead 4,.dead 3,.dead 2,.dead 1,.dead 136,.dead 135],.ret⟩,
   ⟨10,[.assign (.slot 13 6493) (.use (.copy (.field (.index (.deref (.slot 4 19439) 7566) (.copy 14 533) 7049) (.adt 136 none) 0 18649)) true),.dead 14,.live 17,.live 18,.assign (.slot 18 6494) (.ref .shared (.deref (.slot 13 6493) 0) (.lit (.unit) 603))],.call ⟨(.slot 17 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 18 6494))]⟩ 12 11⟩,
   ⟨12,[.dead 18,.live 19,.assign (.slot 19 1848) (.binary .eq (.copy (.global 5 533)) (.lit (.uint .usize 0) 533))],.bool (.move (.slot 19 1848)) 13 14⟩,
   ⟨13,[.live 24,.live 25,.live 26,.assign (.slot 26 6398) (.use (.lit (.text "extension degree/packed width") 45550) true),.assign (.slot 25 6396) (.ref .shared (.deref (.slot 26 6398) 1340) (.copy (.metadata (.slot 26 6398) 533)))],.call ⟨(.slot 24 19631),(.direct 1337 "snarks::packed_extension_lookup::error"),[(.move (.slot 25 6396))]⟩ 16 15⟩,
   ⟨14,[.live 20,.live 21,.assign (.slot 21 533) (.use (.copy (.slot 17 533)) true),.assign (.slot 20 1848) (.binary .lt (.move (.slot 21 533)) (.copy (.global 5 533)))],.bool (.move (.slot 20 1848)) 17 18⟩,
   ⟨16,[.dead 25,.assign (.slot 0 66678) (.aggregate (.data 1117 (some 1)) [(.move (.slot 24 19631))]),.dead 24,.dead 26,.dead 22,.dead 20,.dead 19],.jump 19⟩,
   ⟨17,[.dead 21],.jump 13⟩,
   ⟨18,[.dead 21,.live 22,.live 23,.assign (.slot 23 533) (.use (.copy (.slot 17 533)) true)],.call ⟨(.slot 22 1848),(.direct 378 "core::num::impl::is_power_of_two"),[(.move (.slot 23 533))]⟩ 21 20⟩,
   ⟨19,[.dead 17,.dead 13,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 118,.dead 117,.dead 109,.dead 91,.dead 55,.dead 50,.dead 37,.dead 16,.dead 15,.dead 4,.dead 3,.dead 2,.dead 1,.dead 136,.dead 135],.ret⟩,
   ⟨21,[],.bool (.move (.slot 22 1848)) 22 23⟩,
   ⟨22,[.dead 23,.dead 22,.dead 20,.dead 19,.live 27,.live 28,.live 29,.live 30,.live 31,.live 32,.assign (.slot 32 6497) (.ref .shared (.deref (.slot 13 6493) 0) (.lit (.unit) 603))],.call ⟨(.slot 31 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 32 6497))]⟩ 25 24⟩,
   ⟨23,[.dead 23],.jump 13⟩,
   ⟨25,[.dead 32,.live 33,.live 34,.live 35,.assign (.slot 35 533) (.use (.copy (.slot 17 533)) true)],.call ⟨(.slot 34 3061),(.direct 501 "core::num::impl::ilog2"),[(.move (.slot 35 533))]⟩ 27 26⟩,
   ⟨27,[.dead 35,.assign (.slot 33 533) (.cast (.scalar .u32 .usize) (.move (.slot 34 3061))),.dead 34],.call ⟨(.slot 30 7779),(.direct 762 "core::num::impl::checked_add"),[(.move (.slot 31 533)),(.move (.slot 33 533))]⟩ 29 28⟩,
   ⟨29,[.dead 33,.dead 31,.live 36,.assign (.slot 36 72915) (.aggregate (.data 1193 none) [])],.call ⟨(.slot 29 72906),(.direct 2903 "core::option::impl::ok_or_else"),[(.move (.slot 30 7779)),(.move (.slot 36 72915))]⟩ 31 30⟩,
   ⟨31,[.dead 36,.dead 30],.call ⟨(.slot 28 72902),(.direct 2904 "core::result::impl::branch"),[(.move (.slot 29 72906))]⟩ 33 32⟩,
   ⟨33,[.dead 29,.assign (.slot 37 1295) (.discriminant (.slot 28 72902))],.switchInt (.move (.slot 37 1295)) [(0,34),(1,35)] 36⟩,
   ⟨34,[.live 40,.assign (.slot 40 533) (.use (.copy (.field (.slot 28 72902) (.adt 1191 (some 0)) 0 533)) true),.assign (.slot 27 533) (.use (.copy (.slot 40 533)) true),.dead 40,.assign (.slot 120 1295) (.discriminant (.slot 28 72902))],.switchInt (.move (.slot 120 1295)) [(1,37)] 37⟩,
   ⟨35,[.live 38,.assign (.slot 38 29092) (.use (.move (.field (.slot 28 72902) (.adt 1191 (some 1)) 0 29092)) true),.live 39,.assign (.slot 39 29092) (.use (.move (.slot 38 29092)) true)],.call ⟨(.slot 0 66678),(.direct 2905 "core::result::impl::from_residual"),[(.move (.slot 39 29092))]⟩ 39 38⟩,
   ⟨36,[.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 118,.dead 117,.dead 109,.dead 91,.dead 55,.dead 50,.dead 37,.dead 16,.dead 15,.dead 4,.dead 3,.dead 2,.dead 1,.dead 136,.dead 135],.abort false⟩,
   ⟨37,[.dead 28,.live 41,.live 42,.live 43,.live 44,.live 45,.live 46,.live 47,.live 48,.live 49,.assign (.slot 49 533) (.use (.copy (.slot 27 533)) true)],.call ⟨(.slot 48 28488),(.direct 764 "core::convert::num::ptr_try_from_impls::impl::try_from"),[(.move (.slot 49 533))]⟩ 41 40⟩,
   ⟨39,[.dead 39,.dead 38,.assign (.slot 129 1295) (.discriminant (.slot 28 72902))],.switchInt (.move (.slot 129 1295)) [(1,42)] 42⟩,
   ⟨41,[.dead 49],.call ⟨(.slot 47 40712),(.direct 2906 "core::result::impl::map_err"),[(.move (.slot 48 28488)),(.lit (.function 2907) 73008)]⟩ 44 43⟩,
   ⟨42,[.dead 28],.jump 45⟩,
   ⟨44,[.dead 48],.call ⟨(.slot 46 40708),(.direct 1035 "core::result::impl::branch"),[(.move (.slot 47 40712))]⟩ 46 32⟩,
   ⟨45,[.dead 27],.jump 19⟩,
   ⟨46,[.assign (.slot 117 1848) (.use (.lit (.bool true) 1848) true),.dead 47,.assign (.slot 50 1295) (.discriminant (.slot 46 40708))],.switchInt (.move (.slot 50 1295)) [(0,47),(1,48)] 36⟩,
   ⟨47,[.live 53,.assign (.slot 53 3061) (.use (.copy (.field (.slot 46 40708) (.adt 625 (some 0)) 0 3061)) true),.assign (.slot 45 3061) (.use (.copy (.slot 53 3061)) true),.dead 53],.call ⟨(.slot 44 7779),(.direct 319 "core::num::impl::checked_shl"),[(.lit (.uint .usize 1) 533),(.move (.slot 45 3061))]⟩ 50 49⟩,
   ⟨48,[.live 51,.assign (.slot 51 29092) (.use (.move (.field (.slot 46 40708) (.adt 625 (some 1)) 0 29092)) true),.live 52,.assign (.slot 52 29092) (.use (.move (.slot 51 29092)) true)],.call ⟨(.slot 0 66678),(.direct 2905 "core::result::impl::from_residual"),[(.move (.slot 52 29092))]⟩ 51 49⟩,
   ⟨50,[.dead 45,.live 54,.assign (.slot 54 72924) (.aggregate (.data 1194 none) [])],.call ⟨(.slot 43 72906),(.direct 2908 "core::option::impl::ok_or_else"),[(.move (.slot 44 7779)),(.move (.slot 54 72924))]⟩ 52 49⟩,
   ⟨51,[.dead 52,.dead 51,.dead 45,.dead 44,.dead 43],.jump 53⟩,
   ⟨52,[.dead 54,.dead 44],.call ⟨(.slot 42 72902),(.direct 2904 "core::result::impl::branch"),[(.move (.slot 43 72906))]⟩ 54 49⟩,
   ⟨53,[.assign (.slot 128 1295) (.discriminant (.slot 46 40708))],.switchInt (.move (.slot 128 1295)) [(1,55)] 55⟩,
   ⟨54,[.dead 43,.assign (.slot 55 1295) (.discriminant (.slot 42 72902))],.switchInt (.move (.slot 55 1295)) [(0,56),(1,57)] 36⟩,
   ⟨55,[.assign (.slot 117 1848) (.use (.lit (.bool false) 1848) true),.dead 46,.dead 42],.jump 58⟩,
   ⟨56,[.live 58,.assign (.slot 58 533) (.use (.copy (.field (.slot 42 72902) (.adt 1191 (some 0)) 0 533)) true),.assign (.slot 41 533) (.use (.copy (.slot 58 533)) true),.dead 58,.assign (.slot 121 1295) (.discriminant (.slot 42 72902))],.switchInt (.move (.slot 121 1295)) [(1,59)] 59⟩,
   ⟨57,[.live 56,.assign (.slot 56 29092) (.use (.move (.field (.slot 42 72902) (.adt 1191 (some 1)) 0 29092)) true),.live 57,.assign (.slot 57 29092) (.use (.move (.slot 56 29092)) true)],.call ⟨(.slot 0 66678),(.direct 2905 "core::result::impl::from_residual"),[(.move (.slot 57 29092))]⟩ 61 60⟩,
   ⟨58,[.dead 41],.jump 45⟩,
   ⟨59,[.assign (.slot 122 1295) (.discriminant (.slot 46 40708))],.switchInt (.move (.slot 122 1295)) [(1,62)] 62⟩,
   ⟨61,[.dead 57,.dead 56,.assign (.slot 127 1295) (.discriminant (.slot 42 72902))],.switchInt (.move (.slot 127 1295)) [(1,53)] 53⟩,
   ⟨62,[.assign (.slot 117 1848) (.use (.lit (.bool false) 1848) true),.dead 46,.dead 42,.live 59,.live 60,.assign (.slot 60 533) (.use (.copy (.slot 27 533)) true),.assign (.slot 59 1848) (.binary .eq (.move (.slot 60 533)) (.lit (.uint .usize 0) 533))],.bool (.move (.slot 59 1848)) 63 64⟩,
   ⟨63,[.dead 60],.jump 65⟩,
   ⟨64,[.dead 60,.live 61,.live 62,.live 63,.assign (.slot 63 6498) (.ref .shared (.deref (.slot 3 6485) 0) (.lit (.unit) 603))],.call ⟨(.slot 62 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 63 6498))]⟩ 67 66⟩,
   ⟨65,[.live 83,.live 84,.live 85,.assign (.slot 85 6889) (.use (.lit (.text "incompatible source/helper geometry") 50350) true),.assign (.slot 84 6416) (.ref .shared (.deref (.slot 85 6889) 1340) (.copy (.metadata (.slot 85 6889) 533)))],.call ⟨(.slot 83 19631),(.direct 1337 "snarks::packed_extension_lookup::error"),[(.move (.slot 84 6416))]⟩ 69 68⟩,
   ⟨67,[.dead 63,.live 64,.assign (.slot 64 533) (.use (.copy (.slot 27 533)) true),.assign (.slot 61 1848) (.binary .ne (.move (.slot 62 533)) (.move (.slot 64 533)))],.bool (.move (.slot 61 1848)) 70 71⟩,
   ⟨69,[.dead 84,.assign (.slot 0 66678) (.aggregate (.data 1117 (some 1)) [(.move (.slot 83 19631))]),.dead 83,.dead 85,.dead 76,.dead 72,.dead 69,.dead 65,.dead 61,.dead 59],.jump 58⟩,
   ⟨70,[.dead 64,.dead 62],.jump 65⟩,
   ⟨71,[.dead 64,.dead 62,.live 65,.live 66,.live 67,.assign (.slot 67 6500) (.ref .shared (.deref (.slot 3 6485) 0) (.lit (.unit) 603))],.call ⟨(.slot 66 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 67 6500))]⟩ 73 72⟩,
   ⟨73,[.dead 67,.live 68,.assign (.slot 68 533) (.use (.copy (.slot 17 533)) true),.assign (.slot 65 1848) (.binary .ne (.move (.slot 66 533)) (.move (.slot 68 533)))],.bool (.move (.slot 65 1848)) 74 75⟩,
   ⟨74,[.dead 68,.dead 66,.live 69,.live 70,.live 71,.assign (.slot 71 6502) (.ref .shared (.deref (.slot 3 6485) 0) (.lit (.unit) 603))],.call ⟨(.slot 70 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 71 6502))]⟩ 77 76⟩,
   ⟨75,[.dead 68,.dead 66],.jump 78⟩,
   ⟨77,[.dead 71,.assign (.slot 69 1848) (.binary .ne (.move (.slot 70 533)) (.copy (.global 5 533)))],.bool (.move (.slot 69 1848)) 79 80⟩,
   ⟨78,[.live 72,.live 73,.live 74,.assign (.slot 74 57625) (.ref .shared (.deref (.slot 2 56840) 28406) (.lit (.unit) 603))],.call ⟨(.slot 73 533),(.direct 2513 "snarks::packed_tuple_lookup::impl::logical_len"),[(.move (.slot 74 57625))]⟩ 82 81⟩,
   ⟨79,[.dead 70],.jump 65⟩,
   ⟨80,[.dead 70],.jump 78⟩,
   ⟨82,[.dead 74,.live 75,.assign (.slot 75 533) (.use (.copy (.slot 41 533)) true),.assign (.slot 72 1848) (.binary .gt (.move (.slot 73 533)) (.move (.slot 75 533)))],.bool (.move (.slot 72 1848)) 83 84⟩,
   ⟨83,[.dead 75,.dead 73],.jump 65⟩,
   ⟨84,[.dead 75,.dead 73,.live 76,.live 77,.live 78,.live 79,.assign (.slot 79 29842) (.ref .shared (.deref (.slot 4 19439) 7566) (.copy (.metadata (.slot 4 19439) 533)))],.call ⟨(.slot 78 28044),(.direct 746 "core::slice::impl::iter"),[(.move (.slot 79 29842))]⟩ 86 85⟩,
   ⟨86,[.assign (.slot 77 72926) (.ref .twoPhase (.slot 78 28044) (.lit (.unit) 603)),.dead 79,.live 80,.live 81,.assign (.slot 81 6511) (.ref .shared (.deref (.slot 13 6493) 0) (.lit (.unit) 603)),.live 82,.assign (.slot 82 29863) (.ref .shared (.slot 17 533) (.lit (.unit) 603)),.assign (.slot 80 72939) (.aggregate (.data 1195 none) [(.move (.slot 81 6511)),(.move (.slot 82 29863))]),.dead 82,.dead 81],.call ⟨(.slot 76 1848),(.direct 2909 "core::slice::iter::impl::any"),[(.move (.slot 77 72926)),(.move (.slot 80 72939))]⟩ 88 87⟩,
   ⟨88,[],.bool (.move (.slot 76 1848)) 89 90⟩,
   ⟨89,[.dead 80,.dead 78,.dead 77],.jump 65⟩,
   ⟨90,[.dead 80,.dead 78,.dead 77,.dead 76,.dead 72,.dead 69,.dead 65,.dead 61,.dead 59,.live 86,.live 87,.live 88,.live 89,.live 90,.assign (.slot 90 45524) (.ref .shared (.deref (.slot 4 19439) 7566) (.copy (.metadata (.slot 4 19439) 533)))],.call ⟨(.slot 89 28551),(.direct 770 "snarks::packed_oracle::oracle_contexts"),[(.move (.slot 90 45524))]⟩ 92 91⟩,
   ⟨92,[.dead 90],.call ⟨(.slot 88 72947),(.direct 2910 "core::result::impl::map_err"),[(.move (.slot 89 28551)),(.lit (.function 1368) 47880)]⟩ 93 32⟩,
   ⟨93,[.dead 89],.call ⟨(.slot 87 72943),(.direct 2911 "core::result::impl::branch"),[(.move (.slot 88 72947))]⟩ 94 32⟩,
   ⟨94,[.dead 88,.assign (.slot 91 1295) (.discriminant (.slot 87 72943))],.switchInt (.move (.slot 91 1295)) [(0,95),(1,96)] 36⟩,
   ⟨95,[.live 94,.assign (.slot 94 28534) (.use (.move (.field (.slot 87 72943) (.adt 1196 (some 0)) 0 28534)) true),.assign (.slot 119 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 86 28534) (.use (.move (.slot 94 28534)) true),.dead 94,.assign (.slot 123 1295) (.discriminant (.slot 87 72943))],.switchInt (.move (.slot 123 1295)) [(0,97)] 97⟩,
   ⟨96,[.live 92,.assign (.slot 92 29092) (.use (.move (.field (.slot 87 72943) (.adt 1196 (some 1)) 0 29092)) true),.live 93,.assign (.slot 93 29092) (.use (.move (.slot 92 29092)) true)],.call ⟨(.slot 0 66678),(.direct 2905 "core::result::impl::from_residual"),[(.move (.slot 93 29092))]⟩ 99 98⟩,
   ⟨97,[.dead 87,.live 95,.live 96,.assign (.slot 96 67432) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 97,.live 98,.live 99,.live 135,.assign (.slot 135 32195) (.aggregate (.array 1335 50) [(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 98) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 120) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 49) 1335)]),.live 136,.assign (.slot 136 73037) (.ref .shared (.slot 135 32195) (.lit (.unit) 603)),.assign (.slot 99 72950) (.use (.move (.slot 136 73037)) true),.assign (.slot 98 72949) (.ref .shared (.deref (.slot 99 72950) 32195) (.lit (.unit) 603)),.assign (.slot 97 21957) (.cast (.unsize 72949 20372 50) (.move (.slot 98 72949))),.dead 98,.live 100,.live 101,.live 102,.live 103,.assign (.slot 103 72973) (.use (.copy (.slot 2 56840)) true),.live 104,.live 105,.live 106,.live 107,.live 108,.assign (.slot 108 18146) (.ref .shared (.deref (.slot 3 6485) 0) (.lit (.unit) 603))],.call ⟨(.slot 107 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 108 18146))]⟩ 101 100⟩,
   ⟨99,[.dead 93,.dead 92,.assign (.slot 126 1295) (.discriminant (.slot 87 72943))],.switchInt (.move (.slot 126 1295)) [(0,102)] 102⟩,
   ⟨101,[.dead 108],.call ⟨(.slot 106 40738),(.direct 1701 "core::result::impl::map_err"),[(.move (.slot 107 17543)),(.lit (.function 1368) 47880)]⟩ 104 100⟩,
   ⟨102,[.dead 87],.jump 105⟩,
   ⟨104,[.dead 107],.call ⟨(.slot 105 40734),(.direct 1038 "core::result::impl::branch"),[(.move (.slot 106 40738))]⟩ 107 100⟩,
   ⟨105,[.assign (.slot 119 1848) (.use (.lit (.bool false) 1848) true),.dead 86],.jump 58⟩,
   ⟨107,[.assign (.slot 118 1848) (.use (.lit (.bool true) 1848) true),.dead 106,.assign (.slot 109 1295) (.discriminant (.slot 105 40734))],.switchInt (.move (.slot 109 1295)) [(0,108),(1,109)] 36⟩,
   ⟨108,[.live 112,.assign (.slot 112 393) (.use (.copy (.field (.slot 105 40734) (.adt 629 (some 0)) 0 393)) true),.assign (.slot 104 393) (.use (.copy (.slot 112 393)) true),.dead 112,.live 113,.assign (.slot 119 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 113 28534) (.use (.move (.slot 86 28534)) true),.assign (.slot 102 72972) (.aggregate (.tuple) [(.move (.slot 103 72973)),(.copy (.global 5 533)),(.move (.slot 104 393)),(.move (.slot 113 28534))]),.dead 113,.dead 104,.dead 103,.assign (.slot 101 72970) (.ref .shared (.slot 102 72972) (.lit (.unit) 603)),.assign (.slot 100 72967) (.ref .shared (.deref (.slot 101 72970) 73039) (.lit (.unit) 603))],.call ⟨(.slot 95 603),(.direct 2912 "helper::transcript::impl::append_message"),[(.move (.slot 96 67432)),(.move (.slot 97 21957)),(.move (.slot 100 72967))]⟩ 111 110⟩,
   ⟨109,[.live 110,.assign (.slot 110 29092) (.use (.move (.field (.slot 105 40734) (.adt 629 (some 1)) 0 29092)) true),.live 111,.assign (.slot 111 29092) (.use (.move (.slot 110 29092)) true)],.call ⟨(.slot 0 66678),(.direct 2905 "core::result::impl::from_residual"),[(.move (.slot 111 29092))]⟩ 113 112⟩,
   ⟨111,[.dead 100,.dead 97,.dead 96],.drop (.slot 102 72972) 3173 115 112⟩,
   ⟨113,[.dead 111,.dead 110,.dead 104,.dead 103,.dead 100,.dead 97,.dead 96,.assign (.slot 125 1295) (.discriminant (.slot 105 40734))],.switchInt (.move (.slot 125 1295)) [(1,116)] 116⟩,
   ⟨115,[.assign (.slot 124 1295) (.discriminant (.slot 105 40734))],.switchInt (.move (.slot 124 1295)) [(1,117)] 117⟩,
   ⟨116,[.assign (.slot 118 1848) (.use (.lit (.bool false) 1848) true),.dead 105,.dead 102,.dead 101,.dead 99,.dead 95],.drop (.slot 86 28534) 1278 105 32⟩,
   ⟨117,[.assign (.slot 118 1848) (.use (.lit (.bool false) 1848) true),.dead 105,.dead 102,.dead 101,.dead 99,.dead 95,.live 114,.live 115,.assign (.slot 115 533) (.use (.copy (.slot 27 533)) true),.live 116,.assign (.slot 116 533) (.use (.copy (.slot 17 533)) true),.assign (.slot 114 44408) (.aggregate (.tuple) [(.move (.slot 115 533)),(.move (.slot 116 533))]),.dead 116,.dead 115,.assign (.slot 0 66678) (.aggregate (.data 1117 (some 0)) [(.move (.slot 114 44408))]),.dead 114,.assign (.slot 119 1848) (.use (.lit (.bool false) 1848) true),.dead 86,.dead 41,.dead 27,.dead 17,.dead 13,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 118,.dead 117,.dead 109,.dead 91,.dead 55,.dead 50,.dead 37,.dead 16,.dead 15,.dead 4,.dead 3,.dead 2,.dead 1,.dead 136,.dead 135],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 8 => .result ⟨4,0,16⟩
  | 19 => .result ⟨4,0,38⟩
  | 90 => .call ⟨1,0,180⟩
  | 97 => .call ⟨2,0,194⟩
  | 108 => .visit ⟨3,0,216⟩
  | 117 => .result ⟨4,0,234⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end directBind

namespace tupleDraw
def ullbc : Body :=
  ⟨2543,3,[66900,50461,533,45660,534,53056,16653,53058,53059,1472,533,534,1472,22114,41146,50932,41149,50536,534,73149,16680,73151,73152,1848,50941,51310,66908,66909,534,534,73153,16748,73154,73155,1472,1472,534,50870,99001,31214,99002,31214,99003],
  [⟨0,[.live 0,.live 4,.live 5,.assign (.slot 5 53056) (.ref .twoPhase (.deref (.slot 1 50461) 31019) (.lit (.unit) 603)),.live 6,.live 7,.live 8,.live 37,.assign (.slot 37 50870) (.aggregate (.array 1335 30) [(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 120) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 103) 1335),(.lit (.uint .u8 101) 1335)]),.live 38,.assign (.slot 38 99001) (.ref .shared (.slot 37 50870) (.lit (.unit) 603)),.assign (.slot 8 53059) (.use (.move (.slot 38 99001)) true),.assign (.slot 7 53058) (.ref .shared (.deref (.slot 8 53059) 50870) (.lit (.unit) 603)),.assign (.slot 6 16653) (.cast (.unsize 53058 6413 30) (.move (.slot 7 53058))),.dead 7],.call ⟨(.slot 4 534),(.direct 906 "helper::transcript::impl::get_challenge"),[(.move (.slot 5 53056)),(.move (.slot 6 16653))]⟩ 2 1⟩,
   ⟨2,[.dead 6,.dead 5,.dead 8,.live 9,.live 10,.assign (.slot 10 533) (.use (.copy (.slot 2 533)) true),.live 11,.assign (.slot 11 534) (.use (.copy (.slot 4 534)) true)],.call ⟨(.slot 9 1472),(.direct 2923 "snarks::packed_extension_lookup::tuple_powers"),[(.move (.slot 10 533)),(.move (.slot 11 534))]⟩ 4 3⟩,
   ⟨4,[.dead 11,.dead 10,.live 12,.live 13,.assign (.slot 13 22114) (.ref .shared (.deref (.slot 3 45660) 11274) (.copy (.metadata (.slot 3 45660) 533))),.live 14,.live 15,.live 16,.live 17,.assign (.slot 17 50536) (.ref .shared (.slot 9 1472) (.lit (.unit) 603)),.assign (.slot 16 41149) (.ref .shared (.deref (.slot 17 50536) 1472) (.lit (.unit) 603))],.call ⟨(.slot 15 50932),(.direct 509 "alloc::vec::impl::deref"),[(.move (.slot 16 41149))]⟩ 6 5⟩,
   ⟨6,[.assign (.slot 14 41146) (.ref .shared (.deref (.slot 15 50932) 22418) (.copy (.metadata (.slot 15 50932) 533))),.dead 16],.call ⟨(.slot 12 1472),(.direct 2924 "snarks::packed_extension_lookup::tuple_values"),[(.move (.slot 13 22114)),(.move (.slot 14 41146))]⟩ 9 5⟩,
   ⟨9,[.dead 14,.dead 13,.dead 17,.dead 15,.live 18,.live 19,.assign (.slot 19 73149) (.ref .twoPhase (.deref (.slot 1 50461) 31019) (.lit (.unit) 603)),.live 20,.live 21,.live 22,.live 39,.assign (.slot 39 31214) (.aggregate (.array 1335 36) [(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 120) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 103) 1335),(.lit (.uint .u8 101) 1335)]),.live 40,.assign (.slot 40 99002) (.ref .shared (.slot 39 31214) (.lit (.unit) 603)),.assign (.slot 22 73152) (.use (.move (.slot 40 99002)) true),.assign (.slot 21 73151) (.ref .shared (.deref (.slot 22 73152) 31214) (.lit (.unit) 603)),.assign (.slot 20 16680) (.cast (.unsize 73151 28554 36) (.move (.slot 21 73151))),.dead 21],.call ⟨(.slot 18 534),(.direct 906 "helper::transcript::impl::get_challenge"),[(.move (.slot 19 73149)),(.move (.slot 20 16680))]⟩ 11 10⟩,
   ⟨11,[.dead 20,.dead 19,.dead 22],.jump 13⟩,
   ⟨13,[.live 23,.live 24,.live 25,.live 26,.live 27,.assign (.slot 27 66909) (.ref .shared (.slot 12 1472) (.lit (.unit) 603)),.assign (.slot 26 66908) (.ref .shared (.deref (.slot 27 66909) 1472) (.lit (.unit) 603))],.call ⟨(.slot 25 51310),(.direct 509 "alloc::vec::impl::deref"),[(.move (.slot 26 66908))]⟩ 14 10⟩,
   ⟨14,[.assign (.slot 24 50941) (.ref .shared (.deref (.slot 25 51310) 22418) (.copy (.metadata (.slot 25 51310) 533))),.dead 26,.live 28,.assign (.slot 28 534) (.use (.copy (.slot 18 534)) true)],.call ⟨(.slot 23 1848),(.direct 2925 "snarks::packed_extension_lookup::tuple_rejected"),[(.move (.slot 24 50941)),(.move (.slot 28 534))]⟩ 15 10⟩,
   ⟨15,[],.bool (.move (.slot 23 1848)) 16 17⟩,
   ⟨16,[.dead 28,.dead 27,.dead 25,.dead 24,.live 29,.live 30,.assign (.slot 30 73153) (.ref .twoPhase (.deref (.slot 1 50461) 31019) (.lit (.unit) 603)),.live 31,.live 32,.live 33,.live 41,.assign (.slot 41 31214) (.aggregate (.array 1335 36) [(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 120) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 103) 1335),(.lit (.uint .u8 101) 1335)]),.live 42,.assign (.slot 42 99003) (.ref .shared (.slot 41 31214) (.lit (.unit) 603)),.assign (.slot 33 73155) (.use (.move (.slot 42 99003)) true),.assign (.slot 32 73154) (.ref .shared (.deref (.slot 33 73155) 31214) (.lit (.unit) 603)),.assign (.slot 31 16748) (.cast (.unsize 73154 21971 36) (.move (.slot 32 73154))),.dead 32],.call ⟨(.slot 29 534),(.direct 906 "helper::transcript::impl::get_challenge"),[(.move (.slot 30 73153)),(.move (.slot 31 16748))]⟩ 18 10⟩,
   ⟨17,[.dead 28,.dead 27,.dead 25,.dead 24,.dead 23,.live 34,.assign (.slot 34 1472) (.use (.move (.slot 9 1472)) true),.live 35,.assign (.slot 35 1472) (.use (.move (.slot 12 1472)) true),.live 36,.assign (.slot 36 534) (.use (.copy (.slot 18 534)) true),.assign (.slot 0 66900) (.aggregate (.tuple) [(.move (.slot 34 1472)),(.move (.slot 35 1472)),(.move (.slot 36 534))]),.dead 36,.dead 35,.dead 34,.dead 18,.dead 12,.dead 9,.dead 4,.dead 3,.dead 2,.dead 1,.dead 42,.dead 41,.dead 40,.dead 39,.dead 38,.dead 37],.ret⟩,
   ⟨18,[.dead 31,.dead 30,.assign (.slot 18 534) (.use (.move (.slot 29 534)) true),.dead 29,.dead 33,.dead 23],.jump 13⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .visit ⟨1,0,0⟩
  | 9 => .visit ⟨2,0,18⟩
  | 16 => .visit ⟨3,0,32⟩
  | 17 => .result ⟨4,0,34⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end tupleDraw

namespace productCubics
def ullbc : Body :=
  ⟨2555,4,[67002,50461,533,73197,534,1472,533,533,1848,533,533,73198,73201,533,533,1848,1848,63012,534,73202,62131,46956,603,50766,6395,73204,73205,73218,73221,73223,3933,533,3933,533,73224,534,73153,16748,73225,73226,534,73227,534,603,73228,534,31293,1472,534,6224,99008,57674,99011],
  [⟨0,[.live 0,.live 14,.live 15,.live 5,.live 6,.assign (.slot 6 533) (.use (.copy (.slot 2 533)) true)],.call ⟨(.slot 5 1472),(.direct 1045 "alloc::vec::impl::with_capacity"),[(.move (.slot 6 533))]⟩ 2 1⟩,
   ⟨2,[.dead 6,.live 7,.assign (.slot 7 533) (.use (.lit (.uint .usize 0) 533) true)],.jump 3⟩,
   ⟨3,[.live 8,.live 9,.assign (.slot 9 533) (.use (.copy (.slot 7 533)) true),.live 10,.live 11,.assign (.slot 11 73198) (.ref .shared (.deref (.slot 3 73197) 67006) (.copy (.metadata (.slot 3 73197) 533)))],.call ⟨(.slot 10 533),(.direct 2928 "core::slice::impl::len"),[(.move (.slot 11 73198))]⟩ 5 4⟩,
   ⟨5,[.dead 11,.assign (.slot 8 1848) (.binary .lt (.move (.slot 9 533)) (.move (.slot 10 533)))],.bool (.move (.slot 8 1848)) 8 9⟩,
   ⟨8,[.dead 10,.dead 9,.live 12,.live 13,.assign (.slot 13 533) (.use (.copy (.slot 7 533)) true),.assign (.slot 14 533) (.use (.copy (.metadata (.slot 3 73197) 533)) false),.assign (.slot 15 1848) (.binary .lt (.copy (.slot 13 533)) (.copy (.slot 14 533)))],.check (.move (.slot 15 1848)) true (.bounds (.move (.slot 16 533)) (.copy (.slot 15 533))) 10 4⟩,
   ⟨9,[.dead 10,.dead 9,.dead 8,.live 46,.live 47,.assign (.slot 47 1472) (.use (.move (.slot 5 1472)) true),.live 48,.assign (.slot 48 534) (.use (.copy (.slot 4 534)) true),.assign (.slot 46 31293) (.aggregate (.tuple) [(.move (.slot 47 1472)),(.move (.slot 48 534))]),.dead 48,.dead 47,.assign (.slot 0 67002) (.aggregate (.data 1119 (some 0)) [(.move (.slot 46 31293))]),.dead 46,.dead 7,.dead 5,.dead 15,.dead 14,.dead 4,.dead 3,.dead 2,.dead 1,.dead 52,.dead 51,.dead 50,.dead 49],.ret⟩,
   ⟨10,[.assign (.slot 12 73201) (.ref .shared (.index (.deref (.slot 3 73197) 67006) (.copy 13 533) 43757) (.lit (.unit) 603)),.dead 13,.live 16,.live 17,.live 18,.live 19,.assign (.slot 19 73202) (.ref .shared (.deref (.slot 12 73201) 43757) (.lit (.unit) 603))],.call ⟨(.slot 18 534),(.direct 2929 "snarks::packed_extension_lookup::canonical::gkr::impl::boolean_sum"),[(.move (.slot 19 73202))]⟩ 11 4⟩,
   ⟨11,[.assign (.slot 17 63012) (.ref .shared (.slot 18 534) (.lit (.unit) 603)),.dead 19,.live 20,.assign (.slot 20 62131) (.ref .shared (.slot 4 534) (.lit (.unit) 603))],.call ⟨(.slot 16 1848),(.direct 921 "core::cmp::PartialEq::ne"),[(.move (.slot 17 63012)),(.move (.slot 20 62131))]⟩ 12 4⟩,
   ⟨12,[],.bool (.move (.slot 16 1848)) 13 14⟩,
   ⟨13,[.dead 20,.dead 18,.dead 17,.live 21,.assign (.slot 21 46956) (.aggregate (.data 770 (some 1)) []),.assign (.slot 0 67002) (.aggregate (.data 1119 (some 1)) [(.move (.slot 21 46956))]),.dead 21,.dead 16,.dead 12,.dead 8,.dead 7],.drop (.slot 5 1472) 1043 15 6⟩,
   ⟨14,[.dead 20,.dead 18,.dead 17,.dead 16,.live 22,.live 23,.assign (.slot 23 50766) (.ref .twoPhase (.deref (.slot 1 50461) 31019) (.lit (.unit) 603)),.live 24,.live 25,.live 26,.live 49,.assign (.slot 49 6224) (.aggregate (.array 1335 25) [(.lit (.uint .u8 77) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 45) 1335),(.lit (.uint .u8 71) 1335),(.lit (.uint .u8 75) 1335),(.lit (.uint .u8 82) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 109) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 121) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 49) 1335)]),.live 50,.assign (.slot 50 99008) (.ref .shared (.slot 49 6224) (.lit (.unit) 603)),.assign (.slot 26 73205) (.use (.move (.slot 50 99008)) true),.assign (.slot 25 73204) (.ref .shared (.deref (.slot 26 73205) 6224) (.lit (.unit) 603)),.assign (.slot 24 6395) (.cast (.unsize 73204 18723 25) (.move (.slot 25 73204))),.dead 25,.live 27,.live 28,.live 29,.live 30,.live 31,.assign (.slot 31 533) (.use (.copy (.slot 2 533)) true),.assign (.slot 30 3933) (.cast (.scalar .usize .u64) (.move (.slot 31 533))),.dead 31,.live 32,.live 33,.assign (.slot 33 533) (.use (.copy (.slot 7 533)) true),.assign (.slot 32 3933) (.cast (.scalar .usize .u64) (.move (.slot 33 533))),.dead 33,.live 34,.assign (.slot 34 73224) (.use (.copy (.slot 12 73201)) true),.assign (.slot 29 73223) (.aggregate (.tuple) [(.move (.slot 30 3933)),(.move (.slot 32 3933)),(.move (.slot 34 73224))]),.dead 34,.dead 32,.dead 30,.assign (.slot 28 73221) (.ref .shared (.slot 29 73223) (.lit (.unit) 603)),.assign (.slot 27 73218) (.ref .shared (.deref (.slot 28 73221) 110935) (.lit (.unit) 603))],.call ⟨(.slot 22 603),(.direct 2930 "helper::transcript::impl::append_message"),[(.move (.slot 23 50766)),(.move (.slot 24 6395)),(.move (.slot 27 73218))]⟩ 16 4⟩,
   ⟨15,[.dead 5,.dead 15,.dead 14,.dead 4,.dead 3,.dead 2,.dead 1,.dead 52,.dead 51,.dead 50,.dead 49],.ret⟩,
   ⟨16,[.dead 27,.dead 24,.dead 23,.dead 29,.dead 28,.dead 26,.dead 22,.live 35,.live 36,.assign (.slot 36 73153) (.ref .twoPhase (.deref (.slot 1 50461) 31019) (.lit (.unit) 603)),.live 37,.live 38,.live 39,.live 51,.assign (.slot 51 57674) (.aggregate (.array 1335 21) [(.lit (.uint .u8 77) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 45) 1335),(.lit (.uint .u8 71) 1335),(.lit (.uint .u8 75) 1335),(.lit (.uint .u8 82) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 109) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 111) 1335)]),.live 52,.assign (.slot 52 99011) (.ref .shared (.slot 51 57674) (.lit (.unit) 603)),.assign (.slot 39 73226) (.use (.move (.slot 52 99011)) true),.assign (.slot 38 73225) (.ref .shared (.deref (.slot 39 73226) 57674) (.lit (.unit) 603)),.assign (.slot 37 16748) (.cast (.unsize 73225 21974 21) (.move (.slot 38 73225))),.dead 38],.call ⟨(.slot 35 534),(.direct 906 "helper::transcript::impl::get_challenge"),[(.move (.slot 36 73153)),(.move (.slot 37 16748))]⟩ 17 4⟩,
   ⟨17,[.dead 37,.dead 36,.dead 39,.live 40,.live 41,.assign (.slot 41 73227) (.ref .shared (.deref (.slot 12 73201) 43757) (.lit (.unit) 603)),.live 42,.assign (.slot 42 534) (.use (.copy (.slot 35 534)) true)],.call ⟨(.slot 40 534),(.direct 2931 "snarks::packed_extension_lookup::canonical::gkr::impl::eval"),[(.move (.slot 41 73227)),(.move (.slot 42 534))]⟩ 18 4⟩,
   ⟨18,[.dead 42,.dead 41,.assign (.slot 4 534) (.use (.move (.slot 40 534)) true),.dead 40,.live 43,.live 44,.assign (.slot 44 73228) (.ref .twoPhase (.slot 5 1472) (.lit (.unit) 603)),.live 45,.assign (.slot 45 534) (.use (.copy (.slot 35 534)) true)],.call ⟨(.slot 43 603),(.direct 1046 "alloc::vec::impl::push"),[(.move (.slot 44 73228)),(.move (.slot 45 534))]⟩ 19 4⟩,
   ⟨19,[.dead 45,.dead 44,.dead 43,.assign (.slot 7 533) (.binary .wrapAdd (.copy (.slot 7 533)) (.lit (.uint .usize 1) 533)),.dead 35,.dead 12,.dead 8],.jump 3⟩]⟩

def labels : Nat → Hook := fun
  | 9 => .result ⟨3,0,18⟩
  | 14 => .visit ⟨1,0,28⟩
  | 15 => .result ⟨3,0,30⟩
  | 16 => .visit ⟨2,0,32⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end productCubics

namespace stackedBind
def ullbc : Body :=
  ⟨2846,4,[66678,6378,56840,76382,76417,1848,533,64517,533,66595,19631,3963,3964,40740,533,533,1848,533,40741,1848,1848,533,1848,533,19631,6396,6398,533,72902,72906,7779,533,72048,533,3061,533,76425,1295,29092,29092,533,533,72902,72906,7779,3061,40708,40712,28488,533,1295,29092,29092,3061,76433,1295,29092,29092,533,1848,533,1848,533,76434,533,1848,533,40763,533,1848,533,40764,1848,533,57625,533,1848,76436,54433,64577,76448,40767,29863,19631,6416,6889,28534,72943,72947,72947,76449,1295,29092,29092,28534,603,67432,21957,72949,72950,72967,72970,72972,72973,393,40734,40738,40738,76450,1295,29092,29092,393,28534,44408,533,533,1848,1848,1848,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,32195,73037],
  [⟨0,[.live 0,.live 15,.live 16,.live 37,.live 50,.live 55,.live 91,.live 109,.live 117,.live 118,.live 119,.live 120,.live 121,.live 122,.live 123,.live 124,.live 125,.live 126,.live 127,.live 128,.live 129,.live 130,.live 131,.live 132,.live 133,.live 134,.assign (.slot 119 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 117 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 118 1848) (.use (.lit (.bool false) 1848) true),.live 5,.live 6,.live 7,.assign (.slot 7 64517) (.ref .shared (.deref (.slot 4 76417) 40771) (.copy (.metadata (.slot 4 76417) 533)))],.call ⟨(.slot 6 533),(.direct 1713 "core::slice::impl::len"),[(.move (.slot 7 64517))]⟩ 2 1⟩,
   ⟨2,[.dead 7,.live 8,.live 9,.assign (.slot 9 66595) (.ref .shared (.deref (.slot 2 56840) 28406) (.lit (.unit) 603))],.call ⟨(.slot 8 533),(.direct 1345 "snarks::packed_tuple_lookup::impl::num_columns"),[(.move (.slot 9 66595))]⟩ 4 3⟩,
   ⟨4,[.dead 9,.assign (.slot 5 1848) (.binary .ne (.move (.slot 6 533)) (.move (.slot 8 533)))],.bool (.move (.slot 5 1848)) 5 6⟩,
   ⟨5,[.dead 8,.dead 6,.live 10,.live 11,.live 12,.assign (.slot 12 3964) (.use (.lit (.text "source column count") 26636) true),.assign (.slot 11 3963) (.ref .shared (.deref (.slot 12 3964) 1340) (.copy (.metadata (.slot 12 3964) 533)))],.call ⟨(.slot 10 19631),(.direct 1337 "snarks::packed_extension_lookup::error"),[(.move (.slot 11 3963))]⟩ 8 7⟩,
   ⟨6,[.dead 8,.dead 6,.dead 5,.live 13,.live 14,.assign (.slot 14 533) (.use (.lit (.uint .usize 0) 533) true),.assign (.slot 15 533) (.use (.copy (.metadata (.slot 4 76417) 533)) false),.assign (.slot 16 1848) (.binary .lt (.copy (.slot 14 533)) (.copy (.slot 15 533)))],.check (.move (.slot 16 1848)) true (.bounds (.move (.slot 17 533)) (.copy (.slot 16 533))) 10 9⟩,
   ⟨8,[.dead 11,.assign (.slot 0 66678) (.aggregate (.data 1117 (some 1)) [(.move (.slot 10 19631))]),.dead 10,.dead 12,.dead 5,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 118,.dead 117,.dead 109,.dead 91,.dead 55,.dead 50,.dead 37,.dead 16,.dead 15,.dead 4,.dead 3,.dead 2,.dead 1,.dead 136,.dead 135],.ret⟩,
   ⟨10,[.assign (.slot 13 40740) (.use (.copy (.field (.index (.deref (.slot 4 76417) 40771) (.copy 14 533) 40761) (.adt 632 none) 0 111173)) true),.dead 14,.live 17,.live 18,.assign (.slot 18 40741) (.ref .shared (.deref (.slot 13 40740) 40730) (.lit (.unit) 603))],.call ⟨(.slot 17 533),(.direct 3135 "snarks::packed_extension_lookup::canonical::mult_gkr::impl::width"),[(.move (.slot 18 40741))]⟩ 12 11⟩,
   ⟨12,[.dead 18,.live 19,.assign (.slot 19 1848) (.binary .eq (.copy (.global 5 533)) (.lit (.uint .usize 0) 533))],.bool (.move (.slot 19 1848)) 13 14⟩,
   ⟨13,[.live 24,.live 25,.live 26,.assign (.slot 26 6398) (.use (.lit (.text "extension degree/packed width") 45550) true),.assign (.slot 25 6396) (.ref .shared (.deref (.slot 26 6398) 1340) (.copy (.metadata (.slot 26 6398) 533)))],.call ⟨(.slot 24 19631),(.direct 1337 "snarks::packed_extension_lookup::error"),[(.move (.slot 25 6396))]⟩ 16 15⟩,
   ⟨14,[.live 20,.live 21,.assign (.slot 21 533) (.use (.copy (.slot 17 533)) true),.assign (.slot 20 1848) (.binary .lt (.move (.slot 21 533)) (.copy (.global 5 533)))],.bool (.move (.slot 20 1848)) 17 18⟩,
   ⟨16,[.dead 25,.assign (.slot 0 66678) (.aggregate (.data 1117 (some 1)) [(.move (.slot 24 19631))]),.dead 24,.dead 26,.dead 22,.dead 20,.dead 19],.jump 19⟩,
   ⟨17,[.dead 21],.jump 13⟩,
   ⟨18,[.dead 21,.live 22,.live 23,.assign (.slot 23 533) (.use (.copy (.slot 17 533)) true)],.call ⟨(.slot 22 1848),(.direct 378 "core::num::impl::is_power_of_two"),[(.move (.slot 23 533))]⟩ 21 20⟩,
   ⟨19,[.dead 17,.dead 13,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 118,.dead 117,.dead 109,.dead 91,.dead 55,.dead 50,.dead 37,.dead 16,.dead 15,.dead 4,.dead 3,.dead 2,.dead 1,.dead 136,.dead 135],.ret⟩,
   ⟨21,[],.bool (.move (.slot 22 1848)) 22 23⟩,
   ⟨22,[.dead 23,.dead 22,.dead 20,.dead 19,.live 27,.live 28,.live 29,.live 30,.live 31,.live 32,.assign (.slot 32 72048) (.ref .shared (.deref (.slot 13 40740) 40730) (.lit (.unit) 603))],.call ⟨(.slot 31 533),(.direct 1721 "snarks::packed_extension_lookup::canonical::mult_gkr::impl::num_vars"),[(.move (.slot 32 72048))]⟩ 25 24⟩,
   ⟨23,[.dead 23],.jump 13⟩,
   ⟨25,[.dead 32,.live 33,.live 34,.live 35,.assign (.slot 35 533) (.use (.copy (.slot 17 533)) true)],.call ⟨(.slot 34 3061),(.direct 501 "core::num::impl::ilog2"),[(.move (.slot 35 533))]⟩ 27 26⟩,
   ⟨27,[.dead 35,.assign (.slot 33 533) (.cast (.scalar .u32 .usize) (.move (.slot 34 3061))),.dead 34],.call ⟨(.slot 30 7779),(.direct 762 "core::num::impl::checked_add"),[(.move (.slot 31 533)),(.move (.slot 33 533))]⟩ 29 28⟩,
   ⟨29,[.dead 33,.dead 31,.live 36,.assign (.slot 36 76425) (.aggregate (.data 1241 none) [])],.call ⟨(.slot 29 72906),(.direct 3137 "core::option::impl::ok_or_else"),[(.move (.slot 30 7779)),(.move (.slot 36 76425))]⟩ 31 30⟩,
   ⟨31,[.dead 36,.dead 30],.call ⟨(.slot 28 72902),(.direct 2904 "core::result::impl::branch"),[(.move (.slot 29 72906))]⟩ 33 32⟩,
   ⟨33,[.dead 29,.assign (.slot 37 1295) (.discriminant (.slot 28 72902))],.switchInt (.move (.slot 37 1295)) [(0,34),(1,35)] 36⟩,
   ⟨34,[.live 40,.assign (.slot 40 533) (.use (.copy (.field (.slot 28 72902) (.adt 1191 (some 0)) 0 533)) true),.assign (.slot 27 533) (.use (.copy (.slot 40 533)) true),.dead 40,.assign (.slot 120 1295) (.discriminant (.slot 28 72902))],.switchInt (.move (.slot 120 1295)) [(1,37)] 37⟩,
   ⟨35,[.live 38,.assign (.slot 38 29092) (.use (.move (.field (.slot 28 72902) (.adt 1191 (some 1)) 0 29092)) true),.live 39,.assign (.slot 39 29092) (.use (.move (.slot 38 29092)) true)],.call ⟨(.slot 0 66678),(.direct 2905 "core::result::impl::from_residual"),[(.move (.slot 39 29092))]⟩ 39 38⟩,
   ⟨36,[.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 118,.dead 117,.dead 109,.dead 91,.dead 55,.dead 50,.dead 37,.dead 16,.dead 15,.dead 4,.dead 3,.dead 2,.dead 1,.dead 136,.dead 135],.abort false⟩,
   ⟨37,[.dead 28,.live 41,.live 42,.live 43,.live 44,.live 45,.live 46,.live 47,.live 48,.live 49,.assign (.slot 49 533) (.use (.copy (.slot 27 533)) true)],.call ⟨(.slot 48 28488),(.direct 764 "core::convert::num::ptr_try_from_impls::impl::try_from"),[(.move (.slot 49 533))]⟩ 41 40⟩,
   ⟨39,[.dead 39,.dead 38,.assign (.slot 129 1295) (.discriminant (.slot 28 72902))],.switchInt (.move (.slot 129 1295)) [(1,42)] 42⟩,
   ⟨41,[.dead 49],.call ⟨(.slot 47 40712),(.direct 2906 "core::result::impl::map_err"),[(.move (.slot 48 28488)),(.lit (.function 2907) 73008)]⟩ 44 43⟩,
   ⟨42,[.dead 28],.jump 45⟩,
   ⟨44,[.dead 48],.call ⟨(.slot 46 40708),(.direct 1035 "core::result::impl::branch"),[(.move (.slot 47 40712))]⟩ 46 32⟩,
   ⟨45,[.dead 27],.jump 19⟩,
   ⟨46,[.assign (.slot 117 1848) (.use (.lit (.bool true) 1848) true),.dead 47,.assign (.slot 50 1295) (.discriminant (.slot 46 40708))],.switchInt (.move (.slot 50 1295)) [(0,47),(1,48)] 36⟩,
   ⟨47,[.live 53,.assign (.slot 53 3061) (.use (.copy (.field (.slot 46 40708) (.adt 625 (some 0)) 0 3061)) true),.assign (.slot 45 3061) (.use (.copy (.slot 53 3061)) true),.dead 53],.call ⟨(.slot 44 7779),(.direct 319 "core::num::impl::checked_shl"),[(.lit (.uint .usize 1) 533),(.move (.slot 45 3061))]⟩ 50 49⟩,
   ⟨48,[.live 51,.assign (.slot 51 29092) (.use (.move (.field (.slot 46 40708) (.adt 625 (some 1)) 0 29092)) true),.live 52,.assign (.slot 52 29092) (.use (.move (.slot 51 29092)) true)],.call ⟨(.slot 0 66678),(.direct 2905 "core::result::impl::from_residual"),[(.move (.slot 52 29092))]⟩ 51 49⟩,
   ⟨50,[.dead 45,.live 54,.assign (.slot 54 76433) (.aggregate (.data 1242 none) [])],.call ⟨(.slot 43 72906),(.direct 3138 "core::option::impl::ok_or_else"),[(.move (.slot 44 7779)),(.move (.slot 54 76433))]⟩ 52 49⟩,
   ⟨51,[.dead 52,.dead 51,.dead 45,.dead 44,.dead 43],.jump 53⟩,
   ⟨52,[.dead 54,.dead 44],.call ⟨(.slot 42 72902),(.direct 2904 "core::result::impl::branch"),[(.move (.slot 43 72906))]⟩ 54 49⟩,
   ⟨53,[.assign (.slot 128 1295) (.discriminant (.slot 46 40708))],.switchInt (.move (.slot 128 1295)) [(1,55)] 55⟩,
   ⟨54,[.dead 43,.assign (.slot 55 1295) (.discriminant (.slot 42 72902))],.switchInt (.move (.slot 55 1295)) [(0,56),(1,57)] 36⟩,
   ⟨55,[.assign (.slot 117 1848) (.use (.lit (.bool false) 1848) true),.dead 46,.dead 42],.jump 58⟩,
   ⟨56,[.live 58,.assign (.slot 58 533) (.use (.copy (.field (.slot 42 72902) (.adt 1191 (some 0)) 0 533)) true),.assign (.slot 41 533) (.use (.copy (.slot 58 533)) true),.dead 58,.assign (.slot 121 1295) (.discriminant (.slot 42 72902))],.switchInt (.move (.slot 121 1295)) [(1,59)] 59⟩,
   ⟨57,[.live 56,.assign (.slot 56 29092) (.use (.move (.field (.slot 42 72902) (.adt 1191 (some 1)) 0 29092)) true),.live 57,.assign (.slot 57 29092) (.use (.move (.slot 56 29092)) true)],.call ⟨(.slot 0 66678),(.direct 2905 "core::result::impl::from_residual"),[(.move (.slot 57 29092))]⟩ 61 60⟩,
   ⟨58,[.dead 41],.jump 45⟩,
   ⟨59,[.assign (.slot 122 1295) (.discriminant (.slot 46 40708))],.switchInt (.move (.slot 122 1295)) [(1,62)] 62⟩,
   ⟨61,[.dead 57,.dead 56,.assign (.slot 127 1295) (.discriminant (.slot 42 72902))],.switchInt (.move (.slot 127 1295)) [(1,53)] 53⟩,
   ⟨62,[.assign (.slot 117 1848) (.use (.lit (.bool false) 1848) true),.dead 46,.dead 42,.live 59,.live 60,.assign (.slot 60 533) (.use (.copy (.slot 27 533)) true),.assign (.slot 59 1848) (.binary .eq (.move (.slot 60 533)) (.lit (.uint .usize 0) 533))],.bool (.move (.slot 59 1848)) 63 64⟩,
   ⟨63,[.dead 60],.jump 65⟩,
   ⟨64,[.dead 60,.live 61,.live 62,.live 63,.assign (.slot 63 76434) (.ref .shared (.deref (.slot 3 76382) 40730) (.lit (.unit) 603))],.call ⟨(.slot 62 533),(.direct 1721 "snarks::packed_extension_lookup::canonical::mult_gkr::impl::num_vars"),[(.move (.slot 63 76434))]⟩ 67 66⟩,
   ⟨65,[.live 83,.live 84,.live 85,.assign (.slot 85 6889) (.use (.lit (.text "incompatible source/helper geometry") 50350) true),.assign (.slot 84 6416) (.ref .shared (.deref (.slot 85 6889) 1340) (.copy (.metadata (.slot 85 6889) 533)))],.call ⟨(.slot 83 19631),(.direct 1337 "snarks::packed_extension_lookup::error"),[(.move (.slot 84 6416))]⟩ 69 68⟩,
   ⟨67,[.dead 63,.live 64,.assign (.slot 64 533) (.use (.copy (.slot 27 533)) true),.assign (.slot 61 1848) (.binary .ne (.move (.slot 62 533)) (.move (.slot 64 533)))],.bool (.move (.slot 61 1848)) 70 71⟩,
   ⟨69,[.dead 84,.assign (.slot 0 66678) (.aggregate (.data 1117 (some 1)) [(.move (.slot 83 19631))]),.dead 83,.dead 85,.dead 76,.dead 72,.dead 69,.dead 65,.dead 61,.dead 59],.jump 58⟩,
   ⟨70,[.dead 64,.dead 62],.jump 65⟩,
   ⟨71,[.dead 64,.dead 62,.live 65,.live 66,.live 67,.assign (.slot 67 40763) (.ref .shared (.deref (.slot 3 76382) 40730) (.lit (.unit) 603))],.call ⟨(.slot 66 533),(.direct 3135 "snarks::packed_extension_lookup::canonical::mult_gkr::impl::width"),[(.move (.slot 67 40763))]⟩ 73 72⟩,
   ⟨73,[.dead 67,.live 68,.assign (.slot 68 533) (.use (.copy (.slot 17 533)) true),.assign (.slot 65 1848) (.binary .ne (.move (.slot 66 533)) (.move (.slot 68 533)))],.bool (.move (.slot 65 1848)) 74 75⟩,
   ⟨74,[.dead 68,.dead 66,.live 69,.live 70,.live 71,.assign (.slot 71 40764) (.ref .shared (.deref (.slot 3 76382) 40730) (.lit (.unit) 603))],.call ⟨(.slot 70 533),(.direct 3135 "snarks::packed_extension_lookup::canonical::mult_gkr::impl::width"),[(.move (.slot 71 40764))]⟩ 77 76⟩,
   ⟨75,[.dead 68,.dead 66],.jump 78⟩,
   ⟨77,[.dead 71,.assign (.slot 69 1848) (.binary .ne (.move (.slot 70 533)) (.copy (.global 5 533)))],.bool (.move (.slot 69 1848)) 79 80⟩,
   ⟨78,[.live 72,.live 73,.live 74,.assign (.slot 74 57625) (.ref .shared (.deref (.slot 2 56840) 28406) (.lit (.unit) 603))],.call ⟨(.slot 73 533),(.direct 2513 "snarks::packed_tuple_lookup::impl::logical_len"),[(.move (.slot 74 57625))]⟩ 82 81⟩,
   ⟨79,[.dead 70],.jump 65⟩,
   ⟨80,[.dead 70],.jump 78⟩,
   ⟨82,[.dead 74,.live 75,.assign (.slot 75 533) (.use (.copy (.slot 41 533)) true),.assign (.slot 72 1848) (.binary .gt (.move (.slot 73 533)) (.move (.slot 75 533)))],.bool (.move (.slot 72 1848)) 83 84⟩,
   ⟨83,[.dead 75,.dead 73],.jump 65⟩,
   ⟨84,[.dead 75,.dead 73,.live 76,.live 77,.live 78,.live 79,.assign (.slot 79 64577) (.ref .shared (.deref (.slot 4 76417) 40771) (.copy (.metadata (.slot 4 76417) 533)))],.call ⟨(.slot 78 54433),(.direct 2370 "core::slice::impl::iter"),[(.move (.slot 79 64577))]⟩ 86 85⟩,
   ⟨86,[.assign (.slot 77 76436) (.ref .twoPhase (.slot 78 54433) (.lit (.unit) 603)),.dead 79,.live 80,.live 81,.assign (.slot 81 40767) (.ref .shared (.deref (.slot 13 40740) 40730) (.lit (.unit) 603)),.live 82,.assign (.slot 82 29863) (.ref .shared (.slot 17 533) (.lit (.unit) 603)),.assign (.slot 80 76448) (.aggregate (.data 1243 none) [(.move (.slot 81 40767)),(.move (.slot 82 29863))]),.dead 82,.dead 81],.call ⟨(.slot 76 1848),(.direct 3139 "core::slice::iter::impl::any"),[(.move (.slot 77 76436)),(.move (.slot 80 76448))]⟩ 88 87⟩,
   ⟨88,[],.bool (.move (.slot 76 1848)) 89 90⟩,
   ⟨89,[.dead 80,.dead 78,.dead 77],.jump 65⟩,
   ⟨90,[.dead 80,.dead 78,.dead 77,.dead 76,.dead 72,.dead 69,.dead 65,.dead 61,.dead 59,.live 86,.live 87,.live 88,.live 89,.live 90,.assign (.slot 90 76449) (.ref .shared (.deref (.slot 4 76417) 40771) (.copy (.metadata (.slot 4 76417) 533)))],.call ⟨(.slot 89 72947),(.direct 3140 "snarks::packed_oracle::oracle_contexts"),[(.move (.slot 90 76449))]⟩ 92 91⟩,
   ⟨92,[.dead 90],.call ⟨(.slot 88 72947),(.direct 3141 "core::result::impl::map_err"),[(.move (.slot 89 72947)),(.lit (.function 1724) 54649)]⟩ 93 32⟩,
   ⟨93,[.dead 89],.call ⟨(.slot 87 72943),(.direct 2911 "core::result::impl::branch"),[(.move (.slot 88 72947))]⟩ 94 32⟩,
   ⟨94,[.dead 88,.assign (.slot 91 1295) (.discriminant (.slot 87 72943))],.switchInt (.move (.slot 91 1295)) [(0,95),(1,96)] 36⟩,
   ⟨95,[.live 94,.assign (.slot 94 28534) (.use (.move (.field (.slot 87 72943) (.adt 1196 (some 0)) 0 28534)) true),.assign (.slot 119 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 86 28534) (.use (.move (.slot 94 28534)) true),.dead 94,.assign (.slot 123 1295) (.discriminant (.slot 87 72943))],.switchInt (.move (.slot 123 1295)) [(0,97)] 97⟩,
   ⟨96,[.live 92,.assign (.slot 92 29092) (.use (.move (.field (.slot 87 72943) (.adt 1196 (some 1)) 0 29092)) true),.live 93,.assign (.slot 93 29092) (.use (.move (.slot 92 29092)) true)],.call ⟨(.slot 0 66678),(.direct 2905 "core::result::impl::from_residual"),[(.move (.slot 93 29092))]⟩ 99 98⟩,
   ⟨97,[.dead 87,.live 95,.live 96,.assign (.slot 96 67432) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 97,.live 98,.live 99,.live 135,.assign (.slot 135 32195) (.aggregate (.array 1335 50) [(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 98) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 120) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 49) 1335)]),.live 136,.assign (.slot 136 73037) (.ref .shared (.slot 135 32195) (.lit (.unit) 603)),.assign (.slot 99 72950) (.use (.move (.slot 136 73037)) true),.assign (.slot 98 72949) (.ref .shared (.deref (.slot 99 72950) 32195) (.lit (.unit) 603)),.assign (.slot 97 21957) (.cast (.unsize 72949 20372 50) (.move (.slot 98 72949))),.dead 98,.live 100,.live 101,.live 102,.live 103,.assign (.slot 103 72973) (.use (.copy (.slot 2 56840)) true),.live 104,.live 105,.live 106,.live 107,.live 108,.assign (.slot 108 76450) (.ref .shared (.deref (.slot 3 76382) 40730) (.lit (.unit) 603))],.call ⟨(.slot 107 40738),(.direct 1037 "snarks::packed_extension_lookup::canonical::mult_gkr::impl::context"),[(.move (.slot 108 76450))]⟩ 101 100⟩,
   ⟨99,[.dead 93,.dead 92,.assign (.slot 126 1295) (.discriminant (.slot 87 72943))],.switchInt (.move (.slot 126 1295)) [(0,102)] 102⟩,
   ⟨101,[.dead 108],.call ⟨(.slot 106 40738),(.direct 2376 "core::result::impl::map_err"),[(.move (.slot 107 40738)),(.lit (.function 1724) 54649)]⟩ 104 100⟩,
   ⟨102,[.dead 87],.jump 105⟩,
   ⟨104,[.dead 107],.call ⟨(.slot 105 40734),(.direct 1038 "core::result::impl::branch"),[(.move (.slot 106 40738))]⟩ 107 100⟩,
   ⟨105,[.assign (.slot 119 1848) (.use (.lit (.bool false) 1848) true),.dead 86],.jump 58⟩,
   ⟨107,[.assign (.slot 118 1848) (.use (.lit (.bool true) 1848) true),.dead 106,.assign (.slot 109 1295) (.discriminant (.slot 105 40734))],.switchInt (.move (.slot 109 1295)) [(0,108),(1,109)] 36⟩,
   ⟨108,[.live 112,.assign (.slot 112 393) (.use (.copy (.field (.slot 105 40734) (.adt 629 (some 0)) 0 393)) true),.assign (.slot 104 393) (.use (.copy (.slot 112 393)) true),.dead 112,.live 113,.assign (.slot 119 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 113 28534) (.use (.move (.slot 86 28534)) true),.assign (.slot 102 72972) (.aggregate (.tuple) [(.move (.slot 103 72973)),(.copy (.global 5 533)),(.move (.slot 104 393)),(.move (.slot 113 28534))]),.dead 113,.dead 104,.dead 103,.assign (.slot 101 72970) (.ref .shared (.slot 102 72972) (.lit (.unit) 603)),.assign (.slot 100 72967) (.ref .shared (.deref (.slot 101 72970) 73039) (.lit (.unit) 603))],.call ⟨(.slot 95 603),(.direct 2912 "helper::transcript::impl::append_message"),[(.move (.slot 96 67432)),(.move (.slot 97 21957)),(.move (.slot 100 72967))]⟩ 111 110⟩,
   ⟨109,[.live 110,.assign (.slot 110 29092) (.use (.move (.field (.slot 105 40734) (.adt 629 (some 1)) 0 29092)) true),.live 111,.assign (.slot 111 29092) (.use (.move (.slot 110 29092)) true)],.call ⟨(.slot 0 66678),(.direct 2905 "core::result::impl::from_residual"),[(.move (.slot 111 29092))]⟩ 113 112⟩,
   ⟨111,[.dead 100,.dead 97,.dead 96],.drop (.slot 102 72972) 3173 115 112⟩,
   ⟨113,[.dead 111,.dead 110,.dead 104,.dead 103,.dead 100,.dead 97,.dead 96,.assign (.slot 125 1295) (.discriminant (.slot 105 40734))],.switchInt (.move (.slot 125 1295)) [(1,116)] 116⟩,
   ⟨115,[.assign (.slot 124 1295) (.discriminant (.slot 105 40734))],.switchInt (.move (.slot 124 1295)) [(1,117)] 117⟩,
   ⟨116,[.assign (.slot 118 1848) (.use (.lit (.bool false) 1848) true),.dead 105,.dead 102,.dead 101,.dead 99,.dead 95],.drop (.slot 86 28534) 1278 105 32⟩,
   ⟨117,[.assign (.slot 118 1848) (.use (.lit (.bool false) 1848) true),.dead 105,.dead 102,.dead 101,.dead 99,.dead 95,.live 114,.live 115,.assign (.slot 115 533) (.use (.copy (.slot 27 533)) true),.live 116,.assign (.slot 116 533) (.use (.copy (.slot 17 533)) true),.assign (.slot 114 44408) (.aggregate (.tuple) [(.move (.slot 115 533)),(.move (.slot 116 533))]),.dead 116,.dead 115,.assign (.slot 0 66678) (.aggregate (.data 1117 (some 0)) [(.move (.slot 114 44408))]),.dead 114,.assign (.slot 119 1848) (.use (.lit (.bool false) 1848) true),.dead 86,.dead 41,.dead 27,.dead 17,.dead 13,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 118,.dead 117,.dead 109,.dead 91,.dead 55,.dead 50,.dead 37,.dead 16,.dead 15,.dead 4,.dead 3,.dead 2,.dead 1,.dead 136,.dead 135],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 8 => .result ⟨4,0,16⟩
  | 19 => .result ⟨4,0,38⟩
  | 90 => .call ⟨1,0,180⟩
  | 97 => .call ⟨2,0,194⟩
  | 108 => .visit ⟨3,0,216⟩
  | 117 => .result ⟨4,0,234⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end stackedBind

namespace helper54
def ullbc : Body :=
  ⟨3140,1,[72947,64718,28534,533,79634,54433,72033,54433,54364,79636,79637,1295,79638,603,45754,45756,393,40734,40738,40742,1295,29092,29092,393,27858,28534,72048,1848,1295,1295,1295],
  [⟨0,[.live 0,.live 11,.live 20,.live 26,.live 27,.live 28,.live 29,.live 30,.assign (.slot 27 1848) (.use (.lit (.bool false) 1848) true),.live 2,.live 3,.live 4,.assign (.slot 4 79634) (.ref .shared (.deref (.slot 1 64718) 40771) (.copy (.metadata (.slot 1 64718) 533)))],.call ⟨(.slot 3 533),(.direct 1713 "core::slice::impl::len"),[(.move (.slot 4 79634))]⟩ 2 1⟩,
   ⟨2,[.dead 4],.call ⟨(.slot 2 28534),(.direct 1275 "alloc::vec::impl::with_capacity"),[(.move (.slot 3 533))]⟩ 4 3⟩,
   ⟨4,[.dead 3,.live 5,.live 6,.assign (.slot 6 72033) (.use (.copy (.slot 1 64718)) true)],.call ⟨(.slot 5 54433),(.direct 3323 "core::slice::iter::impl::into_iter"),[(.move (.slot 6 72033))]⟩ 6 5⟩,
   ⟨6,[.dead 6,.live 7,.assign (.slot 7 54433) (.use (.move (.slot 5 54433)) true)],.jump 9⟩,
   ⟨9,[.live 8,.live 9,.live 10,.assign (.slot 10 79637) (.ref .exclusive (.slot 7 54433) (.lit (.unit) 603)),.assign (.slot 9 79636) (.ref .twoPhase (.deref (.slot 10 79637) 54433) (.lit (.unit) 603))],.call ⟨(.slot 8 54364),(.direct 3324 "core::slice::iter::impl::next"),[(.move (.slot 9 79636))]⟩ 10 5⟩,
   ⟨10,[.dead 9,.assign (.slot 11 1295) (.discriminant (.slot 8 54364))],.switchInt (.move (.slot 11 1295)) [(0,11),(1,12)] 13⟩,
   ⟨11,[.dead 10,.dead 8,.dead 7,.dead 5,.live 25,.assign (.slot 25 28534) (.use (.move (.slot 2 28534)) true),.assign (.slot 0 72947) (.aggregate (.data 1197 (some 0)) [(.move (.slot 25 28534))]),.dead 25,.dead 2,.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 20,.dead 11,.dead 1],.ret⟩,
   ⟨12,[.live 12,.assign (.slot 12 79638) (.use (.copy (.field (.slot 8 54364) (.adt 916 (some 1)) 0 111493)) true),.live 13,.live 14,.assign (.slot 14 45754) (.ref .twoPhase (.slot 2 28534) (.lit (.unit) 603)),.live 15,.live 16,.live 17,.live 18,.live 19,.assign (.slot 26 72048) (.use (.copy (.field (.deref (.slot 12 79638) 40761) (.adt 632 none) 0 76400)) false),.assign (.slot 19 40742) (.ref .shared (.deref (.slot 26 72048) 40730) (.lit (.unit) 603))],.call ⟨(.slot 18 40738),(.direct 1037 "snarks::packed_extension_lookup::canonical::mult_gkr::impl::context"),[(.move (.slot 19 40742))]⟩ 14 5⟩,
   ⟨13,[.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 20,.dead 11,.dead 1],.abort false⟩,
   ⟨14,[.dead 19],.call ⟨(.slot 17 40734),(.direct 1038 "core::result::impl::branch"),[(.move (.slot 18 40738))]⟩ 15 5⟩,
   ⟨15,[.assign (.slot 27 1848) (.use (.lit (.bool true) 1848) true),.dead 18,.assign (.slot 20 1295) (.discriminant (.slot 17 40734))],.switchInt (.move (.slot 20 1295)) [(0,16),(1,17)] 13⟩,
   ⟨16,[.live 23,.assign (.slot 23 393) (.use (.copy (.field (.slot 17 40734) (.adt 629 (some 0)) 0 393)) true),.assign (.slot 16 393) (.use (.copy (.slot 23 393)) true),.dead 23,.live 24,.assign (.slot 24 27858) (.use (.copy (.field (.deref (.slot 12 79638) 40761) (.adt 632 none) 1 45760)) true),.assign (.slot 15 45756) (.aggregate (.tuple) [(.move (.slot 16 393)),(.move (.slot 24 27858))]),.dead 24,.dead 16],.call ⟨(.slot 13 603),(.direct 1276 "alloc::vec::impl::push"),[(.move (.slot 14 45754)),(.move (.slot 15 45756))]⟩ 19 18⟩,
   ⟨17,[.live 21,.assign (.slot 21 29092) (.use (.move (.field (.slot 17 40734) (.adt 629 (some 1)) 0 29092)) true),.live 22,.assign (.slot 22 29092) (.use (.move (.slot 21 29092)) true)],.call ⟨(.slot 0 72947),(.direct 3325 "core::result::impl::from_residual"),[(.move (.slot 22 29092))]⟩ 20 18⟩,
   ⟨19,[.dead 15,.dead 14,.assign (.slot 28 1295) (.discriminant (.slot 17 40734))],.switchInt (.move (.slot 28 1295)) [(1,21)] 21⟩,
   ⟨20,[.dead 22,.dead 21,.dead 16,.dead 15,.dead 14,.assign (.slot 29 1295) (.discriminant (.slot 17 40734))],.switchInt (.move (.slot 29 1295)) [(1,22)] 22⟩,
   ⟨21,[.assign (.slot 27 1848) (.use (.lit (.bool false) 1848) true),.dead 17,.dead 13,.dead 12,.dead 10,.dead 8],.jump 9⟩,
   ⟨22,[.assign (.slot 27 1848) (.use (.lit (.bool false) 1848) true),.dead 17,.dead 13,.dead 12,.dead 10,.dead 8,.dead 7,.dead 5],.drop (.slot 2 28534) 1278 23 7⟩,
   ⟨23,[.dead 2,.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 20,.dead 11,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 11 => .result ⟨2,0,22⟩
  | 12 => .call ⟨1,0,24⟩
  | 23 => .result ⟨2,0,46⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end helper54


end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
