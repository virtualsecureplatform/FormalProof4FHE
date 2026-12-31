module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceUllbcLayout
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBlocksHelpers1

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-joint-surface.py.
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

namespace helper16
def ullbc : Body :=
  ⟨660,2,[7076,18214,6546,7090,17423,44307,44308],
  [⟨0,[.live 0,.live 3,.live 4,.assign (.slot 4 17423) (.ref .shared (.deref (.slot 1 18214) 0) (.lit (.unit) 603)),.live 5,.live 6,.assign (.slot 6 44308) (.ref .shared (.field (.deref (.slot 2 6546) 1368) (.adt 21 none) 1 3122) (.lit (.unit) 603)),.assign (.slot 5 44307) (.ref .shared (.deref (.slot 6 44308) 3122) (.lit (.unit) 603))],.call ⟨(.slot 3 7090),(.direct 99 "snarks::packed_bootstrap_key::canonical::public_oracles"),[(.move (.slot 4 17423)),(.move (.slot 5 44307))]⟩ 2 1⟩,
   ⟨2,[.dead 5,.dead 4],.call ⟨(.slot 0 7076),(.direct 100 "core::result::impl::map_err"),[(.move (.slot 3 7090)),(.lit (.function 101) 9173)]⟩ 4 3⟩,
   ⟨4,[.dead 6,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | 4 => .result ⟨2,0,8⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end helper16

namespace helper17
def ullbc : Body :=
  ⟨661,2,[7076,18214,6546,32224,17423,44310,44311],
  [⟨0,[.live 0,.live 3,.live 4,.assign (.slot 4 17423) (.ref .shared (.deref (.slot 1 18214) 0) (.lit (.unit) 603)),.live 5,.live 6,.assign (.slot 6 44311) (.ref .shared (.field (.deref (.slot 2 6546) 1368) (.adt 21 none) 2 3176) (.lit (.unit) 603)),.assign (.slot 5 44310) (.ref .shared (.deref (.slot 6 44311) 3176) (.lit (.unit) 603))],.call ⟨(.slot 3 32224),(.direct 959 "snarks::packed_key_switch::canonical::public_oracles"),[(.move (.slot 4 17423)),(.move (.slot 5 44310))]⟩ 2 1⟩,
   ⟨2,[.dead 5,.dead 4],.call ⟨(.slot 0 7076),(.direct 1204 "core::result::impl::map_err"),[(.move (.slot 3 32224)),(.lit (.function 147) 10701)]⟩ 4 3⟩,
   ⟨4,[.dead 6,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | 4 => .result ⟨2,0,8⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end helper17

namespace helper18
def ullbc : Body :=
  ⟨750,4,[28079,6378,19370,19372,1848,533,27984,27988,27992,30393,1295,18845,18845,533,1848,533,19439,533,1848,19440,1848,45461,28044,28453,45474,45475,7089,1624,6398,6399,7831,45496,28044,20232,45495,1848,603,45497,6404,45499,45500,45517,45520,45522,45523,7831,3189,533,45524,28044,19465,28044,45526,45527,45528,1295,28065,603,45530,393,18846,18850,17543,17603,1295,18845,18845,393,603,19633,45541,45544,45546,45547,3189,7831,603,10832,1848,1848,1848,1295,1295,1295,1295,1295,1295,26212,97601],
  [⟨0,[.live 0,.live 10,.live 55,.live 64,.live 77,.live 78,.live 79,.live 80,.live 81,.live 82,.live 83,.live 84,.live 85,.live 86,.assign (.slot 80 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 79 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 78 1848) (.use (.lit (.bool false) 1848) true),.live 5,.live 6,.live 7,.live 8,.live 9,.assign (.slot 9 30393) (.ref .shared (.deref (.slot 2 19370) 7558) (.lit (.unit) 603))],.call ⟨(.slot 8 27992),(.direct 741 "sumcheck::packed::impl::validate"),[(.move (.slot 9 30393))]⟩ 2 1⟩,
   ⟨2,[.dead 9],.call ⟨(.slot 7 27988),(.direct 742 "core::result::impl::map_err"),[(.move (.slot 8 27992)),(.lit (.function 743) 28171)]⟩ 4 3⟩,
   ⟨4,[.dead 8],.call ⟨(.slot 6 27984),(.direct 744 "core::result::impl::branch"),[(.move (.slot 7 27988))]⟩ 5 3⟩,
   ⟨5,[.dead 7,.assign (.slot 10 1295) (.discriminant (.slot 6 27984))],.switchInt (.move (.slot 10 1295)) [(0,6),(1,7)] 8⟩,
   ⟨6,[.live 13,.assign (.slot 13 533) (.use (.copy (.field (.slot 6 27984) (.adt 489 (some 0)) 0 533)) true),.assign (.slot 5 533) (.use (.copy (.slot 13 533)) true),.dead 13,.assign (.slot 81 1295) (.discriminant (.slot 6 27984))],.switchInt (.move (.slot 81 1295)) [(1,9)] 9⟩,
   ⟨7,[.live 11,.assign (.slot 11 18845) (.use (.move (.field (.slot 6 27984) (.adt 489 (some 1)) 0 18845)) true),.live 12,.assign (.slot 12 18845) (.use (.move (.slot 11 18845)) true)],.call ⟨(.slot 0 28079),(.direct 1260 "core::result::impl::from_residual"),[(.move (.slot 12 18845))]⟩ 11 10⟩,
   ⟨8,[.dead 86,.dead 85,.dead 84,.dead 83,.dead 82,.dead 81,.dead 80,.dead 79,.dead 78,.dead 77,.dead 64,.dead 55,.dead 10,.dead 4,.dead 3,.dead 2,.dead 1,.dead 88,.dead 87],.abort false⟩,
   ⟨9,[.dead 6,.dead 5,.live 14,.live 15,.live 16,.assign (.slot 16 19439) (.ref .shared (.deref (.slot 3 19372) 7566) (.copy (.metadata (.slot 3 19372) 533)))],.call ⟨(.slot 15 533),(.direct 399 "core::slice::impl::len"),[(.move (.slot 16 19439))]⟩ 13 12⟩,
   ⟨11,[.dead 12,.dead 11,.assign (.slot 84 1295) (.discriminant (.slot 6 27984))],.switchInt (.move (.slot 84 1295)) [(1,14)] 14⟩,
   ⟨13,[.dead 16,.live 17,.assign (.slot 17 533) (.use (.copy (.field (.deref (.slot 2 19370) 7558) (.adt 153 none) 2 533)) true),.assign (.slot 14 1848) (.binary .ne (.move (.slot 15 533)) (.move (.slot 17 533)))],.bool (.move (.slot 14 1848)) 15 16⟩,
   ⟨14,[.dead 6,.dead 5,.dead 86,.dead 85,.dead 84,.dead 83,.dead 82,.dead 81,.dead 80,.dead 79,.dead 78,.dead 77,.dead 64,.dead 55,.dead 10,.dead 4,.dead 3,.dead 2,.dead 1,.dead 88,.dead 87],.ret⟩,
   ⟨15,[.dead 17,.dead 15],.jump 17⟩,
   ⟨16,[.dead 17,.dead 15,.live 18,.live 19,.assign (.slot 19 19440) (.ref .shared (.deref (.slot 3 19372) 7566) (.copy (.metadata (.slot 3 19372) 533)))],.call ⟨(.slot 18 1848),(.direct 736 "core::slice::impl::is_empty"),[(.move (.slot 19 19440))]⟩ 19 18⟩,
   ⟨17,[.live 26,.live 27,.live 28,.live 29,.assign (.slot 29 6399) (.use (.lit (.text "relation source dimensions") 45550) true),.assign (.slot 28 6398) (.ref .shared (.deref (.slot 29 6399) 1340) (.copy (.metadata (.slot 29 6399) 533)))],.call ⟨(.slot 27 1624),(.direct 55 "core::convert::impl::into"),[(.move (.slot 28 6398))]⟩ 21 20⟩,
   ⟨19,[],.bool (.move (.slot 18 1848)) 22 23⟩,
   ⟨21,[.dead 28,.assign (.slot 26 7089) (.aggregate (.data 140 none) [(.move (.slot 27 1624))]),.dead 27,.assign (.slot 0 28079) (.aggregate (.data 497 (some 1)) [(.move (.slot 26 7089))]),.dead 26,.dead 29,.dead 20,.dead 18,.dead 14,.dead 86,.dead 85,.dead 84,.dead 83,.dead 82,.dead 81,.dead 80,.dead 79,.dead 78,.dead 77,.dead 64,.dead 55,.dead 10,.dead 4,.dead 3,.dead 2,.dead 1,.dead 88,.dead 87],.ret⟩,
   ⟨22,[.dead 19],.jump 17⟩,
   ⟨23,[.dead 19,.live 20,.live 21,.live 22,.live 23,.assign (.slot 23 28453) (.ref .shared (.deref (.slot 3 19372) 7566) (.copy (.metadata (.slot 3 19372) 533)))],.call ⟨(.slot 22 28044),(.direct 746 "core::slice::impl::iter"),[(.move (.slot 23 28453))]⟩ 25 24⟩,
   ⟨25,[.assign (.slot 21 45461) (.ref .twoPhase (.slot 22 28044) (.lit (.unit) 603)),.dead 23,.live 24,.live 25,.assign (.slot 25 45475) (.ref .shared (.deref (.slot 2 19370) 7558) (.lit (.unit) 603)),.assign (.slot 24 45474) (.aggregate (.data 698 none) [(.move (.slot 25 45475))]),.dead 25],.call ⟨(.slot 20 1848),(.direct 1261 "core::slice::iter::impl::any"),[(.move (.slot 21 45461)),(.move (.slot 24 45474))]⟩ 27 26⟩,
   ⟨27,[],.bool (.move (.slot 20 1848)) 28 29⟩,
   ⟨28,[.dead 24,.dead 22,.dead 21],.jump 17⟩,
   ⟨29,[.dead 24,.dead 22,.dead 21,.dead 20,.dead 18,.dead 14,.live 30,.live 31,.live 32,.live 33,.assign (.slot 33 20232) (.ref .shared (.deref (.slot 3 19372) 7566) (.copy (.metadata (.slot 3 19372) 533)))],.call ⟨(.slot 32 28044),(.direct 746 "core::slice::impl::iter"),[(.move (.slot 33 20232))]⟩ 31 30⟩,
   ⟨31,[.dead 33,.live 34,.assign (.slot 34 45495) (.aggregate (.data 700 none) [])],.call ⟨(.slot 31 45496),(.direct 1262 "core::iter::traits::iterator::Iterator::map"),[(.move (.slot 32 28044)),(.move (.slot 34 45495))]⟩ 33 32⟩,
   ⟨33,[.dead 34,.dead 32,.assign (.slot 80 1848) (.use (.lit (.bool true) 1848) true)],.call ⟨(.slot 30 7831),(.direct 1263 "core::iter::traits::iterator::Iterator::collect"),[(.move (.slot 31 45496))]⟩ 35 34⟩,
   ⟨35,[.dead 31,.live 35,.assign (.slot 35 1848) (.use (.copy (.slot 4 1848)) true)],.bool (.move (.slot 35 1848)) 36 37⟩,
   ⟨36,[.live 36,.live 37,.assign (.slot 37 45497) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 38,.live 39,.live 40,.live 87,.assign (.slot 87 26212) (.aggregate (.array 1335 29) [(.lit (.uint .u8 72) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 66) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 49) 1335)]),.live 88,.assign (.slot 88 97601) (.ref .shared (.slot 87 26212) (.lit (.unit) 603)),.assign (.slot 40 45500) (.use (.move (.slot 88 97601)) true),.assign (.slot 39 45499) (.ref .shared (.deref (.slot 40 45500) 26212) (.lit (.unit) 603)),.assign (.slot 38 6404) (.cast (.unsize 45499 45571 29) (.move (.slot 39 45499))),.dead 39,.live 41,.live 42,.live 43,.live 44,.assign (.slot 44 45523) (.use (.copy (.slot 2 19370)) true),.live 45,.assign (.slot 80 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 45 7831) (.use (.move (.slot 30 7831)) true),.assign (.slot 43 45522) (.aggregate (.tuple) [(.move (.slot 44 45523)),(.move (.slot 45 7831))]),.dead 45,.dead 44,.assign (.slot 42 45520) (.ref .shared (.slot 43 45522) (.lit (.unit) 603)),.assign (.slot 41 45517) (.ref .shared (.deref (.slot 42 45520) 109389) (.lit (.unit) 603))],.call ⟨(.slot 36 603),(.direct 1264 "helper::transcript::impl::append_message"),[(.move (.slot 37 45497)),(.move (.slot 38 6404)),(.move (.slot 41 45517))]⟩ 39 38⟩,
   ⟨37,[.live 46,.live 47,.live 48,.assign (.slot 48 45524) (.ref .shared (.deref (.slot 3 19372) 7566) (.copy (.metadata (.slot 3 19372) 533)))],.call ⟨(.slot 47 533),(.direct 399 "core::slice::impl::len"),[(.move (.slot 48 45524))]⟩ 41 40⟩,
   ⟨39,[.dead 41,.dead 38,.dead 37],.drop (.slot 43 45522) 1894 43 40⟩,
   ⟨41,[.dead 48],.call ⟨(.slot 46 3189),(.direct 721 "alloc::vec::impl::with_capacity"),[(.move (.slot 47 533))]⟩ 45 40⟩,
   ⟨43,[.dead 43,.dead 42,.dead 40,.dead 36],.jump 46⟩,
   ⟨45,[.assign (.slot 79 1848) (.use (.lit (.bool true) 1848) true),.dead 47,.live 49,.live 50,.assign (.slot 50 19465) (.use (.copy (.slot 3 19372)) true)],.call ⟨(.slot 49 28044),(.direct 1265 "core::slice::iter::impl::into_iter"),[(.move (.slot 50 19465))]⟩ 49 48⟩,
   ⟨46,[.dead 35,.live 76,.assign (.slot 76 603) (.aggregate (.tuple) []),.assign (.slot 0 28079) (.aggregate (.data 497 (some 0)) [(.move (.slot 76 603))]),.dead 76,.assign (.slot 80 1848) (.use (.lit (.bool false) 1848) true),.dead 30,.dead 86,.dead 85,.dead 84,.dead 83,.dead 82,.dead 81,.dead 80,.dead 79,.dead 78,.dead 77,.dead 64,.dead 55,.dead 10,.dead 4,.dead 3,.dead 2,.dead 1,.dead 88,.dead 87],.ret⟩,
   ⟨49,[.dead 50,.live 51,.assign (.slot 51 28044) (.use (.move (.slot 49 28044)) true)],.jump 51⟩,
   ⟨51,[.live 52,.live 53,.live 54,.assign (.slot 54 45528) (.ref .exclusive (.slot 51 28044) (.lit (.unit) 603)),.assign (.slot 53 45527) (.ref .twoPhase (.deref (.slot 54 45528) 28044) (.lit (.unit) 603))],.call ⟨(.slot 52 45526),(.direct 1266 "core::slice::iter::impl::next"),[(.move (.slot 53 45527))]⟩ 53 48⟩,
   ⟨53,[.dead 53,.assign (.slot 55 1295) (.discriminant (.slot 52 45526))],.switchInt (.move (.slot 55 1295)) [(0,54),(1,55)] 8⟩,
   ⟨54,[.dead 54,.dead 52,.dead 51,.dead 49,.live 68,.live 69,.assign (.slot 69 19633) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 70,.live 71,.live 72,.live 73,.assign (.slot 73 45547) (.use (.copy (.slot 2 19370)) true),.live 74,.assign (.slot 79 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 74 3189) (.use (.move (.slot 46 3189)) true),.live 75,.assign (.slot 80 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 75 7831) (.use (.move (.slot 30 7831)) true),.assign (.slot 72 45546) (.aggregate (.tuple) [(.move (.slot 73 45547)),(.move (.slot 74 3189)),(.move (.slot 75 7831))]),.dead 75,.dead 74,.dead 73,.assign (.slot 71 45544) (.ref .shared (.slot 72 45546) (.lit (.unit) 603)),.assign (.slot 70 45541) (.ref .shared (.deref (.slot 71 45544) 109391) (.lit (.unit) 603))],.call ⟨(.slot 68 603),(.direct 1267 "helper::transcript::impl::append_message"),[(.move (.slot 69 19633)),(.copy (.global 160 6376)),(.move (.slot 70 45541))]⟩ 57 56⟩,
   ⟨55,[.live 56,.assign (.slot 56 28065) (.use (.copy (.field (.slot 52 45526) (.adt 701 (some 1)) 0 109392)) true),.live 57,.live 58,.assign (.slot 58 45530) (.ref .twoPhase (.slot 46 3189) (.lit (.unit) 603)),.live 59,.live 60,.live 61,.live 62,.live 63,.assign (.slot 77 10832) (.use (.copy (.field (.deref (.slot 56 28065) 7049) (.adt 136 none) 0 17673)) false),.assign (.slot 63 17603) (.ref .shared (.deref (.slot 77 10832) 0) (.lit (.unit) 603))],.call ⟨(.slot 62 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 63 17603))]⟩ 58 48⟩,
   ⟨57,[.dead 70,.dead 69],.drop (.slot 72 45546) 1898 60 48⟩,
   ⟨58,[.dead 63],.call ⟨(.slot 61 18850),(.direct 737 "core::result::impl::map_err"),[(.move (.slot 62 17543)),(.lit (.function 738) 28134)]⟩ 61 48⟩,
   ⟨60,[.dead 72,.dead 71,.dead 68,.assign (.slot 79 1848) (.use (.lit (.bool false) 1848) true),.dead 46],.jump 46⟩,
   ⟨61,[.dead 62],.call ⟨(.slot 60 18846),(.direct 351 "core::result::impl::branch"),[(.move (.slot 61 18850))]⟩ 62 48⟩,
   ⟨62,[.assign (.slot 78 1848) (.use (.lit (.bool true) 1848) true),.dead 61,.assign (.slot 64 1295) (.discriminant (.slot 60 18846))],.switchInt (.move (.slot 64 1295)) [(0,63),(1,64)] 8⟩,
   ⟨63,[.live 67,.assign (.slot 67 393) (.use (.copy (.field (.slot 60 18846) (.adt 304 (some 0)) 0 393)) true),.assign (.slot 59 393) (.use (.copy (.slot 67 393)) true),.dead 67],.call ⟨(.slot 57 603),(.direct 725 "alloc::vec::impl::push"),[(.move (.slot 58 45530)),(.move (.slot 59 393))]⟩ 66 65⟩,
   ⟨64,[.live 65,.assign (.slot 65 18845) (.use (.move (.field (.slot 60 18846) (.adt 304 (some 1)) 0 18845)) true),.live 66,.assign (.slot 66 18845) (.use (.move (.slot 65 18845)) true)],.call ⟨(.slot 0 28079),(.direct 1260 "core::result::impl::from_residual"),[(.move (.slot 66 18845))]⟩ 67 65⟩,
   ⟨66,[.dead 59,.dead 58,.assign (.slot 82 1295) (.discriminant (.slot 60 18846))],.switchInt (.move (.slot 82 1295)) [(1,68)] 68⟩,
   ⟨67,[.dead 66,.dead 65,.dead 59,.dead 58,.assign (.slot 83 1295) (.discriminant (.slot 60 18846))],.switchInt (.move (.slot 83 1295)) [(1,69)] 69⟩,
   ⟨68,[.assign (.slot 78 1848) (.use (.lit (.bool false) 1848) true),.dead 60,.dead 57,.dead 56,.dead 54,.dead 52],.jump 51⟩,
   ⟨69,[.assign (.slot 78 1848) (.use (.lit (.bool false) 1848) true),.dead 60,.dead 57,.dead 56,.dead 54,.dead 52,.dead 51,.dead 49],.drop (.slot 46 3189) 1235 70 40⟩,
   ⟨70,[.assign (.slot 79 1848) (.use (.lit (.bool false) 1848) true),.dead 46,.dead 35],.drop (.slot 30 7831) 439 71 3⟩,
   ⟨71,[.assign (.slot 80 1848) (.use (.lit (.bool false) 1848) true),.dead 30,.dead 86,.dead 85,.dead 84,.dead 83,.dead 82,.dead 81,.dead 80,.dead 79,.dead 78,.dead 77,.dead 64,.dead 55,.dead 10,.dead 4,.dead 3,.dead 2,.dead 1,.dead 88,.dead 87],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 14 => .result ⟨4,0,28⟩
  | 21 => .result ⟨4,0,42⟩
  | 36 => .visit ⟨1,0,72⟩
  | 46 => .result ⟨4,0,92⟩
  | 54 => .visit ⟨2,0,108⟩
  | 55 => .call ⟨3,0,110⟩
  | 71 => .result ⟨4,0,142⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end helper18

namespace helper19
def ullbc : Body :=
  ⟨770,1,[28551,28959,28534,533,20966,28044,20967,28044,45526,45750,45751,1295,26316,603,45754,45756,393,27667,17543,6495,1295,27666,27666,393,27858,28534,6497,1848,1295,1295,1295],
  [⟨0,[.live 0,.live 11,.live 20,.live 26,.live 27,.live 28,.live 29,.live 30,.assign (.slot 27 1848) (.use (.lit (.bool false) 1848) true),.live 2,.live 3,.live 4,.assign (.slot 4 20966) (.ref .shared (.deref (.slot 1 28959) 7566) (.copy (.metadata (.slot 1 28959) 533)))],.call ⟨(.slot 3 533),(.direct 399 "core::slice::impl::len"),[(.move (.slot 4 20966))]⟩ 2 1⟩,
   ⟨2,[.dead 4],.call ⟨(.slot 2 28534),(.direct 1275 "alloc::vec::impl::with_capacity"),[(.move (.slot 3 533))]⟩ 4 3⟩,
   ⟨4,[.dead 3,.live 5,.live 6,.assign (.slot 6 20967) (.use (.copy (.slot 1 28959)) true)],.call ⟨(.slot 5 28044),(.direct 1265 "core::slice::iter::impl::into_iter"),[(.move (.slot 6 20967))]⟩ 6 5⟩,
   ⟨6,[.dead 6,.live 7,.assign (.slot 7 28044) (.use (.move (.slot 5 28044)) true)],.jump 9⟩,
   ⟨9,[.live 8,.live 9,.live 10,.assign (.slot 10 45751) (.ref .exclusive (.slot 7 28044) (.lit (.unit) 603)),.assign (.slot 9 45750) (.ref .twoPhase (.deref (.slot 10 45751) 28044) (.lit (.unit) 603))],.call ⟨(.slot 8 45526),(.direct 1266 "core::slice::iter::impl::next"),[(.move (.slot 9 45750))]⟩ 10 5⟩,
   ⟨10,[.dead 9,.assign (.slot 11 1295) (.discriminant (.slot 8 45526))],.switchInt (.move (.slot 11 1295)) [(0,11),(1,12)] 13⟩,
   ⟨11,[.dead 10,.dead 8,.dead 7,.dead 5,.live 25,.assign (.slot 25 28534) (.use (.move (.slot 2 28534)) true),.assign (.slot 0 28551) (.aggregate (.data 513 (some 0)) [(.move (.slot 25 28534))]),.dead 25,.dead 2,.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 20,.dead 11,.dead 1],.ret⟩,
   ⟨12,[.live 12,.assign (.slot 12 26316) (.use (.copy (.field (.slot 8 45526) (.adt 701 (some 1)) 0 109394)) true),.live 13,.live 14,.assign (.slot 14 45754) (.ref .twoPhase (.slot 2 28534) (.lit (.unit) 603)),.live 15,.live 16,.live 17,.live 18,.live 19,.assign (.slot 26 6497) (.use (.copy (.field (.deref (.slot 12 26316) 7049) (.adt 136 none) 0 6506)) false),.assign (.slot 19 6495) (.ref .shared (.deref (.slot 26 6497) 0) (.lit (.unit) 603))],.call ⟨(.slot 18 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 19 6495))]⟩ 14 5⟩,
   ⟨13,[.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 20,.dead 11,.dead 1],.abort false⟩,
   ⟨14,[.dead 19],.call ⟨(.slot 17 27667),(.direct 724 "core::result::impl::branch"),[(.move (.slot 18 17543))]⟩ 15 5⟩,
   ⟨15,[.assign (.slot 27 1848) (.use (.lit (.bool true) 1848) true),.dead 18,.assign (.slot 20 1295) (.discriminant (.slot 17 27667))],.switchInt (.move (.slot 20 1295)) [(0,16),(1,17)] 13⟩,
   ⟨16,[.live 23,.assign (.slot 23 393) (.use (.copy (.field (.slot 17 27667) (.adt 485 (some 0)) 0 393)) true),.assign (.slot 16 393) (.use (.copy (.slot 23 393)) true),.dead 23,.live 24,.assign (.slot 24 27858) (.use (.copy (.field (.deref (.slot 12 26316) 7049) (.adt 136 none) 1 45760)) true),.assign (.slot 15 45756) (.aggregate (.tuple) [(.move (.slot 16 393)),(.move (.slot 24 27858))]),.dead 24,.dead 16],.call ⟨(.slot 13 603),(.direct 1276 "alloc::vec::impl::push"),[(.move (.slot 14 45754)),(.move (.slot 15 45756))]⟩ 19 18⟩,
   ⟨17,[.live 21,.assign (.slot 21 27666) (.use (.move (.field (.slot 17 27667) (.adt 485 (some 1)) 0 27666)) true),.live 22,.assign (.slot 22 27666) (.use (.move (.slot 21 27666)) true)],.call ⟨(.slot 0 28551),(.direct 1277 "core::result::impl::from_residual"),[(.move (.slot 22 27666))]⟩ 20 18⟩,
   ⟨19,[.dead 15,.dead 14,.assign (.slot 28 1295) (.discriminant (.slot 17 27667))],.switchInt (.move (.slot 28 1295)) [(1,21)] 21⟩,
   ⟨20,[.dead 22,.dead 21,.dead 16,.dead 15,.dead 14,.assign (.slot 29 1295) (.discriminant (.slot 17 27667))],.switchInt (.move (.slot 29 1295)) [(1,22)] 22⟩,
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
end helper19

namespace helper20
def ullbc : Body :=
  ⟨944,1,[8047,53305,393,53407,53411,17543,18102,1295,32114,32114,393,17519,53413,6486,6487,6488,6489,17519,17529,53415,53416,1295,6493,1848,1850,393,53407,53411,17543,6496,1295,32114,32114,393,1852,8046,22265,22266,603,6503,6504,6505,6506,1848,1295,1295,1295,1295,1295,1295,1295],
  [⟨0,[.live 0,.live 7,.live 21,.live 30,.live 39,.live 40,.live 41,.live 42,.live 43,.live 44,.live 45,.live 46,.live 47,.live 48,.live 49,.live 50,.assign (.slot 43 1848) (.use (.lit (.bool false) 1848) true),.live 2,.live 3,.live 4,.live 5,.live 6,.assign (.slot 39 6503) (.use (.copy (.field (.deref (.slot 1 53305) 3914) (.adt 91 none) 0 6507)) false),.assign (.slot 6 18102) (.ref .shared (.deref (.slot 39 6503) 0) (.lit (.unit) 603))],.call ⟨(.slot 5 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 6 18102))]⟩ 2 1⟩,
   ⟨2,[.dead 6],.call ⟨(.slot 4 53411),(.direct 1643 "core::result::impl::map_err"),[(.move (.slot 5 17543)),(.lit (.function 952) 32664)]⟩ 4 3⟩,
   ⟨4,[.dead 5],.call ⟨(.slot 3 53407),(.direct 1644 "core::result::impl::branch"),[(.move (.slot 4 53411))]⟩ 5 3⟩,
   ⟨5,[.dead 4,.assign (.slot 7 1295) (.discriminant (.slot 3 53407))],.switchInt (.move (.slot 7 1295)) [(0,6),(1,7)] 8⟩,
   ⟨6,[.live 10,.assign (.slot 10 393) (.use (.copy (.field (.slot 3 53407) (.adt 898 (some 0)) 0 393)) true),.assign (.slot 2 393) (.use (.copy (.slot 10 393)) true),.dead 10,.assign (.slot 44 1295) (.discriminant (.slot 3 53407))],.switchInt (.move (.slot 44 1295)) [(1,9)] 9⟩,
   ⟨7,[.live 8,.assign (.slot 8 32114) (.use (.move (.field (.slot 3 53407) (.adt 898 (some 1)) 0 32114)) true),.live 9,.assign (.slot 9 32114) (.use (.move (.slot 8 32114)) true)],.call ⟨(.slot 0 8047),(.direct 943 "core::result::impl::from_residual"),[(.move (.slot 9 32114))]⟩ 11 10⟩,
   ⟨8,[.dead 50,.dead 49,.dead 48,.dead 47,.dead 46,.dead 45,.dead 44,.dead 43,.dead 42,.dead 41,.dead 40,.dead 39,.dead 30,.dead 21,.dead 7,.dead 1],.abort false⟩,
   ⟨9,[.dead 3,.live 11,.live 12,.live 13,.assign (.slot 13 6486) (.use (.copy (.field (.deref (.slot 1 53305) 3914) (.adt 91 none) 1 6510)) true),.live 14,.assign (.slot 40 6504) (.use (.copy (.field (.deref (.slot 1 53305) 3914) (.adt 91 none) 2 6511)) false),.assign (.slot 14 6487) (.ref .shared (.deref (.slot 40 6504) 0) (.lit (.unit) 603)),.live 15,.assign (.slot 41 6505) (.use (.copy (.field (.deref (.slot 1 53305) 3914) (.adt 91 none) 3 6512)) false),.assign (.slot 15 6488) (.ref .shared (.deref (.slot 41 6505) 0) (.lit (.unit) 603)),.live 16,.assign (.slot 42 6506) (.use (.copy (.field (.deref (.slot 1 53305) 3914) (.adt 91 none) 4 6513)) false),.assign (.slot 16 6489) (.ref .shared (.deref (.slot 42 6506) 0) (.lit (.unit) 603)),.assign (.slot 12 53413) (.aggregate (.array 6514 4) [(.move (.slot 13 6486)),(.move (.slot 14 6487)),(.move (.slot 15 6488)),(.move (.slot 16 6489))]),.dead 16,.dead 15,.dead 14,.dead 13],.call ⟨(.slot 11 17519),(.direct 295 "core::array::iter::impl::into_iter"),[(.move (.slot 12 53413))]⟩ 13 12⟩,
   ⟨11,[.dead 9,.dead 8,.assign (.slot 48 1295) (.discriminant (.slot 3 53407))],.switchInt (.move (.slot 48 1295)) [(1,14)] 14⟩,
   ⟨13,[.dead 12,.live 17,.assign (.slot 17 17519) (.use (.move (.slot 11 17519)) true)],.jump 15⟩,
   ⟨14,[.dead 3],.jump 16⟩,
   ⟨15,[.live 18,.live 19,.live 20,.assign (.slot 20 53416) (.ref .exclusive (.slot 17 17519) (.lit (.unit) 603)),.assign (.slot 19 53415) (.ref .twoPhase (.deref (.slot 20 53416) 17519) (.lit (.unit) 603))],.call ⟨(.slot 18 17529),(.direct 296 "core::array::iter::impl::next"),[(.move (.slot 19 53415))]⟩ 18 17⟩,
   ⟨16,[.dead 2,.dead 50,.dead 49,.dead 48,.dead 47,.dead 46,.dead 45,.dead 44,.dead 43,.dead 42,.dead 41,.dead 40,.dead 39,.dead 30,.dead 21,.dead 7,.dead 1],.ret⟩,
   ⟨18,[.dead 19,.assign (.slot 21 1295) (.discriminant (.slot 18 17529))],.switchInt (.move (.slot 21 1295)) [(0,20),(1,21)] 8⟩,
   ⟨20,[.dead 20,.dead 18],.drop (.slot 17 17519) 658 22 3⟩,
   ⟨21,[.live 22,.assign (.slot 22 6493) (.use (.copy (.field (.slot 18 17529) (.adt 276 (some 1)) 0 18643)) true),.live 23,.live 24,.live 25,.live 26,.live 27,.live 28,.live 29,.assign (.slot 29 6496) (.ref .shared (.deref (.slot 22 6493) 0) (.lit (.unit) 603))],.call ⟨(.slot 28 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 29 6496))]⟩ 23 17⟩,
   ⟨22,[.dead 17,.dead 11,.live 38,.assign (.slot 38 603) (.aggregate (.tuple) []),.assign (.slot 0 8047) (.aggregate (.data 182 (some 0)) [(.move (.slot 38 603))]),.dead 38,.dead 2,.dead 50,.dead 49,.dead 48,.dead 47,.dead 46,.dead 45,.dead 44,.dead 43,.dead 42,.dead 41,.dead 40,.dead 39,.dead 30,.dead 21,.dead 7,.dead 1],.ret⟩,
   ⟨23,[.dead 29],.call ⟨(.slot 27 53411),(.direct 1643 "core::result::impl::map_err"),[(.move (.slot 28 17543)),(.lit (.function 952) 32664)]⟩ 24 17⟩,
   ⟨24,[.dead 28],.call ⟨(.slot 26 53407),(.direct 1644 "core::result::impl::branch"),[(.move (.slot 27 53411))]⟩ 25 17⟩,
   ⟨25,[.assign (.slot 43 1848) (.use (.lit (.bool true) 1848) true),.dead 27,.assign (.slot 30 1295) (.discriminant (.slot 26 53407))],.switchInt (.move (.slot 30 1295)) [(0,26),(1,27)] 8⟩,
   ⟨26,[.live 33,.assign (.slot 33 393) (.use (.copy (.field (.slot 26 53407) (.adt 898 (some 0)) 0 393)) true),.assign (.slot 25 393) (.use (.copy (.slot 33 393)) true),.dead 33,.assign (.slot 24 1850) (.ref .shared (.slot 25 393) (.lit (.unit) 603)),.live 34,.assign (.slot 34 1852) (.ref .shared (.slot 2 393) (.lit (.unit) 603))],.call ⟨(.slot 23 1848),(.direct 15 "core::cmp::PartialEq::ne"),[(.move (.slot 24 1850)),(.move (.slot 34 1852))]⟩ 29 28⟩,
   ⟨27,[.live 31,.assign (.slot 31 32114) (.use (.move (.field (.slot 26 53407) (.adt 898 (some 1)) 0 32114)) true),.live 32,.assign (.slot 32 32114) (.use (.move (.slot 31 32114)) true)],.call ⟨(.slot 0 8047),(.direct 943 "core::result::impl::from_residual"),[(.move (.slot 32 32114))]⟩ 30 28⟩,
   ⟨29,[],.bool (.move (.slot 23 1848)) 31 32⟩,
   ⟨30,[.dead 32,.dead 31,.assign (.slot 47 1295) (.discriminant (.slot 26 53407))],.switchInt (.move (.slot 47 1295)) [(1,33)] 33⟩,
   ⟨31,[.dead 34,.assign (.slot 45 1295) (.discriminant (.slot 26 53407))],.switchInt (.move (.slot 45 1295)) [(1,34)] 34⟩,
   ⟨32,[.dead 34,.assign (.slot 46 1295) (.discriminant (.slot 26 53407))],.switchInt (.move (.slot 46 1295)) [(1,35)] 35⟩,
   ⟨33,[.assign (.slot 43 1848) (.use (.lit (.bool false) 1848) true),.dead 26,.dead 25,.dead 24],.jump 36⟩,
   ⟨34,[.assign (.slot 43 1848) (.use (.lit (.bool false) 1848) true),.dead 26,.dead 25,.dead 24,.live 35,.live 36,.live 37,.assign (.slot 37 22266) (.use (.lit (.text "deferred Role-2 key-switch opening requires uniform Role-2 PCS context") 1992) true),.assign (.slot 36 22265) (.ref .shared (.deref (.slot 37 22266) 1340) (.copy (.metadata (.slot 37 22266) 533)))],.call ⟨(.slot 35 8046),(.direct 949 "snarks::packed_key_switch::error"),[(.move (.slot 36 22265))]⟩ 37 17⟩,
   ⟨35,[.assign (.slot 43 1848) (.use (.lit (.bool false) 1848) true),.dead 26,.dead 25,.dead 24,.dead 23,.dead 22,.dead 20,.dead 18],.jump 15⟩,
   ⟨36,[.dead 23,.dead 22,.dead 20,.dead 18],.drop (.slot 17 17519) 658 38 3⟩,
   ⟨37,[.dead 36,.assign (.slot 0 8047) (.aggregate (.data 182 (some 1)) [(.move (.slot 35 8046))]),.dead 35,.dead 37],.jump 36⟩,
   ⟨38,[.dead 17,.dead 11],.jump 16⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | 16 => .result ⟨3,0,32⟩
  | 21 => .call ⟨2,0,42⟩
  | 22 => .result ⟨3,0,44⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end helper20

namespace inputBind
def ullbc : Body :=
  ⟨946,7,[8047,6378,21445,21447,18508,15520,457,53440,32125,8047,53441,53442,18504,18522,1295,32114,32114,603,533,32139,32143,53444,1295,32114,32114,533,1848,533,28967,533,533,8046,22265,22266,3189,41493,41497,18623,53449,53454,53456,53457,6517,17591,18643,18135,18136,17600,1295,32114,32114,3189,603,6937,6939,53459,53460,53473,53477,53479,53480,3189,23677,23678,457,53481,603,21775,18660,22399,17657,17658,17659,1848,1295,1295,1295,1295,1295,1295,1295,1295,1295,29340,97794],
  [⟨0,[.live 0,.live 14,.live 22,.live 48,.live 67,.live 68,.live 69,.live 70,.live 71,.live 72,.live 73,.live 74,.live 75,.live 76,.live 77,.live 78,.live 79,.live 80,.live 81,.live 82,.assign (.slot 73 1848) (.use (.lit (.bool false) 1848) true),.live 8,.live 9,.live 10,.assign (.slot 10 53441) (.ref .shared (.deref (.slot 2 21445) 3914) (.lit (.unit) 603)),.live 11,.assign (.slot 11 53442) (.ref .shared (.deref (.slot 3 21447) 3176) (.lit (.unit) 603)),.live 12,.assign (.slot 12 18504) (.ref .shared (.deref (.slot 4 18508) 1371) (.copy (.metadata (.slot 4 18508) 533))),.live 13,.assign (.slot 13 18522) (.ref .shared (.deref (.slot 5 15520) 1371) (.copy (.metadata (.slot 5 15520) 533)))],.call ⟨(.slot 9 8047),(.direct 1079 "snarks::packed_key_switch::canonical::protocol::preflight"),[(.move (.slot 10 53441)),(.move (.slot 11 53442)),(.move (.slot 12 18504)),(.move (.slot 13 18522))]⟩ 2 1⟩,
   ⟨2,[.dead 13,.dead 12,.dead 11,.dead 10],.call ⟨(.slot 8 32125),(.direct 945 "core::result::impl::branch"),[(.move (.slot 9 8047))]⟩ 4 3⟩,
   ⟨4,[.dead 9,.assign (.slot 14 1295) (.discriminant (.slot 8 32125))],.switchInt (.move (.slot 14 1295)) [(0,5),(1,6)] 7⟩,
   ⟨5,[.live 17,.assign (.slot 17 603) (.use (.copy (.field (.slot 8 32125) (.adt 585 (some 0)) 0 603)) true),.dead 17,.assign (.slot 74 1295) (.discriminant (.slot 8 32125))],.switchInt (.move (.slot 74 1295)) [(1,8)] 8⟩,
   ⟨6,[.live 15,.assign (.slot 15 32114) (.use (.move (.field (.slot 8 32125) (.adt 585 (some 1)) 0 32114)) true),.live 16,.assign (.slot 16 32114) (.use (.move (.slot 15 32114)) true)],.call ⟨(.slot 0 8047),(.direct 943 "core::result::impl::from_residual"),[(.move (.slot 16 32114))]⟩ 10 9⟩,
   ⟨7,[.dead 82,.dead 81,.dead 80,.dead 79,.dead 78,.dead 77,.dead 76,.dead 75,.dead 74,.dead 73,.dead 72,.dead 71,.dead 70,.dead 69,.dead 68,.dead 67,.dead 48,.dead 22,.dead 14,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 84,.dead 83],.abort false⟩,
   ⟨8,[.dead 8,.live 18,.live 19,.live 20,.live 21,.assign (.slot 21 53444) (.ref .shared (.field (.deref (.slot 3 21447) 3176) (.adt 68 none) 0 14213) (.lit (.unit) 603))],.call ⟨(.slot 20 32143),(.direct 947 "snarks::packed_key_switch::impl::digits"),[(.move (.slot 21 53444))]⟩ 12 11⟩,
   ⟨10,[.dead 16,.dead 15,.assign (.slot 79 1295) (.discriminant (.slot 8 32125))],.switchInt (.move (.slot 79 1295)) [(1,13)] 13⟩,
   ⟨12,[.dead 21],.call ⟨(.slot 19 32139),(.direct 948 "core::result::impl::branch"),[(.move (.slot 20 32143))]⟩ 14 3⟩,
   ⟨13,[.dead 8,.dead 82,.dead 81,.dead 80,.dead 79,.dead 78,.dead 77,.dead 76,.dead 75,.dead 74,.dead 73,.dead 72,.dead 71,.dead 70,.dead 69,.dead 68,.dead 67,.dead 48,.dead 22,.dead 14,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 84,.dead 83],.ret⟩,
   ⟨14,[.dead 20,.assign (.slot 22 1295) (.discriminant (.slot 19 32139))],.switchInt (.move (.slot 22 1295)) [(0,15),(1,16)] 7⟩,
   ⟨15,[.live 25,.assign (.slot 25 533) (.use (.copy (.field (.slot 19 32139) (.adt 586 (some 0)) 0 533)) true),.assign (.slot 18 533) (.use (.copy (.slot 25 533)) true),.dead 25,.assign (.slot 75 1295) (.discriminant (.slot 19 32139))],.switchInt (.move (.slot 75 1295)) [(1,17)] 17⟩,
   ⟨16,[.live 23,.assign (.slot 23 32114) (.use (.move (.field (.slot 19 32139) (.adt 586 (some 1)) 0 32114)) true),.live 24,.assign (.slot 24 32114) (.use (.move (.slot 23 32114)) true)],.call ⟨(.slot 0 8047),(.direct 943 "core::result::impl::from_residual"),[(.move (.slot 24 32114))]⟩ 19 18⟩,
   ⟨17,[.dead 19,.live 26,.live 27,.live 28,.assign (.slot 28 28967) (.ref .shared (.deref (.slot 7 53440) 7055) (.copy (.metadata (.slot 7 53440) 533)))],.call ⟨(.slot 27 533),(.direct 291 "core::slice::impl::len"),[(.move (.slot 28 28967))]⟩ 21 20⟩,
   ⟨19,[.dead 24,.dead 23,.assign (.slot 78 1295) (.discriminant (.slot 19 32139))],.switchInt (.move (.slot 78 1295)) [(1,22)] 22⟩,
   ⟨21,[.dead 28,.live 29,.live 30,.assign (.slot 30 533) (.use (.copy (.slot 18 533)) true),.assign (.slot 29 533) (.binary .wrapAdd (.move (.slot 30 533)) (.lit (.uint .usize 1) 533)),.dead 30,.assign (.slot 26 1848) (.binary .ne (.move (.slot 27 533)) (.move (.slot 29 533)))],.bool (.move (.slot 26 1848)) 23 24⟩,
   ⟨22,[.dead 19],.jump 25⟩,
   ⟨23,[.dead 29,.dead 27,.live 31,.live 32,.live 33,.assign (.slot 33 22266) (.use (.lit (.text "virtual-input key-switch private source counts") 2375) true),.assign (.slot 32 22265) (.ref .shared (.deref (.slot 33 22266) 1340) (.copy (.metadata (.slot 33 22266) 533)))],.call ⟨(.slot 31 8046),(.direct 949 "snarks::packed_key_switch::error"),[(.move (.slot 32 22265))]⟩ 27 26⟩,
   ⟨24,[.dead 29,.dead 27,.dead 26,.live 34,.live 35,.live 36,.live 37,.live 38,.live 39,.live 40,.live 41,.live 42,.assign (.slot 67 21775) (.use (.copy (.field (.deref (.slot 2 21445) 3914) (.adt 91 none) 0 17674)) false),.assign (.slot 42 6517) (.ref .shared (.deref (.slot 67 21775) 0) (.lit (.unit) 603)),.live 43,.assign (.slot 68 18660) (.use (.copy (.field (.deref (.slot 2 21445) 3914) (.adt 91 none) 1 17675)) false),.assign (.slot 43 17591) (.ref .shared (.deref (.slot 68 18660) 0) (.lit (.unit) 603)),.live 44,.assign (.slot 69 22399) (.use (.copy (.field (.deref (.slot 2 21445) 3914) (.adt 91 none) 2 17676)) false),.assign (.slot 44 18643) (.ref .shared (.deref (.slot 69 22399) 0) (.lit (.unit) 603)),.live 45,.assign (.slot 70 17657) (.use (.copy (.field (.deref (.slot 2 21445) 3914) (.adt 91 none) 3 109568)) false),.assign (.slot 45 18135) (.ref .shared (.deref (.slot 70 17657) 0) (.lit (.unit) 603)),.live 46,.assign (.slot 71 17658) (.use (.copy (.field (.deref (.slot 2 21445) 3914) (.adt 91 none) 4 21791)) false),.assign (.slot 46 18136) (.ref .shared (.deref (.slot 71 17658) 0) (.lit (.unit) 603)),.live 47,.assign (.slot 72 17659) (.use (.copy (.field (.deref (.slot 2 21445) 3914) (.adt 91 none) 5 26668)) false),.assign (.slot 47 17600) (.ref .shared (.deref (.slot 72 17659) 0) (.lit (.unit) 603)),.assign (.slot 41 53457) (.aggregate (.array 29395 6) [(.move (.slot 42 6517)),(.move (.slot 43 17591)),(.move (.slot 44 18643)),(.move (.slot 45 18135)),(.move (.slot 46 18136)),(.move (.slot 47 17600))]),.dead 47,.dead 46,.dead 45,.dead 44,.dead 43,.dead 42,.assign (.slot 40 53456) (.ref .shared (.slot 41 53457) (.lit (.unit) 603)),.assign (.slot 39 53454) (.ref .shared (.deref (.slot 40 53456) 109569) (.lit (.unit) 603)),.assign (.slot 38 53449) (.cast (.unsize 53454 109571 6) (.move (.slot 39 53454))),.dead 39],.call ⟨(.slot 37 18623),(.direct 339 "snarks::packed_oracle::parameter_contexts"),[(.move (.slot 38 53449))]⟩ 29 28⟩,
   ⟨25,[.dead 18,.dead 82,.dead 81,.dead 80,.dead 79,.dead 78,.dead 77,.dead 76,.dead 75,.dead 74,.dead 73,.dead 72,.dead 71,.dead 70,.dead 69,.dead 68,.dead 67,.dead 48,.dead 22,.dead 14,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 84,.dead 83],.ret⟩,
   ⟨27,[.dead 32,.assign (.slot 0 8047) (.aggregate (.data 182 (some 1)) [(.move (.slot 31 8046))]),.dead 31,.dead 33,.dead 26],.jump 25⟩,
   ⟨29,[.dead 38],.call ⟨(.slot 36 41497),(.direct 1077 "core::result::impl::map_err"),[(.move (.slot 37 18623)),(.lit (.function 952) 32664)]⟩ 30 3⟩,
   ⟨30,[.dead 37],.call ⟨(.slot 35 41493),(.direct 1078 "core::result::impl::branch"),[(.move (.slot 36 41497))]⟩ 31 3⟩,
   ⟨31,[.dead 36,.assign (.slot 48 1295) (.discriminant (.slot 35 41493))],.switchInt (.move (.slot 48 1295)) [(0,32),(1,33)] 7⟩,
   ⟨32,[.live 51,.assign (.slot 51 3189) (.use (.move (.field (.slot 35 41493) (.adt 643 (some 0)) 0 3189)) true),.assign (.slot 73 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 34 3189) (.use (.move (.slot 51 3189)) true),.dead 51,.assign (.slot 76 1295) (.discriminant (.slot 35 41493))],.switchInt (.move (.slot 76 1295)) [(0,34)] 34⟩,
   ⟨33,[.live 49,.assign (.slot 49 32114) (.use (.move (.field (.slot 35 41493) (.adt 643 (some 1)) 0 32114)) true),.live 50,.assign (.slot 50 32114) (.use (.move (.slot 49 32114)) true)],.call ⟨(.slot 0 8047),(.direct 943 "core::result::impl::from_residual"),[(.move (.slot 50 32114))]⟩ 36 35⟩,
   ⟨34,[.dead 41,.dead 40,.dead 35,.live 52,.live 53,.assign (.slot 53 6937) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 54,.live 55,.live 56,.live 83,.assign (.slot 83 29340) (.aggregate (.array 1335 39) [(.lit (.uint .u8 72) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 66) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 45) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 121) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 119) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 49) 1335),(.lit (.uint .u8 54) 1335)]),.live 84,.assign (.slot 84 97794) (.ref .shared (.slot 83 29340) (.lit (.unit) 603)),.assign (.slot 56 53460) (.use (.move (.slot 84 97794)) true),.assign (.slot 55 53459) (.ref .shared (.deref (.slot 56 53460) 29340) (.lit (.unit) 603)),.assign (.slot 54 6939) (.cast (.unsize 53459 109572 39) (.move (.slot 55 53459))),.dead 55,.live 57,.live 58,.live 59,.live 60,.assign (.slot 60 53480) (.use (.copy (.slot 3 21447)) true),.live 61,.assign (.slot 73 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 61 3189) (.use (.move (.slot 34 3189)) true),.live 62,.assign (.slot 62 23677) (.use (.copy (.slot 4 18508)) true),.live 63,.assign (.slot 63 23678) (.use (.copy (.slot 5 15520)) true),.live 64,.assign (.slot 64 457) (.use (.copy (.slot 6 457)) true),.live 65,.assign (.slot 65 53481) (.use (.copy (.slot 7 53440)) true),.assign (.slot 59 53479) (.aggregate (.tuple) [(.move (.slot 60 53480)),(.copy (.global 5 533)),(.move (.slot 61 3189)),(.move (.slot 62 23677)),(.move (.slot 63 23678)),(.move (.slot 64 457)),(.move (.slot 65 53481))]),.dead 65,.dead 64,.dead 63,.dead 62,.dead 61,.dead 60,.assign (.slot 58 53477) (.ref .shared (.slot 59 53479) (.lit (.unit) 603)),.assign (.slot 57 53473) (.ref .shared (.deref (.slot 58 53477) 109575) (.lit (.unit) 603))],.call ⟨(.slot 52 603),(.direct 1646 "helper::transcript::impl::append_message"),[(.move (.slot 53 6937)),(.move (.slot 54 6939)),(.move (.slot 57 53473))]⟩ 38 37⟩,
   ⟨36,[.dead 50,.dead 49,.assign (.slot 77 1295) (.discriminant (.slot 35 41493))],.switchInt (.move (.slot 77 1295)) [(0,39)] 39⟩,
   ⟨38,[.dead 57,.dead 54,.dead 53],.drop (.slot 59 53479) 2304 42 40⟩,
   ⟨39,[.dead 41,.dead 40,.dead 35,.assign (.slot 73 1848) (.use (.lit (.bool false) 1848) true),.dead 34],.jump 25⟩,
   ⟨42,[.dead 59,.dead 58,.dead 56,.dead 52,.live 66,.assign (.slot 66 603) (.aggregate (.tuple) []),.assign (.slot 0 8047) (.aggregate (.data 182 (some 0)) [(.move (.slot 66 603))]),.dead 66,.assign (.slot 73 1848) (.use (.lit (.bool false) 1848) true),.dead 34,.dead 18,.dead 82,.dead 81,.dead 80,.dead 79,.dead 78,.dead 77,.dead 76,.dead 75,.dead 74,.dead 73,.dead 72,.dead 71,.dead 70,.dead 69,.dead 68,.dead 67,.dead 48,.dead 22,.dead 14,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 84,.dead 83],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | 13 => .result ⟨4,0,26⟩
  | 24 => .call ⟨2,0,48⟩
  | 25 => .result ⟨4,0,50⟩
  | 34 => .visit ⟨3,0,68⟩
  | 42 => .result ⟨4,0,84⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end inputBind

namespace knownPoint
def ullbc : Body :=
  ⟨955,3,[32185,6378,18102,53556,603,30190,16655,53558,53559,53565,53566,53563,393,53407,53411,17543,6495,1295,32114,32114,393,1458,6496,1458,6831,15542,53567,23933,33641,533,6504,533,6505,4914,53569,53570,1848,1295,1295,1295,20012,97800,22507,97801],
  [⟨0,[.live 0,.live 17,.live 36,.live 37,.live 38,.live 39,.assign (.slot 36 1848) (.use (.lit (.bool false) 1848) true),.live 4,.live 5,.assign (.slot 5 30190) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 6,.live 7,.live 8,.live 40,.assign (.slot 40 20012) (.aggregate (.array 1335 44) [(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 121) 1335),(.lit (.uint .u8 45) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 119) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 119) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 49) 1335),(.lit (.uint .u8 54) 1335)]),.live 41,.assign (.slot 41 97800) (.ref .shared (.slot 40 20012) (.lit (.unit) 603)),.assign (.slot 8 53559) (.use (.move (.slot 41 97800)) true),.assign (.slot 7 53558) (.ref .shared (.deref (.slot 8 53559) 20012) (.lit (.unit) 603)),.assign (.slot 6 16655) (.cast (.unsize 53558 6219 44) (.move (.slot 7 53558))),.dead 7,.live 9,.live 10,.live 11,.live 12,.live 13,.live 14,.live 15,.live 16,.assign (.slot 16 6495) (.ref .shared (.deref (.slot 2 18102) 0) (.lit (.unit) 603))],.call ⟨(.slot 15 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 16 6495))]⟩ 2 1⟩,
   ⟨2,[.dead 16],.call ⟨(.slot 14 53411),(.direct 1643 "core::result::impl::map_err"),[(.move (.slot 15 17543)),(.lit (.function 952) 32664)]⟩ 4 3⟩,
   ⟨4,[.dead 15],.call ⟨(.slot 13 53407),(.direct 1644 "core::result::impl::branch"),[(.move (.slot 14 53411))]⟩ 5 3⟩,
   ⟨5,[.assign (.slot 36 1848) (.use (.lit (.bool true) 1848) true),.dead 14,.assign (.slot 17 1295) (.discriminant (.slot 13 53407))],.switchInt (.move (.slot 17 1295)) [(0,6),(1,7)] 8⟩,
   ⟨6,[.live 20,.assign (.slot 20 393) (.use (.copy (.field (.slot 13 53407) (.adt 898 (some 0)) 0 393)) true),.assign (.slot 12 393) (.use (.copy (.slot 20 393)) true),.dead 20,.live 21,.live 22,.assign (.slot 22 6496) (.ref .shared (.deref (.slot 2 18102) 0) (.lit (.unit) 603)),.live 23,.live 24,.live 25,.live 26,.assign (.slot 26 53567) (.ref .shared (.deref (.slot 3 53556) 32093) (.lit (.unit) 603))],.call ⟨(.slot 25 15542),(.direct 1650 "algebra::matrix_weighted::impl::values"),[(.move (.slot 26 53567))]⟩ 10 9⟩,
   ⟨7,[.live 18,.assign (.slot 18 32114) (.use (.move (.field (.slot 13 53407) (.adt 898 (some 1)) 0 32114)) true),.live 19,.assign (.slot 19 32114) (.use (.move (.slot 18 32114)) true)],.call ⟨(.slot 0 32185),(.direct 1651 "core::result::impl::from_residual"),[(.move (.slot 19 32114))]⟩ 11 9⟩,
   ⟨8,[.dead 39,.dead 38,.dead 37,.dead 36,.dead 17,.dead 3,.dead 2,.dead 1,.dead 43,.dead 42,.dead 41,.dead 40],.abort false⟩,
   ⟨10,[.assign (.slot 24 6831) (.ref .shared (.deref (.slot 25 15542) 1371) (.copy (.metadata (.slot 25 15542) 533))),.dead 26],.call ⟨(.slot 23 1458),(.direct 324 "alloc::slice::impl::to_vec"),[(.move (.slot 24 6831))]⟩ 12 9⟩,
   ⟨11,[.dead 19,.dead 18,.dead 12,.dead 9,.dead 6,.dead 5,.assign (.slot 38 1295) (.discriminant (.slot 13 53407))],.switchInt (.move (.slot 38 1295)) [(1,13)] 13⟩,
   ⟨12,[.dead 24],.call ⟨(.slot 21 1458),(.direct 325 "pcs::matrix_weighted::backend::CanonicalPcs::normalize_values"),[(.move (.slot 22 6496)),(.move (.slot 23 1458))]⟩ 14 9⟩,
   ⟨13,[.assign (.slot 36 1848) (.use (.lit (.bool false) 1848) true),.dead 13,.dead 11,.dead 10,.dead 8,.dead 4,.dead 39,.dead 38,.dead 37,.dead 36,.dead 17,.dead 3,.dead 2,.dead 1,.dead 43,.dead 42,.dead 41,.dead 40],.ret⟩,
   ⟨14,[.dead 23,.dead 22,.assign (.slot 11 53563) (.aggregate (.tuple) [(.move (.slot 12 393)),(.move (.slot 21 1458))]),.dead 21,.dead 12,.assign (.slot 10 53566) (.ref .shared (.slot 11 53563) (.lit (.unit) 603)),.assign (.slot 9 53565) (.ref .shared (.deref (.slot 10 53566) 53563) (.lit (.unit) 603))],.call ⟨(.slot 4 603),(.direct 1652 "helper::transcript::impl::append_message"),[(.move (.slot 5 30190)),(.move (.slot 6 16655)),(.move (.slot 9 53565))]⟩ 16 15⟩,
   ⟨16,[.dead 9,.dead 6,.dead 5],.drop (.slot 11 53563) 2309 18 9⟩,
   ⟨18,[.dead 25,.assign (.slot 37 1295) (.discriminant (.slot 13 53407))],.switchInt (.move (.slot 37 1295)) [(1,19)] 19⟩,
   ⟨19,[.assign (.slot 36 1848) (.use (.lit (.bool false) 1848) true),.dead 13,.dead 11,.dead 10,.dead 8,.dead 4,.live 27,.live 28,.assign (.slot 28 33641) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 29,.live 30,.assign (.slot 30 6504) (.ref .shared (.deref (.slot 2 18102) 0) (.lit (.unit) 603))],.call ⟨(.slot 29 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 30 6504))]⟩ 21 20⟩,
   ⟨21,[.dead 30,.live 31,.live 32,.assign (.slot 32 6505) (.ref .shared (.deref (.slot 2 18102) 0) (.lit (.unit) 603))],.call ⟨(.slot 31 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 32 6505))]⟩ 23 22⟩,
   ⟨23,[.dead 32,.live 33,.live 34,.live 35,.live 42,.assign (.slot 42 22507) (.aggregate (.array 1335 49) [(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 121) 1335),(.lit (.uint .u8 45) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 119) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 103) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 49) 1335),(.lit (.uint .u8 54) 1335)]),.live 43,.assign (.slot 43 97801) (.ref .shared (.slot 42 22507) (.lit (.unit) 603)),.assign (.slot 35 53570) (.use (.move (.slot 43 97801)) true),.assign (.slot 34 53569) (.ref .shared (.deref (.slot 35 53570) 22507) (.lit (.unit) 603)),.assign (.slot 33 4914) (.cast (.unsize 53569 21968 49) (.move (.slot 34 53569))),.dead 34],.call ⟨(.slot 27 23933),(.direct 584 "snarks::virtual_queries::point"),[(.move (.slot 28 33641)),(.move (.slot 29 533)),(.move (.slot 31 533)),(.move (.slot 33 4914))]⟩ 25 24⟩,
   ⟨25,[.dead 33,.dead 31,.dead 29,.dead 28],.call ⟨(.slot 0 32185),(.direct 1653 "core::result::impl::map_err"),[(.move (.slot 27 23933)),(.lit (.function 1654) 53619)]⟩ 26 3⟩,
   ⟨26,[.dead 35,.dead 27,.dead 39,.dead 38,.dead 37,.dead 36,.dead 17,.dead 3,.dead 2,.dead 1,.dead 43,.dead 42,.dead 41,.dead 40],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | 13 => .result ⟨4,0,26⟩
  | 14 => .visit ⟨2,0,28⟩
  | 23 => .call ⟨3,0,46⟩
  | 26 => .result ⟨4,0,52⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end knownPoint

namespace switchOracles
def ullbc : Body :=
  ⟨959,2,[32224,18214,53739,1848,18833,393,53407,53411,17543,6486,1295,32114,32114,393,18851,8046,4875,3962,7050,6491,18853,18854,18855,18856,1848,1295,1295,1295,1295],
  [⟨0,[.live 0,.live 10,.live 24,.live 25,.live 26,.live 27,.live 28,.assign (.slot 24 1848) (.use (.lit (.bool false) 1848) true),.live 3,.live 4,.live 5,.live 6,.live 7,.live 8,.live 9,.assign (.slot 9 6486) (.ref .shared (.deref (.slot 1 18214) 0) (.lit (.unit) 603))],.call ⟨(.slot 8 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 9 6486))]⟩ 2 1⟩,
   ⟨2,[.dead 9],.call ⟨(.slot 7 53411),(.direct 1643 "core::result::impl::map_err"),[(.move (.slot 8 17543)),(.lit (.function 952) 32664)]⟩ 4 3⟩,
   ⟨4,[.dead 8],.call ⟨(.slot 6 53407),(.direct 1644 "core::result::impl::branch"),[(.move (.slot 7 53411))]⟩ 5 3⟩,
   ⟨5,[.assign (.slot 24 1848) (.use (.lit (.bool true) 1848) true),.dead 7,.assign (.slot 10 1295) (.discriminant (.slot 6 53407))],.switchInt (.move (.slot 10 1295)) [(0,6),(1,7)] 8⟩,
   ⟨6,[.live 13,.assign (.slot 13 393) (.use (.copy (.field (.slot 6 53407) (.adt 898 (some 0)) 0 393)) true),.assign (.slot 5 393) (.use (.copy (.slot 13 393)) true),.dead 13,.assign (.slot 4 18833) (.ref .shared (.slot 5 393) (.lit (.unit) 603)),.live 14,.assign (.slot 14 18851) (.ref .shared (.field (.deref (.slot 2 53739) 3176) (.adt 68 none) 1 393) (.lit (.unit) 603))],.call ⟨(.slot 3 1848),(.direct 15 "core::cmp::PartialEq::ne"),[(.move (.slot 4 18833)),(.move (.slot 14 18851))]⟩ 10 9⟩,
   ⟨7,[.live 11,.assign (.slot 11 32114) (.use (.move (.field (.slot 6 53407) (.adt 898 (some 1)) 0 32114)) true),.live 12,.assign (.slot 12 32114) (.use (.move (.slot 11 32114)) true)],.call ⟨(.slot 0 32224),(.direct 1664 "core::result::impl::from_residual"),[(.move (.slot 12 32114))]⟩ 11 9⟩,
   ⟨8,[.dead 28,.dead 27,.dead 26,.dead 25,.dead 24,.dead 10,.dead 2,.dead 1],.abort false⟩,
   ⟨10,[],.bool (.move (.slot 3 1848)) 12 13⟩,
   ⟨11,[.dead 12,.dead 11,.assign (.slot 27 1295) (.discriminant (.slot 6 53407))],.switchInt (.move (.slot 27 1295)) [(1,14)] 14⟩,
   ⟨12,[.dead 14,.assign (.slot 25 1295) (.discriminant (.slot 6 53407))],.switchInt (.move (.slot 25 1295)) [(1,15)] 15⟩,
   ⟨13,[.dead 14,.assign (.slot 26 1295) (.discriminant (.slot 6 53407))],.switchInt (.move (.slot 26 1295)) [(1,16)] 16⟩,
   ⟨14,[.assign (.slot 24 1848) (.use (.lit (.bool false) 1848) true),.dead 6,.dead 5,.dead 4],.jump 17⟩,
   ⟨15,[.assign (.slot 24 1848) (.use (.lit (.bool false) 1848) true),.dead 6,.dead 5,.dead 4,.live 15,.live 16,.live 17,.assign (.slot 17 3962) (.use (.lit (.text "switching key context mismatch") 1859) true),.assign (.slot 16 4875) (.ref .shared (.deref (.slot 17 3962) 1340) (.copy (.metadata (.slot 17 3962) 533)))],.call ⟨(.slot 15 8046),(.direct 949 "snarks::packed_key_switch::error"),[(.move (.slot 16 4875))]⟩ 19 18⟩,
   ⟨16,[.assign (.slot 24 1848) (.use (.lit (.bool false) 1848) true),.dead 6,.dead 5,.dead 4,.dead 3,.live 18,.live 19,.assign (.slot 19 6491) (.ref .shared (.deref (.slot 1 18214) 0) (.lit (.unit) 603)),.live 20,.live 21,.live 22,.live 23,.assign (.slot 23 18856) (.ref .shared (.field (.deref (.slot 2 53739) 3176) (.adt 68 none) 2 3223) (.lit (.unit) 603)),.assign (.slot 22 18855) (.ref .shared (.deref (.slot 23 18856) 3223) (.lit (.unit) 603))],.call ⟨(.slot 21 18854),(.direct 97 "alloc::vec::impl::deref"),[(.move (.slot 22 18855))]⟩ 21 20⟩,
   ⟨17,[.dead 3,.dead 28,.dead 27,.dead 26,.dead 25,.dead 24,.dead 10,.dead 2,.dead 1],.ret⟩,
   ⟨19,[.dead 16,.assign (.slot 0 32224) (.aggregate (.data 594 (some 1)) [(.move (.slot 15 8046))]),.dead 15,.dead 17],.jump 17⟩,
   ⟨21,[.assign (.slot 20 18853) (.ref .shared (.deref (.slot 21 18854) 7055) (.copy (.metadata (.slot 21 18854) 533))),.dead 22],.call ⟨(.slot 18 7050),(.direct 353 "snarks::packed_oracle::key_columns"),[(.move (.slot 19 6491)),(.move (.slot 20 18853))]⟩ 23 22⟩,
   ⟨23,[.dead 20,.dead 19,.assign (.slot 0 32224) (.aggregate (.data 594 (some 0)) [(.move (.slot 18 7050))]),.dead 23,.dead 21,.dead 18,.dead 28,.dead 27,.dead 26,.dead 25,.dead 24,.dead 10,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | 17 => .result ⟨3,0,34⟩
  | 21 => .visit ⟨2,0,42⟩
  | 23 => .result ⟨3,0,46⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end switchOracles

namespace stackDigest
def ullbc : Body :=
  ⟨1037,1,[40738,54284,393,40734,40738,17543,18102,1295,29092,29092,393,955,603,54286,16329,54288,54289,603,54290,17040,6395,1850,603,54291,16679,54293,43842,26205,3933,533,603,54294,6405,54295,54296,26205,3933,533,393,54297,6508,1295,1295,1295,31214,97844],
  [⟨0,[.live 0,.live 7,.live 40,.live 41,.live 42,.live 43,.live 2,.live 3,.live 4,.live 5,.live 6,.assign (.slot 40 6508) (.use (.copy (.field (.deref (.slot 1 54284) 40730) (.adt 628 none) 0 6509)) false),.assign (.slot 6 18102) (.ref .shared (.deref (.slot 40 6508) 0) (.lit (.unit) 603))],.call ⟨(.slot 5 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 6 18102))]⟩ 2 1⟩,
   ⟨2,[.dead 6],.call ⟨(.slot 4 40738),(.direct 1701 "core::result::impl::map_err"),[(.move (.slot 5 17543)),(.lit (.function 1368) 47880)]⟩ 4 3⟩,
   ⟨4,[.dead 5],.call ⟨(.slot 3 40734),(.direct 1038 "core::result::impl::branch"),[(.move (.slot 4 40738))]⟩ 5 3⟩,
   ⟨5,[.dead 4,.assign (.slot 7 1295) (.discriminant (.slot 3 40734))],.switchInt (.move (.slot 7 1295)) [(0,6),(1,7)] 8⟩,
   ⟨6,[.live 10,.assign (.slot 10 393) (.use (.copy (.field (.slot 3 40734) (.adt 629 (some 0)) 0 393)) true),.assign (.slot 2 393) (.use (.copy (.slot 10 393)) true),.dead 10,.assign (.slot 41 1295) (.discriminant (.slot 3 40734))],.switchInt (.move (.slot 41 1295)) [(1,9)] 9⟩,
   ⟨7,[.live 8,.assign (.slot 8 29092) (.use (.move (.field (.slot 3 40734) (.adt 629 (some 1)) 0 29092)) true),.live 9,.assign (.slot 9 29092) (.use (.move (.slot 8 29092)) true)],.call ⟨(.slot 0 40738),(.direct 1702 "core::result::impl::from_residual"),[(.move (.slot 9 29092))]⟩ 11 10⟩,
   ⟨8,[.dead 43,.dead 42,.dead 41,.dead 40,.dead 7,.dead 1,.dead 45,.dead 44],.abort false⟩,
   ⟨9,[.dead 3,.live 11],.call ⟨(.slot 11 955),(.direct 46 "pcs::utils::hash::Hash::new"),[]⟩ 13 12⟩,
   ⟨11,[.dead 9,.dead 8,.assign (.slot 42 1295) (.discriminant (.slot 3 40734))],.switchInt (.move (.slot 42 1295)) [(1,14)] 14⟩,
   ⟨13,[.live 12,.live 13,.assign (.slot 13 54286) (.ref .twoPhase (.slot 11 955) (.lit (.unit) 603)),.live 14,.live 15,.live 16,.live 44,.assign (.slot 44 31214) (.aggregate (.array 1335 36) [(.lit (.uint .u8 72) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 66) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 83) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 86) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 80) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 120) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 49) 1335),(.lit (.uint .u8 54) 1335)]),.live 45,.assign (.slot 45 97844) (.ref .shared (.slot 44 31214) (.lit (.unit) 603)),.assign (.slot 16 54289) (.use (.move (.slot 45 97844)) true),.assign (.slot 15 54288) (.ref .shared (.deref (.slot 16 54289) 31214) (.lit (.unit) 603)),.assign (.slot 14 16329) (.cast (.unsize 54288 6413 36) (.move (.slot 15 54288))),.dead 15],.call ⟨(.slot 12 603),(.direct 51 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 13 54286)),(.move (.slot 14 16329))]⟩ 16 15⟩,
   ⟨14,[.dead 3,.dead 2,.dead 43,.dead 42,.dead 41,.dead 40,.dead 7,.dead 1,.dead 45,.dead 44],.ret⟩,
   ⟨16,[.dead 14,.dead 13,.dead 16,.dead 12,.live 17,.live 18,.assign (.slot 18 54290) (.ref .twoPhase (.slot 11 955) (.lit (.unit) 603)),.live 19,.live 20,.live 21,.assign (.slot 21 1850) (.ref .shared (.slot 2 393) (.lit (.unit) 603))],.call ⟨(.slot 20 6395),(.direct 1593 "pcs::utils::hash::impl::as_ref"),[(.move (.slot 21 1850))]⟩ 18 15⟩,
   ⟨18,[.assign (.slot 19 17040) (.ref .shared (.deref (.slot 20 6395) 1978) (.copy (.metadata (.slot 20 6395) 533))),.dead 21],.call ⟨(.slot 17 603),(.direct 51 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 18 54290)),(.move (.slot 19 17040))]⟩ 19 15⟩,
   ⟨19,[.dead 19,.dead 18,.dead 20,.dead 17,.live 22,.live 23,.assign (.slot 23 54291) (.ref .twoPhase (.slot 11 955) (.lit (.unit) 603)),.live 24,.live 25,.live 26,.live 27,.live 28,.live 29,.assign (.slot 29 533) (.use (.copy (.field (.deref (.slot 1 54284) 40730) (.adt 628 none) 1 533)) true),.assign (.slot 28 3933) (.cast (.scalar .usize .u64) (.move (.slot 29 533))),.dead 29],.call ⟨(.slot 27 26205),(.direct 1190 "core::num::impl::to_le_bytes"),[(.move (.slot 28 3933))]⟩ 20 15⟩,
   ⟨20,[.dead 28,.assign (.slot 26 43842) (.ref .shared (.slot 27 26205) (.lit (.unit) 603)),.assign (.slot 25 54293) (.ref .shared (.deref (.slot 26 43842) 26205) (.lit (.unit) 603)),.assign (.slot 24 16679) (.cast (.unsize 54293 6939 8) (.move (.slot 25 54293))),.dead 25],.call ⟨(.slot 22 603),(.direct 51 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 23 54291)),(.move (.slot 24 16679))]⟩ 21 15⟩,
   ⟨21,[.dead 24,.dead 23,.dead 27,.dead 26,.dead 22,.live 30,.live 31,.assign (.slot 31 54294) (.ref .twoPhase (.slot 11 955) (.lit (.unit) 603)),.live 32,.live 33,.live 34,.live 35,.live 36,.live 37,.assign (.slot 37 533) (.use (.copy (.field (.deref (.slot 1 54284) 40730) (.adt 628 none) 2 533)) true),.assign (.slot 36 3933) (.cast (.scalar .usize .u64) (.move (.slot 37 533))),.dead 37],.call ⟨(.slot 35 26205),(.direct 1190 "core::num::impl::to_le_bytes"),[(.move (.slot 36 3933))]⟩ 22 15⟩,
   ⟨22,[.dead 36,.assign (.slot 34 54296) (.ref .shared (.slot 35 26205) (.lit (.unit) 603)),.assign (.slot 33 54295) (.ref .shared (.deref (.slot 34 54296) 26205) (.lit (.unit) 603)),.assign (.slot 32 6405) (.cast (.unsize 54295 18729 8) (.move (.slot 33 54295))),.dead 33],.call ⟨(.slot 30 603),(.direct 51 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 31 54294)),(.move (.slot 32 6405))]⟩ 23 15⟩,
   ⟨23,[.dead 32,.dead 31,.dead 35,.dead 34,.dead 30,.live 38,.live 39,.assign (.slot 39 54297) (.ref .twoPhase (.slot 11 955) (.lit (.unit) 603))],.call ⟨(.slot 38 393),(.direct 53 "pcs::utils::hash::impl::output_reset"),[(.move (.slot 39 54297))]⟩ 24 15⟩,
   ⟨24,[.dead 39,.assign (.slot 0 40738) (.aggregate (.data 630 (some 0)) [(.move (.slot 38 393))]),.dead 38],.drop (.slot 11 955) 644 25 3⟩,
   ⟨25,[.dead 11,.dead 2,.dead 43,.dead 42,.dead 41,.dead 40,.dead 7,.dead 1,.dead 45,.dead 44],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | 9 => .visit ⟨2,0,18⟩
  | 13 => .visit ⟨3,0,26⟩
  | 14 => .result ⟨8,0,28⟩
  | 18 => .visit ⟨4,0,36⟩
  | 20 => .visit ⟨5,0,40⟩
  | 22 => .visit ⟨6,0,44⟩
  | 23 => .visit ⟨7,0,46⟩
  | 25 => .result ⟨8,0,50⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end stackDigest

namespace slotDigests
def ullbc : Body :=
  ⟨1039,2,[3223,49373,533,3223,533,7338,7338,533,7338,7779,15515,15516,1295,533,955,603,54306,16655,54308,54309,603,4892,6395,4894,1850,603,54291,16679,54293,43842,26205,3933,533,603,54312,3182,393,54313,44854,97845],
  [⟨0,[.live 0,.live 12,.live 3,.live 4,.assign (.slot 4 533) (.use (.copy (.slot 2 533)) true)],.call ⟨(.slot 3 3223),(.direct 1703 "alloc::vec::impl::with_capacity"),[(.move (.slot 4 533))]⟩ 2 1⟩,
   ⟨2,[.dead 4,.live 5,.live 6,.live 7,.assign (.slot 7 533) (.use (.copy (.slot 2 533)) true),.assign (.slot 6 7338) (.aggregate (.data 144 none) [(.lit (.uint .usize 0) 533),(.move (.slot 7 533))]),.dead 7],.call ⟨(.slot 5 7338),(.direct 157 "core::iter::traits::collect::impl::into_iter"),[(.move (.slot 6 7338))]⟩ 4 3⟩,
   ⟨4,[.dead 6,.live 8,.assign (.slot 8 7338) (.use (.move (.slot 5 7338)) true)],.jump 7⟩,
   ⟨7,[.live 9,.live 10,.live 11,.assign (.slot 11 15516) (.ref .exclusive (.slot 8 7338) (.lit (.unit) 603)),.assign (.slot 10 15515) (.ref .twoPhase (.deref (.slot 11 15516) 7338) (.lit (.unit) 603))],.call ⟨(.slot 9 7779),(.direct 158 "core::iter::range::impl::next"),[(.move (.slot 10 15515))]⟩ 8 3⟩,
   ⟨8,[.dead 10,.assign (.slot 12 1295) (.discriminant (.slot 9 7779))],.switchInt (.move (.slot 12 1295)) [(0,9),(1,10)] 11⟩,
   ⟨9,[.dead 11,.dead 9,.dead 8,.dead 5,.assign (.slot 0 3223) (.use (.move (.slot 3 3223)) true),.dead 3,.dead 12,.dead 2,.dead 1,.dead 39,.dead 38],.ret⟩,
   ⟨10,[.live 13,.assign (.slot 13 533) (.use (.copy (.field (.slot 9 7779) (.adt 169 (some 1)) 0 533)) true),.live 14],.call ⟨(.slot 14 955),(.direct 46 "pcs::utils::hash::Hash::new"),[]⟩ 12 3⟩,
   ⟨11,[.dead 12,.dead 2,.dead 1,.dead 39,.dead 38],.abort false⟩,
   ⟨12,[.live 15,.live 16,.assign (.slot 16 54306) (.ref .twoPhase (.slot 14 955) (.lit (.unit) 603)),.live 17,.live 18,.live 19,.live 38,.assign (.slot 38 44854) (.aggregate (.array 1335 37) [(.lit (.uint .u8 72) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 66) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 83) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 86) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 80) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 49) 1335),(.lit (.uint .u8 54) 1335)]),.live 39,.assign (.slot 39 97845) (.ref .shared (.slot 38 44854) (.lit (.unit) 603)),.assign (.slot 19 54309) (.use (.move (.slot 39 97845)) true),.assign (.slot 18 54308) (.ref .shared (.deref (.slot 19 54309) 44854) (.lit (.unit) 603)),.assign (.slot 17 16655) (.cast (.unsize 54308 6409 37) (.move (.slot 18 54308))),.dead 18],.call ⟨(.slot 15 603),(.direct 51 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 16 54306)),(.move (.slot 17 16655))]⟩ 14 13⟩,
   ⟨14,[.dead 17,.dead 16,.dead 19,.dead 15,.live 20,.live 21,.assign (.slot 21 4892) (.ref .twoPhase (.slot 14 955) (.lit (.unit) 603)),.live 22,.live 23,.live 24,.assign (.slot 24 1850) (.ref .shared (.deref (.slot 1 49373) 393) (.lit (.unit) 603))],.call ⟨(.slot 23 4894),(.direct 1593 "pcs::utils::hash::impl::as_ref"),[(.move (.slot 24 1850))]⟩ 16 13⟩,
   ⟨16,[.assign (.slot 22 6395) (.ref .shared (.deref (.slot 23 4894) 1978) (.copy (.metadata (.slot 23 4894) 533))),.dead 24],.call ⟨(.slot 20 603),(.direct 51 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 21 4892)),(.move (.slot 22 6395))]⟩ 17 13⟩,
   ⟨17,[.dead 22,.dead 21,.dead 23,.dead 20,.live 25,.live 26,.assign (.slot 26 54291) (.ref .twoPhase (.slot 14 955) (.lit (.unit) 603)),.live 27,.live 28,.live 29,.live 30,.live 31,.live 32,.assign (.slot 32 533) (.use (.copy (.slot 13 533)) true),.assign (.slot 31 3933) (.cast (.scalar .usize .u64) (.move (.slot 32 533))),.dead 32],.call ⟨(.slot 30 26205),(.direct 1190 "core::num::impl::to_le_bytes"),[(.move (.slot 31 3933))]⟩ 18 13⟩,
   ⟨18,[.dead 31,.assign (.slot 29 43842) (.ref .shared (.slot 30 26205) (.lit (.unit) 603)),.assign (.slot 28 54293) (.ref .shared (.deref (.slot 29 43842) 26205) (.lit (.unit) 603)),.assign (.slot 27 16679) (.cast (.unsize 54293 30454 8) (.move (.slot 28 54293))),.dead 28],.call ⟨(.slot 25 603),(.direct 51 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 26 54291)),(.move (.slot 27 16679))]⟩ 19 13⟩,
   ⟨19,[.dead 27,.dead 26,.dead 30,.dead 29,.dead 25,.live 33,.live 34,.assign (.slot 34 54312) (.ref .twoPhase (.slot 3 3223) (.lit (.unit) 603)),.live 35,.live 36,.live 37,.assign (.slot 37 54313) (.ref .twoPhase (.slot 14 955) (.lit (.unit) 603))],.call ⟨(.slot 36 393),(.direct 53 "pcs::utils::hash::impl::output_reset"),[(.move (.slot 37 54313))]⟩ 20 13⟩,
   ⟨20,[.dead 37,.assign (.slot 35 3182) (.aggregate (.data 70 none) [(.move (.slot 36 393))]),.dead 36],.call ⟨(.slot 33 603),(.direct 1704 "alloc::vec::impl::push"),[(.move (.slot 34 54312)),(.move (.slot 35 3182))]⟩ 21 13⟩,
   ⟨21,[.dead 35,.dead 34,.dead 33],.drop (.slot 14 955) 644 22 3⟩,
   ⟨22,[.dead 14,.dead 13,.dead 11,.dead 9],.jump 7⟩]⟩

def labels : Nat → Hook := fun
  | 9 => .result ⟨6,0,18⟩
  | 10 => .visit ⟨1,0,20⟩
  | 12 => .visit ⟨2,0,24⟩
  | 16 => .visit ⟨3,0,32⟩
  | 18 => .visit ⟨4,0,36⟩
  | 19 => .visit ⟨5,0,38⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end slotDigests

namespace helper26
def ullbc : Body :=
  ⟨1079,4,[8047,53305,53739,18435,18436,53816,533,6490,54995,54999,6493,6494,6495,6496,6497,54995,17529,55002,55003,1295,6503,32125,8047,55004,533,6505,533,6506,1295,32114,32114,603,1848,533,6507,533,8046,1863,1864,393,53407,53411,17543,6511,1295,32114,32114,393,1848,533,1848,1848,533,6512,533,1848,533,6513,1848,533,6514,533,533,6515,533,3061,533,1848,533,32135,533,32139,32143,32144,1295,32114,32114,533,1848,533,48849,533,533,1848,533,48850,533,8046,6442,20283,7050,32220,32224,17601,55005,1295,32114,32114,7050,393,53407,53411,17543,17603,1295,32114,32114,393,603,18138,18140,17605,18142,18143,18145,18146,18148,18149,18644,10832,1848,1848,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295],
  [⟨0,[.live 0,.live 19,.live 28,.live 44,.live 74,.live 95,.live 104,.live 109,.live 110,.live 111,.live 112,.live 113,.live 114,.live 115,.live 116,.live 117,.live 118,.live 119,.live 120,.live 121,.live 122,.live 123,.live 124,.live 125,.live 126,.live 127,.live 128,.live 129,.live 130,.live 131,.live 132,.live 133,.live 134,.live 135,.live 136,.live 137,.assign (.slot 121 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 120 1848) (.use (.lit (.bool false) 1848) true),.live 5,.assign (.slot 5 53816) (.ref .shared (.field (.deref (.slot 2 53739) 3176) (.adt 68 none) 0 14213) (.lit (.unit) 603)),.live 6,.live 7,.assign (.slot 109 18138) (.use (.copy (.field (.deref (.slot 1 53305) 3914) (.adt 91 none) 0 18645)) false),.assign (.slot 7 6490) (.ref .shared (.deref (.slot 109 18138) 0) (.lit (.unit) 603))],.call ⟨(.slot 6 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 7 6490))]⟩ 2 1⟩,
   ⟨2,[.dead 7,.live 8,.live 9,.live 10,.assign (.slot 10 6493) (.use (.copy (.field (.deref (.slot 1 53305) 3914) (.adt 91 none) 0 18649)) true),.live 11,.assign (.slot 110 18140) (.use (.copy (.field (.deref (.slot 1 53305) 3914) (.adt 91 none) 1 18650)) false),.assign (.slot 11 6494) (.ref .shared (.deref (.slot 110 18140) 0) (.lit (.unit) 603)),.live 12,.assign (.slot 111 17605) (.use (.copy (.field (.deref (.slot 1 53305) 3914) (.adt 91 none) 2 17618)) false),.assign (.slot 12 6495) (.ref .shared (.deref (.slot 111 17605) 0) (.lit (.unit) 603)),.live 13,.assign (.slot 112 18142) (.use (.copy (.field (.deref (.slot 1 53305) 3914) (.adt 91 none) 3 17620)) false),.assign (.slot 13 6496) (.ref .shared (.deref (.slot 112 18142) 0) (.lit (.unit) 603)),.live 14,.assign (.slot 113 18143) (.use (.copy (.field (.deref (.slot 1 53305) 3914) (.adt 91 none) 4 10847)) false),.assign (.slot 14 6497) (.ref .shared (.deref (.slot 113 18143) 0) (.lit (.unit) 603)),.assign (.slot 9 54999) (.aggregate (.array 17621 5) [(.move (.slot 10 6493)),(.move (.slot 11 6494)),(.move (.slot 12 6495)),(.move (.slot 13 6496)),(.move (.slot 14 6497))]),.dead 14,.dead 13,.dead 12,.dead 11,.dead 10],.call ⟨(.slot 8 54995),(.direct 1762 "core::array::iter::impl::into_iter"),[(.move (.slot 9 54999))]⟩ 4 3⟩,
   ⟨4,[.dead 9,.live 15,.assign (.slot 15 54995) (.use (.move (.slot 8 54995)) true)],.jump 5⟩,
   ⟨5,[.live 16,.live 17,.live 18,.assign (.slot 18 55003) (.ref .exclusive (.slot 15 54995) (.lit (.unit) 603)),.assign (.slot 17 55002) (.ref .twoPhase (.deref (.slot 18 55003) 54995) (.lit (.unit) 603))],.call ⟨(.slot 16 17529),(.direct 1763 "core::array::iter::impl::next"),[(.move (.slot 17 55002))]⟩ 7 6⟩,
   ⟨7,[.dead 17,.assign (.slot 19 1295) (.discriminant (.slot 16 17529))],.switchInt (.move (.slot 19 1295)) [(0,10),(1,11)] 12⟩,
   ⟨10,[.dead 18,.dead 16],.drop (.slot 15 54995) 2405 13 8⟩,
   ⟨11,[.live 20,.assign (.slot 20 6503) (.use (.copy (.field (.slot 16 17529) (.adt 276 (some 1)) 0 17627)) true),.live 21,.live 22,.live 23,.assign (.slot 23 55004) (.ref .shared (.deref (.slot 5 53816) 14213) (.lit (.unit) 603)),.live 24,.live 25,.assign (.slot 25 6505) (.ref .shared (.deref (.slot 20 6503) 0) (.lit (.unit) 603))],.call ⟨(.slot 24 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 25 6505))]⟩ 14 6⟩,
   ⟨12,[.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 118,.dead 117,.dead 116,.dead 115,.dead 114,.dead 113,.dead 112,.dead 111,.dead 110,.dead 109,.dead 104,.dead 95,.dead 74,.dead 44,.dead 28,.dead 19,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨13,[.dead 15,.dead 8,.live 48,.live 49,.assign (.slot 49 533) (.use (.copy (.slot 6 533)) true),.assign (.slot 48 1848) (.binary .lt (.move (.slot 49 533)) (.copy (.global 5 533)))],.bool (.move (.slot 48 1848)) 15 16⟩,
   ⟨14,[.dead 25,.live 26,.live 27,.assign (.slot 27 6506) (.ref .shared (.deref (.slot 20 6503) 0) (.lit (.unit) 603))],.call ⟨(.slot 26 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 27 6506))]⟩ 17 6⟩,
   ⟨15,[.dead 49],.jump 18⟩,
   ⟨16,[.dead 49,.live 50,.assign (.slot 50 1848) (.binary .eq (.copy (.global 5 533)) (.lit (.uint .usize 0) 533))],.bool (.move (.slot 50 1848)) 18 19⟩,
   ⟨17,[.dead 27],.call ⟨(.slot 22 8047),(.direct 1764 "snarks::packed_key_switch::impl::validate_geometry"),[(.move (.slot 23 55004)),(.move (.slot 24 533)),(.move (.slot 26 533))]⟩ 20 6⟩,
   ⟨18,[.live 87,.live 88,.live 89,.assign (.slot 89 20283) (.use (.lit (.text "key, endpoint or helper dimensions") 26645) true),.assign (.slot 88 6442) (.ref .shared (.deref (.slot 89 20283) 1340) (.copy (.metadata (.slot 89 20283) 533)))],.call ⟨(.slot 87 8046),(.direct 949 "snarks::packed_key_switch::error"),[(.move (.slot 88 6442))]⟩ 22 21⟩,
   ⟨19,[.live 51,.live 52,.live 53,.assign (.slot 114 18145) (.use (.copy (.field (.deref (.slot 1 53305) 3914) (.adt 91 none) 5 17658)) false),.assign (.slot 53 6512) (.ref .shared (.deref (.slot 114 18145) 0) (.lit (.unit) 603))],.call ⟨(.slot 52 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 53 6512))]⟩ 24 23⟩,
   ⟨20,[.dead 26,.dead 24,.dead 23],.call ⟨(.slot 21 32125),(.direct 945 "core::result::impl::branch"),[(.move (.slot 22 8047))]⟩ 25 6⟩,
   ⟨22,[.dead 88,.assign (.slot 0 8047) (.aggregate (.data 182 (some 1)) [(.move (.slot 87 8046))]),.dead 87,.dead 89,.dead 83,.dead 78],.jump 26⟩,
   ⟨24,[.dead 53,.live 54,.assign (.slot 54 533) (.use (.copy (.slot 6 533)) true),.assign (.slot 51 1848) (.binary .ne (.move (.slot 52 533)) (.move (.slot 54 533)))],.bool (.move (.slot 51 1848)) 27 28⟩,
   ⟨25,[.dead 22,.assign (.slot 28 1295) (.discriminant (.slot 21 32125))],.switchInt (.move (.slot 28 1295)) [(0,29),(1,30)] 12⟩,
   ⟨26,[.dead 67,.dead 58,.dead 55,.dead 51,.dead 50,.dead 48],.jump 31⟩,
   ⟨27,[.dead 54,.dead 52,.live 55,.live 56,.live 57,.assign (.slot 115 18146) (.use (.copy (.field (.deref (.slot 1 53305) 3914) (.adt 91 none) 5 26649)) false),.assign (.slot 57 6513) (.ref .shared (.deref (.slot 115 18146) 0) (.lit (.unit) 603))],.call ⟨(.slot 56 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 57 6513))]⟩ 33 32⟩,
   ⟨28,[.dead 54,.dead 52],.jump 34⟩,
   ⟨29,[.live 31,.assign (.slot 31 603) (.use (.copy (.field (.slot 21 32125) (.adt 585 (some 0)) 0 603)) true),.dead 31,.assign (.slot 122 1295) (.discriminant (.slot 21 32125))],.switchInt (.move (.slot 122 1295)) [(1,35)] 35⟩,
   ⟨30,[.live 29,.assign (.slot 29 32114) (.use (.move (.field (.slot 21 32125) (.adt 585 (some 1)) 0 32114)) true),.live 30,.assign (.slot 30 32114) (.use (.move (.slot 29 32114)) true)],.call ⟨(.slot 0 8047),(.direct 943 "core::result::impl::from_residual"),[(.move (.slot 30 32114))]⟩ 37 36⟩,
   ⟨31,[.dead 6,.dead 5,.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 118,.dead 117,.dead 116,.dead 115,.dead 114,.dead 113,.dead 112,.dead 111,.dead 110,.dead 109,.dead 104,.dead 95,.dead 74,.dead 44,.dead 28,.dead 19,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨33,[.dead 57,.assign (.slot 55 1848) (.binary .ne (.move (.slot 56 533)) (.copy (.global 5 533)))],.bool (.move (.slot 55 1848)) 38 39⟩,
   ⟨34,[.live 58,.live 59,.live 60,.assign (.slot 116 18148) (.use (.copy (.field (.deref (.slot 1 53305) 3914) (.adt 91 none) 5 28119)) false),.assign (.slot 60 6514) (.ref .shared (.deref (.slot 116 18148) 0) (.lit (.unit) 603))],.call ⟨(.slot 59 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 60 6514))]⟩ 41 40⟩,
   ⟨35,[.dead 21,.live 32,.live 33,.live 34,.assign (.slot 34 6507) (.ref .shared (.deref (.slot 20 6503) 0) (.lit (.unit) 603))],.call ⟨(.slot 33 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 34 6507))]⟩ 42 6⟩,
   ⟨37,[.dead 30,.dead 29,.assign (.slot 132 1295) (.discriminant (.slot 21 32125))],.switchInt (.move (.slot 132 1295)) [(1,43)] 43⟩,
   ⟨38,[.dead 56],.jump 18⟩,
   ⟨39,[.dead 56],.jump 34⟩,
   ⟨41,[.dead 60,.live 61,.live 62,.live 63,.assign (.slot 117 18149) (.use (.copy (.field (.deref (.slot 1 53305) 3914) (.adt 91 none) 0 7061)) false),.assign (.slot 63 6515) (.ref .shared (.deref (.slot 117 18149) 0) (.lit (.unit) 603))],.call ⟨(.slot 62 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 63 6515))]⟩ 45 44⟩,
   ⟨42,[.dead 34,.live 35,.assign (.slot 35 533) (.use (.copy (.slot 6 533)) true),.assign (.slot 32 1848) (.binary .ne (.move (.slot 33 533)) (.move (.slot 35 533)))],.bool (.move (.slot 32 1848)) 46 47⟩,
   ⟨43,[.dead 21],.jump 48⟩,
   ⟨45,[.dead 63,.live 64,.live 65,.live 66,.assign (.slot 66 533) (.use (.copy (.slot 6 533)) true)],.call ⟨(.slot 65 3061),(.direct 501 "core::num::impl::ilog2"),[(.move (.slot 66 533))]⟩ 50 49⟩,
   ⟨46,[.dead 35,.dead 33,.live 36,.live 37,.live 38,.assign (.slot 38 1864) (.use (.lit (.text "incompatible source widths") 26657) true),.assign (.slot 37 1863) (.ref .shared (.deref (.slot 38 1864) 1340) (.copy (.metadata (.slot 38 1864) 533)))],.call ⟨(.slot 36 8046),(.direct 949 "snarks::packed_key_switch::error"),[(.move (.slot 37 1863))]⟩ 51 6⟩,
   ⟨47,[.dead 35,.dead 33,.dead 32,.live 39,.live 40,.live 41,.live 42,.live 43,.assign (.slot 43 6511) (.ref .shared (.deref (.slot 20 6503) 0) (.lit (.unit) 603))],.call ⟨(.slot 42 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 43 6511))]⟩ 52 6⟩,
   ⟨48,[.dead 20,.dead 18,.dead 16],.drop (.slot 15 54995) 2405 53 8⟩,
   ⟨50,[.dead 66,.assign (.slot 64 533) (.cast (.scalar .u32 .usize) (.move (.slot 65 3061))),.dead 65,.assign (.slot 61 533) (.binary .wrapAdd (.move (.slot 62 533)) (.move (.slot 64 533))),.dead 64,.dead 62,.assign (.slot 58 1848) (.binary .ne (.move (.slot 59 533)) (.move (.slot 61 533)))],.bool (.move (.slot 58 1848)) 54 55⟩,
   ⟨51,[.dead 37,.assign (.slot 0 8047) (.aggregate (.data 182 (some 1)) [(.move (.slot 36 8046))]),.dead 36,.dead 38,.dead 32],.jump 48⟩,
   ⟨52,[.dead 43],.call ⟨(.slot 41 53411),(.direct 1643 "core::result::impl::map_err"),[(.move (.slot 42 17543)),(.lit (.function 952) 32664)]⟩ 56 6⟩,
   ⟨53,[.dead 15,.dead 8],.jump 31⟩,
   ⟨54,[.dead 61,.dead 59],.jump 18⟩,
   ⟨55,[.dead 61,.dead 59,.live 67,.live 68,.live 69,.assign (.slot 69 32135) (.ref .shared (.field (.deref (.slot 2 53739) 3176) (.adt 68 none) 2 3223) (.lit (.unit) 603))],.call ⟨(.slot 68 533),(.direct 86 "alloc::vec::impl::len"),[(.move (.slot 69 32135))]⟩ 58 57⟩,
   ⟨56,[.dead 42],.call ⟨(.slot 40 53407),(.direct 1644 "core::result::impl::branch"),[(.move (.slot 41 53411))]⟩ 59 6⟩,
   ⟨58,[.dead 69,.live 70,.live 71,.live 72,.live 73,.assign (.slot 73 32144) (.ref .shared (.deref (.slot 5 53816) 14213) (.lit (.unit) 603))],.call ⟨(.slot 72 32143),(.direct 947 "snarks::packed_key_switch::impl::digits"),[(.move (.slot 73 32144))]⟩ 61 60⟩,
   ⟨59,[.dead 41,.assign (.slot 44 1295) (.discriminant (.slot 40 53407))],.switchInt (.move (.slot 44 1295)) [(0,62),(1,63)] 12⟩,
   ⟨61,[.dead 73],.call ⟨(.slot 71 32139),(.direct 948 "core::result::impl::branch"),[(.move (.slot 72 32143))]⟩ 64 8⟩,
   ⟨62,[.live 47,.assign (.slot 47 393) (.use (.copy (.field (.slot 40 53407) (.adt 898 (some 0)) 0 393)) true),.assign (.slot 39 393) (.use (.copy (.slot 47 393)) true),.dead 47,.assign (.slot 123 1295) (.discriminant (.slot 40 53407))],.switchInt (.move (.slot 123 1295)) [(1,65)] 65⟩,
   ⟨63,[.live 45,.assign (.slot 45 32114) (.use (.move (.field (.slot 40 53407) (.adt 898 (some 1)) 0 32114)) true),.live 46,.assign (.slot 46 32114) (.use (.move (.slot 45 32114)) true)],.call ⟨(.slot 0 8047),(.direct 943 "core::result::impl::from_residual"),[(.move (.slot 46 32114))]⟩ 67 66⟩,
   ⟨64,[.dead 72,.assign (.slot 74 1295) (.discriminant (.slot 71 32139))],.switchInt (.move (.slot 74 1295)) [(0,68),(1,69)] 12⟩,
   ⟨65,[.dead 40,.dead 39,.dead 20,.dead 18,.dead 16],.jump 5⟩,
   ⟨67,[.dead 46,.dead 45,.assign (.slot 131 1295) (.discriminant (.slot 40 53407))],.switchInt (.move (.slot 131 1295)) [(1,70)] 70⟩,
   ⟨68,[.live 77,.assign (.slot 77 533) (.use (.copy (.field (.slot 71 32139) (.adt 586 (some 0)) 0 533)) true),.assign (.slot 70 533) (.use (.copy (.slot 77 533)) true),.dead 77,.assign (.slot 67 1848) (.binary .ne (.move (.slot 68 533)) (.move (.slot 70 533)))],.bool (.move (.slot 67 1848)) 71 72⟩,
   ⟨69,[.live 75,.assign (.slot 75 32114) (.use (.move (.field (.slot 71 32139) (.adt 586 (some 1)) 0 32114)) true),.live 76,.assign (.slot 76 32114) (.use (.move (.slot 75 32114)) true)],.call ⟨(.slot 0 8047),(.direct 943 "core::result::impl::from_residual"),[(.move (.slot 76 32114))]⟩ 74 73⟩,
   ⟨70,[.dead 40,.dead 39],.jump 48⟩,
   ⟨71,[.assign (.slot 124 1295) (.discriminant (.slot 71 32139))],.switchInt (.move (.slot 124 1295)) [(1,75)] 75⟩,
   ⟨72,[.assign (.slot 125 1295) (.discriminant (.slot 71 32139))],.switchInt (.move (.slot 125 1295)) [(1,76)] 76⟩,
   ⟨74,[.dead 76,.dead 75,.assign (.slot 130 1295) (.discriminant (.slot 71 32139))],.switchInt (.move (.slot 130 1295)) [(1,77)] 77⟩,
   ⟨75,[.dead 71,.dead 70,.dead 68],.jump 18⟩,
   ⟨76,[.dead 71,.dead 70,.dead 68,.live 78,.live 79,.live 80,.assign (.slot 80 48849) (.ref .shared (.deref (.slot 3 18435) 1371) (.copy (.metadata (.slot 3 18435) 533)))],.call ⟨(.slot 79 533),(.direct 236 "core::slice::impl::len"),[(.move (.slot 80 48849))]⟩ 79 78⟩,
   ⟨77,[.dead 71,.dead 70,.dead 68],.jump 26⟩,
   ⟨79,[.dead 80,.live 81,.live 82,.assign (.slot 82 533) (.use (.copy (.field (.deref (.slot 5 53816) 14213) (.adt 243 none) 0 533)) true),.assign (.slot 81 533) (.binary .wrapMul (.lit (.uint .usize 2) 533) (.move (.slot 82 533))),.dead 82,.assign (.slot 78 1848) (.binary .ne (.move (.slot 79 533)) (.move (.slot 81 533)))],.bool (.move (.slot 78 1848)) 80 81⟩,
   ⟨80,[.dead 81,.dead 79],.jump 18⟩,
   ⟨81,[.dead 81,.dead 79,.live 83,.live 84,.live 85,.assign (.slot 85 48850) (.ref .shared (.deref (.slot 4 18436) 1371) (.copy (.metadata (.slot 4 18436) 533)))],.call ⟨(.slot 84 533),(.direct 236 "core::slice::impl::len"),[(.move (.slot 85 48850))]⟩ 83 82⟩,
   ⟨83,[.dead 85,.live 86,.assign (.slot 86 533) (.use (.copy (.field (.deref (.slot 5 53816) 14213) (.adt 243 none) 1 533)) true),.assign (.slot 83 1848) (.binary .ne (.move (.slot 84 533)) (.move (.slot 86 533)))],.bool (.move (.slot 83 1848)) 84 85⟩,
   ⟨84,[.dead 86,.dead 84],.jump 18⟩,
   ⟨85,[.dead 86,.dead 84,.dead 83,.dead 78,.dead 67,.dead 58,.dead 55,.dead 51,.dead 50,.dead 48,.live 90,.live 91,.live 92,.live 93,.assign (.slot 118 18644) (.use (.copy (.field (.deref (.slot 1 53305) 3914) (.adt 91 none) 2 21795)) false),.assign (.slot 93 17601) (.ref .shared (.deref (.slot 118 18644) 0) (.lit (.unit) 603)),.live 94,.assign (.slot 94 55005) (.ref .shared (.deref (.slot 2 53739) 3176) (.lit (.unit) 603))],.call ⟨(.slot 92 32224),(.direct 959 "snarks::packed_key_switch::canonical::public_oracles"),[(.move (.slot 93 17601)),(.move (.slot 94 55005))]⟩ 87 86⟩,
   ⟨87,[.dead 94,.dead 93],.call ⟨(.slot 91 32220),(.direct 960 "core::result::impl::branch"),[(.move (.slot 92 32224))]⟩ 88 8⟩,
   ⟨88,[.assign (.slot 120 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 121 1848) (.use (.lit (.bool true) 1848) true),.dead 92,.assign (.slot 95 1295) (.discriminant (.slot 91 32220))],.switchInt (.move (.slot 95 1295)) [(0,89),(1,90)] 12⟩,
   ⟨89,[.live 98,.assign (.slot 98 7050) (.use (.move (.field (.slot 91 32220) (.adt 593 (some 0)) 0 7050)) true),.assign (.slot 90 7050) (.use (.move (.slot 98 7050)) true),.dead 98],.drop (.slot 90 7050) 348 91 92⟩,
   ⟨90,[.live 96,.assign (.slot 96 32114) (.use (.move (.field (.slot 91 32220) (.adt 593 (some 1)) 0 32114)) true),.live 97,.assign (.slot 97 32114) (.use (.move (.slot 96 32114)) true)],.call ⟨(.slot 0 8047),(.direct 943 "core::result::impl::from_residual"),[(.move (.slot 97 32114))]⟩ 93 92⟩,
   ⟨91,[.assign (.slot 126 1295) (.discriminant (.slot 91 32220))],.switchInt (.move (.slot 126 1295)) [(0,94)] 94⟩,
   ⟨93,[.dead 97,.dead 96,.assign (.slot 129 1295) (.discriminant (.slot 91 32220))],.switchInt (.move (.slot 129 1295)) [(0,95)] 95⟩,
   ⟨94,[.assign (.slot 120 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 121 1848) (.use (.lit (.bool false) 1848) true),.dead 91,.dead 90,.live 99,.live 100,.live 101,.live 102,.live 103,.assign (.slot 119 10832) (.use (.copy (.field (.deref (.slot 1 53305) 3914) (.adt 91 none) 5 17701)) false),.assign (.slot 103 17603) (.ref .shared (.deref (.slot 119 10832) 0) (.lit (.unit) 603))],.call ⟨(.slot 102 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 103 17603))]⟩ 97 96⟩,
   ⟨95,[.assign (.slot 120 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 121 1848) (.use (.lit (.bool false) 1848) true),.dead 91,.dead 90],.jump 31⟩,
   ⟨97,[.dead 103],.call ⟨(.slot 101 53411),(.direct 1643 "core::result::impl::map_err"),[(.move (.slot 102 17543)),(.lit (.function 952) 32664)]⟩ 98 8⟩,
   ⟨98,[.dead 102],.call ⟨(.slot 100 53407),(.direct 1644 "core::result::impl::branch"),[(.move (.slot 101 53411))]⟩ 99 8⟩,
   ⟨99,[.dead 101,.assign (.slot 104 1295) (.discriminant (.slot 100 53407))],.switchInt (.move (.slot 104 1295)) [(0,100),(1,101)] 12⟩,
   ⟨100,[.live 107,.assign (.slot 107 393) (.use (.copy (.field (.slot 100 53407) (.adt 898 (some 0)) 0 393)) true),.assign (.slot 99 393) (.use (.copy (.slot 107 393)) true),.dead 107,.assign (.slot 127 1295) (.discriminant (.slot 100 53407))],.switchInt (.move (.slot 127 1295)) [(1,102)] 102⟩,
   ⟨101,[.live 105,.assign (.slot 105 32114) (.use (.move (.field (.slot 100 53407) (.adt 898 (some 1)) 0 32114)) true),.live 106,.assign (.slot 106 32114) (.use (.move (.slot 105 32114)) true)],.call ⟨(.slot 0 8047),(.direct 943 "core::result::impl::from_residual"),[(.move (.slot 106 32114))]⟩ 104 103⟩,
   ⟨102,[.dead 100,.dead 99,.live 108,.assign (.slot 108 603) (.aggregate (.tuple) []),.assign (.slot 0 8047) (.aggregate (.data 182 (some 0)) [(.move (.slot 108 603))]),.dead 108,.dead 6,.dead 5,.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 118,.dead 117,.dead 116,.dead 115,.dead 114,.dead 113,.dead 112,.dead 111,.dead 110,.dead 109,.dead 104,.dead 95,.dead 74,.dead 44,.dead 28,.dead 19,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨104,[.dead 106,.dead 105,.assign (.slot 128 1295) (.discriminant (.slot 100 53407))],.switchInt (.move (.slot 128 1295)) [(1,105)] 105⟩,
   ⟨105,[.dead 100,.dead 99],.jump 31⟩]⟩

def labels : Nat → Hook := fun
  | 31 => .result ⟨4,0,62⟩
  | 47 => .call ⟨1,0,94⟩
  | 85 => .call ⟨2,0,170⟩
  | 94 => .call ⟨3,0,188⟩
  | 102 => .result ⟨4,0,204⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end helper26

namespace knownLoop
def ullbc : Body :=
  ⟨1081,4,[41574,533,18214,55076,55080,7480,533,533,1848,533,533,603,48298,7479,32181,32185,55083,55087,533,6496,55088,1295,32114,32114,7479,7480,1848,1848,1295,1295,1295],
  [⟨0,[.live 0,.live 21,.live 26,.live 27,.live 28,.live 29,.live 30,.assign (.slot 27 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 26 1848) (.use (.lit (.bool false) 1848) true),.live 5,.live 6,.assign (.slot 6 533) (.use (.copy (.slot 1 533)) true)],.call ⟨(.slot 5 7480),(.direct 489 "alloc::vec::impl::with_capacity"),[(.move (.slot 6 533))]⟩ 2 1⟩,
   ⟨2,[.dead 6,.live 7,.assign (.slot 7 533) (.use (.lit (.uint .usize 0) 533) true)],.jump 3⟩,
   ⟨3,[.live 8,.live 9,.assign (.slot 9 533) (.use (.copy (.slot 7 533)) true),.live 10,.assign (.slot 10 533) (.use (.copy (.slot 1 533)) true),.assign (.slot 8 1848) (.binary .lt (.move (.slot 9 533)) (.move (.slot 10 533)))],.bool (.move (.slot 8 1848)) 4 5⟩,
   ⟨4,[.dead 10,.dead 9,.live 11,.live 12,.assign (.slot 12 48298) (.ref .twoPhase (.slot 5 7480) (.lit (.unit) 603)),.live 13,.live 14,.live 15,.live 16,.assign (.slot 16 55083) (.ref .exclusive (.deref (.slot 4 55080) 109681) (.lit (.unit) 603)),.live 17,.live 18,.assign (.slot 18 533) (.use (.copy (.slot 7 533)) true),.live 19,.assign (.slot 19 6496) (.ref .shared (.deref (.slot 2 18214) 0) (.lit (.unit) 603)),.live 20,.assign (.slot 20 55088) (.ref .shared (.deref (.slot 3 55076) 41403) (.lit (.unit) 603)),.assign (.slot 17 55087) (.aggregate (.tuple) [(.move (.slot 18 533)),(.move (.slot 19 6496)),(.move (.slot 20 55088))])],.call ⟨(.slot 15 32185),(.trait 9 0 "core::ops::function::FnMut::call_mut"),[(.move (.slot 16 55083)),(.move (.slot 17 55087))]⟩ 7 6⟩,
   ⟨5,[.dead 10,.dead 9,.dead 8,.live 25,.assign (.slot 25 7480) (.use (.move (.slot 5 7480)) true),.assign (.slot 0 41574) (.aggregate (.data 646 (some 0)) [(.move (.slot 25 7480))]),.dead 25,.dead 7,.dead 5,.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 21,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨7,[.dead 20,.dead 19,.dead 18,.dead 17,.dead 16],.call ⟨(.slot 14 32181),(.direct 956 "core::result::impl::branch"),[(.move (.slot 15 32185))]⟩ 10 6⟩,
   ⟨10,[.assign (.slot 26 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 27 1848) (.use (.lit (.bool true) 1848) true),.dead 15,.assign (.slot 21 1295) (.discriminant (.slot 14 32181))],.switchInt (.move (.slot 21 1295)) [(0,11),(1,12)] 13⟩,
   ⟨11,[.live 24,.assign (.slot 24 7479) (.use (.move (.field (.slot 14 32181) (.adt 591 (some 0)) 0 7479)) true),.assign (.slot 13 7479) (.use (.move (.slot 24 7479)) true),.dead 24],.call ⟨(.slot 11 603),(.direct 495 "alloc::vec::impl::push"),[(.move (.slot 12 48298)),(.move (.slot 13 7479))]⟩ 15 14⟩,
   ⟨12,[.live 22,.assign (.slot 22 32114) (.use (.move (.field (.slot 14 32181) (.adt 591 (some 1)) 0 32114)) true),.live 23,.assign (.slot 23 32114) (.use (.move (.slot 22 32114)) true)],.call ⟨(.slot 0 41574),(.direct 1768 "core::result::impl::from_residual"),[(.move (.slot 23 32114))]⟩ 16 14⟩,
   ⟨13,[.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 21,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨15,[.dead 13,.dead 12,.assign (.slot 28 1295) (.discriminant (.slot 14 32181))],.switchInt (.move (.slot 28 1295)) [(0,17)] 17⟩,
   ⟨16,[.dead 23,.dead 22,.dead 13,.dead 12,.assign (.slot 29 1295) (.discriminant (.slot 14 32181))],.switchInt (.move (.slot 29 1295)) [(0,18)] 18⟩,
   ⟨17,[.assign (.slot 26 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 27 1848) (.use (.lit (.bool false) 1848) true),.dead 14,.dead 11,.assign (.slot 7 533) (.binary .wrapAdd (.copy (.slot 7 533)) (.lit (.uint .usize 1) 533)),.dead 8],.jump 3⟩,
   ⟨18,[.assign (.slot 26 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 27 1848) (.use (.lit (.bool false) 1848) true),.dead 14,.dead 11,.dead 8,.dead 7],.drop (.slot 5 7480) 521 19 8⟩,
   ⟨19,[.dead 5,.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 21,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 4 => .call ⟨1,0,8⟩
  | 5 => .result ⟨2,0,10⟩
  | 19 => .result ⟨2,0,38⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end knownLoop

namespace extractLoop
def ullbc : Body :=
  ⟨1093,4,[41574,533,55260,55262,55266,7480,533,533,1848,533,533,603,48301,7479,32181,32185,55268,55280,533,55284,41393,1295,32114,32114,7479,7480,1848,1848,1295,1295,1295],
  [⟨0,[.live 0,.live 21,.live 26,.live 27,.live 28,.live 29,.live 30,.assign (.slot 27 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 26 1848) (.use (.lit (.bool false) 1848) true),.live 5,.live 6,.assign (.slot 6 533) (.use (.copy (.slot 1 533)) true)],.call ⟨(.slot 5 7480),(.direct 489 "alloc::vec::impl::with_capacity"),[(.move (.slot 6 533))]⟩ 2 1⟩,
   ⟨2,[.dead 6,.live 7,.assign (.slot 7 533) (.use (.lit (.uint .usize 0) 533) true)],.jump 3⟩,
   ⟨3,[.live 8,.live 9,.assign (.slot 9 533) (.use (.copy (.slot 7 533)) true),.live 10,.assign (.slot 10 533) (.use (.copy (.slot 1 533)) true),.assign (.slot 8 1848) (.binary .lt (.move (.slot 9 533)) (.move (.slot 10 533)))],.bool (.move (.slot 8 1848)) 4 5⟩,
   ⟨4,[.dead 10,.dead 9,.live 11,.live 12,.assign (.slot 12 48301) (.ref .twoPhase (.slot 5 7480) (.lit (.unit) 603)),.live 13,.live 14,.live 15,.live 16,.assign (.slot 16 55268) (.ref .exclusive (.deref (.slot 4 55266) 109706) (.lit (.unit) 603)),.live 17,.live 18,.assign (.slot 18 533) (.use (.copy (.slot 7 533)) true),.live 19,.assign (.slot 19 55284) (.ref .shared (.deref (.slot 2 55260) 109709) (.lit (.unit) 603)),.live 20,.assign (.slot 20 41393) (.ref .shared (.deref (.slot 3 55262) 21522) (.lit (.unit) 603)),.assign (.slot 17 55280) (.aggregate (.tuple) [(.move (.slot 18 533)),(.move (.slot 19 55284)),(.move (.slot 20 41393))])],.call ⟨(.slot 15 32185),(.trait 9 0 "core::ops::function::FnMut::call_mut"),[(.move (.slot 16 55268)),(.move (.slot 17 55280))]⟩ 7 6⟩,
   ⟨5,[.dead 10,.dead 9,.dead 8,.live 25,.assign (.slot 25 7480) (.use (.move (.slot 5 7480)) true),.assign (.slot 0 41574) (.aggregate (.data 646 (some 0)) [(.move (.slot 25 7480))]),.dead 25,.dead 7,.dead 5,.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 21,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨7,[.dead 20,.dead 19,.dead 18,.dead 17,.dead 16],.call ⟨(.slot 14 32181),(.direct 956 "core::result::impl::branch"),[(.move (.slot 15 32185))]⟩ 10 6⟩,
   ⟨10,[.assign (.slot 26 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 27 1848) (.use (.lit (.bool true) 1848) true),.dead 15,.assign (.slot 21 1295) (.discriminant (.slot 14 32181))],.switchInt (.move (.slot 21 1295)) [(0,11),(1,12)] 13⟩,
   ⟨11,[.live 24,.assign (.slot 24 7479) (.use (.move (.field (.slot 14 32181) (.adt 591 (some 0)) 0 7479)) true),.assign (.slot 13 7479) (.use (.move (.slot 24 7479)) true),.dead 24],.call ⟨(.slot 11 603),(.direct 495 "alloc::vec::impl::push"),[(.move (.slot 12 48301)),(.move (.slot 13 7479))]⟩ 15 14⟩,
   ⟨12,[.live 22,.assign (.slot 22 32114) (.use (.move (.field (.slot 14 32181) (.adt 591 (some 1)) 0 32114)) true),.live 23,.assign (.slot 23 32114) (.use (.move (.slot 22 32114)) true)],.call ⟨(.slot 0 41574),(.direct 1768 "core::result::impl::from_residual"),[(.move (.slot 23 32114))]⟩ 16 14⟩,
   ⟨13,[.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 21,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨15,[.dead 13,.dead 12,.assign (.slot 28 1295) (.discriminant (.slot 14 32181))],.switchInt (.move (.slot 28 1295)) [(0,17)] 17⟩,
   ⟨16,[.dead 23,.dead 22,.dead 13,.dead 12,.assign (.slot 29 1295) (.discriminant (.slot 14 32181))],.switchInt (.move (.slot 29 1295)) [(0,18)] 18⟩,
   ⟨17,[.assign (.slot 26 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 27 1848) (.use (.lit (.bool false) 1848) true),.dead 14,.dead 11,.assign (.slot 7 533) (.binary .wrapAdd (.copy (.slot 7 533)) (.lit (.uint .usize 1) 533)),.dead 8],.jump 3⟩,
   ⟨18,[.assign (.slot 26 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 27 1848) (.use (.lit (.bool false) 1848) true),.dead 14,.dead 11,.dead 8,.dead 7],.drop (.slot 5 7480) 521 19 8⟩,
   ⟨19,[.dead 5,.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 21,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 4 => .call ⟨1,0,8⟩
  | 5 => .result ⟨2,0,10⟩
  | 19 => .result ⟨2,0,38⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end extractLoop

namespace directPreflight
def ullbc : Body :=
  ⟨1334,4,[46805,6378,18102,19372,29056,1848,19440,1848,57100,1848,45880,45867,46642,57129,53755,19631,6399,16219,1848,57131,28044,57132,57145,29842,19631,18134,1861,603,6217,6219,57147,57148,57152,57154,57155,17600,57156,57157,29340,57172],
  [⟨0,[.live 0,.live 5,.live 6,.assign (.slot 6 19440) (.ref .shared (.deref (.slot 3 19372) 7566) (.copy (.metadata (.slot 3 19372) 533)))],.call ⟨(.slot 5 1848),(.direct 736 "core::slice::impl::is_empty"),[(.move (.slot 6 19440))]⟩ 2 1⟩,
   ⟨2,[],.bool (.move (.slot 5 1848)) 3 4⟩,
   ⟨3,[.dead 6],.jump 5⟩,
   ⟨4,[.dead 6,.live 7,.live 8,.assign (.slot 8 57100) (.ref .shared (.deref (.slot 4 29056) 19642) (.copy (.metadata (.slot 4 29056) 533)))],.call ⟨(.slot 7 1848),(.direct 1946 "core::slice::impl::is_empty"),[(.move (.slot 8 57100))]⟩ 7 6⟩,
   ⟨5,[.live 15,.live 16,.live 17,.assign (.slot 17 16219) (.use (.lit (.text "mult-gkr lookup registry/request dimensions") 26632) true),.assign (.slot 16 6399) (.ref .shared (.deref (.slot 17 16219) 1340) (.copy (.metadata (.slot 17 16219) 533)))],.call ⟨(.slot 15 19631),(.direct 1337 "snarks::packed_extension_lookup::error"),[(.move (.slot 16 6399))]⟩ 9 8⟩,
   ⟨7,[],.bool (.move (.slot 7 1848)) 10 11⟩,
   ⟨9,[.dead 16,.assign (.slot 0 46805) (.aggregate (.data 761 (some 1)) [(.move (.slot 15 19631))]),.dead 15,.dead 17,.dead 9,.dead 7,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 39,.dead 38],.ret⟩,
   ⟨10,[.dead 8],.jump 5⟩,
   ⟨11,[.dead 8,.live 9,.live 10,.live 11,.live 12,.assign (.slot 12 46642) (.ref .shared (.deref (.slot 4 29056) 19642) (.copy (.metadata (.slot 4 29056) 533)))],.call ⟨(.slot 11 45867),(.direct 1338 "core::slice::impl::iter"),[(.move (.slot 12 46642))]⟩ 13 12⟩,
   ⟨13,[.assign (.slot 10 45880) (.ref .twoPhase (.slot 11 45867) (.lit (.unit) 603)),.dead 12,.live 13,.live 14,.assign (.slot 14 53755) (.ref .shared (.deref (.slot 3 19372) 7566) (.copy (.metadata (.slot 3 19372) 533))),.assign (.slot 13 57129) (.aggregate (.data 952 none) [(.move (.slot 14 53755))]),.dead 14],.call ⟨(.slot 9 1848),(.direct 1947 "core::slice::iter::impl::any"),[(.move (.slot 10 45880)),(.move (.slot 13 57129))]⟩ 15 14⟩,
   ⟨15,[],.bool (.move (.slot 9 1848)) 16 17⟩,
   ⟨16,[.dead 13,.dead 11,.dead 10],.jump 5⟩,
   ⟨17,[.dead 13,.dead 11,.dead 10,.dead 9,.dead 7,.dead 5,.live 18,.live 19,.live 20,.live 21,.assign (.slot 21 57132) (.ref .shared (.deref (.slot 3 19372) 7566) (.copy (.metadata (.slot 3 19372) 533)))],.call ⟨(.slot 20 28044),(.direct 746 "core::slice::impl::iter"),[(.move (.slot 21 57132))]⟩ 19 18⟩,
   ⟨19,[.assign (.slot 19 57131) (.ref .twoPhase (.slot 20 28044) (.lit (.unit) 603)),.dead 21,.live 22,.live 23,.assign (.slot 23 29842) (.ref .shared (.deref (.slot 3 19372) 7566) (.copy (.metadata (.slot 3 19372) 533))),.assign (.slot 22 57145) (.aggregate (.data 953 none) [(.move (.slot 23 29842))]),.dead 23],.call ⟨(.slot 18 1848),(.direct 1948 "core::slice::iter::impl::any"),[(.move (.slot 19 57131)),(.move (.slot 22 57145))]⟩ 21 20⟩,
   ⟨21,[],.bool (.move (.slot 18 1848)) 22 23⟩,
   ⟨22,[.dead 22,.dead 20,.dead 19,.live 24,.live 25,.live 26,.assign (.slot 26 1861) (.use (.lit (.text "mult-gkr lookup registry geometry") 18736) true),.assign (.slot 25 18134) (.ref .shared (.deref (.slot 26 1861) 1340) (.copy (.metadata (.slot 26 1861) 533)))],.call ⟨(.slot 24 19631),(.direct 1337 "snarks::packed_extension_lookup::error"),[(.move (.slot 25 18134))]⟩ 25 24⟩,
   ⟨23,[.dead 22,.dead 20,.dead 19,.dead 18,.live 27,.live 28,.assign (.slot 28 6217) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 29,.live 30,.live 31,.live 38,.assign (.slot 38 29340) (.aggregate (.array 1335 39) [(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 109) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 45) 1335),(.lit (.uint .u8 103) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 120) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 49) 1335)]),.live 39,.assign (.slot 39 57172) (.ref .shared (.slot 38 29340) (.lit (.unit) 603)),.assign (.slot 31 57148) (.use (.move (.slot 39 57172)) true),.assign (.slot 30 57147) (.ref .shared (.deref (.slot 31 57148) 29340) (.lit (.unit) 603)),.assign (.slot 29 6219) (.cast (.unsize 57147 57173 39) (.move (.slot 30 57147))),.dead 30,.live 32,.live 33,.assign (.slot 33 57154) (.ref .shared (.slot 4 29056) (.lit (.unit) 603)),.assign (.slot 32 57152) (.ref .shared (.deref (.slot 33 57154) 57174) (.lit (.unit) 603))],.call ⟨(.slot 27 603),(.direct 1949 "helper::transcript::impl::append_message"),[(.move (.slot 28 6217)),(.move (.slot 29 6219)),(.move (.slot 32 57152))]⟩ 27 26⟩,
   ⟨25,[.dead 25,.assign (.slot 0 46805) (.aggregate (.data 761 (some 1)) [(.move (.slot 24 19631))]),.dead 24,.dead 26,.dead 18,.dead 4,.dead 3,.dead 2,.dead 1,.dead 39,.dead 38],.ret⟩,
   ⟨27,[.dead 32,.dead 29,.dead 28,.dead 33,.dead 31,.dead 27,.live 34,.assign (.slot 34 57155) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 35,.assign (.slot 35 17600) (.ref .shared (.deref (.slot 2 18102) 0) (.lit (.unit) 603)),.live 36,.assign (.slot 36 57156) (.ref .shared (.deref (.slot 3 19372) 7566) (.copy (.metadata (.slot 3 19372) 533))),.live 37,.assign (.slot 37 57157) (.ref .shared (.deref (.slot 4 29056) 19642) (.copy (.metadata (.slot 4 29056) 533)))],.call ⟨(.slot 0 46805),(.direct 1950 "snarks::packed_extension_lookup::canonical::mult_gkr::issue_requests"),[(.move (.slot 34 57155)),(.move (.slot 35 17600)),(.move (.slot 36 57156)),(.move (.slot 37 57157))]⟩ 29 28⟩,
   ⟨29,[.dead 37,.dead 36,.dead 35,.dead 34,.dead 4,.dead 3,.dead 2,.dead 1,.dead 39,.dead 38],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 9 => .result ⟨3,0,18⟩
  | 23 => .visit ⟨1,0,46⟩
  | 25 => .result ⟨3,0,50⟩
  | 27 => .call ⟨2,0,54⟩
  | 29 => .result ⟨3,0,58⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end directPreflight

namespace multChild
def ullbc : Body :=
  ⟨1351,2,[31019,6378,57441,603,22001,16653,54287,54288,57468,57470,1458,57552,57526,57525,57553,57551,21490,15542,15543,18450,19993,31214,98025],
  [⟨0,[.live 0,.live 3,.live 4,.assign (.slot 4 22001) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 5,.live 6,.live 7,.live 21,.assign (.slot 21 31214) (.aggregate (.array 1335 36) [(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 109) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 45) 1335),(.lit (.uint .u8 103) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 109) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 49) 1335)]),.live 22,.assign (.slot 22 98025) (.ref .shared (.slot 21 31214) (.lit (.unit) 603)),.assign (.slot 7 54288) (.use (.move (.slot 22 98025)) true),.assign (.slot 6 54287) (.ref .shared (.deref (.slot 7 54288) 31214) (.lit (.unit) 603)),.assign (.slot 5 16653) (.cast (.unsize 54287 16745 36) (.move (.slot 6 54287))),.dead 6,.live 8,.live 9,.assign (.slot 9 57470) (.ref .shared (.slot 2 57441) (.lit (.unit) 603)),.assign (.slot 8 57468) (.ref .shared (.deref (.slot 9 57470) 109848) (.lit (.unit) 603))],.call ⟨(.slot 3 603),(.direct 1968 "helper::transcript::impl::append_message"),[(.move (.slot 4 22001)),(.move (.slot 5 16653)),(.move (.slot 8 57468))]⟩ 2 1⟩,
   ⟨2,[.dead 8,.dead 5,.dead 4,.dead 9,.dead 7,.dead 3,.live 10,.live 11,.live 12,.live 13,.live 14,.assign (.slot 14 57553) (.ref .shared (.deref (.slot 2 57441) 46828) (.copy (.metadata (.slot 2 57441) 533)))],.call ⟨(.slot 13 57525),(.direct 1969 "core::slice::impl::iter"),[(.move (.slot 14 57553))]⟩ 4 3⟩,
   ⟨4,[.dead 14],.call ⟨(.slot 12 57526),(.direct 1970 "core::iter::traits::iterator::Iterator::flatten"),[(.move (.slot 13 57525))]⟩ 6 5⟩,
   ⟨6,[.dead 13,.live 15,.assign (.slot 15 57551) (.aggregate (.data 961 none) [])],.call ⟨(.slot 11 57552),(.direct 1971 "core::iter::traits::iterator::Iterator::map"),[(.move (.slot 12 57526)),(.move (.slot 15 57551))]⟩ 8 7⟩,
   ⟨8,[.dead 15,.dead 12],.call ⟨(.slot 10 1458),(.direct 1972 "core::iter::traits::iterator::Iterator::collect"),[(.move (.slot 11 57552))]⟩ 10 9⟩,
   ⟨10,[.dead 11,.live 16,.assign (.slot 16 21490) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 17,.live 18,.live 19,.live 20,.assign (.slot 20 19993) (.ref .shared (.slot 10 1458) (.lit (.unit) 603)),.assign (.slot 19 18450) (.ref .shared (.deref (.slot 20 19993) 1458) (.lit (.unit) 603))],.call ⟨(.slot 18 15543),(.direct 73 "alloc::vec::impl::deref"),[(.move (.slot 19 18450))]⟩ 12 11⟩,
   ⟨12,[.assign (.slot 17 15542) (.ref .shared (.deref (.slot 18 15543) 1371) (.copy (.metadata (.slot 18 15543) 533))),.dead 19],.call ⟨(.slot 0 31019),(.direct 1973 "snarks::packed_extension_lookup::child"),[(.move (.slot 16 21490)),(.move (.slot 17 15542))]⟩ 15 11⟩,
   ⟨15,[.dead 20,.dead 18,.dead 17,.dead 16],.drop (.slot 10 1458) 338 16 13⟩,
   ⟨16,[.dead 10,.dead 2,.dead 1,.dead 22,.dead 21],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .visit ⟨1,0,0⟩
  | 12 => .visit ⟨2,0,24⟩
  | 16 => .result ⟨3,0,32⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end multChild

namespace topProducts
def ullbc : Body :=
  ⟨1352,4,[46903,50461,57610,57442,57613,46886,533,57614,533,1848,533,533,57100,603,57615,17040,57617,57618,33095,33142,46886,57622,46903,57623,533,57625,57626,533,533,1848,50249,57627,50252,57628,533,533,1848,57629,46886,1295,21333,21333,46886,46886,1848,1295,1295,1295,1984,98029],
  [⟨0,[.live 0,.live 28,.live 29,.live 35,.live 36,.live 39,.live 44,.live 45,.live 46,.live 47,.assign (.slot 44 1848) (.use (.lit (.bool false) 1848) true),.live 5,.live 6,.live 7,.assign (.slot 7 57614) (.ref .shared (.deref (.slot 4 57613) 31297) (.copy (.metadata (.slot 4 57613) 533)))],.call ⟨(.slot 6 533),(.direct 1536 "core::slice::impl::len"),[(.move (.slot 7 57614))]⟩ 2 1⟩,
   ⟨2,[.dead 7,.assign (.slot 44 1848) (.use (.lit (.bool true) 1848) true)],.call ⟨(.slot 5 46886),(.direct 1974 "alloc::vec::impl::with_capacity"),[(.move (.slot 6 533))]⟩ 4 3⟩,
   ⟨4,[.dead 6,.live 8,.assign (.slot 8 533) (.use (.lit (.uint .usize 0) 533) true)],.jump 5⟩,
   ⟨5,[.live 9,.live 10,.assign (.slot 10 533) (.use (.copy (.slot 8 533)) true),.live 11,.live 12,.assign (.slot 12 57100) (.ref .shared (.deref (.slot 2 57610) 19642) (.copy (.metadata (.slot 2 57610) 533)))],.call ⟨(.slot 11 533),(.direct 1335 "core::slice::impl::len"),[(.move (.slot 12 57100))]⟩ 7 6⟩,
   ⟨7,[.dead 12,.assign (.slot 9 1848) (.binary .lt (.move (.slot 10 533)) (.move (.slot 11 533)))],.bool (.move (.slot 9 1848)) 10 11⟩,
   ⟨10,[.dead 11,.dead 10,.live 13,.live 14,.assign (.slot 14 57615) (.ref .twoPhase (.deref (.slot 1 50461) 31019) (.lit (.unit) 603)),.live 15,.live 16,.live 17,.live 48,.assign (.slot 48 1984) (.aggregate (.array 1335 31) [(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 103) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 113) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 116) 1335)]),.live 49,.assign (.slot 49 98029) (.ref .shared (.slot 48 1984) (.lit (.unit) 603)),.assign (.slot 17 57618) (.use (.move (.slot 49 98029)) true),.assign (.slot 16 57617) (.ref .shared (.deref (.slot 17 57618) 1984) (.lit (.unit) 603)),.assign (.slot 15 17040) (.cast (.unsize 57617 1980 31) (.move (.slot 16 57617))),.dead 16,.live 18,.live 19,.assign (.slot 19 33142) (.ref .shared (.slot 8 533) (.lit (.unit) 603)),.assign (.slot 18 33095) (.ref .shared (.deref (.slot 19 33142) 533) (.lit (.unit) 603))],.call ⟨(.slot 13 603),(.direct 1975 "helper::transcript::impl::append_message"),[(.move (.slot 14 57615)),(.move (.slot 15 17040)),(.move (.slot 18 33095))]⟩ 13 6⟩,
   ⟨11,[.dead 11,.dead 10,.dead 9,.live 43,.assign (.slot 44 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 43 46886) (.use (.move (.slot 5 46886)) true),.assign (.slot 0 46903) (.aggregate (.data 767 (some 0)) [(.move (.slot 43 46886))]),.dead 43,.dead 8,.assign (.slot 44 1848) (.use (.lit (.bool false) 1848) true),.dead 5,.dead 47,.dead 46,.dead 45,.dead 44,.dead 39,.dead 36,.dead 35,.dead 29,.dead 28,.dead 4,.dead 3,.dead 2,.dead 1,.dead 49,.dead 48],.ret⟩,
   ⟨13,[.dead 18,.dead 15,.dead 14,.dead 19,.dead 17,.dead 13,.live 20,.live 21,.live 22,.live 23,.assign (.slot 23 57623) (.ref .twoPhase (.deref (.slot 1 50461) 31019) (.lit (.unit) 603)),.live 24,.assign (.slot 24 533) (.use (.copy (.slot 8 533)) true),.live 25,.live 26,.live 27,.assign (.slot 27 533) (.use (.copy (.slot 8 533)) true),.assign (.slot 28 533) (.use (.copy (.metadata (.slot 2 57610) 533)) false),.assign (.slot 29 1848) (.binary .lt (.copy (.slot 27 533)) (.copy (.slot 28 533)))],.check (.move (.slot 29 1848)) true (.bounds (.move (.slot 30 533)) (.copy (.slot 29 533))) 14 6⟩,
   ⟨14,[.assign (.slot 26 57626) (.ref .shared (.field (.index (.deref (.slot 2 57610) 19642) (.copy 27 533) 19499) (.adt 310 none) 0 28406) (.lit (.unit) 603)),.assign (.slot 25 57625) (.ref .shared (.deref (.slot 26 57626) 28406) (.lit (.unit) 603)),.live 30,.live 31,.live 32,.live 33,.live 34,.assign (.slot 34 533) (.use (.copy (.slot 8 533)) true),.assign (.slot 35 533) (.use (.copy (.metadata (.slot 3 57442) 533)) false),.assign (.slot 36 1848) (.binary .lt (.copy (.slot 34 533)) (.copy (.slot 35 533)))],.check (.move (.slot 36 1848)) true (.bounds (.move (.slot 37 533)) (.copy (.slot 36 533))) 15 6⟩,
   ⟨15,[.assign (.slot 33 57628) (.ref .shared (.index (.deref (.slot 3 57442) 46828) (.copy 34 533) 3194) (.lit (.unit) 603)),.assign (.slot 32 50252) (.ref .shared (.deref (.slot 33 57628) 3194) (.lit (.unit) 603))],.call ⟨(.slot 31 57627),(.direct 433 "alloc::vec::impl::deref"),[(.move (.slot 32 50252))]⟩ 16 6⟩,
   ⟨16,[.assign (.slot 30 50249) (.ref .shared (.deref (.slot 31 57627) 20909) (.copy (.metadata (.slot 31 57627) 533))),.dead 32,.live 37,.assign (.slot 37 57629) (.ref .shared (.deref (.slot 4 57613) 31297) (.copy (.metadata (.slot 4 57613) 533))),.live 38,.assign (.slot 44 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 38 46886) (.use (.move (.slot 5 46886)) true)],.call ⟨(.slot 22 46903),(.direct 1976 "snarks::packed_extension_lookup::canonical::mult_gkr::verifier::repeated_products"),[(.move (.slot 23 57623)),(.move (.slot 24 533)),(.move (.slot 25 57625)),(.move (.slot 30 50249)),(.move (.slot 37 57629)),(.move (.slot 38 46886))]⟩ 17 6⟩,
   ⟨17,[.dead 38,.dead 37,.dead 30,.dead 25,.dead 24,.dead 23],.call ⟨(.slot 21 57622),(.direct 1977 "core::result::impl::branch"),[(.move (.slot 22 46903))]⟩ 18 6⟩,
   ⟨18,[.dead 22,.assign (.slot 39 1295) (.discriminant (.slot 21 57622))],.switchInt (.move (.slot 39 1295)) [(0,19),(1,20)] 21⟩,
   ⟨19,[.live 42,.assign (.slot 42 46886) (.use (.move (.field (.slot 21 57622) (.adt 962 (some 0)) 0 46886)) true),.assign (.slot 20 46886) (.use (.move (.slot 42 46886)) true),.dead 42,.assign (.slot 44 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 5 46886) (.use (.move (.slot 20 46886)) true),.dead 20,.assign (.slot 46 1295) (.discriminant (.slot 21 57622))],.switchInt (.move (.slot 46 1295)) [(0,22)] 22⟩,
   ⟨20,[.live 40,.assign (.slot 40 21333) (.use (.copy (.field (.slot 21 57622) (.adt 962 (some 1)) 0 21333)) true),.live 41,.assign (.slot 41 21333) (.use (.copy (.slot 40 21333)) true)],.call ⟨(.slot 0 46903),(.direct 1978 "core::result::impl::from_residual"),[(.move (.slot 41 21333))]⟩ 24 23⟩,
   ⟨21,[.dead 47,.dead 46,.dead 45,.dead 44,.dead 39,.dead 36,.dead 35,.dead 29,.dead 28,.dead 4,.dead 3,.dead 2,.dead 1,.dead 49,.dead 48],.abort false⟩,
   ⟨22,[.dead 34,.dead 33,.dead 31,.dead 27,.dead 26,.dead 21,.assign (.slot 8 533) (.binary .wrapAdd (.copy (.slot 8 533)) (.lit (.uint .usize 1) 533)),.dead 9],.jump 5⟩,
   ⟨24,[.dead 41,.dead 40,.dead 20,.assign (.slot 45 1295) (.discriminant (.slot 21 57622))],.switchInt (.move (.slot 45 1295)) [(0,25)] 25⟩,
   ⟨25,[.dead 34,.dead 33,.dead 31,.dead 27,.dead 26,.dead 21,.dead 9,.dead 8,.assign (.slot 44 1848) (.use (.lit (.bool false) 1848) true),.dead 5,.dead 47,.dead 46,.dead 45,.dead 44,.dead 39,.dead 36,.dead 35,.dead 29,.dead 28,.dead 4,.dead 3,.dead 2,.dead 1,.dead 49,.dead 48],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 10 => .visit ⟨1,0,20⟩
  | 11 => .result ⟨3,0,22⟩
  | 16 => .call ⟨2,0,32⟩
  | 25 => .result ⟨3,0,50⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end topProducts


end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
