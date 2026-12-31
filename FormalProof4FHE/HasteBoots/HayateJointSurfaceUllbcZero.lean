module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceUllbcLayout
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBlocksZero

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-joint-surface.py.
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

namespace zero
def ullbc : Body :=
  ⟨409,3,[20321,6378,19370,30189,30190,30191,30192,30234],
  [⟨0,[.live 0,.live 4,.assign (.slot 4 30190) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 5,.assign (.slot 5 30191) (.ref .shared (.deref (.slot 2 19370) 7558) (.lit (.unit) 603)),.live 6,.assign (.slot 6 30192) (.ref .shared (.deref (.slot 3 30189) 10977) (.lit (.unit) 603)),.live 7,.assign (.slot 7 30234) (.aggregate (.data 541 none) [])],.call ⟨(.slot 0 20321),(.direct 844 "sumcheck::packed_zero::verify_with_rounds"),[(.move (.slot 4 30190)),(.move (.slot 5 30191)),(.move (.slot 6 30192)),(.move (.slot 7 30234))]⟩ 2 1⟩,
   ⟨2,[.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end zero

namespace packedRounds
def ullbc : Body :=
  ⟨1445,5,[48845,6378,19370,18435,58732,58733,533,45238,27992,58596,1295,22127,22127,533,1848,533,533,22115,58734,48792,29591,11264,6399,16219,22143,20361,45497,58735,19992,1295,22127,22127,603,57990,533,1458,18451,27999,28000,28001,23579,58736,1848,1848,1295,1295,1295,1295,1295,1295],
  [⟨0,[.live 0,.live 10,.live 29,.live 42,.live 43,.live 44,.live 45,.live 46,.live 47,.live 48,.live 49,.assign (.slot 43 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 42 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 43 1848) (.use (.lit (.bool true) 1848) true),.live 6,.live 7,.live 8,.live 9,.assign (.slot 9 58596) (.ref .shared (.deref (.slot 2 19370) 7558) (.lit (.unit) 603))],.call ⟨(.slot 8 27992),(.direct 741 "sumcheck::packed::impl::validate"),[(.move (.slot 9 58596))]⟩ 2 1⟩,
   ⟨2,[.dead 9],.call ⟨(.slot 7 45238),(.direct 1256 "core::result::impl::branch"),[(.move (.slot 8 27992))]⟩ 5 1⟩,
   ⟨5,[.dead 8,.assign (.slot 10 1295) (.discriminant (.slot 7 45238))],.switchInt (.move (.slot 10 1295)) [(0,7),(1,8)] 9⟩,
   ⟨7,[.live 13,.assign (.slot 13 533) (.use (.copy (.field (.slot 7 45238) (.adt 693 (some 0)) 0 533)) true),.assign (.slot 6 533) (.use (.copy (.slot 13 533)) true),.dead 13,.assign (.slot 44 1295) (.discriminant (.slot 7 45238))],.switchInt (.move (.slot 44 1295)) [(1,10)] 10⟩,
   ⟨8,[.live 11,.assign (.slot 11 22127) (.use (.move (.field (.slot 7 45238) (.adt 693 (some 1)) 0 22127)) true),.live 12,.assign (.slot 12 22127) (.use (.move (.slot 11 22127)) true)],.call ⟨(.slot 0 48845),(.direct 2058 "core::result::impl::from_residual"),[(.move (.slot 12 22127))]⟩ 12 11⟩,
   ⟨9,[.dead 49,.dead 48,.dead 47,.dead 46,.dead 45,.dead 44,.dead 43,.dead 42,.dead 29,.dead 10,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨10,[.dead 7,.live 14,.live 15,.assign (.slot 15 533) (.use (.copy (.field (.deref (.slot 2 19370) 7558) (.adt 153 none) 0 533)) true),.live 16,.assign (.slot 16 533) (.use (.copy (.slot 6 533)) true),.live 17,.live 18,.live 19,.live 20,.assign (.slot 20 29591) (.ref .shared (.field (.deref (.slot 4 58732) 21532) (.adt 358 none) 0 1459) (.lit (.unit) 603)),.assign (.slot 19 48792) (.ref .shared (.deref (.slot 20 29591) 1459) (.lit (.unit) 603))],.call ⟨(.slot 18 58734),(.direct 178 "alloc::vec::impl::deref"),[(.move (.slot 19 48792))]⟩ 13 1⟩,
   ⟨12,[.dead 12,.dead 11,.assign (.slot 47 1295) (.discriminant (.slot 7 45238))],.switchInt (.move (.slot 47 1295)) [(1,14)] 14⟩,
   ⟨13,[.assign (.slot 17 22115) (.ref .shared (.deref (.slot 18 58734) 11274) (.copy (.metadata (.slot 18 58734) 533))),.dead 19],.call ⟨(.slot 14 1848),(.direct 2043 "sumcheck::packed::proof_dimensions"),[(.move (.slot 15 533)),(.move (.slot 16 533)),(.move (.slot 17 22115))]⟩ 15 1⟩,
   ⟨14,[.dead 7],.jump 16⟩,
   ⟨15,[],.bool (.move (.slot 14 1848)) 17 18⟩,
   ⟨16,[.dead 6],.drop (.slot 5 58733) 2581 34 4⟩,
   ⟨17,[.dead 17,.dead 16,.dead 15,.dead 20,.dead 18,.dead 14,.live 24,.live 25,.live 26,.assign (.slot 26 45497) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 27,.assign (.slot 27 58735) (.ref .shared (.deref (.slot 2 19370) 7558) (.lit (.unit) 603)),.live 28,.assign (.slot 28 19992) (.ref .shared (.deref (.slot 3 18435) 1371) (.copy (.metadata (.slot 3 18435) 533)))],.call ⟨(.slot 25 20361),(.direct 2059 "sumcheck::packed::bind"),[(.move (.slot 26 45497)),(.move (.slot 27 58735)),(.move (.slot 28 19992))]⟩ 19 1⟩,
   ⟨18,[.dead 17,.dead 16,.dead 15,.dead 20,.dead 18,.live 21,.live 22,.live 23,.assign (.slot 23 16219) (.use (.lit (.text "incorrect packed proof length") 23646) true),.assign (.slot 22 6399) (.ref .shared (.deref (.slot 23 16219) 1340) (.copy (.metadata (.slot 23 16219) 533)))],.call ⟨(.slot 21 11264),(.direct 858 "sumcheck::packed::reject"),[(.move (.slot 22 6399))]⟩ 20 1⟩,
   ⟨19,[.dead 28,.dead 27,.dead 26],.call ⟨(.slot 24 22143),(.direct 494 "core::result::impl::branch"),[(.move (.slot 25 20361))]⟩ 21 1⟩,
   ⟨20,[.dead 22,.assign (.slot 0 48845) (.aggregate (.data 806 (some 1)) [(.move (.slot 21 11264))]),.dead 21,.dead 23,.dead 14],.jump 16⟩,
   ⟨21,[.dead 25,.assign (.slot 29 1295) (.discriminant (.slot 24 22143))],.switchInt (.move (.slot 29 1295)) [(0,22),(1,23)] 9⟩,
   ⟨22,[.live 32,.assign (.slot 32 603) (.use (.copy (.field (.slot 24 22143) (.adt 362 (some 0)) 0 603)) true),.dead 32,.assign (.slot 45 1295) (.discriminant (.slot 24 22143))],.switchInt (.move (.slot 45 1295)) [(1,24)] 24⟩,
   ⟨23,[.live 30,.assign (.slot 30 22127) (.use (.move (.field (.slot 24 22143) (.adt 362 (some 1)) 0 22127)) true),.live 31,.assign (.slot 31 22127) (.use (.move (.slot 30 22127)) true)],.call ⟨(.slot 0 48845),(.direct 2058 "core::result::impl::from_residual"),[(.move (.slot 31 22127))]⟩ 26 25⟩,
   ⟨24,[.dead 24,.live 33,.assign (.slot 33 57990) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 34,.assign (.slot 34 533) (.use (.copy (.field (.deref (.slot 2 19370) 7558) (.adt 153 none) 1 533)) true),.live 35,.live 36,.assign (.slot 36 18451) (.ref .shared (.deref (.slot 3 18435) 1371) (.copy (.metadata (.slot 3 18435) 533)))],.call ⟨(.slot 35 1458),(.direct 324 "alloc::slice::impl::to_vec"),[(.move (.slot 36 18451))]⟩ 27 1⟩,
   ⟨26,[.dead 31,.dead 30,.assign (.slot 46 1295) (.discriminant (.slot 24 22143))],.switchInt (.move (.slot 46 1295)) [(1,28)] 28⟩,
   ⟨27,[.assign (.slot 42 1848) (.use (.lit (.bool true) 1848) true),.dead 36,.live 37,.live 38,.live 39,.live 40,.assign (.slot 40 23579) (.ref .shared (.field (.deref (.slot 4 58732) 21532) (.adt 358 none) 0 1459) (.lit (.unit) 603)),.assign (.slot 39 28001) (.ref .shared (.deref (.slot 40 23579) 1459) (.lit (.unit) 603))],.call ⟨(.slot 38 28000),(.direct 178 "alloc::vec::impl::deref"),[(.move (.slot 39 28001))]⟩ 30 29⟩,
   ⟨28,[.dead 24],.jump 16⟩,
   ⟨30,[.assign (.slot 37 27999) (.ref .shared (.deref (.slot 38 28000) 11274) (.copy (.metadata (.slot 38 28000) 533))),.dead 39,.live 41,.assign (.slot 43 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 41 58736) (.use (.move (.slot 5 58733)) true),.assign (.slot 42 1848) (.use (.lit (.bool false) 1848) true)],.call ⟨(.slot 0 48845),(.direct 2060 "sumcheck::packed::verify_rounds"),[(.move (.slot 33 57990)),(.move (.slot 34 533)),(.move (.slot 35 1458)),(.move (.slot 37 27999)),(.move (.slot 41 58736))]⟩ 32 29⟩,
   ⟨32,[.dead 41,.dead 40,.dead 38,.dead 37,.assign (.slot 42 1848) (.use (.lit (.bool false) 1848) true),.dead 35,.dead 34,.dead 33,.dead 6,.dead 49,.dead 48,.dead 47,.dead 46,.dead 45,.dead 44,.dead 43,.dead 42,.dead 29,.dead 10,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨34,[.dead 49,.dead 48,.dead 47,.dead 46,.dead 45,.dead 44,.dead 43,.dead 42,.dead 29,.dead 10,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | 13 => .predicate ⟨2,0,26⟩
  | 17 => .call ⟨3,0,34⟩
  | 30 => .call ⟨4,0,60⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end packedRounds

namespace packedVisits
def ullbc : Body :=
  ⟨2060,5,[48845,6378,533,1458,45660,67472,7479,533,30384,533,1848,533,533,33070,43443,533,533,1848,22143,20361,533,15522,18509,30395,18504,18522,18505,18523,1295,22127,22127,603,603,21490,16741,67474,67475,19993,1458,67476,16745,67477,67478,533,1458,43487,18535,6888,23518,23519,30448,30312,7478,58640,58644,23951,18536,48849,65069,56053,1295,22127,22127,7478,22143,20361,67482,67487,67488,533,67489,60286,1295,22127,22127,603,603,67491,7478,48832,7479,1458,1848,1848,1295,1295,1295,1295,1295,1295,1295,1295,1295,44021,98599,26212,98600],
  [⟨0,[.live 0,.live 16,.live 17,.live 28,.live 60,.live 72,.live 82,.live 83,.live 84,.live 85,.live 86,.live 87,.live 88,.live 89,.live 90,.live 91,.live 92,.assign (.slot 83 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 82 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 83 1848) (.use (.lit (.bool true) 1848) true),.live 6,.live 7,.live 8,.assign (.slot 8 30384) (.ref .shared (.deref (.slot 4 45660) 11274) (.copy (.metadata (.slot 4 45660) 533)))],.call ⟨(.slot 7 533),(.direct 488 "core::slice::impl::len"),[(.move (.slot 8 30384))]⟩ 2 1⟩,
   ⟨2,[.dead 8],.call ⟨(.slot 6 7479),(.direct 602 "alloc::vec::impl::with_capacity"),[(.move (.slot 7 533))]⟩ 5 1⟩,
   ⟨5,[.dead 7,.live 9,.assign (.slot 9 533) (.use (.lit (.uint .usize 0) 533) true)],.jump 8⟩,
   ⟨8,[.live 10,.live 11,.assign (.slot 11 533) (.use (.copy (.slot 9 533)) true),.live 12,.live 13,.assign (.slot 13 33070) (.ref .shared (.deref (.slot 4 45660) 11274) (.copy (.metadata (.slot 4 45660) 533)))],.call ⟨(.slot 12 533),(.direct 488 "core::slice::impl::len"),[(.move (.slot 13 33070))]⟩ 11 10⟩,
   ⟨11,[.dead 13,.assign (.slot 10 1848) (.binary .lt (.move (.slot 11 533)) (.move (.slot 12 533)))],.bool (.move (.slot 10 1848)) 13 14⟩,
   ⟨13,[.dead 12,.dead 11,.live 14,.live 15,.assign (.slot 15 533) (.use (.copy (.slot 9 533)) true),.assign (.slot 16 533) (.use (.copy (.metadata (.slot 4 45660) 533)) false),.assign (.slot 17 1848) (.binary .lt (.copy (.slot 15 533)) (.copy (.slot 16 533)))],.check (.move (.slot 17 1848)) true (.bounds (.move (.slot 18 533)) (.copy (.slot 17 533))) 15 10⟩,
   ⟨14,[.dead 12,.dead 11,.dead 10,.live 79,.live 80,.assign (.slot 80 7479) (.use (.move (.slot 6 7479)) true),.live 81,.assign (.slot 83 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 81 1458) (.use (.move (.slot 3 1458)) true),.assign (.slot 79 48832) (.aggregate (.data 804 none) [(.move (.slot 80 7479)),(.move (.slot 81 1458))]),.dead 81,.dead 80,.assign (.slot 0 48845) (.aggregate (.data 806 (some 0)) [(.move (.slot 79 48832))]),.dead 79,.dead 9,.dead 6],.drop (.slot 5 67472) 2581 64 3⟩,
   ⟨15,[.assign (.slot 14 43443) (.ref .shared (.index (.deref (.slot 4 45660) 11274) (.copy 15 533) 1458) (.lit (.unit) 603)),.dead 15,.live 18,.live 19,.live 20,.assign (.slot 20 533) (.use (.copy (.slot 2 533)) true),.live 21,.live 22,.live 23,.assign (.slot 23 30395) (.ref .shared (.deref (.slot 14 43443) 1458) (.lit (.unit) 603))],.call ⟨(.slot 22 18509),(.direct 73 "alloc::vec::impl::deref"),[(.move (.slot 23 30395))]⟩ 16 10⟩,
   ⟨16,[.assign (.slot 21 15522) (.ref .shared (.deref (.slot 22 18509) 1371) (.copy (.metadata (.slot 22 18509) 533))),.dead 23,.live 24,.live 25,.live 26,.live 27,.assign (.slot 27 18523) (.ref .shared (.slot 3 1458) (.lit (.unit) 603)),.assign (.slot 26 18505) (.ref .shared (.deref (.slot 27 18523) 1458) (.lit (.unit) 603))],.call ⟨(.slot 25 18522),(.direct 73 "alloc::vec::impl::deref"),[(.move (.slot 26 18505))]⟩ 17 10⟩,
   ⟨17,[.assign (.slot 24 18504) (.ref .shared (.deref (.slot 25 18522) 1371) (.copy (.metadata (.slot 25 18522) 533))),.dead 26],.call ⟨(.slot 19 20361),(.direct 2589 "sumcheck::packed::check_round"),[(.move (.slot 20 533)),(.move (.slot 21 15522)),(.move (.slot 24 18504))]⟩ 18 10⟩,
   ⟨18,[.dead 24,.dead 21,.dead 20],.call ⟨(.slot 18 22143),(.direct 494 "core::result::impl::branch"),[(.move (.slot 19 20361))]⟩ 19 10⟩,
   ⟨19,[.dead 19,.assign (.slot 28 1295) (.discriminant (.slot 18 22143))],.switchInt (.move (.slot 28 1295)) [(0,20),(1,21)] 22⟩,
   ⟨20,[.live 31,.assign (.slot 31 603) (.use (.copy (.field (.slot 18 22143) (.adt 362 (some 0)) 0 603)) true),.dead 31,.assign (.slot 84 1295) (.discriminant (.slot 18 22143))],.switchInt (.move (.slot 84 1295)) [(1,23)] 23⟩,
   ⟨21,[.live 29,.assign (.slot 29 22127) (.use (.move (.field (.slot 18 22143) (.adt 362 (some 1)) 0 22127)) true),.live 30,.assign (.slot 30 22127) (.use (.move (.slot 29 22127)) true)],.call ⟨(.slot 0 48845),(.direct 2058 "core::result::impl::from_residual"),[(.move (.slot 30 22127))]⟩ 25 24⟩,
   ⟨22,[.dead 92,.dead 91,.dead 90,.dead 89,.dead 88,.dead 87,.dead 86,.dead 85,.dead 84,.dead 83,.dead 82,.dead 72,.dead 60,.dead 28,.dead 17,.dead 16,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 96,.dead 95,.dead 94,.dead 93],.abort false⟩,
   ⟨23,[.dead 27,.dead 25,.dead 22,.dead 18,.live 32,.live 33,.assign (.slot 33 21490) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 34,.live 35,.live 36,.live 93,.assign (.slot 93 44021) (.aggregate (.array 1335 12) [(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 100) 1335)]),.live 94,.assign (.slot 94 98599) (.ref .shared (.slot 93 44021) (.lit (.unit) 603)),.assign (.slot 36 67475) (.use (.move (.slot 94 98599)) true),.assign (.slot 35 67474) (.ref .shared (.deref (.slot 36 67475) 44021) (.lit (.unit) 603)),.assign (.slot 34 16741) (.cast (.unsize 67474 51599 12) (.move (.slot 35 67474))),.dead 35,.live 37,.assign (.slot 37 19993) (.ref .shared (.deref (.slot 14 43443) 1458) (.lit (.unit) 603))],.call ⟨(.slot 32 603),(.direct 2590 "helper::transcript::impl::append_message"),[(.move (.slot 33 21490)),(.move (.slot 34 16741)),(.move (.slot 37 19993))]⟩ 26 10⟩,
   ⟨25,[.dead 30,.dead 29,.assign (.slot 89 1295) (.discriminant (.slot 18 22143))],.switchInt (.move (.slot 89 1295)) [(1,27)] 27⟩,
   ⟨26,[.dead 37,.dead 34,.dead 33,.dead 36,.dead 32,.live 38,.live 39,.assign (.slot 39 67476) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 40,.live 41,.live 42,.live 95,.assign (.slot 95 26212) (.aggregate (.array 1335 29) [(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 103) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 115) 1335)]),.live 96,.assign (.slot 96 98600) (.ref .shared (.slot 95 26212) (.lit (.unit) 603)),.assign (.slot 42 67478) (.use (.move (.slot 96 98600)) true),.assign (.slot 41 67477) (.ref .shared (.deref (.slot 42 67478) 26212) (.lit (.unit) 603)),.assign (.slot 40 16745) (.cast (.unsize 67477 66861 29) (.move (.slot 41 67477))),.dead 41,.live 43,.assign (.slot 43 533) (.use (.copy (.slot 2 533)) true)],.call ⟨(.slot 38 1458),(.direct 486 "helper::transcript::impl::get_vec_challenge"),[(.move (.slot 39 67476)),(.move (.slot 40 16745)),(.move (.slot 43 533))]⟩ 28 10⟩,
   ⟨27,[.dead 27,.dead 25,.dead 22,.dead 18],.jump 29⟩,
   ⟨28,[.dead 43,.dead 40,.dead 39,.dead 42,.live 44,.live 45,.live 46,.live 47,.assign (.slot 47 6888) (.ref .shared (.deref (.slot 14 43443) 1458) (.lit (.unit) 603))],.call ⟨(.slot 46 18535),(.direct 73 "alloc::vec::impl::deref"),[(.move (.slot 47 6888))]⟩ 31 30⟩,
   ⟨29,[.dead 14,.dead 10,.dead 9],.drop (.slot 6 7479) 522 32 1⟩,
   ⟨31,[.assign (.slot 45 43487) (.ref .shared (.deref (.slot 46 18535) 1371) (.copy (.metadata (.slot 46 18535) 533))),.dead 47,.live 48,.live 49,.live 50,.live 51,.assign (.slot 51 30312) (.ref .shared (.slot 38 1458) (.lit (.unit) 603)),.assign (.slot 50 30448) (.ref .shared (.deref (.slot 51 30312) 1458) (.lit (.unit) 603))],.call ⟨(.slot 49 23519),(.direct 73 "alloc::vec::impl::deref"),[(.move (.slot 50 30448))]⟩ 34 30⟩,
   ⟨32,[.dead 6],.drop (.slot 5 67472) 2581 35 3⟩,
   ⟨34,[.assign (.slot 48 23518) (.ref .shared (.deref (.slot 49 23519) 1371) (.copy (.metadata (.slot 49 23519) 533))),.dead 50],.call ⟨(.slot 44 1458),(.direct 2591 "sumcheck::packed::round_values"),[(.move (.slot 45 43487)),(.move (.slot 48 23518))]⟩ 36 30⟩,
   ⟨35,[],.drop (.slot 3 1458) 338 65 7⟩,
   ⟨36,[.dead 48,.dead 45],.drop (.slot 3 1458) 338 37 38⟩,
   ⟨37,[.assign (.slot 83 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 3 1458) (.use (.move (.slot 44 1458)) true),.dead 44,.dead 51,.dead 49,.dead 46,.live 52,.live 53,.live 54,.live 55,.live 56,.live 57,.live 58,.live 59,.assign (.slot 59 56053) (.ref .shared (.slot 38 1458) (.lit (.unit) 603)),.assign (.slot 58 65069) (.ref .shared (.deref (.slot 59 56053) 1458) (.lit (.unit) 603))],.call ⟨(.slot 57 48849),(.direct 73 "alloc::vec::impl::deref"),[(.move (.slot 58 65069))]⟩ 39 30⟩,
   ⟨39,[.assign (.slot 56 18536) (.ref .shared (.deref (.slot 57 48849) 1371) (.copy (.metadata (.slot 57 48849) 533))),.dead 58],.call ⟨(.slot 55 23951),(.direct 587 "sumcheck::packed::challenge_pair"),[(.move (.slot 56 18536))]⟩ 40 30⟩,
   ⟨40,[.dead 56],.call ⟨(.slot 54 58644),(.direct 2050 "core::result::impl::map_err"),[(.move (.slot 55 23951)),(.lit (.function 2051) 58674)]⟩ 41 30⟩,
   ⟨41,[.dead 55],.call ⟨(.slot 53 58640),(.direct 2052 "core::result::impl::branch"),[(.move (.slot 54 58644))]⟩ 42 30⟩,
   ⟨42,[.dead 54,.assign (.slot 60 1295) (.discriminant (.slot 53 58640))],.switchInt (.move (.slot 60 1295)) [(0,43),(1,44)] 22⟩,
   ⟨43,[.live 63,.assign (.slot 63 7478) (.use (.move (.field (.slot 53 58640) (.adt 978 (some 0)) 0 7478)) true),.assign (.slot 82 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 52 7478) (.use (.move (.slot 63 7478)) true),.dead 63,.assign (.slot 85 1295) (.discriminant (.slot 53 58640))],.switchInt (.move (.slot 85 1295)) [(0,45)] 45⟩,
   ⟨44,[.live 61,.assign (.slot 61 22127) (.use (.move (.field (.slot 53 58640) (.adt 978 (some 1)) 0 22127)) true),.live 62,.assign (.slot 62 22127) (.use (.move (.slot 61 22127)) true)],.call ⟨(.slot 0 48845),(.direct 2058 "core::result::impl::from_residual"),[(.move (.slot 62 22127))]⟩ 47 46⟩,
   ⟨45,[.dead 59,.dead 57,.dead 53,.live 64,.live 65,.live 66,.assign (.slot 66 67482) (.ref .exclusive (.slot 5 67472) (.lit (.unit) 603)),.live 67,.live 68,.assign (.slot 68 67488) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 69,.assign (.slot 69 533) (.use (.copy (.slot 9 533)) true),.live 70,.live 71,.assign (.slot 71 60286) (.ref .shared (.slot 52 7478) (.lit (.unit) 603)),.assign (.slot 70 67489) (.ref .shared (.deref (.slot 71 60286) 7478) (.lit (.unit) 603)),.assign (.slot 67 67487) (.aggregate (.tuple) [(.move (.slot 68 67488)),(.move (.slot 69 533)),(.move (.slot 70 67489))])],.call ⟨(.slot 65 20361),(.trait 9 0 "core::ops::function::FnMut::call_mut"),[(.move (.slot 66 67482)),(.move (.slot 67 67487))]⟩ 49 48⟩,
   ⟨47,[.dead 62,.dead 61,.assign (.slot 88 1295) (.discriminant (.slot 53 58640))],.switchInt (.move (.slot 88 1295)) [(0,50)] 50⟩,
   ⟨49,[.dead 70,.dead 69,.dead 68,.dead 67,.dead 66],.call ⟨(.slot 64 22143),(.direct 494 "core::result::impl::branch"),[(.move (.slot 65 20361))]⟩ 52 48⟩,
   ⟨50,[.dead 59,.dead 57,.dead 53],.jump 53⟩,
   ⟨52,[.dead 65,.assign (.slot 72 1295) (.discriminant (.slot 64 22143))],.switchInt (.move (.slot 72 1295)) [(0,55),(1,56)] 22⟩,
   ⟨53,[.assign (.slot 82 1848) (.use (.lit (.bool false) 1848) true),.dead 52],.drop (.slot 38 1458) 338 57 10⟩,
   ⟨55,[.live 75,.assign (.slot 75 603) (.use (.copy (.field (.slot 64 22143) (.adt 362 (some 0)) 0 603)) true),.dead 75,.assign (.slot 86 1295) (.discriminant (.slot 64 22143))],.switchInt (.move (.slot 86 1295)) [(1,58)] 58⟩,
   ⟨56,[.live 73,.assign (.slot 73 22127) (.use (.move (.field (.slot 64 22143) (.adt 362 (some 1)) 0 22127)) true),.live 74,.assign (.slot 74 22127) (.use (.move (.slot 73 22127)) true)],.call ⟨(.slot 0 48845),(.direct 2058 "core::result::impl::from_residual"),[(.move (.slot 74 22127))]⟩ 60 59⟩,
   ⟨57,[.dead 38],.jump 29⟩,
   ⟨58,[.dead 71,.dead 64,.live 76,.live 77,.assign (.slot 77 67491) (.ref .twoPhase (.slot 6 7479) (.lit (.unit) 603)),.live 78,.assign (.slot 82 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 78 7478) (.use (.move (.slot 52 7478)) true)],.call ⟨(.slot 76 603),(.direct 604 "alloc::vec::impl::push"),[(.move (.slot 77 67491)),(.move (.slot 78 7478))]⟩ 61 48⟩,
   ⟨60,[.dead 74,.dead 73,.assign (.slot 87 1295) (.discriminant (.slot 64 22143))],.switchInt (.move (.slot 87 1295)) [(1,62)] 62⟩,
   ⟨61,[.dead 78,.dead 77,.dead 76,.assign (.slot 9 533) (.binary .wrapAdd (.copy (.slot 9 533)) (.lit (.uint .usize 1) 533)),.assign (.slot 82 1848) (.use (.lit (.bool false) 1848) true),.dead 52],.drop (.slot 38 1458) 338 63 10⟩,
   ⟨62,[.dead 71,.dead 64],.drop (.slot 52 7478) 1160 53 30⟩,
   ⟨63,[.dead 38,.dead 14,.dead 10],.jump 8⟩,
   ⟨64,[.dead 92,.dead 91,.dead 90,.dead 89,.dead 88,.dead 87,.dead 86,.dead 85,.dead 84,.dead 83,.dead 82,.dead 72,.dead 60,.dead 28,.dead 17,.dead 16,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 96,.dead 95,.dead 94,.dead 93],.ret⟩,
   ⟨65,[.dead 92,.dead 91,.dead 90,.dead 89,.dead 88,.dead 87,.dead 86,.dead 85,.dead 84,.dead 83,.dead 82,.dead 72,.dead 60,.dead 28,.dead 17,.dead 16,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 96,.dead 95,.dead 94,.dead 93],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 17 => .call ⟨1,0,34⟩
  | 23 => .visit ⟨2,0,46⟩
  | 26 => .visit ⟨3,0,52⟩
  | 34 => .visit ⟨4,0,68⟩
  | 39 => .call ⟨5,0,78⟩
  | 64 => .result ⟨6,0,128⟩
  | 65 => .result ⟨6,0,130⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end packedVisits

namespace round
def ullbc : Body :=
  ⟨2589,3,[20361,533,27211,18215,533,1848,533,533,1848,55565,457,457,533,533,533,1848,457,533,533,533,533,1848,55572,533,533,1848,11264,4669,4670,603],
  [⟨0,[.live 0,.live 14,.live 15,.live 20,.live 21,.live 24,.live 25,.live 4,.assign (.slot 4 533) (.use (.lit (.uint .usize 0) 533) true)],.jump 1⟩,
   ⟨1,[.live 5,.live 6,.assign (.slot 6 533) (.use (.copy (.slot 4 533)) true),.live 7,.assign (.slot 7 533) (.use (.copy (.slot 1 533)) true),.assign (.slot 5 1848) (.binary .lt (.move (.slot 6 533)) (.move (.slot 7 533)))],.bool (.move (.slot 5 1848)) 2 3⟩,
   ⟨2,[.dead 7,.dead 6,.live 8,.live 9,.live 10,.live 11,.live 12,.live 13,.assign (.slot 13 533) (.use (.copy (.slot 4 533)) true),.assign (.slot 12 533) (.binary .wrapMul (.lit (.uint .usize 2) 533) (.move (.slot 13 533))),.dead 13,.assign (.slot 14 533) (.use (.copy (.metadata (.slot 2 27211) 533)) false),.assign (.slot 15 1848) (.binary .lt (.copy (.slot 12 533)) (.copy (.slot 14 533)))],.check (.move (.slot 15 1848)) true (.bounds (.move (.slot 17 533)) (.copy (.slot 15 533))) 5 4⟩,
   ⟨3,[.dead 7,.dead 6,.dead 5,.live 29,.assign (.slot 29 603) (.aggregate (.tuple) []),.assign (.slot 0 20361) (.aggregate (.data 339 (some 0)) [(.move (.slot 29 603))]),.dead 29,.dead 4,.dead 25,.dead 24,.dead 21,.dead 20,.dead 15,.dead 14,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨5,[.assign (.slot 11 457) (.use (.copy (.index (.deref (.slot 2 27211) 1371) (.copy 12 533) 457)) true),.live 16,.live 17,.live 18,.live 19,.assign (.slot 19 533) (.use (.copy (.slot 4 533)) true),.assign (.slot 18 533) (.binary .wrapMul (.lit (.uint .usize 2) 533) (.move (.slot 19 533))),.dead 19,.assign (.slot 17 533) (.binary .wrapAdd (.move (.slot 18 533)) (.lit (.uint .usize 1) 533)),.dead 18,.assign (.slot 20 533) (.use (.copy (.metadata (.slot 2 27211) 533)) false),.assign (.slot 21 1848) (.binary .lt (.copy (.slot 17 533)) (.copy (.slot 20 533)))],.check (.move (.slot 21 1848)) true (.bounds (.move (.slot 23 533)) (.copy (.slot 20 533))) 7 6⟩,
   ⟨7,[.assign (.slot 16 457) (.use (.copy (.index (.deref (.slot 2 27211) 1371) (.copy 17 533) 457)) true)],.call ⟨(.slot 10 457),(.direct 323 "algebra::goldilocks::impl::add"),[(.move (.slot 11 457)),(.move (.slot 16 457))]⟩ 9 8⟩,
   ⟨9,[.assign (.slot 9 55565) (.ref .shared (.slot 10 457) (.lit (.unit) 603)),.dead 16,.dead 11,.live 22,.live 23,.assign (.slot 23 533) (.use (.copy (.slot 4 533)) true),.assign (.slot 24 533) (.use (.copy (.metadata (.slot 3 18215) 533)) false),.assign (.slot 25 1848) (.binary .lt (.copy (.slot 23 533)) (.copy (.slot 24 533)))],.check (.move (.slot 25 1848)) true (.bounds (.move (.slot 27 533)) (.copy (.slot 26 533))) 11 10⟩,
   ⟨11,[.assign (.slot 22 55572) (.ref .shared (.index (.deref (.slot 3 18215) 1371) (.copy 23 533) 457) (.lit (.unit) 603))],.call ⟨(.slot 8 1848),(.direct 1178 "algebra::goldilocks::impl::eq"),[(.move (.slot 9 55565)),(.move (.slot 22 55572))]⟩ 13 12⟩,
   ⟨13,[],.bool (.move (.slot 8 1848)) 14 15⟩,
   ⟨14,[.dead 22,.dead 9,.dead 23,.dead 17,.dead 12,.dead 10,.dead 8,.assign (.slot 4 533) (.binary .wrapAdd (.copy (.slot 4 533)) (.lit (.uint .usize 1) 533)),.dead 5],.jump 1⟩,
   ⟨15,[.dead 22,.dead 9,.dead 23,.dead 17,.dead 12,.dead 10,.live 26,.live 27,.live 28,.assign (.slot 28 4670) (.use (.lit (.text "packed round inconsistent with claim") 15526) true),.assign (.slot 27 4669) (.ref .shared (.deref (.slot 28 4670) 1340) (.copy (.metadata (.slot 28 4670) 533)))],.call ⟨(.slot 26 11264),(.direct 858 "sumcheck::packed::reject"),[(.move (.slot 27 4669))]⟩ 17 16⟩,
   ⟨17,[.dead 27,.assign (.slot 0 20361) (.aggregate (.data 339 (some 1)) [(.move (.slot 26 11264))]),.dead 26,.dead 28,.dead 8,.dead 5,.dead 4,.dead 25,.dead 24,.dead 21,.dead 20,.dead 15,.dead 14,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 3 => .result ⟨2,0,6⟩
  | 11 => .predicate ⟨1,0,22⟩
  | 17 => .result ⟨2,0,34⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end round

namespace zeroRounds
def ullbc : Body :=
  ⟨844,4,[20321,6378,19370,30189,30234,533,45238,27992,30190,30191,1295,22127,22127,533,22143,20361,48791,533,22114,22115,33606,48792,1295,22127,22127,603,1459,19449,48793,7478,1458,1458,48796,48806,48810,21490,48811,48812,48813,30282,40567,1295,22127,22127,48796,22143,20361,48816,48822,48823,48824,48825,1295,22127,22127,603,48832,48841,48845,1976,48846,48847,7558,48848,48850,18537,28067,29601,48853,48854,48875,48876,1295,22127,22127,48832,1458,533,20288,48877,20034,33255,29605,22346,29606,20294,48879,48880,48882,48883,7479,48907,48907,7478,603,48909,7479,20304,7479,1458,1458,1848,1848,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,48911],
  [⟨0,[.live 0,.live 10,.live 22,.live 41,.live 52,.live 72,.live 101,.live 102,.live 103,.live 104,.live 105,.live 106,.live 107,.live 108,.live 109,.live 110,.live 111,.live 112,.live 113,.live 114,.live 115,.live 116,.live 117,.live 118,.assign (.slot 102 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 101 1848) (.use (.lit (.bool false) 1848) true),.live 5,.live 6,.live 7,.live 8,.assign (.slot 8 30190) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 9,.assign (.slot 9 30191) (.ref .shared (.deref (.slot 2 19370) 7558) (.lit (.unit) 603))],.call ⟨(.slot 7 27992),(.direct 1438 "sumcheck::packed_zero::bind"),[(.move (.slot 8 30190)),(.move (.slot 9 30191))]⟩ 2 1⟩,
   ⟨2,[.dead 9,.dead 8],.call ⟨(.slot 6 45238),(.direct 1256 "core::result::impl::branch"),[(.move (.slot 7 27992))]⟩ 5 1⟩,
   ⟨5,[.dead 7,.assign (.slot 10 1295) (.discriminant (.slot 6 45238))],.switchInt (.move (.slot 10 1295)) [(0,6),(1,7)] 8⟩,
   ⟨6,[.live 13,.assign (.slot 13 533) (.use (.copy (.field (.slot 6 45238) (.adt 693 (some 0)) 0 533)) true),.assign (.slot 5 533) (.use (.copy (.slot 13 533)) true),.dead 13,.assign (.slot 103 1295) (.discriminant (.slot 6 45238))],.switchInt (.move (.slot 103 1295)) [(1,9)] 9⟩,
   ⟨7,[.live 11,.assign (.slot 11 22127) (.use (.move (.field (.slot 6 45238) (.adt 693 (some 1)) 0 22127)) true),.live 12,.assign (.slot 12 22127) (.use (.move (.slot 11 22127)) true)],.call ⟨(.slot 0 20321),(.direct 1439 "core::result::impl::from_residual"),[(.move (.slot 12 22127))]⟩ 11 10⟩,
   ⟨8,[.dead 118,.dead 117,.dead 116,.dead 115,.dead 114,.dead 113,.dead 112,.dead 111,.dead 110,.dead 109,.dead 108,.dead 107,.dead 106,.dead 105,.dead 104,.dead 103,.dead 102,.dead 101,.dead 72,.dead 52,.dead 41,.dead 22,.dead 10,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨9,[.dead 6,.live 14,.live 15,.live 16,.assign (.slot 16 48791) (.ref .shared (.deref (.slot 2 19370) 7558) (.lit (.unit) 603)),.live 17,.assign (.slot 17 533) (.use (.copy (.slot 5 533)) true),.live 18,.live 19,.live 20,.live 21,.assign (.slot 21 48792) (.ref .shared (.field (.deref (.slot 3 30189) 10977) (.adt 192 none) 0 1459) (.lit (.unit) 603)),.assign (.slot 20 33606) (.ref .shared (.deref (.slot 21 48792) 1459) (.lit (.unit) 603))],.call ⟨(.slot 19 22115),(.direct 178 "alloc::vec::impl::deref"),[(.move (.slot 20 33606))]⟩ 12 1⟩,
   ⟨11,[.dead 12,.dead 11,.assign (.slot 112 1295) (.discriminant (.slot 6 45238))],.switchInt (.move (.slot 112 1295)) [(1,13)] 13⟩,
   ⟨12,[.assign (.slot 18 22114) (.ref .shared (.deref (.slot 19 22115) 11274) (.copy (.metadata (.slot 19 22115) 533))),.dead 20],.call ⟨(.slot 15 20361),(.direct 1440 "sumcheck::packed_zero::check_first"),[(.move (.slot 16 48791)),(.move (.slot 17 533)),(.move (.slot 18 22114))]⟩ 14 1⟩,
   ⟨13,[.dead 6],.jump 15⟩,
   ⟨14,[.dead 18,.dead 17,.dead 16],.call ⟨(.slot 14 22143),(.direct 494 "core::result::impl::branch"),[(.move (.slot 15 20361))]⟩ 16 1⟩,
   ⟨15,[.dead 5],.drop (.slot 4 30234) 2038 89 3⟩,
   ⟨16,[.dead 15,.assign (.slot 22 1295) (.discriminant (.slot 14 22143))],.switchInt (.move (.slot 22 1295)) [(0,17),(1,18)] 8⟩,
   ⟨17,[.live 25,.assign (.slot 25 603) (.use (.copy (.field (.slot 14 22143) (.adt 362 (some 0)) 0 603)) true),.dead 25,.assign (.slot 104 1295) (.discriminant (.slot 14 22143))],.switchInt (.move (.slot 104 1295)) [(1,19)] 19⟩,
   ⟨18,[.live 23,.assign (.slot 23 22127) (.use (.move (.field (.slot 14 22143) (.adt 362 (some 1)) 0 22127)) true),.live 24,.assign (.slot 24 22127) (.use (.move (.slot 23 22127)) true)],.call ⟨(.slot 0 20321),(.direct 1439 "core::result::impl::from_residual"),[(.move (.slot 24 22127))]⟩ 21 20⟩,
   ⟨19,[.dead 21,.dead 19,.dead 14,.live 26,.live 27,.assign (.slot 27 19449) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 28,.assign (.slot 28 48793) (.ref .shared (.deref (.slot 2 19370) 7558) (.lit (.unit) 603))],.call ⟨(.slot 26 1459),(.direct 1441 "sumcheck::packed_zero::sample_points"),[(.move (.slot 27 19449)),(.move (.slot 28 48793))]⟩ 22 1⟩,
   ⟨21,[.dead 24,.dead 23,.assign (.slot 111 1295) (.discriminant (.slot 14 22143))],.switchInt (.move (.slot 111 1295)) [(1,23)] 23⟩,
   ⟨22,[.dead 28,.dead 27,.live 32,.live 33,.live 34,.live 35,.assign (.slot 35 21490) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 36,.assign (.slot 36 48811) (.ref .shared (.deref (.slot 2 19370) 7558) (.lit (.unit) 603)),.live 37,.live 38,.live 39,.live 40,.assign (.slot 40 40567) (.ref .shared (.field (.deref (.slot 3 30189) 10977) (.adt 192 none) 0 1459) (.lit (.unit) 603)),.assign (.slot 39 30282) (.ref .shared (.deref (.slot 40 40567) 1459) (.lit (.unit) 603))],.call ⟨(.slot 38 48813),(.direct 178 "alloc::vec::impl::deref"),[(.move (.slot 39 30282))]⟩ 25 24⟩,
   ⟨23,[.dead 21,.dead 19,.dead 14],.jump 15⟩,
   ⟨25,[.assign (.slot 37 48812) (.ref .shared (.deref (.slot 38 48813) 11274) (.copy (.metadata (.slot 38 48813) 533))),.dead 39],.call ⟨(.slot 34 48810),(.direct 1442 "sumcheck::packed_zero::reduce"),[(.move (.slot 35 21490)),(.move (.slot 36 48811)),(.move (.slot 37 48812))]⟩ 27 24⟩,
   ⟨27,[.dead 37,.dead 36,.dead 35],.call ⟨(.slot 33 48806),(.direct 1443 "core::result::impl::branch"),[(.move (.slot 34 48810))]⟩ 28 24⟩,
   ⟨28,[.dead 34,.assign (.slot 41 1295) (.discriminant (.slot 33 48806))],.switchInt (.move (.slot 41 1295)) [(0,29),(1,30)] 8⟩,
   ⟨29,[.live 44,.assign (.slot 44 48796) (.use (.move (.field (.slot 33 48806) (.adt 802 (some 0)) 0 48796)) true),.assign (.slot 32 48796) (.use (.move (.slot 44 48796)) true),.dead 44,.live 29,.assign (.slot 102 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 29 7478) (.use (.move (.field (.slot 32 48796) (.tuple 3) 0 7478)) true),.live 30,.assign (.slot 30 1458) (.use (.move (.field (.slot 32 48796) (.tuple 3) 1 1458)) true),.live 31,.assign (.slot 31 1458) (.use (.move (.field (.slot 32 48796) (.tuple 3) 2 1458)) true),.assign (.slot 105 1295) (.discriminant (.slot 33 48806))],.switchInt (.move (.slot 105 1295)) [(0,31)] 31⟩,
   ⟨30,[.live 42,.assign (.slot 42 22127) (.use (.move (.field (.slot 33 48806) (.adt 802 (some 1)) 0 22127)) true),.live 43,.assign (.slot 43 22127) (.use (.move (.slot 42 22127)) true)],.call ⟨(.slot 0 20321),(.direct 1439 "core::result::impl::from_residual"),[(.move (.slot 43 22127))]⟩ 33 32⟩,
   ⟨31,[.dead 40,.dead 38,.dead 33,.dead 32,.live 45,.live 46,.live 47,.assign (.slot 47 48816) (.ref .exclusive (.slot 4 30234) (.lit (.unit) 603)),.live 48,.live 49,.assign (.slot 49 48823) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 50,.live 51,.assign (.slot 51 48825) (.ref .shared (.slot 29 7478) (.lit (.unit) 603)),.assign (.slot 50 48824) (.ref .shared (.deref (.slot 51 48825) 7478) (.lit (.unit) 603)),.assign (.slot 48 48822) (.aggregate (.tuple) [(.move (.slot 49 48823)),(.lit (.uint .usize 0) 533),(.move (.slot 50 48824))])],.call ⟨(.slot 46 20361),(.trait 9 0 "core::ops::function::FnMut::call_mut"),[(.move (.slot 47 48816)),(.move (.slot 48 48822))]⟩ 35 34⟩,
   ⟨33,[.dead 43,.dead 42,.assign (.slot 110 1295) (.discriminant (.slot 33 48806))],.switchInt (.move (.slot 110 1295)) [(0,36)] 36⟩,
   ⟨35,[.dead 50,.dead 49,.dead 48,.dead 47],.call ⟨(.slot 45 22143),(.direct 494 "core::result::impl::branch"),[(.move (.slot 46 20361))]⟩ 39 34⟩,
   ⟨36,[.dead 40,.dead 38,.dead 33,.dead 32],.jump 40⟩,
   ⟨39,[.dead 46,.assign (.slot 52 1295) (.discriminant (.slot 45 22143))],.switchInt (.move (.slot 52 1295)) [(0,43),(1,44)] 8⟩,
   ⟨40,[],.drop (.slot 26 1459) 487 45 1⟩,
   ⟨43,[.live 55,.assign (.slot 55 603) (.use (.copy (.field (.slot 45 22143) (.adt 362 (some 0)) 0 603)) true),.dead 55,.assign (.slot 106 1295) (.discriminant (.slot 45 22143))],.switchInt (.move (.slot 106 1295)) [(1,47)] 47⟩,
   ⟨44,[.live 53,.assign (.slot 53 22127) (.use (.move (.field (.slot 45 22143) (.adt 362 (some 1)) 0 22127)) true),.live 54,.assign (.slot 54 22127) (.use (.move (.slot 53 22127)) true)],.call ⟨(.slot 0 20321),(.direct 1439 "core::result::impl::from_residual"),[(.move (.slot 54 22127))]⟩ 49 48⟩,
   ⟨45,[.dead 26],.jump 15⟩,
   ⟨47,[.dead 51,.dead 45,.live 56,.live 57,.live 58,.live 59,.assign (.slot 59 1976) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 60,.live 61,.live 62,.live 63,.assign (.slot 63 48848) (.ref .shared (.deref (.slot 2 19370) 7558) (.lit (.unit) 603))],.call ⟨(.slot 62 7558),(.direct 1444 "sumcheck::packed_zero::reduced_shape"),[(.move (.slot 63 48848))]⟩ 51 34⟩,
   ⟨49,[.dead 54,.dead 53,.assign (.slot 109 1295) (.discriminant (.slot 45 22143))],.switchInt (.move (.slot 109 1295)) [(1,52)] 52⟩,
   ⟨51,[.dead 63,.assign (.slot 61 48847) (.ref .shared (.slot 62 7558) (.lit (.unit) 603)),.assign (.slot 60 48846) (.ref .shared (.deref (.slot 61 48847) 7558) (.lit (.unit) 603)),.live 64,.live 65,.live 66,.live 67,.assign (.slot 67 29601) (.ref .shared (.slot 31 1458) (.lit (.unit) 603)),.assign (.slot 66 28067) (.ref .shared (.deref (.slot 67 29601) 1458) (.lit (.unit) 603))],.call ⟨(.slot 65 18537),(.direct 73 "alloc::vec::impl::deref"),[(.move (.slot 66 28067))]⟩ 54 53⟩,
   ⟨52,[.dead 51,.dead 45],.jump 55⟩,
   ⟨54,[.assign (.slot 64 48850) (.ref .shared (.deref (.slot 65 18537) 1371) (.copy (.metadata (.slot 65 18537) 533))),.dead 66,.live 68,.live 69,.assign (.slot 69 48854) (.ref .shared (.field (.deref (.slot 3 30189) 10977) (.adt 192 none) 1 21532) (.lit (.unit) 603)),.assign (.slot 68 48853) (.ref .shared (.deref (.slot 69 48854) 21532) (.lit (.unit) 603)),.live 70,.live 71,.assign (.slot 71 48876) (.ref .exclusive (.slot 4 30234) (.lit (.unit) 603)),.assign (.slot 70 48875) (.aggregate (.data 807 none) [(.move (.slot 71 48876))]),.dead 71],.call ⟨(.slot 58 48845),(.direct 1445 "sumcheck::packed::verify_with_rounds"),[(.move (.slot 59 1976)),(.move (.slot 60 48846)),(.move (.slot 64 48850)),(.move (.slot 68 48853)),(.move (.slot 70 48875))]⟩ 57 53⟩,
   ⟨55,[],.drop (.slot 31 1458) 338 58 37⟩,
   ⟨57,[.dead 70,.dead 68,.dead 64,.dead 60,.dead 59],.call ⟨(.slot 57 48841),(.direct 1446 "core::result::impl::branch"),[(.move (.slot 58 48845))]⟩ 59 53⟩,
   ⟨58,[.dead 31],.drop (.slot 30 1458) 338 60 41⟩,
   ⟨59,[.dead 58,.assign (.slot 72 1295) (.discriminant (.slot 57 48841))],.switchInt (.move (.slot 72 1295)) [(0,61),(1,62)] 8⟩,
   ⟨60,[.dead 30],.drop (.slot 29 7478) 1160 63 24⟩,
   ⟨61,[.live 75,.assign (.slot 75 48832) (.use (.move (.field (.slot 57 48841) (.adt 805 (some 0)) 0 48832)) true),.assign (.slot 101 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 56 48832) (.use (.move (.slot 75 48832)) true),.dead 75,.assign (.slot 107 1295) (.discriminant (.slot 57 48841))],.switchInt (.move (.slot 107 1295)) [(0,64)] 64⟩,
   ⟨62,[.live 73,.assign (.slot 73 22127) (.use (.move (.field (.slot 57 48841) (.adt 805 (some 1)) 0 22127)) true),.live 74,.assign (.slot 74 22127) (.use (.move (.slot 73 22127)) true)],.call ⟨(.slot 0 20321),(.direct 1439 "core::result::impl::from_residual"),[(.move (.slot 74 22127))]⟩ 66 65⟩,
   ⟨63,[.assign (.slot 102 1848) (.use (.lit (.bool false) 1848) true),.dead 29],.jump 40⟩,
   ⟨64,[.dead 69,.dead 67,.dead 65],.drop (.slot 62 7558) 357 67 68⟩,
   ⟨66,[.dead 74,.dead 73,.assign (.slot 108 1295) (.discriminant (.slot 57 48841))],.switchInt (.move (.slot 108 1295)) [(0,69)] 69⟩,
   ⟨67,[.dead 62,.dead 61,.dead 57,.live 76,.live 77,.assign (.slot 77 533) (.use (.copy (.field (.deref (.slot 2 19370) 7558) (.adt 153 none) 1 533)) true),.live 78,.live 79,.live 80,.live 81,.assign (.slot 81 33255) (.ref .shared (.slot 26 1459) (.lit (.unit) 603)),.assign (.slot 80 20034) (.ref .shared (.deref (.slot 81 33255) 1459) (.lit (.unit) 603))],.call ⟨(.slot 79 48877),(.direct 178 "alloc::vec::impl::deref"),[(.move (.slot 80 20034))]⟩ 70 68⟩,
   ⟨69,[.dead 69,.dead 67,.dead 65],.drop (.slot 62 7558) 357 73 34⟩,
   ⟨70,[.assign (.slot 78 20288) (.ref .shared (.deref (.slot 79 48877) 11274) (.copy (.metadata (.slot 79 48877) 533))),.dead 80,.live 82,.live 83,.live 84,.live 85,.assign (.slot 85 20294) (.ref .shared (.slot 30 1458) (.lit (.unit) 603)),.assign (.slot 84 29606) (.ref .shared (.deref (.slot 85 20294) 1458) (.lit (.unit) 603))],.call ⟨(.slot 83 22346),(.direct 73 "alloc::vec::impl::deref"),[(.move (.slot 84 29606))]⟩ 74 68⟩,
   ⟨73,[.dead 62,.dead 61,.dead 57,.assign (.slot 101 1848) (.use (.lit (.bool false) 1848) true),.dead 56],.jump 55⟩,
   ⟨74,[.assign (.slot 82 29605) (.ref .shared (.deref (.slot 83 22346) 1371) (.copy (.metadata (.slot 83 22346) 533))),.dead 84,.live 86,.live 87,.live 88,.live 89,.assign (.slot 89 48883) (.ref .shared (.field (.slot 56 48832) (.adt 804 none) 0 7479) (.lit (.unit) 603)),.assign (.slot 88 48882) (.ref .shared (.deref (.slot 89 48883) 7479) (.lit (.unit) 603))],.call ⟨(.slot 87 48880),(.direct 413 "alloc::vec::impl::deref"),[(.move (.slot 88 48882))]⟩ 77 68⟩,
   ⟨77,[.assign (.slot 86 48879) (.ref .shared (.deref (.slot 87 48880) 20349) (.copy (.metadata (.slot 87 48880) 533))),.dead 88],.call ⟨(.slot 76 1458),(.direct 1447 "sumcheck::packed_zero::evaluate_public_equality"),[(.move (.slot 77 533)),(.move (.slot 78 20288)),(.move (.slot 82 29605)),(.move (.slot 86 48879))]⟩ 78 68⟩,
   ⟨78,[.dead 86,.dead 82,.dead 78,.dead 77,.dead 89,.dead 87,.dead 85,.dead 83,.dead 81,.dead 79,.live 90,.live 91,.live 92],.call ⟨(.slot 92 48907),(.direct 1448 "alloc::boxed::impl::new_uninit"),[]⟩ 80 79⟩,
   ⟨80,[.live 93,.assign (.slot 102 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 93 7478) (.use (.move (.slot 29 7478)) true),.assign (.slot 118 48911) (.cast (.transmute 49051 48911) (.copy (.field (.field (.slot 92 48907) (.adt 808 none) 0 109452) (.adt 811 none) 0 49051))),.assign (.field (.field (.field (.deref (.slot 118 48911) 48906) (.adt 809 none) 1 109453) (.adt 813 none) 0 109454) (.adt 814 none) 0 48905) (.aggregate (.array 7478 1) [(.move (.slot 93 7478))]),.dead 93,.assign (.slot 91 48907) (.use (.move (.slot 92 48907)) true),.dead 92],.call ⟨(.slot 90 7479),(.direct 1449 "alloc::boxed::box_assume_init_into_vec_unsafe"),[(.move (.slot 91 48907))]⟩ 82 79⟩,
   ⟨82,[.dead 91,.live 94,.live 95,.assign (.slot 95 48909) (.ref .twoPhase (.slot 90 7479) (.lit (.unit) 603)),.live 96,.assign (.slot 101 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 96 7479) (.use (.move (.field (.slot 56 48832) (.adt 804 none) 0 7479)) true)],.call ⟨(.slot 94 603),(.direct 1450 "alloc::vec::impl::extend"),[(.move (.slot 95 48909)),(.move (.slot 96 7479))]⟩ 84 83⟩,
   ⟨84,[.dead 96,.dead 95,.dead 94,.live 97,.live 98,.assign (.slot 98 7479) (.use (.move (.slot 90 7479)) true),.live 99,.assign (.slot 99 1458) (.use (.move (.field (.slot 56 48832) (.adt 804 none) 1 1458)) true),.live 100,.assign (.slot 100 1458) (.use (.move (.slot 76 1458)) true),.assign (.slot 97 20304) (.aggregate (.data 333 none) [(.move (.slot 98 7479)),(.move (.slot 99 1458)),(.move (.slot 100 1458))]),.dead 100,.dead 99,.dead 98,.assign (.slot 0 20321) (.aggregate (.data 336 (some 0)) [(.move (.slot 97 20304))]),.dead 97,.dead 90,.dead 76,.assign (.slot 101 1848) (.use (.lit (.bool false) 1848) true),.dead 56],.drop (.slot 31 1458) 338 86 37⟩,
   ⟨86,[.dead 31],.drop (.slot 30 1458) 338 87 41⟩,
   ⟨87,[.dead 30,.assign (.slot 102 1848) (.use (.lit (.bool false) 1848) true),.dead 29],.drop (.slot 26 1459) 487 88 1⟩,
   ⟨88,[.dead 26,.dead 5],.drop (.slot 4 30234) 2038 90 3⟩,
   ⟨89,[.dead 118,.dead 117,.dead 116,.dead 115,.dead 114,.dead 113,.dead 112,.dead 111,.dead 110,.dead 109,.dead 108,.dead 107,.dead 106,.dead 105,.dead 104,.dead 103,.dead 102,.dead 101,.dead 72,.dead 52,.dead 41,.dead 22,.dead 10,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨90,[.dead 118,.dead 117,.dead 116,.dead 115,.dead 114,.dead 113,.dead 112,.dead 111,.dead 110,.dead 109,.dead 108,.dead 107,.dead 106,.dead 105,.dead 104,.dead 103,.dead 102,.dead 101,.dead 72,.dead 52,.dead 41,.dead 22,.dead 10,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | 12 => .call ⟨2,0,24⟩
  | 19 => .visit ⟨3,0,38⟩
  | 25 => .call ⟨4,0,50⟩
  | 54 => .call ⟨5,0,108⟩
  | 77 => .visit ⟨6,0,154⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end zeroRounds

namespace checks
def ullbc : Body :=
  ⟨179,6,[11265,6378,18102,22109,22111,22113,533,7480,533,22114,533,1848,533,533,22115,20304,22128,20321,22129,22130,22132,22133,22134,22136,533,1295,22127,22127,20304,1459,6502,533,22137,18451,18452,22139,18708,533,533,1848,533,533,22143,20361,22145,22146,22147,20249,20251,22149,1295,22127,22127,603,603,22152,7479,7480,1848,1295,1295,1295,1295,1295,1295],
  [⟨0,[.live 0,.live 25,.live 38,.live 39,.live 50,.live 58,.live 59,.live 60,.live 61,.live 62,.live 63,.live 64,.assign (.slot 58 1848) (.use (.lit (.bool false) 1848) true),.live 7,.live 8,.live 9,.assign (.slot 9 22114) (.ref .shared (.deref (.slot 5 22113) 11274) (.copy (.metadata (.slot 5 22113) 533)))],.call ⟨(.slot 8 533),(.direct 488 "core::slice::impl::len"),[(.move (.slot 9 22114))]⟩ 2 1⟩,
   ⟨2,[.dead 9],.call ⟨(.slot 7 7480),(.direct 489 "alloc::vec::impl::with_capacity"),[(.move (.slot 8 533))]⟩ 4 3⟩,
   ⟨4,[.dead 8,.live 10,.assign (.slot 10 533) (.use (.lit (.uint .usize 0) 533) true)],.jump 5⟩,
   ⟨5,[.live 11,.live 12,.assign (.slot 12 533) (.use (.copy (.slot 10 533)) true),.live 13,.live 14,.assign (.slot 14 22115) (.ref .shared (.deref (.slot 5 22113) 11274) (.copy (.metadata (.slot 5 22113) 533)))],.call ⟨(.slot 13 533),(.direct 488 "core::slice::impl::len"),[(.move (.slot 14 22115))]⟩ 7 6⟩,
   ⟨7,[.dead 14,.assign (.slot 11 1848) (.binary .lt (.move (.slot 12 533)) (.move (.slot 13 533)))],.bool (.move (.slot 11 1848)) 10 11⟩,
   ⟨10,[.dead 13,.dead 12,.live 15,.live 16,.live 17,.live 18,.assign (.slot 18 22129) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 19,.assign (.slot 19 22130) (.ref .shared (.deref (.slot 3 22109) 7558) (.lit (.unit) 603)),.live 20,.live 21,.live 22,.live 23,.assign (.slot 23 22136) (.ref .shared (.field (.deref (.slot 4 22111) 10728) (.adt 185 none) 0 10978) (.lit (.unit) 603)),.live 24,.assign (.slot 24 533) (.use (.copy (.slot 10 533)) true)],.call ⟨(.slot 22 22134),(.direct 490 "alloc::vec::impl::index"),[(.move (.slot 23 22136)),(.move (.slot 24 533))]⟩ 12 6⟩,
   ⟨11,[.dead 13,.dead 12,.dead 11,.live 57,.assign (.slot 57 7480) (.use (.move (.slot 7 7480)) true),.assign (.slot 0 11265) (.aggregate (.data 203 (some 0)) [(.move (.slot 57 7480))]),.dead 57,.dead 10,.dead 7,.dead 64,.dead 63,.dead 62,.dead 61,.dead 60,.dead 59,.dead 58,.dead 50,.dead 39,.dead 38,.dead 25,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨12,[.dead 24,.dead 23,.assign (.slot 21 22133) (.ref .shared (.deref (.slot 22 22134) 10977) (.lit (.unit) 603)),.assign (.slot 20 22132) (.ref .shared (.deref (.slot 21 22133) 10977) (.lit (.unit) 603))],.call ⟨(.slot 17 20321),(.direct 409 "sumcheck::packed_zero::verify"),[(.move (.slot 18 22129)),(.move (.slot 19 22130)),(.move (.slot 20 22132))]⟩ 13 6⟩,
   ⟨13,[.dead 20,.dead 19,.dead 18],.call ⟨(.slot 16 22128),(.direct 491 "core::result::impl::branch"),[(.move (.slot 17 20321))]⟩ 14 6⟩,
   ⟨14,[.dead 17,.assign (.slot 25 1295) (.discriminant (.slot 16 22128))],.switchInt (.move (.slot 25 1295)) [(0,15),(1,16)] 17⟩,
   ⟨15,[.live 28,.assign (.slot 28 20304) (.use (.move (.field (.slot 16 22128) (.adt 360 (some 0)) 0 20304)) true),.assign (.slot 58 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 15 20304) (.use (.move (.slot 28 20304)) true),.dead 28,.assign (.slot 59 1295) (.discriminant (.slot 16 22128))],.switchInt (.move (.slot 59 1295)) [(0,18)] 18⟩,
   ⟨16,[.live 26,.assign (.slot 26 22127) (.use (.move (.field (.slot 16 22128) (.adt 360 (some 1)) 0 22127)) true),.live 27,.assign (.slot 27 22127) (.use (.move (.slot 26 22127)) true)],.call ⟨(.slot 0 11265),(.direct 492 "core::result::impl::from_residual"),[(.move (.slot 27 22127))]⟩ 20 19⟩,
   ⟨17,[.dead 64,.dead 63,.dead 62,.dead 61,.dead 60,.dead 59,.dead 58,.dead 50,.dead 39,.dead 38,.dead 25,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨18,[.dead 22,.dead 21,.dead 16,.live 29,.live 30,.assign (.slot 30 6502) (.ref .shared (.deref (.slot 2 18102) 0) (.lit (.unit) 603)),.live 31,.assign (.slot 31 533) (.use (.copy (.field (.deref (.slot 3 22109) 7558) (.adt 153 none) 1 533)) true),.live 32,.assign (.slot 32 22137) (.ref .shared (.deref (.slot 4 22111) 10728) (.lit (.unit) 603)),.live 33,.live 34,.live 35,.live 36,.live 37,.assign (.slot 37 533) (.use (.copy (.slot 10 533)) true),.assign (.slot 38 533) (.use (.copy (.metadata (.slot 5 22113) 533)) false),.assign (.slot 39 1848) (.binary .lt (.copy (.slot 37 533)) (.copy (.slot 38 533)))],.check (.move (.slot 39 1848)) true (.bounds (.move (.slot 41 533)) (.copy (.slot 40 533))) 22 21⟩,
   ⟨20,[.dead 27,.dead 26,.assign (.slot 62 1295) (.discriminant (.slot 16 22128))],.switchInt (.move (.slot 62 1295)) [(0,23)] 23⟩,
   ⟨22,[.assign (.slot 36 18708) (.ref .shared (.index (.deref (.slot 5 22113) 11274) (.copy 37 533) 1458) (.lit (.unit) 603)),.assign (.slot 35 22139) (.ref .shared (.deref (.slot 36 18708) 1458) (.lit (.unit) 603))],.call ⟨(.slot 34 18452),(.direct 73 "alloc::vec::impl::deref"),[(.move (.slot 35 22139))]⟩ 26 21⟩,
   ⟨23,[.dead 22,.dead 21,.dead 16],.jump 27⟩,
   ⟨26,[.assign (.slot 33 18451) (.ref .shared (.deref (.slot 34 18452) 1371) (.copy (.metadata (.slot 34 18452) 533))),.dead 35,.live 40,.assign (.slot 40 533) (.use (.copy (.slot 6 533)) true),.live 41,.assign (.slot 41 533) (.use (.copy (.slot 10 533)) true)],.call ⟨(.slot 29 1459),(.direct 493 "snarks::packed_key_switch::canonical::protocol::folded::factors"),[(.move (.slot 30 6502)),(.move (.slot 31 533)),(.move (.slot 32 22137)),(.move (.slot 33 18451)),(.move (.slot 40 533)),(.move (.slot 41 533))]⟩ 31 21⟩,
   ⟨27,[.assign (.slot 58 1848) (.use (.lit (.bool false) 1848) true),.dead 15,.dead 11,.dead 10],.drop (.slot 7 7480) 521 32 8⟩,
   ⟨31,[.dead 41,.dead 40,.dead 33,.dead 32,.dead 31,.dead 30,.dead 37,.dead 36,.dead 34,.live 42,.live 43,.live 44,.assign (.slot 44 22145) (.ref .shared (.slot 15 20304) (.lit (.unit) 603)),.live 45,.assign (.slot 45 22146) (.ref .shared (.deref (.slot 3 22109) 7558) (.lit (.unit) 603)),.live 46,.live 47,.live 48,.live 49,.assign (.slot 49 22149) (.ref .shared (.slot 29 1459) (.lit (.unit) 603)),.assign (.slot 48 20251) (.ref .shared (.deref (.slot 49 22149) 1459) (.lit (.unit) 603))],.call ⟨(.slot 47 20249),(.direct 178 "alloc::vec::impl::deref"),[(.move (.slot 48 20251))]⟩ 35 34⟩,
   ⟨32,[.dead 7,.dead 64,.dead 63,.dead 62,.dead 61,.dead 60,.dead 59,.dead 58,.dead 50,.dead 39,.dead 38,.dead 25,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨35,[.assign (.slot 46 22147) (.ref .shared (.deref (.slot 47 20249) 11274) (.copy (.metadata (.slot 47 20249) 533))),.dead 48],.call ⟨(.slot 43 20361),(.direct 416 "sumcheck::packed_zero::impl::check"),[(.move (.slot 44 22145)),(.move (.slot 45 22146)),(.move (.slot 46 22147))]⟩ 37 34⟩,
   ⟨37,[.dead 46,.dead 45,.dead 44],.call ⟨(.slot 42 22143),(.direct 494 "core::result::impl::branch"),[(.move (.slot 43 20361))]⟩ 38 34⟩,
   ⟨38,[.dead 43,.assign (.slot 50 1295) (.discriminant (.slot 42 22143))],.switchInt (.move (.slot 50 1295)) [(0,39),(1,40)] 17⟩,
   ⟨39,[.live 53,.assign (.slot 53 603) (.use (.copy (.field (.slot 42 22143) (.adt 362 (some 0)) 0 603)) true),.dead 53,.assign (.slot 60 1295) (.discriminant (.slot 42 22143))],.switchInt (.move (.slot 60 1295)) [(1,41)] 41⟩,
   ⟨40,[.live 51,.assign (.slot 51 22127) (.use (.move (.field (.slot 42 22143) (.adt 362 (some 1)) 0 22127)) true),.live 52,.assign (.slot 52 22127) (.use (.move (.slot 51 22127)) true)],.call ⟨(.slot 0 11265),(.direct 492 "core::result::impl::from_residual"),[(.move (.slot 52 22127))]⟩ 43 42⟩,
   ⟨41,[.dead 49,.dead 47,.dead 42,.live 54,.live 55,.assign (.slot 55 22152) (.ref .twoPhase (.slot 7 7480) (.lit (.unit) 603)),.live 56,.assign (.slot 58 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 56 7479) (.use (.move (.field (.slot 15 20304) (.adt 333 none) 0 7479)) true)],.call ⟨(.slot 54 603),(.direct 495 "alloc::vec::impl::push"),[(.move (.slot 55 22152)),(.move (.slot 56 7479))]⟩ 44 34⟩,
   ⟨43,[.dead 52,.dead 51,.assign (.slot 61 1295) (.discriminant (.slot 42 22143))],.switchInt (.move (.slot 61 1295)) [(1,45)] 45⟩,
   ⟨44,[.dead 56,.dead 55,.dead 54,.assign (.slot 10 533) (.binary .wrapAdd (.copy (.slot 10 533)) (.lit (.uint .usize 1) 533))],.drop (.slot 29 1459) 487 46 21⟩,
   ⟨45,[.dead 49,.dead 47,.dead 42],.drop (.slot 29 1459) 487 47 21⟩,
   ⟨46,[.dead 29],.drop (.field (.slot 15 20304) (.adt 333 none) 1 1458) 338 48 49⟩,
   ⟨47,[.dead 29],.drop (.slot 15 20304) 845 27 6⟩,
   ⟨48,[],.drop (.field (.slot 15 20304) (.adt 333 none) 2 1458) 338 50 6⟩,
   ⟨50,[.assign (.slot 58 1848) (.use (.lit (.bool false) 1848) true),.dead 15,.dead 11],.jump 5⟩]⟩

def labels : Nat → Hook := fun
  | 11 => .result ⟨3,0,22⟩
  | 12 => .call ⟨1,0,24⟩
  | 32 => .result ⟨3,0,64⟩
  | 35 => .call ⟨2,0,70⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end checks


end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
