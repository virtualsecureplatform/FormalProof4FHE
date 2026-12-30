module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation
public import FormalProof4FHE.HasteBoots.HayateRustSource.UllbcLayout
public import FormalProof4FHE.HasteBoots.HayateRustSource.BlocksZero

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

namespace zero
def ullbc : Body :=
  ⟨416,3,[20883,7828,19981,30392,30393,30394,30395,30430],
  [⟨0,[.live 0,.live 4,.assign (.slot 4 30393) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 5,.assign (.slot 5 30394) (.ref .shared (.deref (.slot 2 19981) 8691) (.lit (.unit) 1353)),.live 6,.assign (.slot 6 30395) (.ref .shared (.deref (.slot 3 30392) 12083) (.lit (.unit) 1353)),.live 7,.assign (.slot 7 30430) (.aggregate (.data 563 none) [])],.call ⟨(.slot 0 20883),(.direct 817 "sumcheck::packed_zero::verify_with_rounds"),[(.move (.slot 4 30393)),(.move (.slot 5 30394)),(.move (.slot 6 30395)),(.move (.slot 7 30430))]⟩ 2 1⟩,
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
  ⟨1321,5,[47570,7828,19981,19109,55410,55411,827,44097,28289,55271,2140,22708,22708,827,2098,827,827,22697,55412,47520,29781,12304,7849,16947,22724,20921,44335,55413,20574,2140,22708,22708,1353,54702,827,2095,19125,28296,28297,28298,24092,55414,2098,2098,2140,2140,2140,2140,2140,2140],
  [⟨0,[.live 0,.live 10,.live 29,.live 42,.live 43,.live 44,.live 45,.live 46,.live 47,.live 48,.live 49,.assign (.slot 43 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 42 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 43 2098) (.use (.lit (.bool true) 2098) true),.live 6,.live 7,.live 8,.live 9,.assign (.slot 9 55271) (.ref .shared (.deref (.slot 2 19981) 8691) (.lit (.unit) 1353))],.call ⟨(.slot 8 28289),(.direct 718 "sumcheck::packed::impl::validate"),[(.move (.slot 9 55271))]⟩ 2 1⟩,
   ⟨2,[.dead 9],.call ⟨(.slot 7 44097),(.direct 1145 "core::result::impl::branch"),[(.move (.slot 8 28289))]⟩ 5 1⟩,
   ⟨5,[.dead 8,.assign (.slot 10 2140) (.discriminant (.slot 7 44097))],.switchInt (.move (.slot 10 2140)) [(0,7),(1,8)] 9⟩,
   ⟨7,[.live 13,.assign (.slot 13 827) (.use (.copy (.field (.slot 7 44097) (.adt 692 (some 0)) 0 827)) true),.assign (.slot 6 827) (.use (.copy (.slot 13 827)) true),.dead 13,.assign (.slot 44 2140) (.discriminant (.slot 7 44097))],.switchInt (.move (.slot 44 2140)) [(1,10)] 10⟩,
   ⟨8,[.live 11,.assign (.slot 11 22708) (.use (.move (.field (.slot 7 44097) (.adt 692 (some 1)) 0 22708)) true),.live 12,.assign (.slot 12 22708) (.use (.move (.slot 11 22708)) true)],.call ⟨(.slot 0 47570),(.direct 1775 "core::result::impl::from_residual"),[(.move (.slot 12 22708))]⟩ 12 11⟩,
   ⟨9,[.dead 49,.dead 48,.dead 47,.dead 46,.dead 45,.dead 44,.dead 43,.dead 42,.dead 29,.dead 10,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨10,[.dead 7,.live 14,.live 15,.assign (.slot 15 827) (.use (.copy (.field (.deref (.slot 2 19981) 8691) (.adt 178 none) 0 827)) true),.live 16,.assign (.slot 16 827) (.use (.copy (.slot 6 827)) true),.live 17,.live 18,.live 19,.live 20,.assign (.slot 20 29781) (.ref .shared (.field (.deref (.slot 4 55410) 22178) (.adt 383 none) 0 4658) (.lit (.unit) 1353)),.assign (.slot 19 47520) (.ref .shared (.deref (.slot 20 29781) 4658) (.lit (.unit) 1353))],.call ⟨(.slot 18 55412),(.direct 188 "alloc::vec::impl::deref"),[(.move (.slot 19 47520))]⟩ 13 1⟩,
   ⟨12,[.dead 12,.dead 11,.assign (.slot 47 2140) (.discriminant (.slot 7 44097))],.switchInt (.move (.slot 47 2140)) [(1,14)] 14⟩,
   ⟨13,[.assign (.slot 17 22697) (.ref .shared (.deref (.slot 18 55412) 12314) (.copy (.metadata (.slot 18 55412) 827))),.dead 19],.call ⟨(.slot 14 2098),(.direct 1760 "sumcheck::packed::proof_dimensions"),[(.move (.slot 15 827)),(.move (.slot 16 827)),(.move (.slot 17 22697))]⟩ 15 1⟩,
   ⟨14,[.dead 7],.jump 16⟩,
   ⟨15,[],.bool (.move (.slot 14 2098)) 17 18⟩,
   ⟨16,[.dead 6],.drop (.slot 5 55411) 2105 34 4⟩,
   ⟨17,[.dead 17,.dead 16,.dead 15,.dead 20,.dead 18,.dead 14,.live 24,.live 25,.live 26,.assign (.slot 26 44335) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 27,.assign (.slot 27 55413) (.ref .shared (.deref (.slot 2 19981) 8691) (.lit (.unit) 1353)),.live 28,.assign (.slot 28 20574) (.ref .shared (.deref (.slot 3 19109) 2201) (.copy (.metadata (.slot 3 19109) 827)))],.call ⟨(.slot 25 20921),(.direct 1776 "sumcheck::packed::bind"),[(.move (.slot 26 44335)),(.move (.slot 27 55413)),(.move (.slot 28 20574))]⟩ 19 1⟩,
   ⟨18,[.dead 17,.dead 16,.dead 15,.dead 20,.dead 18,.live 21,.live 22,.live 23,.assign (.slot 23 16947) (.use (.lit (.text "incorrect packed proof length") 24155) true),.assign (.slot 22 7849) (.ref .shared (.deref (.slot 23 16947) 2172) (.copy (.metadata (.slot 23 16947) 827)))],.call ⟨(.slot 21 12304),(.direct 831 "sumcheck::packed::reject"),[(.move (.slot 22 7849))]⟩ 20 1⟩,
   ⟨19,[.dead 28,.dead 27,.dead 26],.call ⟨(.slot 24 22724),(.direct 497 "core::result::impl::branch"),[(.move (.slot 25 20921))]⟩ 21 1⟩,
   ⟨20,[.dead 22,.assign (.slot 0 47570) (.aggregate (.data 806 (some 1)) [(.move (.slot 21 12304))]),.dead 21,.dead 23,.dead 14],.jump 16⟩,
   ⟨21,[.dead 25,.assign (.slot 29 2140) (.discriminant (.slot 24 22724))],.switchInt (.move (.slot 29 2140)) [(0,22),(1,23)] 9⟩,
   ⟨22,[.live 32,.assign (.slot 32 1353) (.use (.copy (.field (.slot 24 22724) (.adt 387 (some 0)) 0 1353)) true),.dead 32,.assign (.slot 45 2140) (.discriminant (.slot 24 22724))],.switchInt (.move (.slot 45 2140)) [(1,24)] 24⟩,
   ⟨23,[.live 30,.assign (.slot 30 22708) (.use (.move (.field (.slot 24 22724) (.adt 387 (some 1)) 0 22708)) true),.live 31,.assign (.slot 31 22708) (.use (.move (.slot 30 22708)) true)],.call ⟨(.slot 0 47570),(.direct 1775 "core::result::impl::from_residual"),[(.move (.slot 31 22708))]⟩ 26 25⟩,
   ⟨24,[.dead 24,.live 33,.assign (.slot 33 54702) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 34,.assign (.slot 34 827) (.use (.copy (.field (.deref (.slot 2 19981) 8691) (.adt 178 none) 1 827)) true),.live 35,.live 36,.assign (.slot 36 19125) (.ref .shared (.deref (.slot 3 19109) 2201) (.copy (.metadata (.slot 3 19109) 827)))],.call ⟨(.slot 35 2095),(.direct 330 "alloc::slice::impl::to_vec"),[(.move (.slot 36 19125))]⟩ 27 1⟩,
   ⟨26,[.dead 31,.dead 30,.assign (.slot 46 2140) (.discriminant (.slot 24 22724))],.switchInt (.move (.slot 46 2140)) [(1,28)] 28⟩,
   ⟨27,[.assign (.slot 42 2098) (.use (.lit (.bool true) 2098) true),.dead 36,.live 37,.live 38,.live 39,.live 40,.assign (.slot 40 24092) (.ref .shared (.field (.deref (.slot 4 55410) 22178) (.adt 383 none) 0 4658) (.lit (.unit) 1353)),.assign (.slot 39 28298) (.ref .shared (.deref (.slot 40 24092) 4658) (.lit (.unit) 1353))],.call ⟨(.slot 38 28297),(.direct 188 "alloc::vec::impl::deref"),[(.move (.slot 39 28298))]⟩ 30 29⟩,
   ⟨28,[.dead 24],.jump 16⟩,
   ⟨30,[.assign (.slot 37 28296) (.ref .shared (.deref (.slot 38 28297) 12314) (.copy (.metadata (.slot 38 28297) 827))),.dead 39,.live 41,.assign (.slot 43 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 41 55414) (.use (.move (.slot 5 55411)) true),.assign (.slot 42 2098) (.use (.lit (.bool false) 2098) true)],.call ⟨(.slot 0 47570),(.direct 1777 "sumcheck::packed::verify_rounds"),[(.move (.slot 33 54702)),(.move (.slot 34 827)),(.move (.slot 35 2095)),(.move (.slot 37 28296)),(.move (.slot 41 55414))]⟩ 32 29⟩,
   ⟨32,[.dead 41,.dead 40,.dead 38,.dead 37,.assign (.slot 42 2098) (.use (.lit (.bool false) 2098) true),.dead 35,.dead 34,.dead 33,.dead 6,.dead 49,.dead 48,.dead 47,.dead 46,.dead 45,.dead 44,.dead 43,.dead 42,.dead 29,.dead 10,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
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
  ⟨1777,5,[47570,7828,827,2095,44494,61525,8617,827,30570,827,2098,827,827,32186,42371,827,827,2098,22724,20921,827,16257,19183,30581,19178,19196,19179,19197,2140,22708,22708,1353,1353,22115,17450,61527,61528,20575,2095,61529,17454,61530,61531,827,2095,42413,19209,8066,24036,24037,30633,30500,8616,55320,55324,24450,19210,47574,59250,52836,2140,22708,22708,8616,22724,20921,61535,61540,48425,827,61541,61542,2140,22708,22708,1353,1353,61544,8616,47558,8617,2095,2098,2098,2140,2140,2140,2140,2140,2140,2140,2140,2140,42899,100214,26592,100216],
  [⟨0,[.live 0,.live 16,.live 17,.live 28,.live 60,.live 72,.live 82,.live 83,.live 84,.live 85,.live 86,.live 87,.live 88,.live 89,.live 90,.live 91,.live 92,.assign (.slot 83 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 82 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 83 2098) (.use (.lit (.bool true) 2098) true),.live 6,.live 7,.live 8,.assign (.slot 8 30570) (.ref .shared (.deref (.slot 4 44494) 12314) (.copy (.metadata (.slot 4 44494) 827)))],.call ⟨(.slot 7 827),(.direct 491 "core::slice::impl::len"),[(.move (.slot 8 30570))]⟩ 2 1⟩,
   ⟨2,[.dead 8],.call ⟨(.slot 6 8617),(.direct 603 "alloc::vec::impl::with_capacity"),[(.move (.slot 7 827))]⟩ 5 1⟩,
   ⟨5,[.dead 7,.live 9,.assign (.slot 9 827) (.use (.lit (.uint .usize 0) 827) true)],.jump 8⟩,
   ⟨8,[.live 10,.live 11,.assign (.slot 11 827) (.use (.copy (.slot 9 827)) true),.live 12,.live 13,.assign (.slot 13 32186) (.ref .shared (.deref (.slot 4 44494) 12314) (.copy (.metadata (.slot 4 44494) 827)))],.call ⟨(.slot 12 827),(.direct 491 "core::slice::impl::len"),[(.move (.slot 13 32186))]⟩ 11 10⟩,
   ⟨11,[.dead 13,.assign (.slot 10 2098) (.binary .lt (.move (.slot 11 827)) (.move (.slot 12 827)))],.bool (.move (.slot 10 2098)) 13 14⟩,
   ⟨13,[.dead 12,.dead 11,.live 14,.live 15,.assign (.slot 15 827) (.use (.copy (.slot 9 827)) true),.assign (.slot 16 827) (.use (.copy (.metadata (.slot 4 44494) 827)) false),.assign (.slot 17 2098) (.binary .lt (.copy (.slot 15 827)) (.copy (.slot 16 827)))],.check (.move (.slot 17 2098)) true (.bounds (.move (.slot 18 827)) (.copy (.slot 17 827))) 15 10⟩,
   ⟨14,[.dead 12,.dead 11,.dead 10,.live 79,.live 80,.assign (.slot 80 8617) (.use (.move (.slot 6 8617)) true),.live 81,.assign (.slot 83 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 81 2095) (.use (.move (.slot 3 2095)) true),.assign (.slot 79 47558) (.aggregate (.data 804 none) [(.move (.slot 80 8617)),(.move (.slot 81 2095))]),.dead 81,.dead 80,.assign (.slot 0 47570) (.aggregate (.data 806 (some 0)) [(.move (.slot 79 47558))]),.dead 79,.dead 9,.dead 6],.drop (.slot 5 61525) 2105 64 3⟩,
   ⟨15,[.assign (.slot 14 42371) (.ref .shared (.index (.deref (.slot 4 44494) 12314) (.copy 15 827) 2095) (.lit (.unit) 1353)),.dead 15,.live 18,.live 19,.live 20,.assign (.slot 20 827) (.use (.copy (.slot 2 827)) true),.live 21,.live 22,.live 23,.assign (.slot 23 30581) (.ref .shared (.deref (.slot 14 42371) 2095) (.lit (.unit) 1353))],.call ⟨(.slot 22 19183),(.direct 84 "alloc::vec::impl::deref"),[(.move (.slot 23 30581))]⟩ 16 10⟩,
   ⟨16,[.assign (.slot 21 16257) (.ref .shared (.deref (.slot 22 19183) 2201) (.copy (.metadata (.slot 22 19183) 827))),.dead 23,.live 24,.live 25,.live 26,.live 27,.assign (.slot 27 19197) (.ref .shared (.slot 3 2095) (.lit (.unit) 1353)),.assign (.slot 26 19179) (.ref .shared (.deref (.slot 27 19197) 2095) (.lit (.unit) 1353))],.call ⟨(.slot 25 19196),(.direct 84 "alloc::vec::impl::deref"),[(.move (.slot 26 19179))]⟩ 17 10⟩,
   ⟨17,[.assign (.slot 24 19178) (.ref .shared (.deref (.slot 25 19196) 2201) (.copy (.metadata (.slot 25 19196) 827))),.dead 26],.call ⟨(.slot 19 20921),(.direct 2106 "sumcheck::packed::check_round"),[(.move (.slot 20 827)),(.move (.slot 21 16257)),(.move (.slot 24 19178))]⟩ 18 10⟩,
   ⟨18,[.dead 24,.dead 21,.dead 20],.call ⟨(.slot 18 22724),(.direct 497 "core::result::impl::branch"),[(.move (.slot 19 20921))]⟩ 19 10⟩,
   ⟨19,[.dead 19,.assign (.slot 28 2140) (.discriminant (.slot 18 22724))],.switchInt (.move (.slot 28 2140)) [(0,20),(1,21)] 22⟩,
   ⟨20,[.live 31,.assign (.slot 31 1353) (.use (.copy (.field (.slot 18 22724) (.adt 387 (some 0)) 0 1353)) true),.dead 31,.assign (.slot 84 2140) (.discriminant (.slot 18 22724))],.switchInt (.move (.slot 84 2140)) [(1,23)] 23⟩,
   ⟨21,[.live 29,.assign (.slot 29 22708) (.use (.move (.field (.slot 18 22724) (.adt 387 (some 1)) 0 22708)) true),.live 30,.assign (.slot 30 22708) (.use (.move (.slot 29 22708)) true)],.call ⟨(.slot 0 47570),(.direct 1775 "core::result::impl::from_residual"),[(.move (.slot 30 22708))]⟩ 25 24⟩,
   ⟨22,[.dead 92,.dead 91,.dead 90,.dead 89,.dead 88,.dead 87,.dead 86,.dead 85,.dead 84,.dead 83,.dead 82,.dead 72,.dead 60,.dead 28,.dead 17,.dead 16,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 96,.dead 95,.dead 94,.dead 93],.abort false⟩,
   ⟨23,[.dead 27,.dead 25,.dead 22,.dead 18,.live 32,.live 33,.assign (.slot 33 22115) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 34,.live 35,.live 36,.live 93,.assign (.slot 93 42899) (.aggregate (.array 2167 12) [(.lit (.uint .u8 112) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 107) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 100) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 100) 2167)]),.live 94,.assign (.slot 94 100214) (.ref .shared (.slot 93 42899) (.lit (.unit) 1353)),.assign (.slot 36 61528) (.use (.move (.slot 94 100214)) true),.assign (.slot 35 61527) (.ref .shared (.deref (.slot 36 61528) 42899) (.lit (.unit) 1353)),.assign (.slot 34 17450) (.cast (.unsize 61527 110597 12) (.move (.slot 35 61527))),.dead 35,.live 37,.assign (.slot 37 20575) (.ref .shared (.deref (.slot 14 42371) 2095) (.lit (.unit) 1353))],.call ⟨(.slot 32 1353),(.direct 2107 "helper::transcript::impl::append_message"),[(.move (.slot 33 22115)),(.move (.slot 34 17450)),(.move (.slot 37 20575))]⟩ 26 10⟩,
   ⟨25,[.dead 30,.dead 29,.assign (.slot 89 2140) (.discriminant (.slot 18 22724))],.switchInt (.move (.slot 89 2140)) [(1,27)] 27⟩,
   ⟨26,[.dead 37,.dead 34,.dead 33,.dead 36,.dead 32,.live 38,.live 39,.assign (.slot 39 61529) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 40,.live 41,.live 42,.live 95,.assign (.slot 95 26592) (.aggregate (.array 2167 29) [(.lit (.uint .u8 112) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 107) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 100) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 100) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 112) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 100) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 104) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 103) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 115) 2167)]),.live 96,.assign (.slot 96 100216) (.ref .shared (.slot 95 26592) (.lit (.unit) 1353)),.assign (.slot 42 61531) (.use (.move (.slot 96 100216)) true),.assign (.slot 41 61530) (.ref .shared (.deref (.slot 42 61531) 26592) (.lit (.unit) 1353)),.assign (.slot 40 17454) (.cast (.unsize 61530 60891 29) (.move (.slot 41 61530))),.dead 41,.live 43,.assign (.slot 43 827) (.use (.copy (.slot 2 827)) true)],.call ⟨(.slot 38 2095),(.direct 489 "helper::transcript::impl::get_vec_challenge"),[(.move (.slot 39 61529)),(.move (.slot 40 17454)),(.move (.slot 43 827))]⟩ 28 10⟩,
   ⟨27,[.dead 27,.dead 25,.dead 22,.dead 18],.jump 29⟩,
   ⟨28,[.dead 43,.dead 40,.dead 39,.dead 42,.live 44,.live 45,.live 46,.live 47,.assign (.slot 47 8066) (.ref .shared (.deref (.slot 14 42371) 2095) (.lit (.unit) 1353))],.call ⟨(.slot 46 19209),(.direct 84 "alloc::vec::impl::deref"),[(.move (.slot 47 8066))]⟩ 31 30⟩,
   ⟨29,[.dead 14,.dead 10,.dead 9],.drop (.slot 6 8617) 525 32 1⟩,
   ⟨31,[.assign (.slot 45 42413) (.ref .shared (.deref (.slot 46 19209) 2201) (.copy (.metadata (.slot 46 19209) 827))),.dead 47,.live 48,.live 49,.live 50,.live 51,.assign (.slot 51 30500) (.ref .shared (.slot 38 2095) (.lit (.unit) 1353)),.assign (.slot 50 30633) (.ref .shared (.deref (.slot 51 30500) 2095) (.lit (.unit) 1353))],.call ⟨(.slot 49 24037),(.direct 84 "alloc::vec::impl::deref"),[(.move (.slot 50 30633))]⟩ 34 30⟩,
   ⟨32,[.dead 6],.drop (.slot 5 61525) 2105 35 3⟩,
   ⟨34,[.assign (.slot 48 24036) (.ref .shared (.deref (.slot 49 24037) 2201) (.copy (.metadata (.slot 49 24037) 827))),.dead 50],.call ⟨(.slot 44 2095),(.direct 2108 "sumcheck::packed::round_values"),[(.move (.slot 45 42413)),(.move (.slot 48 24036))]⟩ 36 30⟩,
   ⟨35,[],.drop (.slot 3 2095) 344 65 7⟩,
   ⟨36,[.dead 48,.dead 45],.drop (.slot 3 2095) 344 37 38⟩,
   ⟨37,[.assign (.slot 83 2098) (.use (.lit (.bool true) 2098) true),.assign (.slot 3 2095) (.use (.move (.slot 44 2095)) true),.dead 44,.dead 51,.dead 49,.dead 46,.live 52,.live 53,.live 54,.live 55,.live 56,.live 57,.live 58,.live 59,.assign (.slot 59 52836) (.ref .shared (.slot 38 2095) (.lit (.unit) 1353)),.assign (.slot 58 59250) (.ref .shared (.deref (.slot 59 52836) 2095) (.lit (.unit) 1353))],.call ⟨(.slot 57 47574),(.direct 84 "alloc::vec::impl::deref"),[(.move (.slot 58 59250))]⟩ 39 30⟩,
   ⟨39,[.assign (.slot 56 19210) (.ref .shared (.deref (.slot 57 47574) 2201) (.copy (.metadata (.slot 57 47574) 827))),.dead 58],.call ⟨(.slot 55 24450),(.direct 588 "sumcheck::packed::challenge_pair"),[(.move (.slot 56 19210))]⟩ 40 30⟩,
   ⟨40,[.dead 56],.call ⟨(.slot 54 55324),(.direct 1767 "core::result::impl::map_err"),[(.move (.slot 55 24450)),(.lit (.function 1768) 55354)]⟩ 41 30⟩,
   ⟨41,[.dead 55],.call ⟨(.slot 53 55320),(.direct 1769 "core::result::impl::branch"),[(.move (.slot 54 55324))]⟩ 42 30⟩,
   ⟨42,[.dead 54,.assign (.slot 60 2140) (.discriminant (.slot 53 55320))],.switchInt (.move (.slot 60 2140)) [(0,43),(1,44)] 22⟩,
   ⟨43,[.live 63,.assign (.slot 63 8616) (.use (.move (.field (.slot 53 55320) (.adt 947 (some 0)) 0 8616)) true),.assign (.slot 82 2098) (.use (.lit (.bool true) 2098) true),.assign (.slot 52 8616) (.use (.move (.slot 63 8616)) true),.dead 63,.assign (.slot 85 2140) (.discriminant (.slot 53 55320))],.switchInt (.move (.slot 85 2140)) [(0,45)] 45⟩,
   ⟨44,[.live 61,.assign (.slot 61 22708) (.use (.move (.field (.slot 53 55320) (.adt 947 (some 1)) 0 22708)) true),.live 62,.assign (.slot 62 22708) (.use (.move (.slot 61 22708)) true)],.call ⟨(.slot 0 47570),(.direct 1775 "core::result::impl::from_residual"),[(.move (.slot 62 22708))]⟩ 47 46⟩,
   ⟨45,[.dead 59,.dead 57,.dead 53,.live 64,.live 65,.live 66,.assign (.slot 66 61535) (.ref .exclusive (.slot 5 61525) (.lit (.unit) 1353)),.live 67,.live 68,.assign (.slot 68 48425) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 69,.assign (.slot 69 827) (.use (.copy (.slot 9 827)) true),.live 70,.live 71,.assign (.slot 71 61542) (.ref .shared (.slot 52 8616) (.lit (.unit) 1353)),.assign (.slot 70 61541) (.ref .shared (.deref (.slot 71 61542) 8616) (.lit (.unit) 1353)),.assign (.slot 67 61540) (.aggregate (.tuple) [(.move (.slot 68 48425)),(.move (.slot 69 827)),(.move (.slot 70 61541))])],.call ⟨(.slot 65 20921),(.trait 9 0 "core::ops::function::FnMut::call_mut"),[(.move (.slot 66 61535)),(.move (.slot 67 61540))]⟩ 49 48⟩,
   ⟨47,[.dead 62,.dead 61,.assign (.slot 88 2140) (.discriminant (.slot 53 55320))],.switchInt (.move (.slot 88 2140)) [(0,50)] 50⟩,
   ⟨49,[.dead 70,.dead 69,.dead 68,.dead 67,.dead 66],.call ⟨(.slot 64 22724),(.direct 497 "core::result::impl::branch"),[(.move (.slot 65 20921))]⟩ 52 48⟩,
   ⟨50,[.dead 59,.dead 57,.dead 53],.jump 53⟩,
   ⟨52,[.dead 65,.assign (.slot 72 2140) (.discriminant (.slot 64 22724))],.switchInt (.move (.slot 72 2140)) [(0,55),(1,56)] 22⟩,
   ⟨53,[.assign (.slot 82 2098) (.use (.lit (.bool false) 2098) true),.dead 52],.drop (.slot 38 2095) 344 57 10⟩,
   ⟨55,[.live 75,.assign (.slot 75 1353) (.use (.copy (.field (.slot 64 22724) (.adt 387 (some 0)) 0 1353)) true),.dead 75,.assign (.slot 86 2140) (.discriminant (.slot 64 22724))],.switchInt (.move (.slot 86 2140)) [(1,58)] 58⟩,
   ⟨56,[.live 73,.assign (.slot 73 22708) (.use (.move (.field (.slot 64 22724) (.adt 387 (some 1)) 0 22708)) true),.live 74,.assign (.slot 74 22708) (.use (.move (.slot 73 22708)) true)],.call ⟨(.slot 0 47570),(.direct 1775 "core::result::impl::from_residual"),[(.move (.slot 74 22708))]⟩ 60 59⟩,
   ⟨57,[.dead 38],.jump 29⟩,
   ⟨58,[.dead 71,.dead 64,.live 76,.live 77,.assign (.slot 77 61544) (.ref .twoPhase (.slot 6 8617) (.lit (.unit) 1353)),.live 78,.assign (.slot 82 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 78 8616) (.use (.move (.slot 52 8616)) true)],.call ⟨(.slot 76 1353),(.direct 605 "alloc::vec::impl::push"),[(.move (.slot 77 61544)),(.move (.slot 78 8616))]⟩ 61 48⟩,
   ⟨60,[.dead 74,.dead 73,.assign (.slot 87 2140) (.discriminant (.slot 64 22724))],.switchInt (.move (.slot 87 2140)) [(1,62)] 62⟩,
   ⟨61,[.dead 78,.dead 77,.dead 76,.assign (.slot 9 827) (.binary .wrapAdd (.copy (.slot 9 827)) (.lit (.uint .usize 1) 827)),.assign (.slot 82 2098) (.use (.lit (.bool false) 2098) true),.dead 52],.drop (.slot 38 2095) 344 63 10⟩,
   ⟨62,[.dead 71,.dead 64],.drop (.slot 52 8616) 1074 53 30⟩,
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
  ⟨2106,3,[20921,827,27559,18837,827,2098,827,827,2098,52323,780,780,827,827,827,2098,780,827,827,827,827,2098,52330,827,827,2098,12304,3756,3757,1353],
  [⟨0,[.live 0,.live 14,.live 15,.live 20,.live 21,.live 24,.live 25,.live 4,.assign (.slot 4 827) (.use (.lit (.uint .usize 0) 827) true)],.jump 1⟩,
   ⟨1,[.live 5,.live 6,.assign (.slot 6 827) (.use (.copy (.slot 4 827)) true),.live 7,.assign (.slot 7 827) (.use (.copy (.slot 1 827)) true),.assign (.slot 5 2098) (.binary .lt (.move (.slot 6 827)) (.move (.slot 7 827)))],.bool (.move (.slot 5 2098)) 2 3⟩,
   ⟨2,[.dead 7,.dead 6,.live 8,.live 9,.live 10,.live 11,.live 12,.live 13,.assign (.slot 13 827) (.use (.copy (.slot 4 827)) true),.assign (.slot 12 827) (.binary .wrapMul (.lit (.uint .usize 2) 827) (.move (.slot 13 827))),.dead 13,.assign (.slot 14 827) (.use (.copy (.metadata (.slot 2 27559) 827)) false),.assign (.slot 15 2098) (.binary .lt (.copy (.slot 12 827)) (.copy (.slot 14 827)))],.check (.move (.slot 15 2098)) true (.bounds (.move (.slot 17 827)) (.copy (.slot 15 827))) 5 4⟩,
   ⟨3,[.dead 7,.dead 6,.dead 5,.live 29,.assign (.slot 29 1353) (.aggregate (.tuple) []),.assign (.slot 0 20921) (.aggregate (.data 365 (some 0)) [(.move (.slot 29 1353))]),.dead 29,.dead 4,.dead 25,.dead 24,.dead 21,.dead 20,.dead 15,.dead 14,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨5,[.assign (.slot 11 780) (.use (.copy (.index (.deref (.slot 2 27559) 2201) (.copy 12 827) 780)) true),.live 16,.live 17,.live 18,.live 19,.assign (.slot 19 827) (.use (.copy (.slot 4 827)) true),.assign (.slot 18 827) (.binary .wrapMul (.lit (.uint .usize 2) 827) (.move (.slot 19 827))),.dead 19,.assign (.slot 17 827) (.binary .wrapAdd (.move (.slot 18 827)) (.lit (.uint .usize 1) 827)),.dead 18,.assign (.slot 20 827) (.use (.copy (.metadata (.slot 2 27559) 827)) false),.assign (.slot 21 2098) (.binary .lt (.copy (.slot 17 827)) (.copy (.slot 20 827)))],.check (.move (.slot 21 2098)) true (.bounds (.move (.slot 23 827)) (.copy (.slot 20 827))) 7 6⟩,
   ⟨7,[.assign (.slot 16 780) (.use (.copy (.index (.deref (.slot 2 27559) 2201) (.copy 17 827) 780)) true)],.call ⟨(.slot 10 780),(.direct 329 "algebra::goldilocks::impl::add"),[(.move (.slot 11 780)),(.move (.slot 16 780))]⟩ 9 8⟩,
   ⟨9,[.assign (.slot 9 52323) (.ref .shared (.slot 10 780) (.lit (.unit) 1353)),.dead 16,.dead 11,.live 22,.live 23,.assign (.slot 23 827) (.use (.copy (.slot 4 827)) true),.assign (.slot 24 827) (.use (.copy (.metadata (.slot 3 18837) 827)) false),.assign (.slot 25 2098) (.binary .lt (.copy (.slot 23 827)) (.copy (.slot 24 827)))],.check (.move (.slot 25 2098)) true (.bounds (.move (.slot 27 827)) (.copy (.slot 26 827))) 11 10⟩,
   ⟨11,[.assign (.slot 22 52330) (.ref .shared (.index (.deref (.slot 3 18837) 2201) (.copy 23 827) 780) (.lit (.unit) 1353))],.call ⟨(.slot 8 2098),(.direct 1092 "algebra::goldilocks::impl::eq"),[(.move (.slot 9 52323)),(.move (.slot 22 52330))]⟩ 13 12⟩,
   ⟨13,[],.bool (.move (.slot 8 2098)) 14 15⟩,
   ⟨14,[.dead 22,.dead 9,.dead 23,.dead 17,.dead 12,.dead 10,.dead 8,.assign (.slot 4 827) (.binary .wrapAdd (.copy (.slot 4 827)) (.lit (.uint .usize 1) 827)),.dead 5],.jump 1⟩,
   ⟨15,[.dead 22,.dead 9,.dead 23,.dead 17,.dead 12,.dead 10,.live 26,.live 27,.live 28,.assign (.slot 28 3757) (.use (.lit (.text "packed round inconsistent with claim") 16261) true),.assign (.slot 27 3756) (.ref .shared (.deref (.slot 28 3757) 2172) (.copy (.metadata (.slot 28 3757) 827)))],.call ⟨(.slot 26 12304),(.direct 831 "sumcheck::packed::reject"),[(.move (.slot 27 3756))]⟩ 17 16⟩,
   ⟨17,[.dead 27,.assign (.slot 0 20921) (.aggregate (.data 365 (some 1)) [(.move (.slot 26 12304))]),.dead 26,.dead 28,.dead 8,.dead 5,.dead 4,.dead 25,.dead 24,.dead 21,.dead 20,.dead 15,.dead 14,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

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
  ⟨817,4,[20883,7828,19981,30392,30430,827,44097,28289,30393,30394,2140,22708,22708,827,22724,20921,47519,827,22696,22697,32720,47520,2140,22708,22708,1353,4658,20057,47521,8616,2095,2095,47524,47532,47536,22115,47537,47538,47539,30472,39669,2140,22708,22708,47524,22724,20921,47542,47548,47549,47550,47551,2140,22708,22708,1353,47558,47566,47570,3194,47571,47572,8691,47573,47575,19211,28360,29791,47578,47579,47599,47600,2140,22708,22708,47558,2095,827,20851,47601,20614,32370,29795,22920,29796,20857,47603,47604,47606,47607,8617,47628,47628,8616,1353,47630,8617,20867,8617,2095,2095,2098,2098,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,47632],
  [⟨0,[.live 0,.live 10,.live 22,.live 41,.live 52,.live 72,.live 101,.live 102,.live 103,.live 104,.live 105,.live 106,.live 107,.live 108,.live 109,.live 110,.live 111,.live 112,.live 113,.live 114,.live 115,.live 116,.live 117,.live 118,.assign (.slot 102 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 101 2098) (.use (.lit (.bool false) 2098) true),.live 5,.live 6,.live 7,.live 8,.assign (.slot 8 30393) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 9,.assign (.slot 9 30394) (.ref .shared (.deref (.slot 2 19981) 8691) (.lit (.unit) 1353))],.call ⟨(.slot 7 28289),(.direct 1314 "sumcheck::packed_zero::bind"),[(.move (.slot 8 30393)),(.move (.slot 9 30394))]⟩ 2 1⟩,
   ⟨2,[.dead 9,.dead 8],.call ⟨(.slot 6 44097),(.direct 1145 "core::result::impl::branch"),[(.move (.slot 7 28289))]⟩ 5 1⟩,
   ⟨5,[.dead 7,.assign (.slot 10 2140) (.discriminant (.slot 6 44097))],.switchInt (.move (.slot 10 2140)) [(0,6),(1,7)] 8⟩,
   ⟨6,[.live 13,.assign (.slot 13 827) (.use (.copy (.field (.slot 6 44097) (.adt 692 (some 0)) 0 827)) true),.assign (.slot 5 827) (.use (.copy (.slot 13 827)) true),.dead 13,.assign (.slot 103 2140) (.discriminant (.slot 6 44097))],.switchInt (.move (.slot 103 2140)) [(1,9)] 9⟩,
   ⟨7,[.live 11,.assign (.slot 11 22708) (.use (.move (.field (.slot 6 44097) (.adt 692 (some 1)) 0 22708)) true),.live 12,.assign (.slot 12 22708) (.use (.move (.slot 11 22708)) true)],.call ⟨(.slot 0 20883),(.direct 1315 "core::result::impl::from_residual"),[(.move (.slot 12 22708))]⟩ 11 10⟩,
   ⟨8,[.dead 118,.dead 117,.dead 116,.dead 115,.dead 114,.dead 113,.dead 112,.dead 111,.dead 110,.dead 109,.dead 108,.dead 107,.dead 106,.dead 105,.dead 104,.dead 103,.dead 102,.dead 101,.dead 72,.dead 52,.dead 41,.dead 22,.dead 10,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨9,[.dead 6,.live 14,.live 15,.live 16,.assign (.slot 16 47519) (.ref .shared (.deref (.slot 2 19981) 8691) (.lit (.unit) 1353)),.live 17,.assign (.slot 17 827) (.use (.copy (.slot 5 827)) true),.live 18,.live 19,.live 20,.live 21,.assign (.slot 21 47520) (.ref .shared (.field (.deref (.slot 3 30392) 12083) (.adt 217 none) 0 4658) (.lit (.unit) 1353)),.assign (.slot 20 32720) (.ref .shared (.deref (.slot 21 47520) 4658) (.lit (.unit) 1353))],.call ⟨(.slot 19 22697),(.direct 188 "alloc::vec::impl::deref"),[(.move (.slot 20 32720))]⟩ 12 1⟩,
   ⟨11,[.dead 12,.dead 11,.assign (.slot 112 2140) (.discriminant (.slot 6 44097))],.switchInt (.move (.slot 112 2140)) [(1,13)] 13⟩,
   ⟨12,[.assign (.slot 18 22696) (.ref .shared (.deref (.slot 19 22697) 12314) (.copy (.metadata (.slot 19 22697) 827))),.dead 20],.call ⟨(.slot 15 20921),(.direct 1316 "sumcheck::packed_zero::check_first"),[(.move (.slot 16 47519)),(.move (.slot 17 827)),(.move (.slot 18 22696))]⟩ 14 1⟩,
   ⟨13,[.dead 6],.jump 15⟩,
   ⟨14,[.dead 18,.dead 17,.dead 16],.call ⟨(.slot 14 22724),(.direct 497 "core::result::impl::branch"),[(.move (.slot 15 20921))]⟩ 16 1⟩,
   ⟨15,[.dead 5],.drop (.slot 4 30430) 1759 89 3⟩,
   ⟨16,[.dead 15,.assign (.slot 22 2140) (.discriminant (.slot 14 22724))],.switchInt (.move (.slot 22 2140)) [(0,17),(1,18)] 8⟩,
   ⟨17,[.live 25,.assign (.slot 25 1353) (.use (.copy (.field (.slot 14 22724) (.adt 387 (some 0)) 0 1353)) true),.dead 25,.assign (.slot 104 2140) (.discriminant (.slot 14 22724))],.switchInt (.move (.slot 104 2140)) [(1,19)] 19⟩,
   ⟨18,[.live 23,.assign (.slot 23 22708) (.use (.move (.field (.slot 14 22724) (.adt 387 (some 1)) 0 22708)) true),.live 24,.assign (.slot 24 22708) (.use (.move (.slot 23 22708)) true)],.call ⟨(.slot 0 20883),(.direct 1315 "core::result::impl::from_residual"),[(.move (.slot 24 22708))]⟩ 21 20⟩,
   ⟨19,[.dead 21,.dead 19,.dead 14,.live 26,.live 27,.assign (.slot 27 20057) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 28,.assign (.slot 28 47521) (.ref .shared (.deref (.slot 2 19981) 8691) (.lit (.unit) 1353))],.call ⟨(.slot 26 4658),(.direct 1317 "sumcheck::packed_zero::sample_points"),[(.move (.slot 27 20057)),(.move (.slot 28 47521))]⟩ 22 1⟩,
   ⟨21,[.dead 24,.dead 23,.assign (.slot 111 2140) (.discriminant (.slot 14 22724))],.switchInt (.move (.slot 111 2140)) [(1,23)] 23⟩,
   ⟨22,[.dead 28,.dead 27,.live 32,.live 33,.live 34,.live 35,.assign (.slot 35 22115) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 36,.assign (.slot 36 47537) (.ref .shared (.deref (.slot 2 19981) 8691) (.lit (.unit) 1353)),.live 37,.live 38,.live 39,.live 40,.assign (.slot 40 39669) (.ref .shared (.field (.deref (.slot 3 30392) 12083) (.adt 217 none) 0 4658) (.lit (.unit) 1353)),.assign (.slot 39 30472) (.ref .shared (.deref (.slot 40 39669) 4658) (.lit (.unit) 1353))],.call ⟨(.slot 38 47539),(.direct 188 "alloc::vec::impl::deref"),[(.move (.slot 39 30472))]⟩ 25 24⟩,
   ⟨23,[.dead 21,.dead 19,.dead 14],.jump 15⟩,
   ⟨25,[.assign (.slot 37 47538) (.ref .shared (.deref (.slot 38 47539) 12314) (.copy (.metadata (.slot 38 47539) 827))),.dead 39],.call ⟨(.slot 34 47536),(.direct 1318 "sumcheck::packed_zero::reduce"),[(.move (.slot 35 22115)),(.move (.slot 36 47537)),(.move (.slot 37 47538))]⟩ 27 24⟩,
   ⟨27,[.dead 37,.dead 36,.dead 35],.call ⟨(.slot 33 47532),(.direct 1319 "core::result::impl::branch"),[(.move (.slot 34 47536))]⟩ 28 24⟩,
   ⟨28,[.dead 34,.assign (.slot 41 2140) (.discriminant (.slot 33 47532))],.switchInt (.move (.slot 41 2140)) [(0,29),(1,30)] 8⟩,
   ⟨29,[.live 44,.assign (.slot 44 47524) (.use (.move (.field (.slot 33 47532) (.adt 802 (some 0)) 0 47524)) true),.assign (.slot 32 47524) (.use (.move (.slot 44 47524)) true),.dead 44,.live 29,.assign (.slot 102 2098) (.use (.lit (.bool true) 2098) true),.assign (.slot 29 8616) (.use (.move (.field (.slot 32 47524) (.tuple 3) 0 8616)) true),.live 30,.assign (.slot 30 2095) (.use (.move (.field (.slot 32 47524) (.tuple 3) 1 2095)) true),.live 31,.assign (.slot 31 2095) (.use (.move (.field (.slot 32 47524) (.tuple 3) 2 2095)) true),.assign (.slot 105 2140) (.discriminant (.slot 33 47532))],.switchInt (.move (.slot 105 2140)) [(0,31)] 31⟩,
   ⟨30,[.live 42,.assign (.slot 42 22708) (.use (.move (.field (.slot 33 47532) (.adt 802 (some 1)) 0 22708)) true),.live 43,.assign (.slot 43 22708) (.use (.move (.slot 42 22708)) true)],.call ⟨(.slot 0 20883),(.direct 1315 "core::result::impl::from_residual"),[(.move (.slot 43 22708))]⟩ 33 32⟩,
   ⟨31,[.dead 40,.dead 38,.dead 33,.dead 32,.live 45,.live 46,.live 47,.assign (.slot 47 47542) (.ref .exclusive (.slot 4 30430) (.lit (.unit) 1353)),.live 48,.live 49,.assign (.slot 49 47549) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 50,.live 51,.assign (.slot 51 47551) (.ref .shared (.slot 29 8616) (.lit (.unit) 1353)),.assign (.slot 50 47550) (.ref .shared (.deref (.slot 51 47551) 8616) (.lit (.unit) 1353)),.assign (.slot 48 47548) (.aggregate (.tuple) [(.move (.slot 49 47549)),(.lit (.uint .usize 0) 827),(.move (.slot 50 47550))])],.call ⟨(.slot 46 20921),(.trait 9 0 "core::ops::function::FnMut::call_mut"),[(.move (.slot 47 47542)),(.move (.slot 48 47548))]⟩ 35 34⟩,
   ⟨33,[.dead 43,.dead 42,.assign (.slot 110 2140) (.discriminant (.slot 33 47532))],.switchInt (.move (.slot 110 2140)) [(0,36)] 36⟩,
   ⟨35,[.dead 50,.dead 49,.dead 48,.dead 47],.call ⟨(.slot 45 22724),(.direct 497 "core::result::impl::branch"),[(.move (.slot 46 20921))]⟩ 39 34⟩,
   ⟨36,[.dead 40,.dead 38,.dead 33,.dead 32],.jump 40⟩,
   ⟨39,[.dead 46,.assign (.slot 52 2140) (.discriminant (.slot 45 22724))],.switchInt (.move (.slot 52 2140)) [(0,43),(1,44)] 8⟩,
   ⟨40,[],.drop (.slot 26 4658) 490 45 1⟩,
   ⟨43,[.live 55,.assign (.slot 55 1353) (.use (.copy (.field (.slot 45 22724) (.adt 387 (some 0)) 0 1353)) true),.dead 55,.assign (.slot 106 2140) (.discriminant (.slot 45 22724))],.switchInt (.move (.slot 106 2140)) [(1,47)] 47⟩,
   ⟨44,[.live 53,.assign (.slot 53 22708) (.use (.move (.field (.slot 45 22724) (.adt 387 (some 1)) 0 22708)) true),.live 54,.assign (.slot 54 22708) (.use (.move (.slot 53 22708)) true)],.call ⟨(.slot 0 20883),(.direct 1315 "core::result::impl::from_residual"),[(.move (.slot 54 22708))]⟩ 49 48⟩,
   ⟨45,[.dead 26],.jump 15⟩,
   ⟨47,[.dead 51,.dead 45,.live 56,.live 57,.live 58,.live 59,.assign (.slot 59 3194) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 60,.live 61,.live 62,.live 63,.assign (.slot 63 47573) (.ref .shared (.deref (.slot 2 19981) 8691) (.lit (.unit) 1353))],.call ⟨(.slot 62 8691),(.direct 1320 "sumcheck::packed_zero::reduced_shape"),[(.move (.slot 63 47573))]⟩ 51 34⟩,
   ⟨49,[.dead 54,.dead 53,.assign (.slot 109 2140) (.discriminant (.slot 45 22724))],.switchInt (.move (.slot 109 2140)) [(1,52)] 52⟩,
   ⟨51,[.dead 63,.assign (.slot 61 47572) (.ref .shared (.slot 62 8691) (.lit (.unit) 1353)),.assign (.slot 60 47571) (.ref .shared (.deref (.slot 61 47572) 8691) (.lit (.unit) 1353)),.live 64,.live 65,.live 66,.live 67,.assign (.slot 67 29791) (.ref .shared (.slot 31 2095) (.lit (.unit) 1353)),.assign (.slot 66 28360) (.ref .shared (.deref (.slot 67 29791) 2095) (.lit (.unit) 1353))],.call ⟨(.slot 65 19211),(.direct 84 "alloc::vec::impl::deref"),[(.move (.slot 66 28360))]⟩ 54 53⟩,
   ⟨52,[.dead 51,.dead 45],.jump 55⟩,
   ⟨54,[.assign (.slot 64 47575) (.ref .shared (.deref (.slot 65 19211) 2201) (.copy (.metadata (.slot 65 19211) 827))),.dead 66,.live 68,.live 69,.assign (.slot 69 47579) (.ref .shared (.field (.deref (.slot 3 30392) 12083) (.adt 217 none) 1 22178) (.lit (.unit) 1353)),.assign (.slot 68 47578) (.ref .shared (.deref (.slot 69 47579) 22178) (.lit (.unit) 1353)),.live 70,.live 71,.assign (.slot 71 47600) (.ref .exclusive (.slot 4 30430) (.lit (.unit) 1353)),.assign (.slot 70 47599) (.aggregate (.data 807 none) [(.move (.slot 71 47600))]),.dead 71],.call ⟨(.slot 58 47570),(.direct 1321 "sumcheck::packed::verify_with_rounds"),[(.move (.slot 59 3194)),(.move (.slot 60 47571)),(.move (.slot 64 47575)),(.move (.slot 68 47578)),(.move (.slot 70 47599))]⟩ 57 53⟩,
   ⟨55,[],.drop (.slot 31 2095) 344 58 37⟩,
   ⟨57,[.dead 70,.dead 68,.dead 64,.dead 60,.dead 59],.call ⟨(.slot 57 47566),(.direct 1322 "core::result::impl::branch"),[(.move (.slot 58 47570))]⟩ 59 53⟩,
   ⟨58,[.dead 31],.drop (.slot 30 2095) 344 60 41⟩,
   ⟨59,[.dead 58,.assign (.slot 72 2140) (.discriminant (.slot 57 47566))],.switchInt (.move (.slot 72 2140)) [(0,61),(1,62)] 8⟩,
   ⟨60,[.dead 30],.drop (.slot 29 8616) 1074 63 24⟩,
   ⟨61,[.live 75,.assign (.slot 75 47558) (.use (.move (.field (.slot 57 47566) (.adt 805 (some 0)) 0 47558)) true),.assign (.slot 101 2098) (.use (.lit (.bool true) 2098) true),.assign (.slot 56 47558) (.use (.move (.slot 75 47558)) true),.dead 75,.assign (.slot 107 2140) (.discriminant (.slot 57 47566))],.switchInt (.move (.slot 107 2140)) [(0,64)] 64⟩,
   ⟨62,[.live 73,.assign (.slot 73 22708) (.use (.move (.field (.slot 57 47566) (.adt 805 (some 1)) 0 22708)) true),.live 74,.assign (.slot 74 22708) (.use (.move (.slot 73 22708)) true)],.call ⟨(.slot 0 20883),(.direct 1315 "core::result::impl::from_residual"),[(.move (.slot 74 22708))]⟩ 66 65⟩,
   ⟨63,[.assign (.slot 102 2098) (.use (.lit (.bool false) 2098) true),.dead 29],.jump 40⟩,
   ⟨64,[.dead 69,.dead 67,.dead 65],.drop (.slot 62 8691) 364 67 68⟩,
   ⟨66,[.dead 74,.dead 73,.assign (.slot 108 2140) (.discriminant (.slot 57 47566))],.switchInt (.move (.slot 108 2140)) [(0,69)] 69⟩,
   ⟨67,[.dead 62,.dead 61,.dead 57,.live 76,.live 77,.assign (.slot 77 827) (.use (.copy (.field (.deref (.slot 2 19981) 8691) (.adt 178 none) 1 827)) true),.live 78,.live 79,.live 80,.live 81,.assign (.slot 81 32370) (.ref .shared (.slot 26 4658) (.lit (.unit) 1353)),.assign (.slot 80 20614) (.ref .shared (.deref (.slot 81 32370) 4658) (.lit (.unit) 1353))],.call ⟨(.slot 79 47601),(.direct 188 "alloc::vec::impl::deref"),[(.move (.slot 80 20614))]⟩ 70 68⟩,
   ⟨69,[.dead 69,.dead 67,.dead 65],.drop (.slot 62 8691) 364 73 34⟩,
   ⟨70,[.assign (.slot 78 20851) (.ref .shared (.deref (.slot 79 47601) 12314) (.copy (.metadata (.slot 79 47601) 827))),.dead 80,.live 82,.live 83,.live 84,.live 85,.assign (.slot 85 20857) (.ref .shared (.slot 30 2095) (.lit (.unit) 1353)),.assign (.slot 84 29796) (.ref .shared (.deref (.slot 85 20857) 2095) (.lit (.unit) 1353))],.call ⟨(.slot 83 22920),(.direct 84 "alloc::vec::impl::deref"),[(.move (.slot 84 29796))]⟩ 74 68⟩,
   ⟨73,[.dead 62,.dead 61,.dead 57,.assign (.slot 101 2098) (.use (.lit (.bool false) 2098) true),.dead 56],.jump 55⟩,
   ⟨74,[.assign (.slot 82 29795) (.ref .shared (.deref (.slot 83 22920) 2201) (.copy (.metadata (.slot 83 22920) 827))),.dead 84,.live 86,.live 87,.live 88,.live 89,.assign (.slot 89 47607) (.ref .shared (.field (.slot 56 47558) (.adt 804 none) 0 8617) (.lit (.unit) 1353)),.assign (.slot 88 47606) (.ref .shared (.deref (.slot 89 47607) 8617) (.lit (.unit) 1353))],.call ⟨(.slot 87 47604),(.direct 420 "alloc::vec::impl::deref"),[(.move (.slot 88 47606))]⟩ 77 68⟩,
   ⟨77,[.assign (.slot 86 47603) (.ref .shared (.deref (.slot 87 47604) 20909) (.copy (.metadata (.slot 87 47604) 827))),.dead 88],.call ⟨(.slot 76 2095),(.direct 1323 "sumcheck::packed_zero::evaluate_public_equality"),[(.move (.slot 77 827)),(.move (.slot 78 20851)),(.move (.slot 82 29795)),(.move (.slot 86 47603))]⟩ 78 68⟩,
   ⟨78,[.dead 86,.dead 82,.dead 78,.dead 77,.dead 89,.dead 87,.dead 85,.dead 83,.dead 81,.dead 79,.live 90,.live 91,.live 92],.call ⟨(.slot 92 47628),(.direct 1324 "alloc::boxed::impl::new_uninit"),[]⟩ 80 79⟩,
   ⟨80,[.live 93,.assign (.slot 102 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 93 8616) (.use (.move (.slot 29 8616)) true),.assign (.slot 118 47632) (.cast (.transmute 47767 47632) (.copy (.field (.field (.slot 92 47628) (.adt 808 none) 0 109986) (.adt 811 none) 0 47767))),.assign (.field (.field (.field (.deref (.slot 118 47632) 47627) (.adt 809 none) 1 109987) (.adt 813 none) 0 109988) (.adt 814 none) 0 47626) (.aggregate (.array 8616 1) [(.move (.slot 93 8616))]),.dead 93,.assign (.slot 91 47628) (.use (.move (.slot 92 47628)) true),.dead 92],.call ⟨(.slot 90 8617),(.direct 1325 "alloc::boxed::box_assume_init_into_vec_unsafe"),[(.move (.slot 91 47628))]⟩ 82 79⟩,
   ⟨82,[.dead 91,.live 94,.live 95,.assign (.slot 95 47630) (.ref .twoPhase (.slot 90 8617) (.lit (.unit) 1353)),.live 96,.assign (.slot 101 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 96 8617) (.use (.move (.field (.slot 56 47558) (.adt 804 none) 0 8617)) true)],.call ⟨(.slot 94 1353),(.direct 1326 "alloc::vec::impl::extend"),[(.move (.slot 95 47630)),(.move (.slot 96 8617))]⟩ 84 83⟩,
   ⟨84,[.dead 96,.dead 95,.dead 94,.live 97,.live 98,.assign (.slot 98 8617) (.use (.move (.slot 90 8617)) true),.live 99,.assign (.slot 99 2095) (.use (.move (.field (.slot 56 47558) (.adt 804 none) 1 2095)) true),.live 100,.assign (.slot 100 2095) (.use (.move (.slot 76 2095)) true),.assign (.slot 97 20867) (.aggregate (.data 359 none) [(.move (.slot 98 8617)),(.move (.slot 99 2095)),(.move (.slot 100 2095))]),.dead 100,.dead 99,.dead 98,.assign (.slot 0 20883) (.aggregate (.data 362 (some 0)) [(.move (.slot 97 20867))]),.dead 97,.dead 90,.dead 76,.assign (.slot 101 2098) (.use (.lit (.bool false) 2098) true),.dead 56],.drop (.slot 31 2095) 344 86 37⟩,
   ⟨86,[.dead 31],.drop (.slot 30 2095) 344 87 41⟩,
   ⟨87,[.dead 30,.assign (.slot 102 2098) (.use (.lit (.bool false) 2098) true),.dead 29],.drop (.slot 26 4658) 490 88 1⟩,
   ⟨88,[.dead 26,.dead 5],.drop (.slot 4 30430) 1759 90 3⟩,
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
  ⟨189,6,[12305,7828,18733,22691,22693,22695,827,8618,827,22696,827,2098,827,827,22697,20867,22709,20883,22710,22711,22713,22714,22715,22717,827,2140,22708,22708,20867,4658,7948,827,22718,19125,19126,22720,19375,827,827,2098,827,827,22724,20921,22726,22727,22728,20815,20817,22730,2140,22708,22708,1353,1353,22733,8617,8618,2098,2140,2140,2140,2140,2140,2140],
  [⟨0,[.live 0,.live 25,.live 38,.live 39,.live 50,.live 58,.live 59,.live 60,.live 61,.live 62,.live 63,.live 64,.assign (.slot 58 2098) (.use (.lit (.bool false) 2098) true),.live 7,.live 8,.live 9,.assign (.slot 9 22696) (.ref .shared (.deref (.slot 5 22695) 12314) (.copy (.metadata (.slot 5 22695) 827)))],.call ⟨(.slot 8 827),(.direct 491 "core::slice::impl::len"),[(.move (.slot 9 22696))]⟩ 2 1⟩,
   ⟨2,[.dead 9],.call ⟨(.slot 7 8618),(.direct 492 "alloc::vec::impl::with_capacity"),[(.move (.slot 8 827))]⟩ 4 3⟩,
   ⟨4,[.dead 8,.live 10,.assign (.slot 10 827) (.use (.lit (.uint .usize 0) 827) true)],.jump 5⟩,
   ⟨5,[.live 11,.live 12,.assign (.slot 12 827) (.use (.copy (.slot 10 827)) true),.live 13,.live 14,.assign (.slot 14 22697) (.ref .shared (.deref (.slot 5 22695) 12314) (.copy (.metadata (.slot 5 22695) 827)))],.call ⟨(.slot 13 827),(.direct 491 "core::slice::impl::len"),[(.move (.slot 14 22697))]⟩ 7 6⟩,
   ⟨7,[.dead 14,.assign (.slot 11 2098) (.binary .lt (.move (.slot 12 827)) (.move (.slot 13 827)))],.bool (.move (.slot 11 2098)) 10 11⟩,
   ⟨10,[.dead 13,.dead 12,.live 15,.live 16,.live 17,.live 18,.assign (.slot 18 22710) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 19,.assign (.slot 19 22711) (.ref .shared (.deref (.slot 3 22691) 8691) (.lit (.unit) 1353)),.live 20,.live 21,.live 22,.live 23,.assign (.slot 23 22717) (.ref .shared (.field (.deref (.slot 4 22693) 11841) (.adt 210 none) 0 12084) (.lit (.unit) 1353)),.live 24,.assign (.slot 24 827) (.use (.copy (.slot 10 827)) true)],.call ⟨(.slot 22 22715),(.direct 493 "alloc::vec::impl::index"),[(.move (.slot 23 22717)),(.move (.slot 24 827))]⟩ 12 6⟩,
   ⟨11,[.dead 13,.dead 12,.dead 11,.live 57,.assign (.slot 57 8618) (.use (.move (.slot 7 8618)) true),.assign (.slot 0 12305) (.aggregate (.data 228 (some 0)) [(.move (.slot 57 8618))]),.dead 57,.dead 10,.dead 7,.dead 64,.dead 63,.dead 62,.dead 61,.dead 60,.dead 59,.dead 58,.dead 50,.dead 39,.dead 38,.dead 25,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨12,[.dead 24,.dead 23,.assign (.slot 21 22714) (.ref .shared (.deref (.slot 22 22715) 12083) (.lit (.unit) 1353)),.assign (.slot 20 22713) (.ref .shared (.deref (.slot 21 22714) 12083) (.lit (.unit) 1353))],.call ⟨(.slot 17 20883),(.direct 416 "sumcheck::packed_zero::verify"),[(.move (.slot 18 22710)),(.move (.slot 19 22711)),(.move (.slot 20 22713))]⟩ 13 6⟩,
   ⟨13,[.dead 20,.dead 19,.dead 18],.call ⟨(.slot 16 22709),(.direct 494 "core::result::impl::branch"),[(.move (.slot 17 20883))]⟩ 14 6⟩,
   ⟨14,[.dead 17,.assign (.slot 25 2140) (.discriminant (.slot 16 22709))],.switchInt (.move (.slot 25 2140)) [(0,15),(1,16)] 17⟩,
   ⟨15,[.live 28,.assign (.slot 28 20867) (.use (.move (.field (.slot 16 22709) (.adt 385 (some 0)) 0 20867)) true),.assign (.slot 58 2098) (.use (.lit (.bool true) 2098) true),.assign (.slot 15 20867) (.use (.move (.slot 28 20867)) true),.dead 28,.assign (.slot 59 2140) (.discriminant (.slot 16 22709))],.switchInt (.move (.slot 59 2140)) [(0,18)] 18⟩,
   ⟨16,[.live 26,.assign (.slot 26 22708) (.use (.move (.field (.slot 16 22709) (.adt 385 (some 1)) 0 22708)) true),.live 27,.assign (.slot 27 22708) (.use (.move (.slot 26 22708)) true)],.call ⟨(.slot 0 12305),(.direct 495 "core::result::impl::from_residual"),[(.move (.slot 27 22708))]⟩ 20 19⟩,
   ⟨17,[.dead 64,.dead 63,.dead 62,.dead 61,.dead 60,.dead 59,.dead 58,.dead 50,.dead 39,.dead 38,.dead 25,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨18,[.dead 22,.dead 21,.dead 16,.live 29,.live 30,.assign (.slot 30 7948) (.ref .shared (.deref (.slot 2 18733) 829) (.lit (.unit) 1353)),.live 31,.assign (.slot 31 827) (.use (.copy (.field (.deref (.slot 3 22691) 8691) (.adt 178 none) 1 827)) true),.live 32,.assign (.slot 32 22718) (.ref .shared (.deref (.slot 4 22693) 11841) (.lit (.unit) 1353)),.live 33,.live 34,.live 35,.live 36,.live 37,.assign (.slot 37 827) (.use (.copy (.slot 10 827)) true),.assign (.slot 38 827) (.use (.copy (.metadata (.slot 5 22695) 827)) false),.assign (.slot 39 2098) (.binary .lt (.copy (.slot 37 827)) (.copy (.slot 38 827)))],.check (.move (.slot 39 2098)) true (.bounds (.move (.slot 41 827)) (.copy (.slot 40 827))) 22 21⟩,
   ⟨20,[.dead 27,.dead 26,.assign (.slot 62 2140) (.discriminant (.slot 16 22709))],.switchInt (.move (.slot 62 2140)) [(0,23)] 23⟩,
   ⟨22,[.assign (.slot 36 19375) (.ref .shared (.index (.deref (.slot 5 22695) 12314) (.copy 37 827) 2095) (.lit (.unit) 1353)),.assign (.slot 35 22720) (.ref .shared (.deref (.slot 36 19375) 2095) (.lit (.unit) 1353))],.call ⟨(.slot 34 19126),(.direct 84 "alloc::vec::impl::deref"),[(.move (.slot 35 22720))]⟩ 26 21⟩,
   ⟨23,[.dead 22,.dead 21,.dead 16],.jump 27⟩,
   ⟨26,[.assign (.slot 33 19125) (.ref .shared (.deref (.slot 34 19126) 2201) (.copy (.metadata (.slot 34 19126) 827))),.dead 35,.live 40,.assign (.slot 40 827) (.use (.copy (.slot 6 827)) true),.live 41,.assign (.slot 41 827) (.use (.copy (.slot 10 827)) true)],.call ⟨(.slot 29 4658),(.direct 496 "snarks::packed_key_switch::canonical::protocol::folded::factors"),[(.move (.slot 30 7948)),(.move (.slot 31 827)),(.move (.slot 32 22718)),(.move (.slot 33 19125)),(.move (.slot 40 827)),(.move (.slot 41 827))]⟩ 31 21⟩,
   ⟨27,[.assign (.slot 58 2098) (.use (.lit (.bool false) 2098) true),.dead 15,.dead 11,.dead 10],.drop (.slot 7 8618) 524 32 8⟩,
   ⟨31,[.dead 41,.dead 40,.dead 33,.dead 32,.dead 31,.dead 30,.dead 37,.dead 36,.dead 34,.live 42,.live 43,.live 44,.assign (.slot 44 22726) (.ref .shared (.slot 15 20867) (.lit (.unit) 1353)),.live 45,.assign (.slot 45 22727) (.ref .shared (.deref (.slot 3 22691) 8691) (.lit (.unit) 1353)),.live 46,.live 47,.live 48,.live 49,.assign (.slot 49 22730) (.ref .shared (.slot 29 4658) (.lit (.unit) 1353)),.assign (.slot 48 20817) (.ref .shared (.deref (.slot 49 22730) 4658) (.lit (.unit) 1353))],.call ⟨(.slot 47 20815),(.direct 188 "alloc::vec::impl::deref"),[(.move (.slot 48 20817))]⟩ 35 34⟩,
   ⟨32,[.dead 7,.dead 64,.dead 63,.dead 62,.dead 61,.dead 60,.dead 59,.dead 58,.dead 50,.dead 39,.dead 38,.dead 25,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨35,[.assign (.slot 46 22728) (.ref .shared (.deref (.slot 47 20815) 12314) (.copy (.metadata (.slot 47 20815) 827))),.dead 48],.call ⟨(.slot 43 20921),(.direct 423 "sumcheck::packed_zero::impl::check"),[(.move (.slot 44 22726)),(.move (.slot 45 22727)),(.move (.slot 46 22728))]⟩ 37 34⟩,
   ⟨37,[.dead 46,.dead 45,.dead 44],.call ⟨(.slot 42 22724),(.direct 497 "core::result::impl::branch"),[(.move (.slot 43 20921))]⟩ 38 34⟩,
   ⟨38,[.dead 43,.assign (.slot 50 2140) (.discriminant (.slot 42 22724))],.switchInt (.move (.slot 50 2140)) [(0,39),(1,40)] 17⟩,
   ⟨39,[.live 53,.assign (.slot 53 1353) (.use (.copy (.field (.slot 42 22724) (.adt 387 (some 0)) 0 1353)) true),.dead 53,.assign (.slot 60 2140) (.discriminant (.slot 42 22724))],.switchInt (.move (.slot 60 2140)) [(1,41)] 41⟩,
   ⟨40,[.live 51,.assign (.slot 51 22708) (.use (.move (.field (.slot 42 22724) (.adt 387 (some 1)) 0 22708)) true),.live 52,.assign (.slot 52 22708) (.use (.move (.slot 51 22708)) true)],.call ⟨(.slot 0 12305),(.direct 495 "core::result::impl::from_residual"),[(.move (.slot 52 22708))]⟩ 43 42⟩,
   ⟨41,[.dead 49,.dead 47,.dead 42,.live 54,.live 55,.assign (.slot 55 22733) (.ref .twoPhase (.slot 7 8618) (.lit (.unit) 1353)),.live 56,.assign (.slot 58 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 56 8617) (.use (.move (.field (.slot 15 20867) (.adt 359 none) 0 8617)) true)],.call ⟨(.slot 54 1353),(.direct 498 "alloc::vec::impl::push"),[(.move (.slot 55 22733)),(.move (.slot 56 8617))]⟩ 44 34⟩,
   ⟨43,[.dead 52,.dead 51,.assign (.slot 61 2140) (.discriminant (.slot 42 22724))],.switchInt (.move (.slot 61 2140)) [(1,45)] 45⟩,
   ⟨44,[.dead 56,.dead 55,.dead 54,.assign (.slot 10 827) (.binary .wrapAdd (.copy (.slot 10 827)) (.lit (.uint .usize 1) 827))],.drop (.slot 29 4658) 490 46 21⟩,
   ⟨45,[.dead 49,.dead 47,.dead 42],.drop (.slot 29 4658) 490 47 21⟩,
   ⟨46,[.dead 29],.drop (.field (.slot 15 20867) (.adt 359 none) 1 2095) 344 48 49⟩,
   ⟨47,[.dead 29],.drop (.slot 15 20867) 818 27 6⟩,
   ⟨48,[],.drop (.field (.slot 15 20867) (.adt 359 none) 2 2095) 344 50 6⟩,
   ⟨50,[.assign (.slot 58 2098) (.use (.lit (.bool false) 2098) true),.dead 15,.dead 11],.jump 5⟩]⟩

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


end FormalProof4FHE.HasteBoots.HayateRustSource
