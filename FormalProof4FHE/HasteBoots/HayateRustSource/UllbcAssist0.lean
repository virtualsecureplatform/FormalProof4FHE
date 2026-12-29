module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation
public import FormalProof4FHE.HasteBoots.HayateRustSource.UllbcLayout
public import FormalProof4FHE.HasteBoots.HayateRustSource.BlocksAssist0

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

namespace profileHash
def ullbc : Body :=
  ⟨22,1,[1221,5596,6361,6425,6437,6438,6497,3758,4374,6511,6512,2140,1664,1353,6515,6517,6518,6521,6522,6523,6531,1353,6534,6535,6536,6537,6538,6539,2168,6707,6361,2098,3202,98873],
  [⟨0,[.live 0,.live 11,.live 31,.assign (.slot 31 2098) (.use (.lit (.bool false) 2098) true),.live 2,.live 3,.live 4,.live 5,.assign (.slot 5 6438) (.use (.copy (.slot 1 5596)) true),.live 32,.assign (.slot 32 3202) (.aggregate (.array 2167 31) [(.lit (.uint .u8 72) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 66) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 112) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 102) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 49) 2167)]),.live 33,.assign (.slot 33 98873) (.ref .shared (.slot 32 3202) (.lit (.unit) 1353)),.assign (.slot 4 6437) (.aggregate (.tuple) [(.move (.slot 33 98873)),(.move (.slot 5 6438))]),.dead 5,.live 6],.call ⟨(.slot 6 6497),(.direct 53 "bincode::config::standard"),[]⟩ 2 1⟩,
   ⟨2,[],.call ⟨(.slot 3 6425),(.direct 54 "bincode::features::serde::ser::encode_to_vec"),[(.move (.slot 4 6437)),(.move (.slot 6 6497))]⟩ 4 3⟩,
   ⟨4,[.dead 6,.dead 4,.live 7,.live 8,.assign (.slot 8 4374) (.use (.lit (.text "serializable profile") 3094) true),.assign (.slot 7 3758) (.ref .shared (.deref (.slot 8 4374) 2172) (.copy (.metadata (.slot 8 4374) 827)))],.call ⟨(.slot 2 6361),(.direct 55 "core::result::impl::expect"),[(.move (.slot 3 6425)),(.move (.slot 7 3758))]⟩ 6 5⟩,
   ⟨6,[.assign (.slot 31 2098) (.use (.lit (.bool true) 2098) true),.dead 7,.dead 3,.dead 8,.live 9,.live 10,.assign (.slot 10 6512) (.ref .shared (.deref (.slot 1 5596) 2161) (.lit (.unit) 1353))],.call ⟨(.slot 9 6511),(.direct 56 "pcs::classical_profile::impl::hash_suite"),[(.move (.slot 10 6512))]⟩ 8 7⟩,
   ⟨8,[.dead 10,.assign (.slot 11 2140) (.discriminant (.slot 9 6511))],.switchInt (.move (.slot 11 2140)) [(0,10),(1,11),(2,10),(3,11),(4,12)] 13⟩,
   ⟨10,[.live 12],.call ⟨(.slot 12 1664),(.direct 57 "pcs::utils::hash::Hash::new"),[]⟩ 15 7⟩,
   ⟨11,[.live 20],.call ⟨(.slot 20 6531),(.direct 58 "pcs::utils::hash::Hash::new"),[]⟩ 16 7⟩,
   ⟨12,[.live 28,.live 29,.live 30,.assign (.slot 31 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 30 6361) (.use (.move (.slot 2 6361)) true)],.call ⟨(.slot 29 6707),(.direct 59 "digest::digest::impl::digest"),[(.move (.slot 30 6361))]⟩ 17 7⟩,
   ⟨13,[.dead 31,.dead 11,.dead 1,.dead 33,.dead 32],.abort false⟩,
   ⟨15,[.live 13,.live 14,.assign (.slot 14 6515) (.ref .twoPhase (.slot 12 1664) (.lit (.unit) 1353)),.live 15,.live 16,.live 17,.live 18,.assign (.slot 18 6522) (.ref .shared (.slot 2 6361) (.lit (.unit) 1353)),.assign (.slot 17 6521) (.ref .shared (.deref (.slot 18 6522) 6361) (.lit (.unit) 1353))],.call ⟨(.slot 16 6518),(.direct 60 "alloc::vec::impl::deref"),[(.move (.slot 17 6521))]⟩ 18 7⟩,
   ⟨16,[.live 21,.live 22,.assign (.slot 22 6534) (.ref .twoPhase (.slot 20 6531) (.lit (.unit) 1353)),.live 23,.live 24,.live 25,.live 26,.assign (.slot 26 6538) (.ref .shared (.slot 2 6361) (.lit (.unit) 1353)),.assign (.slot 25 6537) (.ref .shared (.deref (.slot 26 6538) 6361) (.lit (.unit) 1353))],.call ⟨(.slot 24 6536),(.direct 60 "alloc::vec::impl::deref"),[(.move (.slot 25 6537))]⟩ 20 19⟩,
   ⟨17,[.dead 30],.call ⟨(.slot 28 2168),(.direct 61 "core::convert::impl::into"),[(.move (.slot 29 6707))]⟩ 21 7⟩,
   ⟨18,[.assign (.slot 15 6517) (.ref .shared (.deref (.slot 16 6518) 3196) (.copy (.metadata (.slot 16 6518) 827))),.dead 17],.call ⟨(.slot 13 1353),(.direct 62 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 14 6515)),(.move (.slot 15 6517))]⟩ 22 7⟩,
   ⟨20,[.assign (.slot 23 6535) (.ref .shared (.deref (.slot 24 6536) 3196) (.copy (.metadata (.slot 24 6536) 827))),.dead 25],.call ⟨(.slot 21 1353),(.direct 63 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 22 6534)),(.move (.slot 23 6535))]⟩ 24 19⟩,
   ⟨21,[.dead 29,.assign (.slot 0 1221) (.aggregate (.data 5 none) [(.move (.slot 28 2168))]),.dead 28],.jump 25⟩,
   ⟨22,[.dead 15,.dead 14,.dead 18,.dead 16,.dead 13,.live 19,.assign (.slot 19 6523) (.ref .twoPhase (.slot 12 1664) (.lit (.unit) 1353))],.call ⟨(.slot 0 1221),(.direct 64 "pcs::utils::hash::impl::output_reset"),[(.move (.slot 19 6523))]⟩ 26 7⟩,
   ⟨24,[.dead 23,.dead 22,.dead 26,.dead 24,.dead 21,.live 27,.assign (.slot 27 6539) (.ref .twoPhase (.slot 20 6531) (.lit (.unit) 1353))],.call ⟨(.slot 0 1221),(.direct 65 "pcs::utils::hash::impl::output_reset"),[(.move (.slot 27 6539))]⟩ 27 19⟩,
   ⟨25,[.dead 9],.bool (.copy (.slot 31 2098)) 28 29⟩,
   ⟨26,[.dead 19,.dead 12],.jump 25⟩,
   ⟨27,[.dead 27],.drop (.slot 20 6531) 259 30 7⟩,
   ⟨28,[],.drop (.slot 2 6361) 255 29 5⟩,
   ⟨29,[.assign (.slot 31 2098) (.use (.lit (.bool false) 2098) true),.dead 2,.dead 31,.dead 11,.dead 1,.dead 33,.dead 32],.ret⟩,
   ⟨30,[.dead 20],.jump 25⟩]⟩

def labels : Nat → Hook := fun
  | 10 => .visit ⟨1,0,20⟩
  | 11 => .visit ⟨2,0,22⟩
  | 12 => .visit ⟨3,0,24⟩
  | 18 => .visit ⟨4,0,36⟩
  | 20 => .visit ⟨5,0,40⟩
  | 22 => .visit ⟨6,0,44⟩
  | 24 => .visit ⟨7,0,48⟩
  | 29 => .result ⟨8,0,58⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end profileHash

namespace trustedParent
def ullbc : Body :=
  ⟨26,1,[3189,5596,2098,5603,5604,2014,5607,4652,3757,3758,3173,2098,4475,7656,7657,1221,3076,2098,4475,7658,7659,1221,7660,2098,4475,7661,7662,1221,7663,2098,4475,7664,7665,1221,7666,7667,7668,1221,7669,1353,7671,7672,7674,7680,7681,7682,3173,7678,98874],
  [⟨0,[.live 0,.live 2,.live 3,.assign (.slot 3 5603) (.ref .shared (.field (.deref (.slot 1 5596) 2161) (.adt 23 none) 2 2014) (.lit (.unit) 1353)),.live 4,.live 5,.live 6,.live 7,.assign (.slot 7 4652) (.use (.copy (.global 4 4652)) true),.assign (.slot 6 5607) (.ref .shared (.slot 7 4652) (.lit (.unit) 1353))],.call ⟨(.slot 5 2014),(.direct 46 "alloc::string::impl::to_string"),[(.move (.slot 6 5607))]⟩ 2 1⟩,
   ⟨2,[.assign (.slot 4 5604) (.ref .shared (.slot 5 2014) (.lit (.unit) 1353)),.dead 6],.call ⟨(.slot 2 2098),(.direct 47 "core::cmp::PartialEq::ne"),[(.move (.slot 3 5603)),(.move (.slot 4 5604))]⟩ 4 3⟩,
   ⟨4,[],.bool (.move (.slot 2 2098)) 7 8⟩,
   ⟨7,[],.drop (.slot 5 2014) 234 9 5⟩,
   ⟨8,[],.drop (.slot 5 2014) 234 10 5⟩,
   ⟨9,[.dead 7,.dead 5,.dead 4,.dead 3,.live 8,.live 9,.assign (.slot 9 3758) (.use (.lit (.text "profile prime field mismatch") 3210) true),.assign (.slot 8 3757) (.ref .shared (.deref (.slot 9 3758) 2172) (.copy (.metadata (.slot 9 3758) 827))),.assign (.slot 0 3189) (.aggregate (.data 47 (some 1)) [(.move (.slot 8 3757))]),.dead 8,.dead 9,.dead 2,.dead 1,.dead 48,.dead 47],.ret⟩,
   ⟨10,[.dead 7,.dead 5,.dead 4,.dead 3,.dead 2,.live 10,.live 11,.live 12,.assign (.slot 12 4475) (.use (.copy (.field (.deref (.slot 1 5596) 2161) (.adt 23 none) 0 4475)) true),.assign (.slot 11 2098) (.binary .eq (.move (.slot 12 4475)) (.lit (.uint .u32 5) 4475))],.bool (.move (.slot 11 2098)) 11 12⟩,
   ⟨11,[.dead 12,.live 13,.live 14,.live 15,.live 16,.assign (.slot 16 3076) (.ref .shared (.deref (.slot 1 5596) 2161) (.lit (.unit) 1353))],.call ⟨(.slot 15 1221),(.direct 22 "pcs::classical_profile::impl::id"),[(.move (.slot 16 3076))]⟩ 14 13⟩,
   ⟨12,[.dead 12,.live 17,.live 18,.assign (.slot 18 4475) (.use (.copy (.field (.deref (.slot 1 5596) 2161) (.adt 23 none) 0 4475)) true),.assign (.slot 17 2098) (.binary .eq (.move (.slot 18 4475)) (.lit (.uint .u32 4) 4475))],.bool (.move (.slot 17 2098)) 15 16⟩,
   ⟨14,[.dead 16,.assign (.slot 14 7657) (.ref .shared (.field (.slot 15 1221) (.adt 5 none) 0 2168) (.lit (.unit) 1353)),.assign (.slot 13 7656) (.ref .shared (.deref (.slot 14 7657) 2168) (.lit (.unit) 1353))],.call ⟨(.slot 10 3173),(.direct 68 "helper::transcript::impl::new_classical_atomic_columns"),[(.move (.slot 13 7656))]⟩ 18 17⟩,
   ⟨15,[.dead 18,.live 19,.live 20,.live 21,.live 22,.assign (.slot 22 7660) (.ref .shared (.deref (.slot 1 5596) 2161) (.lit (.unit) 1353))],.call ⟨(.slot 21 1221),(.direct 22 "pcs::classical_profile::impl::id"),[(.move (.slot 22 7660))]⟩ 20 19⟩,
   ⟨16,[.dead 18,.live 23,.live 24,.assign (.slot 24 4475) (.use (.copy (.field (.deref (.slot 1 5596) 2161) (.adt 23 none) 0 4475)) true),.assign (.slot 23 2098) (.binary .eq (.move (.slot 24 4475)) (.lit (.uint .u32 3) 4475))],.bool (.move (.slot 23 2098)) 21 22⟩,
   ⟨18,[.dead 15,.dead 14,.dead 13],.jump 23⟩,
   ⟨20,[.dead 22,.assign (.slot 20 7659) (.ref .shared (.field (.slot 21 1221) (.adt 5 none) 0 2168) (.lit (.unit) 1353)),.assign (.slot 19 7658) (.ref .shared (.deref (.slot 20 7659) 2168) (.lit (.unit) 1353))],.call ⟨(.slot 10 3173),(.direct 69 "helper::transcript::impl::new_classical_atomic_zerocheck"),[(.move (.slot 19 7658))]⟩ 25 24⟩,
   ⟨21,[.dead 24,.live 25,.live 26,.live 27,.live 28,.assign (.slot 28 7663) (.ref .shared (.deref (.slot 1 5596) 2161) (.lit (.unit) 1353))],.call ⟨(.slot 27 1221),(.direct 22 "pcs::classical_profile::impl::id"),[(.move (.slot 28 7663))]⟩ 27 26⟩,
   ⟨22,[.dead 24,.live 29,.live 30,.assign (.slot 30 4475) (.use (.copy (.field (.deref (.slot 1 5596) 2161) (.adt 23 none) 0 4475)) true),.assign (.slot 29 2098) (.binary .eq (.move (.slot 30 4475)) (.lit (.uint .u32 2) 4475))],.bool (.move (.slot 29 2098)) 28 29⟩,
   ⟨23,[.dead 11,.live 39,.live 40,.live 41,.assign (.slot 41 7672) (.ref .exclusive (.slot 10 3173) (.lit (.unit) 1353)),.assign (.slot 40 7671) (.ref .twoPhase (.deref (.slot 41 7672) 3173) (.lit (.unit) 1353)),.live 42,.live 43,.live 44,.live 47,.assign (.slot 47 7678) (.aggregate (.array 2167 25) [(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 100) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 112) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 102) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 101) 2167)]),.live 48,.assign (.slot 48 98874) (.ref .shared (.slot 47 7678) (.lit (.unit) 1353)),.assign (.slot 44 7681) (.use (.move (.slot 48 98874)) true),.assign (.slot 43 7680) (.ref .shared (.deref (.slot 44 7681) 7678) (.lit (.unit) 1353)),.assign (.slot 42 7674) (.cast (.unsize 7680 7712 25) (.move (.slot 43 7680))),.dead 43,.live 45,.assign (.slot 45 7682) (.ref .shared (.deref (.slot 1 5596) 2161) (.lit (.unit) 1353))],.call ⟨(.slot 39 1353),(.direct 70 "helper::transcript::impl::append_message"),[(.move (.slot 40 7671)),(.move (.slot 42 7674)),(.move (.slot 45 7682))]⟩ 31 30⟩,
   ⟨25,[.dead 21,.dead 20,.dead 19],.jump 32⟩,
   ⟨27,[.dead 28,.assign (.slot 26 7662) (.ref .shared (.field (.slot 27 1221) (.adt 5 none) 0 2168) (.lit (.unit) 1353)),.assign (.slot 25 7661) (.ref .shared (.deref (.slot 26 7662) 2168) (.lit (.unit) 1353))],.call ⟨(.slot 10 3173),(.direct 71 "helper::transcript::impl::new_classical_atomic_phases"),[(.move (.slot 25 7661))]⟩ 34 33⟩,
   ⟨28,[.dead 30,.live 31,.live 32,.live 33,.live 34,.assign (.slot 34 7666) (.ref .shared (.deref (.slot 1 5596) 2161) (.lit (.unit) 1353))],.call ⟨(.slot 33 1221),(.direct 22 "pcs::classical_profile::impl::id"),[(.move (.slot 34 7666))]⟩ 36 35⟩,
   ⟨29,[.dead 30,.live 35,.live 36,.live 37,.live 38,.assign (.slot 38 7669) (.ref .shared (.deref (.slot 1 5596) 2161) (.lit (.unit) 1353))],.call ⟨(.slot 37 1221),(.direct 22 "pcs::classical_profile::impl::id"),[(.move (.slot 38 7669))]⟩ 38 37⟩,
   ⟨31,[.dead 45,.dead 42,.dead 40,.dead 44,.dead 41,.dead 39,.live 46,.assign (.slot 46 3173) (.use (.move (.slot 10 3173)) true),.assign (.slot 0 3189) (.aggregate (.data 47 (some 0)) [(.move (.slot 46 3173))]),.dead 46,.dead 10,.dead 1,.dead 48,.dead 47],.ret⟩,
   ⟨32,[.dead 17],.jump 23⟩,
   ⟨34,[.dead 27,.dead 26,.dead 25],.jump 40⟩,
   ⟨36,[.dead 34,.assign (.slot 32 7665) (.ref .shared (.field (.slot 33 1221) (.adt 5 none) 0 2168) (.lit (.unit) 1353)),.assign (.slot 31 7664) (.ref .shared (.deref (.slot 32 7665) 2168) (.lit (.unit) 1353))],.call ⟨(.slot 10 3173),(.direct 72 "helper::transcript::impl::new_classical_atomic_ntt"),[(.move (.slot 31 7664))]⟩ 42 41⟩,
   ⟨38,[.dead 38,.assign (.slot 36 7668) (.ref .shared (.field (.slot 37 1221) (.adt 5 none) 0 2168) (.lit (.unit) 1353)),.assign (.slot 35 7667) (.ref .shared (.deref (.slot 36 7668) 2168) (.lit (.unit) 1353))],.call ⟨(.slot 10 3173),(.direct 73 "helper::transcript::impl::new_classical"),[(.move (.slot 35 7667))]⟩ 44 43⟩,
   ⟨40,[.dead 23],.jump 32⟩,
   ⟨42,[.dead 33,.dead 32,.dead 31],.jump 45⟩,
   ⟨44,[.dead 37,.dead 36,.dead 35],.jump 45⟩,
   ⟨45,[.dead 29],.jump 40⟩]⟩

def labels : Nat → Hook := fun
  | 9 => .result ⟨12,0,18⟩
  | 11 => .visit ⟨1,0,22⟩
  | 14 => .visit ⟨2,0,28⟩
  | 15 => .visit ⟨3,0,30⟩
  | 20 => .visit ⟨4,0,40⟩
  | 21 => .visit ⟨5,0,42⟩
  | 23 => .visit ⟨6,0,46⟩
  | 27 => .visit ⟨7,0,54⟩
  | 28 => .visit ⟨8,0,56⟩
  | 29 => .visit ⟨9,0,58⟩
  | 31 => .result ⟨12,0,62⟩
  | 36 => .visit ⟨10,0,72⟩
  | 38 => .visit ⟨11,0,76⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end trustedParent

namespace helper2
def ullbc : Body :=
  ⟨82,2,[1357,7988,7990,827,7931,18113,18121,18125,14274,827,2140,3056,3056,18113,2098,2098,827,1356,3758,4374,18193,18193,18177,18197,7939,7940,7941,7942,7943,7944,18198,18193,18202,18205,18206,2140,7952,2098,827,7953,827,2098,827,7954,827,827,2098,1356,3092,3093,1221,18210,18214,18216,7957,2140,3056,3056,1221,18246,18253,18254,7962,827,827,2098,18255,18256,827,827,2098,18246,18260,18263,18264,2140,18265,827,2098,827,18266,827,2098,827,18267,2098,827,18268,827,1356,3210,18269,1221,18210,18214,18216,18270,2140,3056,3056,1221,827,8041,8045,8058,18272,8024,8032,8036,18273,2140,3056,3056,8024,2140,3056,3056,827,2098,827,18275,18276,18278,827,827,2098,827,18279,827,2098,827,18280,827,2098,4475,18281,4475,1356,18282,3256,18192,18284,18285,11958,18286,18287,18192,18202,18290,18291,2140,18292,2098,827,18293,827,2098,827,18294,827,827,2098,1356,18295,18296,1221,18210,18214,18216,18297,2140,3056,3056,1221,3057,1357,18320,18321,18318,18322,18323,18324,18325,18326,2140,3056,3056,1353,3057,1357,18327,14583,18328,2140,3056,3056,1353,1353,18329,18330,18331,18332,8225,18333,18334,8253,18335,18336,18337,18338,18339,18340,2098,2098,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140],
  [⟨0,[.live 0,.live 10,.live 35,.live 46,.live 55,.live 65,.live 70,.live 75,.live 97,.live 110,.live 114,.live 150,.live 161,.live 170,.live 184,.live 193,.live 198,.live 199,.live 200,.live 201,.live 202,.live 203,.live 204,.live 205,.live 206,.live 207,.live 208,.live 209,.live 210,.live 211,.live 212,.live 213,.live 214,.live 215,.live 216,.live 217,.live 218,.live 219,.live 220,.live 221,.live 222,.live 223,.live 224,.live 225,.live 226,.live 227,.live 228,.live 229,.live 230,.live 231,.live 232,.live 233,.live 234,.live 235,.live 236,.live 237,.assign (.slot 213 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 212 2098) (.use (.lit (.bool false) 2098) true),.live 3,.live 4,.assign (.slot 198 18329) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 0 18341)) false),.assign (.slot 4 7931) (.ref .shared (.deref (.slot 198 18329) 829) (.lit (.unit) 1353))],.call ⟨(.slot 3 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 4 7931))]⟩ 2 1⟩,
   ⟨2,[.dead 4,.live 5,.live 6,.live 7,.live 8,.assign (.slot 8 14274) (.ref .shared (.field (.deref (.slot 2 7990) 2198) (.adt 24 none) 0 3988) (.lit (.unit) 1353)),.live 9,.assign (.slot 9 827) (.use (.copy (.slot 3 827)) true)],.call ⟨(.slot 7 18125),(.direct 284 "snarks::packed_pbs::impl::variables"),[(.move (.slot 8 14274)),(.move (.slot 9 827))]⟩ 4 3⟩,
   ⟨4,[.dead 9,.dead 8],.call ⟨(.slot 6 18121),(.direct 285 "core::result::impl::branch"),[(.move (.slot 7 18125))]⟩ 6 5⟩,
   ⟨6,[.dead 7,.assign (.slot 10 2140) (.discriminant (.slot 6 18121))],.switchInt (.move (.slot 10 2140)) [(0,7),(1,8)] 9⟩,
   ⟨7,[.live 13,.assign (.slot 13 18113) (.use (.copy (.field (.slot 6 18121) (.adt 297 (some 0)) 0 18113)) true),.assign (.slot 5 18113) (.use (.copy (.slot 13 18113)) true),.dead 13,.assign (.slot 214 2140) (.discriminant (.slot 6 18121))],.switchInt (.move (.slot 214 2140)) [(1,10)] 10⟩,
   ⟨8,[.live 11,.assign (.slot 11 3056) (.use (.move (.field (.slot 6 18121) (.adt 297 (some 1)) 0 3056)) true),.live 12,.assign (.slot 12 3056) (.use (.move (.slot 11 3056)) true)],.call ⟨(.slot 0 1357),(.direct 21 "core::result::impl::from_residual"),[(.move (.slot 12 3056))]⟩ 12 11⟩,
   ⟨9,[.dead 237,.dead 236,.dead 235,.dead 234,.dead 233,.dead 232,.dead 231,.dead 230,.dead 229,.dead 228,.dead 227,.dead 226,.dead 225,.dead 224,.dead 223,.dead 222,.dead 221,.dead 220,.dead 219,.dead 218,.dead 217,.dead 216,.dead 215,.dead 214,.dead 213,.dead 212,.dead 211,.dead 210,.dead 209,.dead 208,.dead 207,.dead 206,.dead 205,.dead 204,.dead 203,.dead 202,.dead 201,.dead 200,.dead 199,.dead 198,.dead 193,.dead 184,.dead 170,.dead 161,.dead 150,.dead 114,.dead 110,.dead 97,.dead 75,.dead 70,.dead 65,.dead 55,.dead 46,.dead 35,.dead 10,.dead 2,.dead 1],.abort false⟩,
   ⟨10,[.dead 6,.live 14,.assign (.slot 14 2098) (.binary .eq (.copy (.global 5 827)) (.lit (.uint .usize 0) 827))],.bool (.move (.slot 14 2098)) 13 14⟩,
   ⟨12,[.dead 12,.dead 11,.assign (.slot 229 2140) (.discriminant (.slot 6 18121))],.switchInt (.move (.slot 229 2140)) [(1,15)] 15⟩,
   ⟨13,[.live 17,.live 18,.live 19,.assign (.slot 19 4374) (.use (.lit (.text "extension degree/packed width") 18361) true),.assign (.slot 18 3758) (.ref .shared (.deref (.slot 19 4374) 2172) (.copy (.metadata (.slot 19 4374) 827)))],.call ⟨(.slot 17 1356),(.direct 24 "snarks::packed_pbs::error"),[(.move (.slot 18 3758))]⟩ 17 16⟩,
   ⟨14,[.live 15,.live 16,.assign (.slot 16 827) (.use (.copy (.slot 3 827)) true),.assign (.slot 15 2098) (.binary .lt (.move (.slot 16 827)) (.copy (.global 5 827)))],.bool (.move (.slot 15 2098)) 18 19⟩,
   ⟨15,[.dead 6],.jump 20⟩,
   ⟨17,[.dead 18,.assign (.slot 0 1357) (.aggregate (.data 10 (some 1)) [(.move (.slot 17 1356))]),.dead 17,.dead 19,.dead 15,.dead 14],.jump 20⟩,
   ⟨18,[.dead 16],.jump 13⟩,
   ⟨19,[.dead 16,.dead 15,.dead 14,.live 20,.live 21,.live 22,.live 23,.live 24,.assign (.slot 24 7939) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 0 109368)) true),.live 25,.assign (.slot 199 18330) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 1 18363)) false),.assign (.slot 25 7940) (.ref .shared (.deref (.slot 199 18330) 829) (.lit (.unit) 1353)),.live 26,.assign (.slot 200 18331) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 2 109369)) false),.assign (.slot 26 7941) (.ref .shared (.deref (.slot 200 18331) 829) (.lit (.unit) 1353)),.live 27,.assign (.slot 201 18332) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 3 18365)) false),.assign (.slot 27 7942) (.ref .shared (.deref (.slot 201 18332) 829) (.lit (.unit) 1353)),.live 28,.assign (.slot 202 8225) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 4 18366)) false),.assign (.slot 28 7943) (.ref .shared (.deref (.slot 202 8225) 829) (.lit (.unit) 1353)),.live 29,.assign (.slot 203 18333) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 7 8695)) false),.assign (.slot 29 7944) (.ref .shared (.deref (.slot 203 18333) 829) (.lit (.unit) 1353)),.assign (.slot 23 18197) (.aggregate (.array 109370 6) [(.move (.slot 24 7939)),(.move (.slot 25 7940)),(.move (.slot 26 7941)),(.move (.slot 27 7942)),(.move (.slot 28 7943)),(.move (.slot 29 7944))]),.dead 29,.dead 28,.dead 27,.dead 26,.dead 25,.dead 24],.call ⟨(.slot 22 18177),(.direct 286 "core::array::iter::impl::into_iter"),[(.move (.slot 23 18197))]⟩ 22 21⟩,
   ⟨20,[.dead 5,.dead 3,.dead 237,.dead 236,.dead 235,.dead 234,.dead 233,.dead 232,.dead 231,.dead 230,.dead 229,.dead 228,.dead 227,.dead 226,.dead 225,.dead 224,.dead 223,.dead 222,.dead 221,.dead 220,.dead 219,.dead 218,.dead 217,.dead 216,.dead 215,.dead 214,.dead 213,.dead 212,.dead 211,.dead 210,.dead 209,.dead 208,.dead 207,.dead 206,.dead 205,.dead 204,.dead 203,.dead 202,.dead 201,.dead 200,.dead 199,.dead 198,.dead 193,.dead 184,.dead 170,.dead 161,.dead 150,.dead 114,.dead 110,.dead 97,.dead 75,.dead 70,.dead 65,.dead 55,.dead 46,.dead 35,.dead 10,.dead 2,.dead 1],.ret⟩,
   ⟨22,[.dead 23,.live 30,.assign (.slot 30 18198) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 6 109371)) true)],.call ⟨(.slot 21 18193),(.direct 287 "core::iter::traits::iterator::Iterator::chain"),[(.move (.slot 22 18177)),(.move (.slot 30 18198))]⟩ 23 5⟩,
   ⟨23,[.dead 30,.dead 22],.call ⟨(.slot 20 18193),(.direct 288 "core::iter::traits::collect::impl::into_iter"),[(.move (.slot 21 18193))]⟩ 24 5⟩,
   ⟨24,[.dead 21,.live 31,.assign (.slot 31 18193) (.use (.move (.slot 20 18193)) true)],.jump 25⟩,
   ⟨25,[.live 32,.live 33,.live 34,.assign (.slot 34 18206) (.ref .exclusive (.slot 31 18193) (.lit (.unit) 1353)),.assign (.slot 33 18205) (.ref .twoPhase (.deref (.slot 34 18206) 18193) (.lit (.unit) 1353))],.call ⟨(.slot 32 18202),(.direct 289 "core::iter::adapters::chain::impl::next"),[(.move (.slot 33 18205))]⟩ 27 26⟩,
   ⟨27,[.dead 33,.assign (.slot 35 2140) (.discriminant (.slot 32 18202))],.switchInt (.move (.slot 35 2140)) [(0,29),(1,30)] 9⟩,
   ⟨29,[.dead 34,.dead 32],.drop (.slot 31 18193) 640 31 5⟩,
   ⟨30,[.live 36,.assign (.slot 36 7952) (.use (.copy (.field (.slot 32 18202) (.adt 302 (some 1)) 0 18524)) true),.live 37,.live 38,.live 39,.assign (.slot 39 7953) (.ref .shared (.deref (.slot 36 7952) 829) (.lit (.unit) 1353))],.call ⟨(.slot 38 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 39 7953))]⟩ 32 26⟩,
   ⟨31,[.dead 31,.dead 20,.live 59,.live 60,.live 61,.live 62,.assign (.slot 62 7962) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 5 8713)) true),.live 63,.live 64,.assign (.slot 64 827) (.use (.lit (.uint .usize 1) 827) true),.assign (.slot 65 2098) (.binary .lt (.copy (.slot 64 827)) (.lit (.uint .usize 4) 827))],.check (.move (.slot 65 2098)) true (.bounds (.lit (.uint .usize 4) 827) (.copy (.slot 75 827))) 34 33⟩,
   ⟨32,[.dead 39,.live 40,.assign (.slot 40 827) (.use (.copy (.slot 3 827)) true),.assign (.slot 37 2098) (.binary .ne (.move (.slot 38 827)) (.move (.slot 40 827)))],.bool (.move (.slot 37 2098)) 35 36⟩,
   ⟨34,[.assign (.slot 63 827) (.use (.copy (.index (.slot 5 18113) (.copy 64 827) 827)) true),.assign (.slot 61 18254) (.aggregate (.tuple) [(.move (.slot 62 7962)),(.move (.slot 63 827))]),.dead 63,.dead 62,.live 66,.live 67,.assign (.slot 204 18334) (.use (.copy (.field (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 8 5587) (.adt 116 none) 5 18525)) false),.assign (.slot 67 18256) (.ref .shared (.deref (.slot 204 18334) 829) (.lit (.unit) 1353)),.live 68,.live 69,.assign (.slot 69 827) (.use (.lit (.uint .usize 3) 827) true),.assign (.slot 70 2098) (.binary .lt (.copy (.slot 69 827)) (.lit (.uint .usize 4) 827))],.check (.move (.slot 70 2098)) true (.bounds (.lit (.uint .usize 4) 827) (.copy (.slot 80 827))) 38 37⟩,
   ⟨35,[.dead 40,.dead 38],.jump 39⟩,
   ⟨36,[.dead 40,.dead 38,.live 41,.live 42,.live 43,.assign (.slot 43 7954) (.ref .shared (.deref (.slot 36 7952) 829) (.lit (.unit) 1353))],.call ⟨(.slot 42 827),(.direct 120 "pcs::matrix_weighted::whir::impl::num_vars"),[(.move (.slot 43 7954))]⟩ 40 26⟩,
   ⟨38,[.assign (.slot 68 827) (.use (.copy (.index (.slot 5 18113) (.copy 69 827) 827)) true),.assign (.slot 66 18255) (.aggregate (.tuple) [(.move (.slot 67 18256)),(.move (.slot 68 827))]),.dead 68,.dead 67,.assign (.slot 60 18253) (.aggregate (.array 109372 2) [(.move (.slot 61 18254)),(.move (.slot 66 18255))]),.dead 66,.dead 61],.call ⟨(.slot 59 18246),(.direct 290 "core::array::iter::impl::into_iter"),[(.move (.slot 60 18253))]⟩ 42 41⟩,
   ⟨39,[.live 47,.live 48,.live 49,.assign (.slot 49 3093) (.use (.lit (.text "incompatible trusted source geometry") 18545) true),.assign (.slot 48 3092) (.ref .shared (.deref (.slot 49 3093) 2172) (.copy (.metadata (.slot 49 3093) 827)))],.call ⟨(.slot 47 1356),(.direct 24 "snarks::packed_pbs::error"),[(.move (.slot 48 3092))]⟩ 43 26⟩,
   ⟨40,[.dead 43,.live 44,.live 45,.assign (.slot 45 827) (.use (.lit (.uint .usize 0) 827) true),.assign (.slot 46 2098) (.binary .lt (.copy (.slot 45 827)) (.lit (.uint .usize 4) 827))],.check (.move (.slot 46 2098)) true (.bounds (.lit (.uint .usize 4) 827) (.copy (.slot 53 827))) 44 26⟩,
   ⟨42,[.dead 60,.live 71,.assign (.slot 71 18246) (.use (.move (.slot 59 18246)) true)],.jump 45⟩,
   ⟨43,[.dead 48,.assign (.slot 0 1357) (.aggregate (.data 10 (some 1)) [(.move (.slot 47 1356))]),.dead 47,.dead 49,.dead 41,.dead 37],.jump 46⟩,
   ⟨44,[.assign (.slot 44 827) (.use (.copy (.index (.slot 5 18113) (.copy 45 827) 827)) true),.assign (.slot 41 2098) (.binary .ne (.move (.slot 42 827)) (.move (.slot 44 827)))],.bool (.move (.slot 41 2098)) 47 48⟩,
   ⟨45,[.live 72,.live 73,.live 74,.assign (.slot 74 18264) (.ref .exclusive (.slot 71 18246) (.lit (.unit) 1353)),.assign (.slot 73 18263) (.ref .twoPhase (.deref (.slot 74 18264) 18246) (.lit (.unit) 1353))],.call ⟨(.slot 72 18260),(.direct 291 "core::array::iter::impl::next"),[(.move (.slot 73 18263))]⟩ 50 49⟩,
   ⟨46,[.dead 36,.dead 34,.dead 32],.drop (.slot 31 18193) 640 51 5⟩,
   ⟨47,[.dead 45,.dead 44,.dead 42],.jump 39⟩,
   ⟨48,[.dead 45,.dead 44,.dead 42,.dead 41,.dead 37,.live 50,.live 51,.live 52,.live 53,.live 54,.assign (.slot 54 7957) (.ref .shared (.deref (.slot 36 7952) 829) (.lit (.unit) 1353))],.call ⟨(.slot 53 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 54 7957))]⟩ 52 26⟩,
   ⟨50,[.dead 73,.assign (.slot 75 2140) (.discriminant (.slot 72 18260))],.switchInt (.move (.slot 75 2140)) [(0,54),(1,55)] 9⟩,
   ⟨51,[.dead 31,.dead 20],.jump 20⟩,
   ⟨52,[.dead 54],.call ⟨(.slot 52 18214),(.direct 293 "core::result::impl::map_err"),[(.move (.slot 53 18216)),(.lit (.function 87) 9315)]⟩ 56 26⟩,
   ⟨54,[.dead 74,.dead 72],.drop (.slot 71 18246) 642 57 5⟩,
   ⟨55,[.live 76,.assign (.slot 76 18265) (.use (.copy (.field (.field (.slot 72 18260) (.adt 307 (some 1)) 0 109373) (.tuple 2) 0 18618)) true),.live 77,.assign (.slot 77 827) (.use (.copy (.field (.field (.slot 72 18260) (.adt 307 (some 1)) 0 109374) (.tuple 2) 1 827)) true),.live 78,.live 79,.live 80,.assign (.slot 80 18266) (.ref .shared (.deref (.slot 76 18265) 829) (.lit (.unit) 1353))],.call ⟨(.slot 79 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 80 18266))]⟩ 58 49⟩,
   ⟨56,[.dead 53],.call ⟨(.slot 51 18210),(.direct 294 "core::result::impl::branch"),[(.move (.slot 52 18214))]⟩ 59 26⟩,
   ⟨57,[.dead 71,.dead 69,.dead 64,.dead 59,.live 101,.live 102,.live 103,.live 104,.live 105,.live 106,.live 107,.live 108,.live 109,.assign (.slot 109 18273) (.ref .shared (.field (.deref (.slot 2 7990) 2198) (.adt 24 none) 0 3988) (.lit (.unit) 1353))],.call ⟨(.slot 108 8036),(.direct 89 "snarks::packed_pbs::impl::decomposition"),[(.move (.slot 109 18273))]⟩ 61 60⟩,
   ⟨58,[.dead 80,.live 81,.assign (.slot 81 827) (.use (.copy (.slot 3 827)) true),.assign (.slot 78 2098) (.binary .ne (.move (.slot 79 827)) (.move (.slot 81 827)))],.bool (.move (.slot 78 2098)) 62 63⟩,
   ⟨59,[.dead 52,.assign (.slot 55 2140) (.discriminant (.slot 51 18210))],.switchInt (.move (.slot 55 2140)) [(0,64),(1,65)] 9⟩,
   ⟨61,[.dead 109],.call ⟨(.slot 107 8032),(.direct 90 "core::result::impl::branch"),[(.move (.slot 108 8036))]⟩ 66 5⟩,
   ⟨62,[.dead 81,.dead 79,.live 82,.live 83,.live 84,.assign (.slot 84 18267) (.ref .shared (.deref (.slot 76 18265) 829) (.lit (.unit) 1353))],.call ⟨(.slot 83 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 84 18267))]⟩ 67 49⟩,
   ⟨63,[.dead 81,.dead 79],.jump 68⟩,
   ⟨64,[.live 58,.assign (.slot 58 1221) (.use (.copy (.field (.slot 51 18210) (.adt 303 (some 0)) 0 1221)) true),.assign (.slot 50 1221) (.use (.copy (.slot 58 1221)) true),.dead 58,.assign (.slot 215 2140) (.discriminant (.slot 51 18210))],.switchInt (.move (.slot 215 2140)) [(1,69)] 69⟩,
   ⟨65,[.live 56,.assign (.slot 56 3056) (.use (.move (.field (.slot 51 18210) (.adt 303 (some 1)) 0 3056)) true),.live 57,.assign (.slot 57 3056) (.use (.move (.slot 56 3056)) true)],.call ⟨(.slot 0 1357),(.direct 21 "core::result::impl::from_residual"),[(.move (.slot 57 3056))]⟩ 71 70⟩,
   ⟨66,[.assign (.slot 212 2098) (.use (.lit (.bool true) 2098) true),.assign (.slot 213 2098) (.use (.lit (.bool true) 2098) true),.dead 108,.assign (.slot 110 2140) (.discriminant (.slot 107 8032))],.switchInt (.move (.slot 110 2140)) [(0,72),(1,73)] 9⟩,
   ⟨67,[.dead 84,.assign (.slot 82 2098) (.binary .ne (.move (.slot 83 827)) (.copy (.global 5 827)))],.bool (.move (.slot 82 2098)) 74 75⟩,
   ⟨68,[.live 85,.live 86,.live 87,.assign (.slot 87 18268) (.ref .shared (.deref (.slot 76 18265) 829) (.lit (.unit) 1353))],.call ⟨(.slot 86 827),(.direct 120 "pcs::matrix_weighted::whir::impl::num_vars"),[(.move (.slot 87 18268))]⟩ 76 49⟩,
   ⟨69,[.dead 51,.dead 50,.dead 36,.dead 34,.dead 32],.jump 25⟩,
   ⟨71,[.dead 57,.dead 56,.assign (.slot 228 2140) (.discriminant (.slot 51 18210))],.switchInt (.move (.slot 228 2140)) [(1,77)] 77⟩,
   ⟨72,[.live 113,.assign (.slot 113 8024) (.use (.move (.field (.slot 107 8032) (.adt 148 (some 0)) 0 8024)) true),.assign (.slot 106 8024) (.use (.move (.slot 113 8024)) true),.dead 113,.assign (.slot 105 18272) (.ref .shared (.slot 106 8024) (.lit (.unit) 1353))],.call ⟨(.slot 104 8058),(.direct 91 "snarks::packed_decomposition::impl::num_digits"),[(.move (.slot 105 18272))]⟩ 79 78⟩,
   ⟨73,[.live 111,.assign (.slot 111 3056) (.use (.move (.field (.slot 107 8032) (.adt 148 (some 1)) 0 3056)) true),.live 112,.assign (.slot 112 3056) (.use (.move (.slot 111 3056)) true)],.call ⟨(.slot 0 1357),(.direct 21 "core::result::impl::from_residual"),[(.move (.slot 112 3056))]⟩ 80 78⟩,
   ⟨74,[.dead 83],.jump 81⟩,
   ⟨75,[.dead 83],.jump 68⟩,
   ⟨76,[.dead 87,.live 88,.assign (.slot 88 827) (.use (.copy (.slot 77 827)) true),.assign (.slot 85 2098) (.binary .ne (.move (.slot 86 827)) (.move (.slot 88 827)))],.bool (.move (.slot 85 2098)) 82 83⟩,
   ⟨77,[.dead 51,.dead 50],.jump 46⟩,
   ⟨79,[.dead 105],.call ⟨(.slot 103 8045),(.direct 92 "core::result::impl::map_err"),[(.move (.slot 104 8058)),(.lit (.function 93) 10052)]⟩ 84 78⟩,
   ⟨80,[.dead 112,.dead 111,.dead 105,.dead 104,.dead 103],.jump 85⟩,
   ⟨81,[.live 89,.live 90,.live 91,.assign (.slot 91 18269) (.use (.lit (.text "incompatible trusted helper geometry") 109375) true),.assign (.slot 90 3210) (.ref .shared (.deref (.slot 91 18269) 2172) (.copy (.metadata (.slot 91 18269) 827)))],.call ⟨(.slot 89 1356),(.direct 24 "snarks::packed_pbs::error"),[(.move (.slot 90 3210))]⟩ 86 49⟩,
   ⟨82,[.dead 88,.dead 86],.jump 81⟩,
   ⟨83,[.dead 88,.dead 86,.dead 85,.dead 82,.dead 78,.live 92,.live 93,.live 94,.live 95,.live 96,.assign (.slot 96 18270) (.ref .shared (.deref (.slot 76 18265) 829) (.lit (.unit) 1353))],.call ⟨(.slot 95 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 96 18270))]⟩ 87 49⟩,
   ⟨84,[.dead 104],.call ⟨(.slot 102 8041),(.direct 94 "core::result::impl::branch"),[(.move (.slot 103 8045))]⟩ 88 78⟩,
   ⟨85,[.assign (.slot 226 2140) (.discriminant (.slot 107 8032))],.switchInt (.move (.slot 226 2140)) [(0,89)] 89⟩,
   ⟨86,[.dead 90,.assign (.slot 0 1357) (.aggregate (.data 10 (some 1)) [(.move (.slot 89 1356))]),.dead 89,.dead 91,.dead 85,.dead 82,.dead 78],.jump 90⟩,
   ⟨87,[.dead 96],.call ⟨(.slot 94 18214),(.direct 293 "core::result::impl::map_err"),[(.move (.slot 95 18216)),(.lit (.function 87) 9315)]⟩ 91 49⟩,
   ⟨88,[.dead 103,.assign (.slot 114 2140) (.discriminant (.slot 102 8041))],.switchInt (.move (.slot 114 2140)) [(0,92),(1,93)] 9⟩,
   ⟨89,[.assign (.slot 212 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 213 2098) (.use (.lit (.bool false) 2098) true),.dead 107,.dead 106,.dead 102],.jump 94⟩,
   ⟨90,[.dead 77,.dead 76,.dead 74,.dead 72],.drop (.slot 71 18246) 642 95 5⟩,
   ⟨91,[.dead 95],.call ⟨(.slot 93 18210),(.direct 294 "core::result::impl::branch"),[(.move (.slot 94 18214))]⟩ 96 49⟩,
   ⟨92,[.live 117,.assign (.slot 117 827) (.use (.copy (.field (.slot 102 8041) (.adt 150 (some 0)) 0 827)) true),.assign (.slot 101 827) (.use (.copy (.slot 117 827)) true),.dead 117,.assign (.slot 217 2140) (.discriminant (.slot 102 8041))],.switchInt (.move (.slot 217 2140)) [(1,97)] 97⟩,
   ⟨93,[.live 115,.assign (.slot 115 3056) (.use (.move (.field (.slot 102 8041) (.adt 150 (some 1)) 0 3056)) true),.live 116,.assign (.slot 116 3056) (.use (.move (.slot 115 3056)) true)],.call ⟨(.slot 0 1357),(.direct 21 "core::result::impl::from_residual"),[(.move (.slot 116 3056))]⟩ 99 98⟩,
   ⟨94,[.dead 101],.jump 20⟩,
   ⟨95,[.dead 71,.dead 69,.dead 64,.dead 59],.jump 20⟩,
   ⟨96,[.dead 94,.assign (.slot 97 2140) (.discriminant (.slot 93 18210))],.switchInt (.move (.slot 97 2140)) [(0,100),(1,101)] 9⟩,
   ⟨97,[.assign (.slot 218 2140) (.discriminant (.slot 107 8032))],.switchInt (.move (.slot 218 2140)) [(0,102)] 102⟩,
   ⟨99,[.dead 116,.dead 115,.assign (.slot 225 2140) (.discriminant (.slot 102 8041))],.switchInt (.move (.slot 225 2140)) [(1,85)] 85⟩,
   ⟨100,[.live 100,.assign (.slot 100 1221) (.use (.copy (.field (.slot 93 18210) (.adt 303 (some 0)) 0 1221)) true),.assign (.slot 92 1221) (.use (.copy (.slot 100 1221)) true),.dead 100,.assign (.slot 216 2140) (.discriminant (.slot 93 18210))],.switchInt (.move (.slot 216 2140)) [(1,103)] 103⟩,
   ⟨101,[.live 98,.assign (.slot 98 3056) (.use (.move (.field (.slot 93 18210) (.adt 303 (some 1)) 0 3056)) true),.live 99,.assign (.slot 99 3056) (.use (.move (.slot 98 3056)) true)],.call ⟨(.slot 0 1357),(.direct 21 "core::result::impl::from_residual"),[(.move (.slot 99 3056))]⟩ 105 104⟩,
   ⟨102,[.assign (.slot 212 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 213 2098) (.use (.lit (.bool false) 2098) true),.dead 107,.dead 106,.dead 102,.live 118,.live 119,.live 120,.live 121,.live 122,.assign (.slot 122 18278) (.ref .shared (.field (.deref (.slot 2 7990) 2198) (.adt 24 none) 1 4530) (.lit (.unit) 1353))],.call ⟨(.slot 121 18276),(.direct 295 "snarks::packed_bootstrap_key::impl::roots"),[(.move (.slot 122 18278))]⟩ 107 106⟩,
   ⟨103,[.dead 93,.dead 92,.dead 77,.dead 76,.dead 74,.dead 72],.jump 45⟩,
   ⟨105,[.dead 99,.dead 98,.assign (.slot 227 2140) (.discriminant (.slot 93 18210))],.switchInt (.move (.slot 227 2140)) [(1,108)] 108⟩,
   ⟨107,[.assign (.slot 120 18275) (.ref .shared (.deref (.slot 121 18276) 8219) (.copy (.metadata (.slot 121 18276) 827))),.dead 122],.call ⟨(.slot 119 827),(.direct 296 "core::slice::impl::len"),[(.move (.slot 120 18275))]⟩ 110 109⟩,
   ⟨108,[.dead 93,.dead 92],.jump 90⟩,
   ⟨110,[.dead 120,.live 123,.live 124,.assign (.slot 124 827) (.use (.copy (.slot 101 827)) true),.assign (.slot 123 827) (.binary .wrapMul (.lit (.uint .usize 2) 827) (.move (.slot 124 827))),.dead 124,.assign (.slot 118 2098) (.binary .ne (.move (.slot 119 827)) (.move (.slot 123 827)))],.bool (.move (.slot 118 2098)) 111 112⟩,
   ⟨111,[.dead 123,.dead 121,.dead 119],.jump 113⟩,
   ⟨112,[.dead 123,.dead 121,.dead 119,.live 125,.live 126,.live 127,.assign (.slot 127 18279) (.ref .shared (.field (.deref (.slot 2 7990) 2198) (.adt 24 none) 1 4530) (.lit (.unit) 1353))],.call ⟨(.slot 126 827),(.direct 297 "snarks::packed_bootstrap_key::impl::polynomial_size"),[(.move (.slot 127 18279))]⟩ 115 114⟩,
   ⟨113,[.live 137,.live 138,.live 139,.assign (.slot 139 3256) (.use (.lit (.text "bootstrapping key/configuration mismatch") 18656) true),.assign (.slot 138 18282) (.ref .shared (.deref (.slot 139 3256) 2172) (.copy (.metadata (.slot 139 3256) 827)))],.call ⟨(.slot 137 1356),(.direct 24 "snarks::packed_pbs::error"),[(.move (.slot 138 18282))]⟩ 117 116⟩,
   ⟨115,[.dead 127,.live 128,.assign (.slot 128 827) (.use (.copy (.field (.field (.deref (.slot 2 7990) 2198) (.adt 24 none) 0 3988) (.adt 53 none) 0 827)) true),.assign (.slot 125 2098) (.binary .ne (.move (.slot 126 827)) (.move (.slot 128 827)))],.bool (.move (.slot 125 2098)) 118 119⟩,
   ⟨117,[.dead 138,.assign (.slot 0 1357) (.aggregate (.data 10 (some 1)) [(.move (.slot 137 1356))]),.dead 137,.dead 139,.dead 133,.dead 129,.dead 125,.dead 118],.jump 94⟩,
   ⟨118,[.dead 128,.dead 126],.jump 113⟩,
   ⟨119,[.dead 128,.dead 126,.live 129,.live 130,.live 131,.assign (.slot 131 18280) (.ref .shared (.field (.deref (.slot 2 7990) 2198) (.adt 24 none) 1 4530) (.lit (.unit) 1353))],.call ⟨(.slot 130 827),(.direct 298 "snarks::packed_bootstrap_key::impl::rounds"),[(.move (.slot 131 18280))]⟩ 121 120⟩,
   ⟨121,[.dead 131,.live 132,.assign (.slot 132 827) (.use (.copy (.field (.field (.deref (.slot 2 7990) 2198) (.adt 24 none) 0 3988) (.adt 53 none) 1 827)) true),.assign (.slot 129 2098) (.binary .ne (.move (.slot 130 827)) (.move (.slot 132 827)))],.bool (.move (.slot 129 2098)) 122 123⟩,
   ⟨122,[.dead 132,.dead 130],.jump 113⟩,
   ⟨123,[.dead 132,.dead 130,.live 133,.live 134,.live 135,.assign (.slot 135 18281) (.ref .shared (.field (.deref (.slot 2 7990) 2198) (.adt 24 none) 1 4530) (.lit (.unit) 1353))],.call ⟨(.slot 134 4475),(.direct 299 "snarks::packed_bootstrap_key::impl::basis_bits"),[(.move (.slot 135 18281))]⟩ 125 124⟩,
   ⟨125,[.dead 135,.live 136,.assign (.slot 136 4475) (.use (.copy (.field (.field (.deref (.slot 2 7990) 2198) (.adt 24 none) 0 3988) (.adt 53 none) 2 4475)) true),.assign (.slot 133 2098) (.binary .ne (.move (.slot 134 4475)) (.move (.slot 136 4475)))],.bool (.move (.slot 133 2098)) 126 127⟩,
   ⟨126,[.dead 136,.dead 134],.jump 113⟩,
   ⟨127,[.dead 136,.dead 134,.dead 133,.dead 129,.dead 125,.dead 118,.live 140,.live 141,.live 142,.assign (.slot 142 18285) (.use (.copy (.field (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 8 5587) (.adt 116 none) 0 18663)) true),.live 143,.assign (.slot 205 8253) (.use (.copy (.field (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 8 5587) (.adt 116 none) 1 109376)) false),.assign (.slot 143 11958) (.ref .shared (.deref (.slot 205 8253) 829) (.lit (.unit) 1353)),.live 144,.assign (.slot 206 18335) (.use (.copy (.field (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 8 5587) (.adt 116 none) 3 18665)) false),.assign (.slot 144 18286) (.ref .shared (.deref (.slot 206 18335) 829) (.lit (.unit) 1353)),.live 145,.assign (.slot 207 18336) (.use (.copy (.field (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 8 5587) (.adt 116 none) 4 18666)) false),.assign (.slot 145 18287) (.ref .shared (.deref (.slot 207 18336) 829) (.lit (.unit) 1353)),.assign (.slot 141 18284) (.aggregate (.array 109377 4) [(.move (.slot 142 18285)),(.move (.slot 143 11958)),(.move (.slot 144 18286)),(.move (.slot 145 18287))]),.dead 145,.dead 144,.dead 143,.dead 142],.call ⟨(.slot 140 18192),(.direct 300 "core::array::iter::impl::into_iter"),[(.move (.slot 141 18284))]⟩ 129 128⟩,
   ⟨129,[.dead 141,.live 146,.assign (.slot 146 18192) (.use (.move (.slot 140 18192)) true)],.jump 130⟩,
   ⟨130,[.live 147,.live 148,.live 149,.assign (.slot 149 18291) (.ref .exclusive (.slot 146 18192) (.lit (.unit) 1353)),.assign (.slot 148 18290) (.ref .twoPhase (.deref (.slot 149 18291) 18192) (.lit (.unit) 1353))],.call ⟨(.slot 147 18202),(.direct 301 "core::array::iter::impl::next"),[(.move (.slot 148 18290))]⟩ 132 131⟩,
   ⟨132,[.dead 148,.assign (.slot 150 2140) (.discriminant (.slot 147 18202))],.switchInt (.move (.slot 150 2140)) [(0,134),(1,135)] 9⟩,
   ⟨134,[.dead 149,.dead 147],.drop (.slot 146 18192) 643 136 5⟩,
   ⟨135,[.live 151,.assign (.slot 151 18292) (.use (.copy (.field (.slot 147 18202) (.adt 302 (some 1)) 0 18692)) true),.live 152,.live 153,.live 154,.assign (.slot 154 18293) (.ref .shared (.deref (.slot 151 18292) 829) (.lit (.unit) 1353))],.call ⟨(.slot 153 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 154 18293))]⟩ 137 131⟩,
   ⟨136,[.dead 146,.dead 140,.live 174,.live 175,.live 176,.live 177,.live 178,.live 179,.assign (.slot 208 18337) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 2 109378)) false),.assign (.slot 179 18322) (.ref .shared (.deref (.slot 208 18337) 829) (.lit (.unit) 1353)),.live 180,.assign (.slot 209 18338) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 5 12271)) false),.assign (.slot 180 18323) (.ref .shared (.deref (.slot 209 18338) 829) (.lit (.unit) 1353)),.live 181,.assign (.slot 210 18339) (.use (.copy (.field (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 8 5587) (.adt 116 none) 2 109379)) false),.assign (.slot 181 18324) (.ref .shared (.deref (.slot 210 18339) 829) (.lit (.unit) 1353)),.live 182,.assign (.slot 211 18340) (.use (.copy (.field (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 8 5587) (.adt 116 none) 5 18695)) false),.assign (.slot 182 18325) (.ref .shared (.deref (.slot 211 18340) 829) (.lit (.unit) 1353)),.assign (.slot 178 18318) (.aggregate (.data 308 none) [(.move (.slot 179 18322)),(.move (.slot 180 18323)),(.move (.slot 181 18324)),(.move (.slot 182 18325))]),.dead 182,.dead 181,.dead 180,.dead 179,.assign (.slot 177 18321) (.ref .shared (.slot 178 18318) (.lit (.unit) 1353)),.assign (.slot 176 18320) (.ref .shared (.deref (.slot 177 18321) 18318) (.lit (.unit) 1353)),.live 183,.assign (.slot 183 18326) (.ref .shared (.deref (.slot 2 7990) 2198) (.lit (.unit) 1353))],.call ⟨(.slot 175 1357),(.direct 302 "snarks::packed_pbs::canonical_setup::validate"),[(.move (.slot 176 18320)),(.move (.slot 183 18326))]⟩ 139 138⟩,
   ⟨137,[.dead 154,.live 155,.assign (.slot 155 827) (.use (.copy (.slot 3 827)) true),.assign (.slot 152 2098) (.binary .ne (.move (.slot 153 827)) (.move (.slot 155 827)))],.bool (.move (.slot 152 2098)) 140 141⟩,
   ⟨139,[.dead 183,.dead 176],.call ⟨(.slot 174 3057),(.direct 20 "core::result::impl::branch"),[(.move (.slot 175 1357))]⟩ 142 5⟩,
   ⟨140,[.dead 155,.dead 153],.jump 143⟩,
   ⟨141,[.dead 155,.dead 153,.live 156,.live 157,.live 158,.assign (.slot 158 18294) (.ref .shared (.deref (.slot 151 18292) 829) (.lit (.unit) 1353))],.call ⟨(.slot 157 827),(.direct 120 "pcs::matrix_weighted::whir::impl::num_vars"),[(.move (.slot 158 18294))]⟩ 144 131⟩,
   ⟨142,[.dead 175,.assign (.slot 184 2140) (.discriminant (.slot 174 3057))],.switchInt (.move (.slot 184 2140)) [(0,145),(1,146)] 9⟩,
   ⟨143,[.live 162,.live 163,.live 164,.assign (.slot 164 18296) (.use (.lit (.text "incompatible trusted final-stage geometry") 18707) true),.assign (.slot 163 18295) (.ref .shared (.deref (.slot 164 18296) 2172) (.copy (.metadata (.slot 164 18296) 827)))],.call ⟨(.slot 162 1356),(.direct 24 "snarks::packed_pbs::error"),[(.move (.slot 163 18295))]⟩ 147 131⟩,
   ⟨144,[.dead 158,.live 159,.live 160,.assign (.slot 160 827) (.use (.lit (.uint .usize 2) 827) true),.assign (.slot 161 2098) (.binary .lt (.copy (.slot 160 827)) (.lit (.uint .usize 4) 827))],.check (.move (.slot 161 2098)) true (.bounds (.lit (.uint .usize 4) 827) (.copy (.slot 184 827))) 148 131⟩,
   ⟨145,[.live 187,.assign (.slot 187 1353) (.use (.copy (.field (.slot 174 3057) (.adt 40 (some 0)) 0 1353)) true),.dead 187,.assign (.slot 220 2140) (.discriminant (.slot 174 3057))],.switchInt (.move (.slot 220 2140)) [(1,149)] 149⟩,
   ⟨146,[.live 185,.assign (.slot 185 3056) (.use (.move (.field (.slot 174 3057) (.adt 40 (some 1)) 0 3056)) true),.live 186,.assign (.slot 186 3056) (.use (.move (.slot 185 3056)) true)],.call ⟨(.slot 0 1357),(.direct 21 "core::result::impl::from_residual"),[(.move (.slot 186 3056))]⟩ 151 150⟩,
   ⟨147,[.dead 163,.assign (.slot 0 1357) (.aggregate (.data 10 (some 1)) [(.move (.slot 162 1356))]),.dead 162,.dead 164,.dead 156,.dead 152],.jump 152⟩,
   ⟨148,[.assign (.slot 159 827) (.use (.copy (.index (.slot 5 18113) (.copy 160 827) 827)) true),.assign (.slot 156 2098) (.binary .ne (.move (.slot 157 827)) (.move (.slot 159 827)))],.bool (.move (.slot 156 2098)) 153 154⟩,
   ⟨149,[.dead 178,.dead 177,.dead 174,.live 188,.live 189,.live 190,.assign (.slot 190 18327) (.ref .shared (.deref (.slot 1 7988) 3236) (.lit (.unit) 1353)),.live 191,.live 192,.assign (.slot 192 18328) (.ref .shared (.field (.deref (.slot 2 7990) 2198) (.adt 24 none) 0 3988) (.lit (.unit) 1353)),.assign (.slot 191 14583) (.ref .shared (.deref (.slot 192 18328) 3988) (.lit (.unit) 1353))],.call ⟨(.slot 189 1357),(.direct 303 "snarks::packed_pbs::canonical::budget::impl::check_opening_limits"),[(.move (.slot 190 18327)),(.move (.slot 191 14583))]⟩ 156 155⟩,
   ⟨151,[.dead 186,.dead 185,.assign (.slot 223 2140) (.discriminant (.slot 174 3057))],.switchInt (.move (.slot 223 2140)) [(1,157)] 157⟩,
   ⟨152,[.dead 151,.dead 149,.dead 147],.drop (.slot 146 18192) 643 158 5⟩,
   ⟨153,[.dead 160,.dead 159,.dead 157],.jump 143⟩,
   ⟨154,[.dead 160,.dead 159,.dead 157,.dead 156,.dead 152,.live 165,.live 166,.live 167,.live 168,.live 169,.assign (.slot 169 18297) (.ref .shared (.deref (.slot 151 18292) 829) (.lit (.unit) 1353))],.call ⟨(.slot 168 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 169 18297))]⟩ 159 131⟩,
   ⟨156,[.dead 191,.dead 190],.call ⟨(.slot 188 3057),(.direct 20 "core::result::impl::branch"),[(.move (.slot 189 1357))]⟩ 160 5⟩,
   ⟨157,[.dead 178,.dead 177,.dead 174],.jump 94⟩,
   ⟨158,[.dead 146,.dead 140],.jump 94⟩,
   ⟨159,[.dead 169],.call ⟨(.slot 167 18214),(.direct 293 "core::result::impl::map_err"),[(.move (.slot 168 18216)),(.lit (.function 87) 9315)]⟩ 161 131⟩,
   ⟨160,[.dead 189,.assign (.slot 193 2140) (.discriminant (.slot 188 3057))],.switchInt (.move (.slot 193 2140)) [(0,162),(1,163)] 9⟩,
   ⟨161,[.dead 168],.call ⟨(.slot 166 18210),(.direct 294 "core::result::impl::branch"),[(.move (.slot 167 18214))]⟩ 164 131⟩,
   ⟨162,[.live 196,.assign (.slot 196 1353) (.use (.copy (.field (.slot 188 3057) (.adt 40 (some 0)) 0 1353)) true),.dead 196,.assign (.slot 221 2140) (.discriminant (.slot 188 3057))],.switchInt (.move (.slot 221 2140)) [(1,165)] 165⟩,
   ⟨163,[.live 194,.assign (.slot 194 3056) (.use (.move (.field (.slot 188 3057) (.adt 40 (some 1)) 0 3056)) true),.live 195,.assign (.slot 195 3056) (.use (.move (.slot 194 3056)) true)],.call ⟨(.slot 0 1357),(.direct 21 "core::result::impl::from_residual"),[(.move (.slot 195 3056))]⟩ 167 166⟩,
   ⟨164,[.dead 167,.assign (.slot 170 2140) (.discriminant (.slot 166 18210))],.switchInt (.move (.slot 170 2140)) [(0,168),(1,169)] 9⟩,
   ⟨165,[.dead 192,.dead 188,.live 197,.assign (.slot 197 1353) (.aggregate (.tuple) []),.assign (.slot 0 1357) (.aggregate (.data 10 (some 0)) [(.move (.slot 197 1353))]),.dead 197,.dead 101,.dead 5,.dead 3,.dead 237,.dead 236,.dead 235,.dead 234,.dead 233,.dead 232,.dead 231,.dead 230,.dead 229,.dead 228,.dead 227,.dead 226,.dead 225,.dead 224,.dead 223,.dead 222,.dead 221,.dead 220,.dead 219,.dead 218,.dead 217,.dead 216,.dead 215,.dead 214,.dead 213,.dead 212,.dead 211,.dead 210,.dead 209,.dead 208,.dead 207,.dead 206,.dead 205,.dead 204,.dead 203,.dead 202,.dead 201,.dead 200,.dead 199,.dead 198,.dead 193,.dead 184,.dead 170,.dead 161,.dead 150,.dead 114,.dead 110,.dead 97,.dead 75,.dead 70,.dead 65,.dead 55,.dead 46,.dead 35,.dead 10,.dead 2,.dead 1],.ret⟩,
   ⟨167,[.dead 195,.dead 194,.assign (.slot 222 2140) (.discriminant (.slot 188 3057))],.switchInt (.move (.slot 222 2140)) [(1,170)] 170⟩,
   ⟨168,[.live 173,.assign (.slot 173 1221) (.use (.copy (.field (.slot 166 18210) (.adt 303 (some 0)) 0 1221)) true),.assign (.slot 165 1221) (.use (.copy (.slot 173 1221)) true),.dead 173,.assign (.slot 219 2140) (.discriminant (.slot 166 18210))],.switchInt (.move (.slot 219 2140)) [(1,171)] 171⟩,
   ⟨169,[.live 171,.assign (.slot 171 3056) (.use (.move (.field (.slot 166 18210) (.adt 303 (some 1)) 0 3056)) true),.live 172,.assign (.slot 172 3056) (.use (.move (.slot 171 3056)) true)],.call ⟨(.slot 0 1357),(.direct 21 "core::result::impl::from_residual"),[(.move (.slot 172 3056))]⟩ 173 172⟩,
   ⟨170,[.dead 192,.dead 188],.jump 94⟩,
   ⟨171,[.dead 166,.dead 165,.dead 151,.dead 149,.dead 147],.jump 130⟩,
   ⟨173,[.dead 172,.dead 171,.assign (.slot 224 2140) (.discriminant (.slot 166 18210))],.switchInt (.move (.slot 224 2140)) [(1,174)] 174⟩,
   ⟨174,[.dead 166,.dead 165],.jump 152⟩]⟩

def labels : Nat → Hook := fun
  | 20 => .result ⟨5,0,40⟩
  | 48 => .call ⟨1,0,96⟩
  | 83 => .call ⟨2,0,166⟩
  | 136 => .call ⟨3,0,272⟩
  | 154 => .call ⟨4,0,308⟩
  | 165 => .result ⟨5,0,330⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end helper2

namespace helper3
def ullbc : Body :=
  ⟨83,1,[1357,7988,1221,18210,18214,18216,18733,2140,3056,3056,1221,18750,18754,7932,7933,7934,7935,7936,7937,827,2098,7938,827,2098,7939,827,2098,7940,827,2098,18750,18202,18757,18758,2140,7944,2098,18759,1221,18210,18214,18216,7949,2140,3056,3056,1221,18760,1356,3088,18761,1353,7954,7955,7956,7957,7958,7959,7960,7961,7962,2098,2140,2140,2140,2140,2140,2140,2140],
  [⟨0,[.live 0,.live 7,.live 20,.live 23,.live 26,.live 29,.live 34,.live 43,.live 52,.live 53,.live 54,.live 55,.live 56,.live 57,.live 58,.live 59,.live 60,.live 61,.live 62,.live 63,.live 64,.live 65,.live 66,.live 67,.live 68,.assign (.slot 61 2098) (.use (.lit (.bool false) 2098) true),.live 2,.live 3,.live 4,.live 5,.live 6,.assign (.slot 52 7954) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 0 7963)) false),.assign (.slot 6 18733) (.ref .shared (.deref (.slot 52 7954) 829) (.lit (.unit) 1353))],.call ⟨(.slot 5 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 6 18733))]⟩ 2 1⟩,
   ⟨2,[.dead 6],.call ⟨(.slot 4 18214),(.direct 293 "core::result::impl::map_err"),[(.move (.slot 5 18216)),(.lit (.function 87) 9315)]⟩ 4 3⟩,
   ⟨4,[.dead 5],.call ⟨(.slot 3 18210),(.direct 294 "core::result::impl::branch"),[(.move (.slot 4 18214))]⟩ 5 3⟩,
   ⟨5,[.dead 4,.assign (.slot 7 2140) (.discriminant (.slot 3 18210))],.switchInt (.move (.slot 7 2140)) [(0,6),(1,7)] 8⟩,
   ⟨6,[.live 10,.assign (.slot 10 1221) (.use (.copy (.field (.slot 3 18210) (.adt 303 (some 0)) 0 1221)) true),.assign (.slot 2 1221) (.use (.copy (.slot 10 1221)) true),.dead 10,.assign (.slot 62 2140) (.discriminant (.slot 3 18210))],.switchInt (.move (.slot 62 2140)) [(1,9)] 9⟩,
   ⟨7,[.live 8,.assign (.slot 8 3056) (.use (.move (.field (.slot 3 18210) (.adt 303 (some 1)) 0 3056)) true),.live 9,.assign (.slot 9 3056) (.use (.move (.slot 8 3056)) true)],.call ⟨(.slot 0 1357),(.direct 21 "core::result::impl::from_residual"),[(.move (.slot 9 3056))]⟩ 11 10⟩,
   ⟨8,[.dead 68,.dead 67,.dead 66,.dead 65,.dead 64,.dead 63,.dead 62,.dead 61,.dead 60,.dead 59,.dead 58,.dead 57,.dead 56,.dead 55,.dead 54,.dead 53,.dead 52,.dead 43,.dead 34,.dead 29,.dead 26,.dead 23,.dead 20,.dead 7,.dead 1],.abort false⟩,
   ⟨9,[.dead 3,.live 11,.live 12,.live 13,.assign (.slot 13 7932) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 1 18762)) true),.live 14,.assign (.slot 53 7955) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 2 18763)) false),.assign (.slot 14 7933) (.ref .shared (.deref (.slot 53 7955) 829) (.lit (.unit) 1353)),.live 15,.assign (.slot 54 7956) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 3 18265)) false),.assign (.slot 15 7934) (.ref .shared (.deref (.slot 54 7956) 829) (.lit (.unit) 1353)),.live 16,.assign (.slot 55 7957) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 4 18266)) false),.assign (.slot 16 7935) (.ref .shared (.deref (.slot 55 7957) 829) (.lit (.unit) 1353)),.live 17,.assign (.slot 56 7958) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 7 18267)) false),.assign (.slot 17 7936) (.ref .shared (.deref (.slot 56 7958) 829) (.lit (.unit) 1353)),.live 18,.live 19,.assign (.slot 19 827) (.use (.lit (.uint .usize 0) 827) true),.assign (.slot 20 2098) (.binary .lt (.copy (.slot 19 827)) (.lit (.uint .usize 4) 827))],.check (.move (.slot 20 2098)) true (.bounds (.lit (.uint .usize 4) 827) (.copy (.slot 21 827))) 13 12⟩,
   ⟨11,[.dead 9,.dead 8,.assign (.slot 66 2140) (.discriminant (.slot 3 18210))],.switchInt (.move (.slot 66 2140)) [(1,14)] 14⟩,
   ⟨13,[.assign (.slot 57 7959) (.use (.copy (.index (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 6 109380) (.copy 19 827) 18767)) false),.assign (.slot 18 7937) (.ref .shared (.deref (.slot 57 7959) 829) (.lit (.unit) 1353)),.live 21,.live 22,.assign (.slot 22 827) (.use (.lit (.uint .usize 1) 827) true),.assign (.slot 23 2098) (.binary .lt (.copy (.slot 22 827)) (.lit (.uint .usize 4) 827))],.check (.move (.slot 23 2098)) true (.bounds (.lit (.uint .usize 4) 827) (.copy (.slot 24 827))) 16 15⟩,
   ⟨14,[.dead 3],.jump 17⟩,
   ⟨16,[.assign (.slot 58 7960) (.use (.copy (.index (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 6 109381) (.copy 22 827) 18769)) false),.assign (.slot 21 7938) (.ref .shared (.deref (.slot 58 7960) 829) (.lit (.unit) 1353)),.live 24,.live 25,.assign (.slot 25 827) (.use (.lit (.uint .usize 2) 827) true),.assign (.slot 26 2098) (.binary .lt (.copy (.slot 25 827)) (.lit (.uint .usize 4) 827))],.check (.move (.slot 26 2098)) true (.bounds (.lit (.uint .usize 4) 827) (.copy (.slot 27 827))) 19 18⟩,
   ⟨17,[.dead 2,.dead 68,.dead 67,.dead 66,.dead 65,.dead 64,.dead 63,.dead 62,.dead 61,.dead 60,.dead 59,.dead 58,.dead 57,.dead 56,.dead 55,.dead 54,.dead 53,.dead 52,.dead 43,.dead 34,.dead 29,.dead 26,.dead 23,.dead 20,.dead 7,.dead 1],.ret⟩,
   ⟨19,[.assign (.slot 59 7961) (.use (.copy (.index (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 6 109382) (.copy 25 827) 18772)) false),.assign (.slot 24 7939) (.ref .shared (.deref (.slot 59 7961) 829) (.lit (.unit) 1353)),.live 27,.live 28,.assign (.slot 28 827) (.use (.lit (.uint .usize 3) 827) true),.assign (.slot 29 2098) (.binary .lt (.copy (.slot 28 827)) (.lit (.uint .usize 4) 827))],.check (.move (.slot 29 2098)) true (.bounds (.lit (.uint .usize 4) 827) (.copy (.slot 30 827))) 21 20⟩,
   ⟨21,[.assign (.slot 60 7962) (.use (.copy (.index (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 6 109383) (.copy 28 827) 18775)) false),.assign (.slot 27 7940) (.ref .shared (.deref (.slot 60 7962) 829) (.lit (.unit) 1353)),.assign (.slot 12 18754) (.aggregate (.array 18776 9) [(.move (.slot 13 7932)),(.move (.slot 14 7933)),(.move (.slot 15 7934)),(.move (.slot 16 7935)),(.move (.slot 17 7936)),(.move (.slot 18 7937)),(.move (.slot 21 7938)),(.move (.slot 24 7939)),(.move (.slot 27 7940))]),.dead 27,.dead 24,.dead 21,.dead 18,.dead 17,.dead 16,.dead 15,.dead 14,.dead 13],.call ⟨(.slot 11 18750),(.direct 305 "core::array::iter::impl::into_iter"),[(.move (.slot 12 18754))]⟩ 23 22⟩,
   ⟨23,[.dead 12,.live 30,.assign (.slot 30 18750) (.use (.move (.slot 11 18750)) true)],.jump 24⟩,
   ⟨24,[.live 31,.live 32,.live 33,.assign (.slot 33 18758) (.ref .exclusive (.slot 30 18750) (.lit (.unit) 1353)),.assign (.slot 32 18757) (.ref .twoPhase (.deref (.slot 33 18758) 18750) (.lit (.unit) 1353))],.call ⟨(.slot 31 18202),(.direct 306 "core::array::iter::impl::next"),[(.move (.slot 32 18757))]⟩ 26 25⟩,
   ⟨26,[.dead 32,.assign (.slot 34 2140) (.discriminant (.slot 31 18202))],.switchInt (.move (.slot 34 2140)) [(0,28),(1,29)] 8⟩,
   ⟨28,[.dead 33,.dead 31],.drop (.slot 30 18750) 658 30 3⟩,
   ⟨29,[.live 35,.assign (.slot 35 7944) (.use (.copy (.field (.slot 31 18202) (.adt 302 (some 1)) 0 18813)) true),.live 36,.live 37,.live 38,.live 39,.live 40,.live 41,.live 42,.assign (.slot 42 7949) (.ref .shared (.deref (.slot 35 7944) 829) (.lit (.unit) 1353))],.call ⟨(.slot 41 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 42 7949))]⟩ 31 25⟩,
   ⟨30,[.dead 30,.dead 28,.dead 25,.dead 22,.dead 19,.dead 11,.live 51,.assign (.slot 51 1353) (.aggregate (.tuple) []),.assign (.slot 0 1357) (.aggregate (.data 10 (some 0)) [(.move (.slot 51 1353))]),.dead 51,.dead 2,.dead 68,.dead 67,.dead 66,.dead 65,.dead 64,.dead 63,.dead 62,.dead 61,.dead 60,.dead 59,.dead 58,.dead 57,.dead 56,.dead 55,.dead 54,.dead 53,.dead 52,.dead 43,.dead 34,.dead 29,.dead 26,.dead 23,.dead 20,.dead 7,.dead 1],.ret⟩,
   ⟨31,[.dead 42],.call ⟨(.slot 40 18214),(.direct 293 "core::result::impl::map_err"),[(.move (.slot 41 18216)),(.lit (.function 87) 9315)]⟩ 32 25⟩,
   ⟨32,[.dead 41],.call ⟨(.slot 39 18210),(.direct 294 "core::result::impl::branch"),[(.move (.slot 40 18214))]⟩ 33 25⟩,
   ⟨33,[.assign (.slot 61 2098) (.use (.lit (.bool true) 2098) true),.dead 40,.assign (.slot 43 2140) (.discriminant (.slot 39 18210))],.switchInt (.move (.slot 43 2140)) [(0,34),(1,35)] 8⟩,
   ⟨34,[.live 46,.assign (.slot 46 1221) (.use (.copy (.field (.slot 39 18210) (.adt 303 (some 0)) 0 1221)) true),.assign (.slot 38 1221) (.use (.copy (.slot 46 1221)) true),.dead 46,.assign (.slot 37 18759) (.ref .shared (.slot 38 1221) (.lit (.unit) 1353)),.live 47,.assign (.slot 47 18760) (.ref .shared (.slot 2 1221) (.lit (.unit) 1353))],.call ⟨(.slot 36 2098),(.direct 23 "core::cmp::PartialEq::ne"),[(.move (.slot 37 18759)),(.move (.slot 47 18760))]⟩ 37 36⟩,
   ⟨35,[.live 44,.assign (.slot 44 3056) (.use (.move (.field (.slot 39 18210) (.adt 303 (some 1)) 0 3056)) true),.live 45,.assign (.slot 45 3056) (.use (.move (.slot 44 3056)) true)],.call ⟨(.slot 0 1357),(.direct 21 "core::result::impl::from_residual"),[(.move (.slot 45 3056))]⟩ 38 36⟩,
   ⟨37,[],.bool (.move (.slot 36 2098)) 39 40⟩,
   ⟨38,[.dead 45,.dead 44,.assign (.slot 65 2140) (.discriminant (.slot 39 18210))],.switchInt (.move (.slot 65 2140)) [(1,41)] 41⟩,
   ⟨39,[.dead 47,.assign (.slot 63 2140) (.discriminant (.slot 39 18210))],.switchInt (.move (.slot 63 2140)) [(1,42)] 42⟩,
   ⟨40,[.dead 47,.assign (.slot 64 2140) (.discriminant (.slot 39 18210))],.switchInt (.move (.slot 64 2140)) [(1,43)] 43⟩,
   ⟨41,[.assign (.slot 61 2098) (.use (.lit (.bool false) 2098) true),.dead 39,.dead 38,.dead 37],.jump 44⟩,
   ⟨42,[.assign (.slot 61 2098) (.use (.lit (.bool false) 2098) true),.dead 39,.dead 38,.dead 37,.live 48,.live 49,.live 50,.assign (.slot 50 18761) (.use (.lit (.text "deferred Role-0 opening requires uniform Role-0 PCS context") 18814) true),.assign (.slot 49 3088) (.ref .shared (.deref (.slot 50 18761) 2172) (.copy (.metadata (.slot 50 18761) 827)))],.call ⟨(.slot 48 1356),(.direct 24 "snarks::packed_pbs::error"),[(.move (.slot 49 3088))]⟩ 45 25⟩,
   ⟨43,[.assign (.slot 61 2098) (.use (.lit (.bool false) 2098) true),.dead 39,.dead 38,.dead 37,.dead 36,.dead 35,.dead 33,.dead 31],.jump 24⟩,
   ⟨44,[.dead 36,.dead 35,.dead 33,.dead 31],.drop (.slot 30 18750) 658 46 3⟩,
   ⟨45,[.dead 49,.assign (.slot 0 1357) (.aggregate (.data 10 (some 1)) [(.move (.slot 48 1356))]),.dead 48,.dead 50],.jump 44⟩,
   ⟨46,[.dead 30,.dead 28,.dead 25,.dead 22,.dead 19,.dead 11],.jump 17⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | 17 => .result ⟨3,0,34⟩
  | 29 => .call ⟨2,0,58⟩
  | 30 => .result ⟨3,0,60⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end helper3

namespace parentContexts
def ullbc : Body :=
  ⟨105,1,[8185,7988,19293,19301,19309,19311,19312,7942,7943,7944,7946,7948,7949,7950,827,2098,7951,827,2098,7952,827,2098,7953,827,2098,7954,7955,7956,7957,7958,7959,7960,7961,7962,7963,18256,19313,18762,18763,18265,18266,18267,18268,18765,18767,18270,18769,18770,18772],
  [⟨0,[.live 0,.live 15,.live 18,.live 21,.live 24,.live 32,.live 33,.live 34,.live 35,.live 36,.live 37,.live 38,.live 39,.live 40,.live 41,.live 42,.live 43,.live 44,.live 45,.live 46,.live 47,.live 48,.live 2,.live 3,.live 4,.live 5,.live 6,.live 7,.assign (.slot 32 7961) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 0 18773)) false),.assign (.slot 7 7942) (.ref .shared (.deref (.slot 32 7961) 829) (.lit (.unit) 1353)),.live 8,.assign (.slot 33 7962) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 1 18775)) false),.assign (.slot 8 7943) (.ref .shared (.deref (.slot 33 7962) 829) (.lit (.unit) 1353)),.live 9,.assign (.slot 34 7963) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 2 18776)) false),.assign (.slot 9 7944) (.ref .shared (.deref (.slot 34 7963) 829) (.lit (.unit) 1353)),.live 10,.assign (.slot 35 18256) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 3 19314)) false),.assign (.slot 10 7946) (.ref .shared (.deref (.slot 35 18256) 829) (.lit (.unit) 1353)),.live 11,.assign (.slot 36 19313) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 4 11943)) false),.assign (.slot 11 7948) (.ref .shared (.deref (.slot 36 19313) 829) (.lit (.unit) 1353)),.live 12,.assign (.slot 37 18762) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 5 19315)) false),.assign (.slot 12 7949) (.ref .shared (.deref (.slot 37 18762) 829) (.lit (.unit) 1353)),.live 13,.live 14,.assign (.slot 14 827) (.use (.lit (.uint .usize 0) 827) true),.assign (.slot 15 2098) (.binary .lt (.copy (.slot 14 827)) (.lit (.uint .usize 4) 827))],.check (.move (.slot 15 2098)) true (.bounds (.lit (.uint .usize 4) 827) (.copy (.slot 14 827))) 2 1⟩,
   ⟨2,[.assign (.slot 38 18763) (.use (.copy (.index (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 6 109384) (.copy 14 827) 19319)) false),.assign (.slot 13 7950) (.ref .shared (.deref (.slot 38 18763) 829) (.lit (.unit) 1353)),.live 16,.live 17,.assign (.slot 17 827) (.use (.lit (.uint .usize 1) 827) true),.assign (.slot 18 2098) (.binary .lt (.copy (.slot 17 827)) (.lit (.uint .usize 4) 827))],.check (.move (.slot 18 2098)) true (.bounds (.lit (.uint .usize 4) 827) (.copy (.slot 17 827))) 4 3⟩,
   ⟨4,[.assign (.slot 39 18265) (.use (.copy (.index (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 6 109385) (.copy 17 827) 18283)) false),.assign (.slot 16 7951) (.ref .shared (.deref (.slot 39 18265) 829) (.lit (.unit) 1353)),.live 19,.live 20,.assign (.slot 20 827) (.use (.lit (.uint .usize 2) 827) true),.assign (.slot 21 2098) (.binary .lt (.copy (.slot 20 827)) (.lit (.uint .usize 4) 827))],.check (.move (.slot 21 2098)) true (.bounds (.lit (.uint .usize 4) 827) (.copy (.slot 20 827))) 6 5⟩,
   ⟨6,[.assign (.slot 40 18266) (.use (.copy (.index (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 6 109386) (.copy 20 827) 11958)) false),.assign (.slot 19 7952) (.ref .shared (.deref (.slot 40 18266) 829) (.lit (.unit) 1353)),.live 22,.live 23,.assign (.slot 23 827) (.use (.lit (.uint .usize 3) 827) true),.assign (.slot 24 2098) (.binary .lt (.copy (.slot 23 827)) (.lit (.uint .usize 4) 827))],.check (.move (.slot 24 2098)) true (.bounds (.lit (.uint .usize 4) 827) (.copy (.slot 23 827))) 8 7⟩,
   ⟨8,[.assign (.slot 41 18267) (.use (.copy (.index (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 6 109387) (.copy 23 827) 18287)) false),.assign (.slot 22 7953) (.ref .shared (.deref (.slot 41 18267) 829) (.lit (.unit) 1353)),.live 25,.assign (.slot 42 18268) (.use (.copy (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 7 19324)) false),.assign (.slot 25 7954) (.ref .shared (.deref (.slot 42 18268) 829) (.lit (.unit) 1353)),.live 26,.assign (.slot 43 18765) (.use (.copy (.field (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 8 5587) (.adt 116 none) 0 19325)) false),.assign (.slot 26 7955) (.ref .shared (.deref (.slot 43 18765) 829) (.lit (.unit) 1353)),.live 27,.assign (.slot 44 18767) (.use (.copy (.field (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 8 5587) (.adt 116 none) 1 19326)) false),.assign (.slot 27 7956) (.ref .shared (.deref (.slot 44 18767) 829) (.lit (.unit) 1353)),.live 28,.assign (.slot 45 18270) (.use (.copy (.field (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 8 5587) (.adt 116 none) 2 18292)) false),.assign (.slot 28 7957) (.ref .shared (.deref (.slot 45 18270) 829) (.lit (.unit) 1353)),.live 29,.assign (.slot 46 18769) (.use (.copy (.field (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 8 5587) (.adt 116 none) 3 18293)) false),.assign (.slot 29 7958) (.ref .shared (.deref (.slot 46 18769) 829) (.lit (.unit) 1353)),.live 30,.assign (.slot 47 18770) (.use (.copy (.field (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 8 5587) (.adt 116 none) 4 18294)) false),.assign (.slot 30 7959) (.ref .shared (.deref (.slot 47 18770) 829) (.lit (.unit) 1353)),.live 31,.assign (.slot 48 18772) (.use (.copy (.field (.field (.deref (.slot 1 7988) 3236) (.adt 48 none) 8 5587) (.adt 116 none) 5 19327)) false),.assign (.slot 31 7960) (.ref .shared (.deref (.slot 48 18772) 829) (.lit (.unit) 1353)),.assign (.slot 6 19312) (.aggregate (.array 19328 17) [(.move (.slot 7 7942)),(.move (.slot 8 7943)),(.move (.slot 9 7944)),(.move (.slot 10 7946)),(.move (.slot 11 7948)),(.move (.slot 12 7949)),(.move (.slot 13 7950)),(.move (.slot 16 7951)),(.move (.slot 19 7952)),(.move (.slot 22 7953)),(.move (.slot 25 7954)),(.move (.slot 26 7955)),(.move (.slot 27 7956)),(.move (.slot 28 7957)),(.move (.slot 29 7958)),(.move (.slot 30 7959)),(.move (.slot 31 7960))]),.dead 31,.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 25,.dead 22,.dead 19,.dead 16,.dead 13,.dead 12,.dead 11,.dead 10,.dead 9,.dead 8,.dead 7,.assign (.slot 5 19311) (.ref .shared (.slot 6 19312) (.lit (.unit) 1353)),.assign (.slot 4 19309) (.ref .shared (.deref (.slot 5 19311) 109388) (.lit (.unit) 1353)),.assign (.slot 3 19301) (.cast (.unsize 19309 109390 17) (.move (.slot 4 19309))),.dead 4],.call ⟨(.slot 2 19293),(.direct 345 "snarks::packed_oracle::parameter_contexts"),[(.move (.slot 3 19301))]⟩ 10 9⟩,
   ⟨10,[.dead 3],.call ⟨(.slot 0 8185),(.direct 346 "core::result::impl::map_err"),[(.move (.slot 2 19293)),(.lit (.function 87) 9315)]⟩ 12 11⟩,
   ⟨12,[.dead 23,.dead 20,.dead 17,.dead 14,.dead 6,.dead 5,.dead 2,.dead 48,.dead 47,.dead 46,.dead 45,.dead 44,.dead 43,.dead 42,.dead 41,.dead 40,.dead 39,.dead 38,.dead 37,.dead 36,.dead 35,.dead 34,.dead 33,.dead 32,.dead 24,.dead 21,.dead 18,.dead 15,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 8 => .call ⟨1,0,16⟩
  | 12 => .result ⟨2,0,24⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end parentContexts

namespace mainOracles
def ullbc : Body :=
  ⟨110,2,[8252,18836,19491,2098,19493,1221,19505,19509,18216,7932,2140,19504,19504,1221,19510,8251,2014,3758,4374,8214,7937,19512,19513,19514,19515,2098,2140,2140,2140,2140],
  [⟨0,[.live 0,.live 10,.live 25,.live 26,.live 27,.live 28,.live 29,.assign (.slot 25 2098) (.use (.lit (.bool false) 2098) true),.live 3,.live 4,.live 5,.live 6,.live 7,.live 8,.live 9,.assign (.slot 9 7932) (.ref .shared (.deref (.slot 1 18836) 829) (.lit (.unit) 1353))],.call ⟨(.slot 8 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 9 7932))]⟩ 2 1⟩,
   ⟨2,[.dead 9],.call ⟨(.slot 7 19509),(.direct 355 "core::result::impl::map_err"),[(.move (.slot 8 18216)),(.lit (.function 356) 19528)]⟩ 4 3⟩,
   ⟨4,[.dead 8],.call ⟨(.slot 6 19505),(.direct 357 "core::result::impl::branch"),[(.move (.slot 7 19509))]⟩ 5 3⟩,
   ⟨5,[.assign (.slot 25 2098) (.use (.lit (.bool true) 2098) true),.dead 7,.assign (.slot 10 2140) (.discriminant (.slot 6 19505))],.switchInt (.move (.slot 10 2140)) [(0,6),(1,7)] 8⟩,
   ⟨6,[.live 13,.assign (.slot 13 1221) (.use (.copy (.field (.slot 6 19505) (.adt 330 (some 0)) 0 1221)) true),.assign (.slot 5 1221) (.use (.copy (.slot 13 1221)) true),.dead 13,.assign (.slot 4 19493) (.ref .shared (.slot 5 1221) (.lit (.unit) 1353)),.live 14,.assign (.slot 14 19510) (.ref .shared (.field (.deref (.slot 2 19491) 4530) (.adt 71 none) 1 1221) (.lit (.unit) 1353))],.call ⟨(.slot 3 2098),(.direct 23 "core::cmp::PartialEq::ne"),[(.move (.slot 4 19493)),(.move (.slot 14 19510))]⟩ 10 9⟩,
   ⟨7,[.live 11,.assign (.slot 11 19504) (.use (.move (.field (.slot 6 19505) (.adt 330 (some 1)) 0 19504)) true),.live 12,.assign (.slot 12 19504) (.use (.move (.slot 11 19504)) true)],.call ⟨(.slot 0 8252),(.direct 358 "core::result::impl::from_residual"),[(.move (.slot 12 19504))]⟩ 11 9⟩,
   ⟨8,[.dead 29,.dead 28,.dead 27,.dead 26,.dead 25,.dead 10,.dead 2,.dead 1],.abort false⟩,
   ⟨10,[],.bool (.move (.slot 3 2098)) 12 13⟩,
   ⟨11,[.dead 12,.dead 11,.assign (.slot 28 2140) (.discriminant (.slot 6 19505))],.switchInt (.move (.slot 28 2140)) [(1,14)] 14⟩,
   ⟨12,[.dead 14,.assign (.slot 26 2140) (.discriminant (.slot 6 19505))],.switchInt (.move (.slot 26 2140)) [(1,15)] 15⟩,
   ⟨13,[.dead 14,.assign (.slot 27 2140) (.discriminant (.slot 6 19505))],.switchInt (.move (.slot 27 2140)) [(1,16)] 16⟩,
   ⟨14,[.assign (.slot 25 2098) (.use (.lit (.bool false) 2098) true),.dead 6,.dead 5,.dead 4],.jump 17⟩,
   ⟨15,[.assign (.slot 25 2098) (.use (.lit (.bool false) 2098) true),.dead 6,.dead 5,.dead 4,.live 15,.live 16,.live 17,.live 18,.assign (.slot 18 4374) (.use (.lit (.text "public key context mismatch") 3088) true),.assign (.slot 17 3758) (.ref .shared (.deref (.slot 18 4374) 2172) (.copy (.metadata (.slot 18 4374) 827)))],.call ⟨(.slot 16 2014),(.direct 66 "core::convert::impl::into"),[(.move (.slot 17 3758))]⟩ 19 18⟩,
   ⟨16,[.assign (.slot 25 2098) (.use (.lit (.bool false) 2098) true),.dead 6,.dead 5,.dead 4,.dead 3,.live 19,.live 20,.assign (.slot 20 7937) (.ref .shared (.deref (.slot 1 18836) 829) (.lit (.unit) 1353)),.live 21,.live 22,.live 23,.live 24,.assign (.slot 24 19515) (.ref .shared (.field (.deref (.slot 2 19491) 4530) (.adt 71 none) 0 4891) (.lit (.unit) 1353)),.assign (.slot 23 19514) (.ref .shared (.deref (.slot 24 19515) 4891) (.lit (.unit) 1353))],.call ⟨(.slot 22 19513),(.direct 108 "alloc::vec::impl::deref"),[(.move (.slot 23 19514))]⟩ 21 20⟩,
   ⟨17,[.dead 3,.dead 29,.dead 28,.dead 27,.dead 26,.dead 25,.dead 10,.dead 2,.dead 1],.ret⟩,
   ⟨19,[.dead 17,.assign (.slot 15 8251) (.aggregate (.data 165 none) [(.move (.slot 16 2014))]),.dead 16,.assign (.slot 0 8252) (.aggregate (.data 164 (some 1)) [(.move (.slot 15 8251))]),.dead 15,.dead 18],.jump 17⟩,
   ⟨21,[.assign (.slot 21 19512) (.ref .shared (.deref (.slot 22 19513) 8219) (.copy (.metadata (.slot 22 19513) 827))),.dead 23],.call ⟨(.slot 19 8214),(.direct 359 "snarks::packed_oracle::key_columns"),[(.move (.slot 20 7937)),(.move (.slot 21 19512))]⟩ 23 22⟩,
   ⟨23,[.dead 21,.dead 20,.assign (.slot 0 8252) (.aggregate (.data 164 (some 0)) [(.move (.slot 19 8214))]),.dead 24,.dead 22,.dead 19,.dead 29,.dead 28,.dead 27,.dead 26,.dead 25,.dead 10,.dead 2,.dead 1],.ret⟩]⟩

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
end mainOracles

namespace taus
def ullbc : Body :=
  ⟨172,4,[4658,7828,827,827,2098,4658,2098,827,1353,22595,2095,780,827,827,2098,827,2095,2098,22596,17367,22603,22604,827,19990,17376,22606,22607,827,827,2098,827,827,1353,22608,2095,780,19121,8013,827,827,2098,22601,99077,17476,99078],
  [⟨0,[.live 0,.live 40,.assign (.slot 40 2098) (.use (.lit (.bool false) 2098) true),.live 5,.assign (.slot 40 2098) (.use (.lit (.bool true) 2098) true)],.call ⟨(.slot 5 4658),(.direct 486 "alloc::vec::impl::new"),[]⟩ 2 1⟩,
   ⟨2,[.live 6,.live 7,.assign (.slot 7 827) (.use (.copy (.slot 2 827)) true),.assign (.slot 6 2098) (.binary .le (.move (.slot 7 827)) (.lit (.uint .usize 1) 827))],.bool (.move (.slot 6 2098)) 3 4⟩,
   ⟨3,[.dead 7,.live 8,.live 9,.assign (.slot 9 22595) (.ref .twoPhase (.slot 5 4658) (.lit (.unit) 1353)),.live 10,.live 11],.call ⟨(.slot 11 780),(.direct 327 "algebra::goldilocks::impl::one"),[]⟩ 6 5⟩,
   ⟨4,[.dead 7,.dead 6,.live 13,.live 14,.live 15,.assign (.slot 15 827) (.use (.copy (.slot 3 827)) true),.assign (.slot 14 2098) (.binary .ge (.move (.slot 15 827)) (.lit (.uint .usize 6) 827))],.bool (.move (.slot 14 2098)) 7 8⟩,
   ⟨6,[.live 12,.assign (.slot 12 827) (.use (.copy (.slot 2 827)) true)],.call ⟨(.slot 10 2095),(.direct 487 "snarks::packed_key_switch::canonical::protocol::folded::powers"),[(.move (.slot 11 780)),(.move (.slot 12 827))]⟩ 11 5⟩,
   ⟨7,[.dead 15,.assign (.slot 13 827) (.use (.lit (.uint .usize 6) 827) true)],.jump 12⟩,
   ⟨8,[.dead 15,.assign (.slot 13 827) (.use (.lit (.uint .usize 3) 827) true)],.jump 12⟩,
   ⟨11,[.dead 12,.dead 11],.call ⟨(.slot 8 1353),(.direct 488 "alloc::vec::impl::push"),[(.move (.slot 9 22595)),(.move (.slot 10 2095))]⟩ 14 5⟩,
   ⟨12,[.dead 14,.live 16,.live 17,.assign (.slot 17 2098) (.use (.copy (.slot 4 2098)) true)],.bool (.move (.slot 17 2098)) 15 16⟩,
   ⟨14,[.dead 10,.dead 9,.dead 8,.assign (.slot 40 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 0 4658) (.use (.move (.slot 5 4658)) true),.dead 6,.assign (.slot 40 2098) (.use (.lit (.bool false) 2098) true),.dead 5,.dead 40,.dead 4,.dead 3,.dead 2,.dead 1,.dead 44,.dead 43,.dead 42,.dead 41],.ret⟩,
   ⟨15,[.live 18,.assign (.slot 18 22596) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 19,.live 20,.live 21,.live 41,.assign (.slot 41 22601) (.aggregate (.array 2167 42) [(.lit (.uint .u8 72) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 66) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 82) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 45) 2167),(.lit (.uint .u8 48) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 104) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 100) 2167),(.lit (.uint .u8 45) 2167),(.lit (.uint .u8 107) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 121) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 102) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 100) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 49) 2167),(.lit (.uint .u8 54) 2167)]),.live 42,.assign (.slot 42 99077) (.ref .shared (.slot 41 22601) (.lit (.unit) 1353)),.assign (.slot 21 22604) (.use (.move (.slot 42 99077)) true),.assign (.slot 20 22603) (.ref .shared (.deref (.slot 21 22604) 22601) (.lit (.unit) 1353)),.assign (.slot 19 17367) (.cast (.unsize 22603 6536 42) (.move (.slot 20 22603))),.dead 20,.live 22,.assign (.slot 22 827) (.use (.copy (.slot 13 827)) true)],.call ⟨(.slot 16 2095),(.direct 489 "helper::transcript::impl::get_vec_challenge"),[(.move (.slot 18 22596)),(.move (.slot 19 17367)),(.move (.slot 22 827))]⟩ 17 5⟩,
   ⟨16,[.live 23,.assign (.slot 23 19990) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 24,.live 25,.live 26,.live 43,.assign (.slot 43 17476) (.aggregate (.array 2167 35) [(.lit (.uint .u8 72) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 66) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 104) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 100) 2167),(.lit (.uint .u8 45) 2167),(.lit (.uint .u8 107) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 121) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 102) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 100) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 49) 2167),(.lit (.uint .u8 54) 2167)]),.live 44,.assign (.slot 44 99078) (.ref .shared (.slot 43 17476) (.lit (.unit) 1353)),.assign (.slot 26 22607) (.use (.move (.slot 44 99078)) true),.assign (.slot 25 22606) (.ref .shared (.deref (.slot 26 22607) 17476) (.lit (.unit) 1353)),.assign (.slot 24 17376) (.cast (.unsize 22606 7859 35) (.move (.slot 25 22606))),.dead 25,.live 27,.assign (.slot 27 827) (.use (.copy (.slot 13 827)) true)],.call ⟨(.slot 16 2095),(.direct 489 "helper::transcript::impl::get_vec_challenge"),[(.move (.slot 23 19990)),(.move (.slot 24 17376)),(.move (.slot 27 827))]⟩ 18 5⟩,
   ⟨17,[.dead 22,.dead 21,.dead 19,.dead 18],.jump 19⟩,
   ⟨18,[.dead 27,.dead 26,.dead 24,.dead 23],.jump 19⟩,
   ⟨19,[.dead 17,.live 28,.assign (.slot 28 827) (.use (.lit (.uint .usize 0) 827) true)],.jump 20⟩,
   ⟨20,[.live 29,.live 30,.assign (.slot 30 827) (.use (.copy (.slot 28 827)) true),.live 31,.assign (.slot 31 827) (.use (.copy (.slot 13 827)) true),.assign (.slot 29 2098) (.binary .lt (.move (.slot 30 827)) (.move (.slot 31 827)))],.bool (.move (.slot 29 2098)) 21 22⟩,
   ⟨21,[.dead 31,.dead 30,.live 32,.live 33,.assign (.slot 33 22608) (.ref .twoPhase (.slot 5 4658) (.lit (.unit) 1353)),.live 34,.live 35,.live 36,.live 37,.assign (.slot 37 8013) (.ref .shared (.slot 16 2095) (.lit (.unit) 1353)),.live 38,.assign (.slot 38 827) (.use (.copy (.slot 28 827)) true)],.call ⟨(.slot 36 19121),(.direct 332 "alloc::vec::impl::index"),[(.move (.slot 37 8013)),(.move (.slot 38 827))]⟩ 24 23⟩,
   ⟨22,[.dead 31,.dead 30,.dead 29,.assign (.slot 40 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 0 4658) (.use (.move (.slot 5 4658)) true),.dead 28],.drop (.slot 16 2095) 344 25 5⟩,
   ⟨24,[.assign (.slot 35 780) (.use (.copy (.deref (.slot 36 19121) 780)) true),.dead 38,.dead 37,.live 39,.assign (.slot 39 827) (.use (.copy (.slot 2 827)) true)],.call ⟨(.slot 34 2095),(.direct 487 "snarks::packed_key_switch::canonical::protocol::folded::powers"),[(.move (.slot 35 780)),(.move (.slot 39 827))]⟩ 27 23⟩,
   ⟨25,[.dead 16,.dead 13,.assign (.slot 40 2098) (.use (.lit (.bool false) 2098) true),.dead 5,.dead 40,.dead 4,.dead 3,.dead 2,.dead 1,.dead 44,.dead 43,.dead 42,.dead 41],.ret⟩,
   ⟨27,[.dead 39,.dead 35],.call ⟨(.slot 32 1353),(.direct 488 "alloc::vec::impl::push"),[(.move (.slot 33 22608)),(.move (.slot 34 2095))]⟩ 28 23⟩,
   ⟨28,[.dead 34,.dead 33,.dead 36,.dead 32,.assign (.slot 28 827) (.binary .wrapAdd (.copy (.slot 28 827)) (.lit (.uint .usize 1) 827)),.dead 29],.jump 20⟩]⟩

def labels : Nat → Hook := fun
  | 14 => .result ⟨3,0,28⟩
  | 15 => .visit ⟨1,0,30⟩
  | 16 => .visit ⟨2,0,32⟩
  | 25 => .result ⟨3,0,50⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end taus

namespace rotationLoop
def ullbc : Body :=
  ⟨197,4,[12426,827,23328,23330,23334,12414,827,827,2098,827,827,1353,23337,12413,23341,12524,23343,23356,827,23362,23363,2140,3056,3056,12413,12414,2098,2098,2140,2140,2140],
  [⟨0,[.live 0,.live 21,.live 26,.live 27,.live 28,.live 29,.live 30,.assign (.slot 27 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 26 2098) (.use (.lit (.bool false) 2098) true),.live 5,.live 6,.assign (.slot 6 827) (.use (.copy (.slot 1 827)) true)],.call ⟨(.slot 5 12414),(.direct 526 "alloc::vec::impl::with_capacity"),[(.move (.slot 6 827))]⟩ 2 1⟩,
   ⟨2,[.dead 6,.live 7,.assign (.slot 7 827) (.use (.lit (.uint .usize 0) 827) true)],.jump 3⟩,
   ⟨3,[.live 8,.live 9,.assign (.slot 9 827) (.use (.copy (.slot 7 827)) true),.live 10,.assign (.slot 10 827) (.use (.copy (.slot 1 827)) true),.assign (.slot 8 2098) (.binary .lt (.move (.slot 9 827)) (.move (.slot 10 827)))],.bool (.move (.slot 8 2098)) 4 5⟩,
   ⟨4,[.dead 10,.dead 9,.live 11,.live 12,.assign (.slot 12 23337) (.ref .twoPhase (.slot 5 12414) (.lit (.unit) 1353)),.live 13,.live 14,.live 15,.live 16,.assign (.slot 16 23343) (.ref .exclusive (.deref (.slot 4 23334) 109482) (.lit (.unit) 1353)),.live 17,.live 18,.assign (.slot 18 827) (.use (.copy (.slot 7 827)) true),.live 19,.assign (.slot 19 23362) (.ref .shared (.deref (.slot 2 23328) 109487) (.lit (.unit) 1353)),.live 20,.assign (.slot 20 23363) (.ref .shared (.deref (.slot 3 23330) 3710) (.lit (.unit) 1353)),.assign (.slot 17 23356) (.aggregate (.tuple) [(.move (.slot 18 827)),(.move (.slot 19 23362)),(.move (.slot 20 23363))])],.call ⟨(.slot 15 12524),(.trait 9 0 "core::ops::function::FnMut::call_mut"),[(.move (.slot 16 23343)),(.move (.slot 17 23356))]⟩ 7 6⟩,
   ⟨5,[.dead 10,.dead 9,.dead 8,.live 25,.assign (.slot 25 12414) (.use (.move (.slot 5 12414)) true),.assign (.slot 0 12426) (.aggregate (.data 235 (some 0)) [(.move (.slot 25 12414))]),.dead 25,.dead 7,.dead 5,.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 21,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨7,[.dead 20,.dead 19,.dead 18,.dead 17,.dead 16],.call ⟨(.slot 14 23341),(.direct 527 "core::result::impl::branch"),[(.move (.slot 15 12524))]⟩ 10 6⟩,
   ⟨10,[.assign (.slot 26 2098) (.use (.lit (.bool true) 2098) true),.assign (.slot 27 2098) (.use (.lit (.bool true) 2098) true),.dead 15,.assign (.slot 21 2140) (.discriminant (.slot 14 23341))],.switchInt (.move (.slot 21 2140)) [(0,11),(1,12)] 13⟩,
   ⟨11,[.live 24,.assign (.slot 24 12413) (.use (.move (.field (.slot 14 23341) (.adt 402 (some 0)) 0 12413)) true),.assign (.slot 13 12413) (.use (.move (.slot 24 12413)) true),.dead 24],.call ⟨(.slot 11 1353),(.direct 528 "alloc::vec::impl::push"),[(.move (.slot 12 23337)),(.move (.slot 13 12413))]⟩ 15 14⟩,
   ⟨12,[.live 22,.assign (.slot 22 3056) (.use (.move (.field (.slot 14 23341) (.adt 402 (some 1)) 0 3056)) true),.live 23,.assign (.slot 23 3056) (.use (.move (.slot 22 3056)) true)],.call ⟨(.slot 0 12426),(.direct 529 "core::result::impl::from_residual"),[(.move (.slot 23 3056))]⟩ 16 14⟩,
   ⟨13,[.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 21,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨15,[.dead 13,.dead 12,.assign (.slot 28 2140) (.discriminant (.slot 14 23341))],.switchInt (.move (.slot 28 2140)) [(0,17)] 17⟩,
   ⟨16,[.dead 23,.dead 22,.dead 13,.dead 12,.assign (.slot 29 2140) (.discriminant (.slot 14 23341))],.switchInt (.move (.slot 29 2140)) [(0,18)] 18⟩,
   ⟨17,[.assign (.slot 26 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 27 2098) (.use (.lit (.bool false) 2098) true),.dead 14,.dead 11,.assign (.slot 7 827) (.binary .wrapAdd (.copy (.slot 7 827)) (.lit (.uint .usize 1) 827)),.dead 8],.jump 3⟩,
   ⟨18,[.assign (.slot 26 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 27 2098) (.use (.lit (.bool false) 2098) true),.dead 14,.dead 11,.dead 8,.dead 7],.drop (.slot 5 12414) 533 19 8⟩,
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
end rotationLoop

namespace matrixContext
def ullbc : Body :=
  ⟨292,1,[18216,18836,1221,18732],
  [⟨0,[.live 0,.live 2,.live 3,.assign (.slot 3 18732) (.ref .shared (.deref (.slot 1 18836) 829) (.lit (.unit) 1353))],.call ⟨(.slot 2 1221),(.direct 641 "pcs::matrix_weighted::whir::impl::context_digest"),[(.move (.slot 3 18732))]⟩ 2 1⟩,
   ⟨2,[.dead 3,.assign (.slot 0 18216) (.aggregate (.data 305 (some 0)) [(.move (.slot 2 1221))]),.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .visit ⟨1,0,0⟩
  | 2 => .result ⟨2,0,4⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end matrixContext

namespace helper9
def ullbc : Body :=
  ⟨302,2,[1357,26848,7990,3057,1357,26849,18126,14274,2140,3056,3056,1353,8214,8235,8239,7935,26851,2140,3056,3056,8214,8214,8235,8239,7937,7994,2140,3056,3056,8214,1353,7939,7940,2098,2098,2098,2098,2140,2140,2140,2140,2140,2140,2140,2140,2140],
  [⟨0,[.live 0,.live 8,.live 17,.live 26,.live 31,.live 32,.live 33,.live 34,.live 35,.live 36,.live 37,.live 38,.live 39,.live 40,.live 41,.live 42,.live 43,.live 44,.live 45,.assign (.slot 36 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 35 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 34 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 33 2098) (.use (.lit (.bool false) 2098) true),.live 3,.live 4,.live 5,.assign (.slot 5 26849) (.ref .shared (.deref (.slot 1 26848) 18318) (.lit (.unit) 1353)),.live 6,.live 7,.assign (.slot 7 14274) (.ref .shared (.field (.deref (.slot 2 7990) 2198) (.adt 24 none) 0 3988) (.lit (.unit) 1353)),.assign (.slot 6 18126) (.ref .shared (.deref (.slot 7 14274) 3988) (.lit (.unit) 1353))],.call ⟨(.slot 4 1357),(.direct 644 "snarks::packed_pbs::canonical_setup::impl::validate"),[(.move (.slot 5 26849)),(.move (.slot 6 18126))]⟩ 2 1⟩,
   ⟨2,[.dead 6,.dead 5],.call ⟨(.slot 3 3057),(.direct 20 "core::result::impl::branch"),[(.move (.slot 4 1357))]⟩ 4 3⟩,
   ⟨4,[.dead 4,.assign (.slot 8 2140) (.discriminant (.slot 3 3057))],.switchInt (.move (.slot 8 2140)) [(0,5),(1,6)] 7⟩,
   ⟨5,[.live 11,.assign (.slot 11 1353) (.use (.copy (.field (.slot 3 3057) (.adt 40 (some 0)) 0 1353)) true),.dead 11,.assign (.slot 37 2140) (.discriminant (.slot 3 3057))],.switchInt (.move (.slot 37 2140)) [(1,8)] 8⟩,
   ⟨6,[.live 9,.assign (.slot 9 3056) (.use (.move (.field (.slot 3 3057) (.adt 40 (some 1)) 0 3056)) true),.live 10,.assign (.slot 10 3056) (.use (.move (.slot 9 3056)) true)],.call ⟨(.slot 0 1357),(.direct 21 "core::result::impl::from_residual"),[(.move (.slot 10 3056))]⟩ 10 9⟩,
   ⟨7,[.dead 45,.dead 44,.dead 43,.dead 42,.dead 41,.dead 40,.dead 39,.dead 38,.dead 37,.dead 36,.dead 35,.dead 34,.dead 33,.dead 32,.dead 31,.dead 26,.dead 17,.dead 8,.dead 2,.dead 1],.abort false⟩,
   ⟨8,[.dead 7,.dead 3,.live 12,.live 13,.live 14,.live 15,.assign (.slot 31 7939) (.use (.copy (.field (.deref (.slot 1 26848) 18318) (.adt 308 none) 0 7946)) false),.assign (.slot 15 7935) (.ref .shared (.deref (.slot 31 7939) 829) (.lit (.unit) 1353)),.live 16,.assign (.slot 16 26851) (.ref .shared (.deref (.slot 2 7990) 2198) (.lit (.unit) 1353))],.call ⟨(.slot 14 8239),(.direct 645 "snarks::packed_pbs::canonical_setup::br_oracles"),[(.move (.slot 15 7935)),(.move (.slot 16 26851))]⟩ 12 11⟩,
   ⟨10,[.dead 10,.dead 9,.assign (.slot 42 2140) (.discriminant (.slot 3 3057))],.switchInt (.move (.slot 42 2140)) [(1,13)] 13⟩,
   ⟨12,[.dead 16,.dead 15],.call ⟨(.slot 13 8235),(.direct 113 "core::result::impl::branch"),[(.move (.slot 14 8239))]⟩ 14 3⟩,
   ⟨13,[.dead 7,.dead 3,.dead 45,.dead 44,.dead 43,.dead 42,.dead 41,.dead 40,.dead 39,.dead 38,.dead 37,.dead 36,.dead 35,.dead 34,.dead 33,.dead 32,.dead 31,.dead 26,.dead 17,.dead 8,.dead 2,.dead 1],.ret⟩,
   ⟨14,[.assign (.slot 35 2098) (.use (.lit (.bool true) 2098) true),.assign (.slot 36 2098) (.use (.lit (.bool true) 2098) true),.dead 14,.assign (.slot 17 2140) (.discriminant (.slot 13 8235))],.switchInt (.move (.slot 17 2140)) [(0,15),(1,16)] 7⟩,
   ⟨15,[.live 20,.assign (.slot 20 8214) (.use (.move (.field (.slot 13 8235) (.adt 162 (some 0)) 0 8214)) true),.assign (.slot 12 8214) (.use (.move (.slot 20 8214)) true),.dead 20],.drop (.slot 12 8214) 354 17 18⟩,
   ⟨16,[.live 18,.assign (.slot 18 3056) (.use (.move (.field (.slot 13 8235) (.adt 162 (some 1)) 0 3056)) true),.live 19,.assign (.slot 19 3056) (.use (.move (.slot 18 3056)) true)],.call ⟨(.slot 0 1357),(.direct 21 "core::result::impl::from_residual"),[(.move (.slot 19 3056))]⟩ 19 18⟩,
   ⟨17,[.assign (.slot 38 2140) (.discriminant (.slot 13 8235))],.switchInt (.move (.slot 38 2140)) [(0,20)] 20⟩,
   ⟨19,[.dead 19,.dead 18,.assign (.slot 41 2140) (.discriminant (.slot 13 8235))],.switchInt (.move (.slot 41 2140)) [(0,21)] 21⟩,
   ⟨20,[.assign (.slot 35 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 36 2098) (.use (.lit (.bool false) 2098) true),.dead 13,.dead 12,.live 21,.live 22,.live 23,.live 24,.assign (.slot 32 7940) (.use (.copy (.field (.deref (.slot 1 26848) 18318) (.adt 308 none) 2 7951)) false),.assign (.slot 24 7937) (.ref .shared (.deref (.slot 32 7940) 829) (.lit (.unit) 1353)),.live 25,.assign (.slot 25 7994) (.ref .shared (.deref (.slot 2 7990) 2198) (.lit (.unit) 1353))],.call ⟨(.slot 23 8239),(.direct 646 "snarks::packed_pbs::canonical_setup::ks_oracles"),[(.move (.slot 24 7937)),(.move (.slot 25 7994))]⟩ 23 22⟩,
   ⟨21,[.assign (.slot 35 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 36 2098) (.use (.lit (.bool false) 2098) true),.dead 13,.dead 12,.dead 45,.dead 44,.dead 43,.dead 42,.dead 41,.dead 40,.dead 39,.dead 38,.dead 37,.dead 36,.dead 35,.dead 34,.dead 33,.dead 32,.dead 31,.dead 26,.dead 17,.dead 8,.dead 2,.dead 1],.ret⟩,
   ⟨23,[.dead 25,.dead 24],.call ⟨(.slot 22 8235),(.direct 113 "core::result::impl::branch"),[(.move (.slot 23 8239))]⟩ 24 3⟩,
   ⟨24,[.assign (.slot 33 2098) (.use (.lit (.bool true) 2098) true),.assign (.slot 34 2098) (.use (.lit (.bool true) 2098) true),.dead 23,.assign (.slot 26 2140) (.discriminant (.slot 22 8235))],.switchInt (.move (.slot 26 2140)) [(0,25),(1,26)] 7⟩,
   ⟨25,[.live 29,.assign (.slot 29 8214) (.use (.move (.field (.slot 22 8235) (.adt 162 (some 0)) 0 8214)) true),.assign (.slot 21 8214) (.use (.move (.slot 29 8214)) true),.dead 29],.drop (.slot 21 8214) 354 27 28⟩,
   ⟨26,[.live 27,.assign (.slot 27 3056) (.use (.move (.field (.slot 22 8235) (.adt 162 (some 1)) 0 3056)) true),.live 28,.assign (.slot 28 3056) (.use (.move (.slot 27 3056)) true)],.call ⟨(.slot 0 1357),(.direct 21 "core::result::impl::from_residual"),[(.move (.slot 28 3056))]⟩ 29 28⟩,
   ⟨27,[.assign (.slot 39 2140) (.discriminant (.slot 22 8235))],.switchInt (.move (.slot 39 2140)) [(0,30)] 30⟩,
   ⟨29,[.dead 28,.dead 27,.assign (.slot 40 2140) (.discriminant (.slot 22 8235))],.switchInt (.move (.slot 40 2140)) [(0,31)] 31⟩,
   ⟨30,[.assign (.slot 33 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 34 2098) (.use (.lit (.bool false) 2098) true),.dead 22,.dead 21,.live 30,.assign (.slot 30 1353) (.aggregate (.tuple) []),.assign (.slot 0 1357) (.aggregate (.data 10 (some 0)) [(.move (.slot 30 1353))]),.dead 30,.dead 45,.dead 44,.dead 43,.dead 42,.dead 41,.dead 40,.dead 39,.dead 38,.dead 37,.dead 36,.dead 35,.dead 34,.dead 33,.dead 32,.dead 31,.dead 26,.dead 17,.dead 8,.dead 2,.dead 1],.ret⟩,
   ⟨31,[.assign (.slot 33 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 34 2098) (.use (.lit (.bool false) 2098) true),.dead 22,.dead 21,.dead 45,.dead 44,.dead 43,.dead 42,.dead 41,.dead 40,.dead 39,.dead 38,.dead 37,.dead 36,.dead 35,.dead 34,.dead 33,.dead 32,.dead 31,.dead 26,.dead 17,.dead 8,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | 8 => .call ⟨2,0,16⟩
  | 13 => .result ⟨4,0,26⟩
  | 20 => .call ⟨3,0,40⟩
  | 21 => .result ⟨4,0,42⟩
  | 30 => .result ⟨4,0,60⟩
  | 31 => .result ⟨4,0,62⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end helper9

namespace paramContexts
def ullbc : Body :=
  ⟨345,1,[19293,27947,4687,827,19301,27957,27959,27957,27968,27971,27972,2140,27974,1353,27977,1221,27989,18216,7946,2140,27988,27988,1221,4687,7948,2098,2140,2140,2140],
  [⟨0,[.live 0,.live 11,.live 19,.live 24,.live 25,.live 26,.live 27,.live 28,.assign (.slot 25 2098) (.use (.lit (.bool false) 2098) true),.live 2,.live 3,.live 4,.assign (.slot 4 19301) (.ref .shared (.deref (.slot 1 27947) 109624) (.copy (.metadata (.slot 1 27947) 827)))],.call ⟨(.slot 3 827),(.direct 701 "core::slice::impl::len"),[(.move (.slot 4 19301))]⟩ 2 1⟩,
   ⟨2,[.dead 4],.call ⟨(.slot 2 4687),(.direct 702 "alloc::vec::impl::with_capacity"),[(.move (.slot 3 827))]⟩ 4 3⟩,
   ⟨4,[.dead 3,.live 5,.live 6,.assign (.slot 6 27959) (.use (.copy (.slot 1 27947)) true)],.call ⟨(.slot 5 27957),(.direct 703 "core::slice::iter::impl::into_iter"),[(.move (.slot 6 27959))]⟩ 6 5⟩,
   ⟨6,[.dead 6,.live 7,.assign (.slot 7 27957) (.use (.move (.slot 5 27957)) true)],.jump 9⟩,
   ⟨9,[.live 8,.live 9,.live 10,.assign (.slot 10 27972) (.ref .exclusive (.slot 7 27957) (.lit (.unit) 1353)),.assign (.slot 9 27971) (.ref .twoPhase (.deref (.slot 10 27972) 27957) (.lit (.unit) 1353))],.call ⟨(.slot 8 27968),(.direct 704 "core::slice::iter::impl::next"),[(.move (.slot 9 27971))]⟩ 10 5⟩,
   ⟨10,[.dead 9,.assign (.slot 11 2140) (.discriminant (.slot 8 27968))],.switchInt (.move (.slot 11 2140)) [(0,11),(1,12)] 13⟩,
   ⟨11,[.dead 10,.dead 8,.dead 7,.dead 5,.live 23,.assign (.slot 23 4687) (.use (.move (.slot 2 4687)) true),.assign (.slot 0 19293) (.aggregate (.data 326 (some 0)) [(.move (.slot 23 4687))]),.dead 23,.dead 2,.dead 28,.dead 27,.dead 26,.dead 25,.dead 24,.dead 19,.dead 11,.dead 1],.ret⟩,
   ⟨12,[.live 12,.assign (.slot 12 27974) (.use (.copy (.field (.slot 8 27968) (.adt 507 (some 1)) 0 109625)) true),.live 13,.live 14,.assign (.slot 14 27977) (.ref .twoPhase (.slot 2 4687) (.lit (.unit) 1353)),.live 15,.live 16,.live 17,.live 18,.assign (.slot 24 7948) (.use (.copy (.deref (.slot 12 27974) 7957)) false),.assign (.slot 18 7946) (.ref .shared (.deref (.slot 24 7948) 829) (.lit (.unit) 1353))],.call ⟨(.slot 17 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 18 7946))]⟩ 14 5⟩,
   ⟨13,[.dead 28,.dead 27,.dead 26,.dead 25,.dead 24,.dead 19,.dead 11,.dead 1],.abort false⟩,
   ⟨14,[.dead 18],.call ⟨(.slot 16 27989),(.direct 705 "core::result::impl::branch"),[(.move (.slot 17 18216))]⟩ 15 5⟩,
   ⟨15,[.assign (.slot 25 2098) (.use (.lit (.bool true) 2098) true),.dead 17,.assign (.slot 19 2140) (.discriminant (.slot 16 27989))],.switchInt (.move (.slot 19 2140)) [(0,16),(1,17)] 13⟩,
   ⟨16,[.live 22,.assign (.slot 22 1221) (.use (.copy (.field (.slot 16 27989) (.adt 508 (some 0)) 0 1221)) true),.assign (.slot 15 1221) (.use (.copy (.slot 22 1221)) true),.dead 22],.call ⟨(.slot 13 1353),(.direct 706 "alloc::vec::impl::push"),[(.move (.slot 14 27977)),(.move (.slot 15 1221))]⟩ 19 18⟩,
   ⟨17,[.live 20,.assign (.slot 20 27988) (.use (.move (.field (.slot 16 27989) (.adt 508 (some 1)) 0 27988)) true),.live 21,.assign (.slot 21 27988) (.use (.move (.slot 20 27988)) true)],.call ⟨(.slot 0 19293),(.direct 707 "core::result::impl::from_residual"),[(.move (.slot 21 27988))]⟩ 20 18⟩,
   ⟨19,[.dead 15,.dead 14,.assign (.slot 26 2140) (.discriminant (.slot 16 27989))],.switchInt (.move (.slot 26 2140)) [(1,21)] 21⟩,
   ⟨20,[.dead 21,.dead 20,.dead 15,.dead 14,.assign (.slot 27 2140) (.discriminant (.slot 16 27989))],.switchInt (.move (.slot 27 2140)) [(1,22)] 22⟩,
   ⟨21,[.assign (.slot 25 2098) (.use (.lit (.bool false) 2098) true),.dead 16,.dead 13,.dead 12,.dead 10,.dead 8],.jump 9⟩,
   ⟨22,[.assign (.slot 25 2098) (.use (.lit (.bool false) 2098) true),.dead 16,.dead 13,.dead 12,.dead 10,.dead 8,.dead 7,.dead 5],.drop (.slot 2 4687) 1129 23 7⟩,
   ⟨23,[.dead 2,.dead 28,.dead 27,.dead 26,.dead 25,.dead 24,.dead 19,.dead 11,.dead 1],.ret⟩]⟩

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
end paramContexts

namespace virtualBind
def ullbc : Body :=
  ⟨371,5,[18991,7828,19005,7931,7932,20048,18987,18991,28730,2140,18986,18986,1353,2098,20775,2098,827,28731,827,19004,8058,28732,2140,18986,18986,827,8057,16262,7846,7942,827,827,2098,827,7943,827,19004,8058,8901,827,7944,827,4475,28736,28740,28744,827,28752,2140,18986,18986,4475,28760,2140,18986,18986,827,827,19004,8058,8901,4475,28736,28740,28764,827,2140,18986,18986,4475,28772,2140,18986,18986,827,2098,827,7946,2098,827,2098,827,2098,2098,827,20060,827,2098,827,7949,827,2098,827,7950,2098,827,7951,827,2098,827,7952,827,2098,827,7953,827,7954,2098,28775,28339,28776,28790,28792,18256,8057,26990,28793,28806,28814,28818,28822,28823,2140,18986,18986,28806,1353,28824,28825,28827,28828,28842,28845,28847,28848,2014,28850,4652,1221,28854,28858,18216,18813,2140,18986,18986,1221,1221,28854,28858,18216,19319,2140,18986,18986,1221,28806,1353,2098,2098,2098,2098,2098,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,11967,99261],
  [⟨0,[.live 0,.live 9,.live 22,.live 31,.live 32,.live 48,.live 53,.live 66,.live 71,.live 122,.live 143,.live 152,.live 158,.live 159,.live 160,.live 161,.live 162,.live 163,.live 164,.live 165,.live 166,.live 167,.live 168,.live 169,.live 170,.live 171,.live 172,.live 173,.live 174,.live 175,.live 176,.live 177,.live 178,.live 179,.live 180,.live 181,.live 182,.live 183,.live 184,.live 185,.live 186,.live 187,.live 188,.live 189,.live 190,.assign (.slot 162 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 160 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 159 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 158 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 161 2098) (.use (.lit (.bool false) 2098) true),.live 6,.live 7,.live 8,.assign (.slot 8 28730) (.ref .shared (.deref (.slot 2 19005) 8024) (.lit (.unit) 1353))],.call ⟨(.slot 7 18991),(.direct 316 "snarks::packed_decomposition::impl::validate"),[(.move (.slot 8 28730))]⟩ 2 1⟩,
   ⟨2,[.dead 8],.call ⟨(.slot 6 18987),(.direct 317 "core::result::impl::branch"),[(.move (.slot 7 18991))]⟩ 4 3⟩,
   ⟨4,[.dead 7,.assign (.slot 9 2140) (.discriminant (.slot 6 18987))],.switchInt (.move (.slot 9 2140)) [(0,5),(1,6)] 7⟩,
   ⟨5,[.live 12,.assign (.slot 12 1353) (.use (.copy (.field (.slot 6 18987) (.adt 314 (some 0)) 0 1353)) true),.dead 12,.assign (.slot 163 2140) (.discriminant (.slot 6 18987))],.switchInt (.move (.slot 163 2140)) [(1,8)] 8⟩,
   ⟨6,[.live 10,.assign (.slot 10 18986) (.use (.move (.field (.slot 6 18987) (.adt 314 (some 1)) 0 18986)) true),.live 11,.assign (.slot 11 18986) (.use (.move (.slot 10 18986)) true)],.call ⟨(.slot 0 18991),(.direct 664 "core::result::impl::from_residual"),[(.move (.slot 11 18986))]⟩ 10 9⟩,
   ⟨7,[.dead 190,.dead 189,.dead 188,.dead 187,.dead 186,.dead 185,.dead 184,.dead 183,.dead 182,.dead 181,.dead 180,.dead 179,.dead 178,.dead 177,.dead 176,.dead 175,.dead 174,.dead 173,.dead 172,.dead 171,.dead 170,.dead 169,.dead 168,.dead 167,.dead 166,.dead 165,.dead 164,.dead 163,.dead 162,.dead 161,.dead 160,.dead 159,.dead 158,.dead 152,.dead 143,.dead 122,.dead 71,.dead 66,.dead 53,.dead 48,.dead 32,.dead 31,.dead 22,.dead 9,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 192,.dead 191],.abort false⟩,
   ⟨8,[.dead 6,.live 13,.live 14,.assign (.slot 14 20775) (.ref .shared (.deref (.slot 5 20048) 8699) (.copy (.metadata (.slot 5 20048) 827)))],.call ⟨(.slot 13 2098),(.direct 713 "core::slice::impl::is_empty"),[(.move (.slot 14 20775))]⟩ 12 11⟩,
   ⟨10,[.dead 11,.dead 10,.assign (.slot 181 2140) (.discriminant (.slot 6 18987))],.switchInt (.move (.slot 181 2140)) [(1,13)] 13⟩,
   ⟨12,[],.bool (.move (.slot 13 2098)) 14 15⟩,
   ⟨13,[.dead 6,.dead 190,.dead 189,.dead 188,.dead 187,.dead 186,.dead 185,.dead 184,.dead 183,.dead 182,.dead 181,.dead 180,.dead 179,.dead 178,.dead 177,.dead 176,.dead 175,.dead 174,.dead 173,.dead 172,.dead 171,.dead 170,.dead 169,.dead 168,.dead 167,.dead 166,.dead 165,.dead 164,.dead 163,.dead 162,.dead 161,.dead 160,.dead 159,.dead 158,.dead 152,.dead 143,.dead 122,.dead 71,.dead 66,.dead 53,.dead 48,.dead 32,.dead 31,.dead 22,.dead 9,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 192,.dead 191],.ret⟩,
   ⟨14,[.dead 14],.jump 16⟩,
   ⟨15,[.dead 14,.live 15,.live 16,.live 17,.assign (.slot 17 28731) (.ref .shared (.deref (.slot 5 20048) 8699) (.copy (.metadata (.slot 5 20048) 827)))],.call ⟨(.slot 16 827),(.direct 406 "core::slice::impl::len"),[(.move (.slot 17 28731))]⟩ 18 17⟩,
   ⟨16,[.live 26,.live 27,.live 28,.assign (.slot 28 7846) (.use (.lit (.text "virtual canonical digit count") 22583) true),.assign (.slot 27 16262) (.ref .shared (.deref (.slot 28 7846) 2172) (.copy (.metadata (.slot 28 7846) 827)))],.call ⟨(.slot 26 8057),(.direct 324 "snarks::packed_decomposition::error"),[(.move (.slot 27 16262))]⟩ 20 19⟩,
   ⟨18,[.dead 17,.live 18,.live 19,.live 20,.live 21,.assign (.slot 21 28732) (.ref .shared (.deref (.slot 2 19005) 8024) (.lit (.unit) 1353))],.call ⟨(.slot 20 8058),(.direct 91 "snarks::packed_decomposition::impl::num_digits"),[(.move (.slot 21 28732))]⟩ 22 21⟩,
   ⟨20,[.dead 27,.assign (.slot 0 18991) (.aggregate (.data 316 (some 1)) [(.move (.slot 26 8057))]),.dead 26,.dead 28],.jump 23⟩,
   ⟨22,[.dead 21],.call ⟨(.slot 19 19004),(.direct 321 "core::result::impl::branch"),[(.move (.slot 20 8058))]⟩ 24 3⟩,
   ⟨23,[.dead 15,.dead 13,.dead 190,.dead 189,.dead 188,.dead 187,.dead 186,.dead 185,.dead 184,.dead 183,.dead 182,.dead 181,.dead 180,.dead 179,.dead 178,.dead 177,.dead 176,.dead 175,.dead 174,.dead 173,.dead 172,.dead 171,.dead 170,.dead 169,.dead 168,.dead 167,.dead 166,.dead 165,.dead 164,.dead 163,.dead 162,.dead 161,.dead 160,.dead 159,.dead 158,.dead 152,.dead 143,.dead 122,.dead 71,.dead 66,.dead 53,.dead 48,.dead 32,.dead 31,.dead 22,.dead 9,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 192,.dead 191],.ret⟩,
   ⟨24,[.dead 20,.assign (.slot 22 2140) (.discriminant (.slot 19 19004))],.switchInt (.move (.slot 22 2140)) [(0,25),(1,26)] 7⟩,
   ⟨25,[.live 25,.assign (.slot 25 827) (.use (.copy (.field (.slot 19 19004) (.adt 319 (some 0)) 0 827)) true),.assign (.slot 18 827) (.use (.copy (.slot 25 827)) true),.dead 25,.assign (.slot 15 2098) (.binary .ne (.move (.slot 16 827)) (.move (.slot 18 827)))],.bool (.move (.slot 15 2098)) 27 28⟩,
   ⟨26,[.live 23,.assign (.slot 23 18986) (.use (.move (.field (.slot 19 19004) (.adt 319 (some 1)) 0 18986)) true),.live 24,.assign (.slot 24 18986) (.use (.move (.slot 23 18986)) true)],.call ⟨(.slot 0 18991),(.direct 664 "core::result::impl::from_residual"),[(.move (.slot 24 18986))]⟩ 30 29⟩,
   ⟨27,[.assign (.slot 164 2140) (.discriminant (.slot 19 19004))],.switchInt (.move (.slot 164 2140)) [(1,31)] 31⟩,
   ⟨28,[.assign (.slot 165 2140) (.discriminant (.slot 19 19004))],.switchInt (.move (.slot 165 2140)) [(1,32)] 32⟩,
   ⟨30,[.dead 24,.dead 23,.assign (.slot 180 2140) (.discriminant (.slot 19 19004))],.switchInt (.move (.slot 180 2140)) [(1,33)] 33⟩,
   ⟨31,[.dead 19,.dead 18,.dead 16],.jump 16⟩,
   ⟨32,[.dead 19,.dead 18,.dead 16,.dead 15,.dead 13,.live 29,.live 30,.assign (.slot 30 827) (.use (.lit (.uint .usize 0) 827) true),.assign (.slot 31 827) (.use (.copy (.metadata (.slot 5 20048) 827)) false),.assign (.slot 32 2098) (.binary .lt (.copy (.slot 30 827)) (.copy (.slot 31 827)))],.check (.move (.slot 32 2098)) true (.bounds (.move (.slot 36 827)) (.copy (.slot 35 827))) 35 34⟩,
   ⟨33,[.dead 19,.dead 18,.dead 16],.jump 23⟩,
   ⟨35,[.assign (.slot 29 7942) (.use (.copy (.field (.index (.deref (.slot 5 20048) 8699) (.copy 30 827) 8213) (.adt 161 none) 0 18294)) true),.dead 30,.live 33,.live 34,.assign (.slot 34 7943) (.ref .shared (.deref (.slot 29 7942) 829) (.lit (.unit) 1353))],.call ⟨(.slot 33 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 34 7943))]⟩ 37 36⟩,
   ⟨37,[.dead 34,.live 35,.live 36,.live 37,.live 38,.live 39,.live 40,.assign (.slot 40 7944) (.ref .shared (.deref (.slot 29 7942) 829) (.lit (.unit) 1353))],.call ⟨(.slot 39 827),(.direct 120 "pcs::matrix_weighted::whir::impl::num_vars"),[(.move (.slot 40 7944))]⟩ 39 38⟩,
   ⟨39,[.dead 40,.live 41,.live 42,.live 43,.live 44,.live 45,.live 46,.assign (.slot 46 827) (.use (.copy (.slot 33 827)) true)],.call ⟨(.slot 45 28744),(.direct 735 "core::num::impl::checked_ilog2"),[(.move (.slot 46 827))]⟩ 41 40⟩,
   ⟨41,[.dead 46,.live 47,.assign (.slot 47 28752) (.aggregate (.data 528 none) [])],.call ⟨(.slot 44 28740),(.direct 736 "core::option::impl::ok_or_else"),[(.move (.slot 45 28744)),(.move (.slot 47 28752))]⟩ 43 42⟩,
   ⟨43,[.dead 47,.dead 45],.call ⟨(.slot 43 28736),(.direct 737 "core::result::impl::branch"),[(.move (.slot 44 28740))]⟩ 44 3⟩,
   ⟨44,[.assign (.slot 160 2098) (.use (.lit (.bool true) 2098) true),.dead 44,.assign (.slot 48 2140) (.discriminant (.slot 43 28736))],.switchInt (.move (.slot 48 2140)) [(0,45),(1,46)] 7⟩,
   ⟨45,[.live 51,.assign (.slot 51 4475) (.use (.copy (.field (.slot 43 28736) (.adt 525 (some 0)) 0 4475)) true),.assign (.slot 42 4475) (.use (.copy (.slot 51 4475)) true),.dead 51,.assign (.slot 41 827) (.cast (.scalar .u32 .usize) (.move (.slot 42 4475))),.dead 42],.call ⟨(.slot 38 8901),(.direct 738 "core::num::impl::checked_add"),[(.move (.slot 39 827)),(.move (.slot 41 827))]⟩ 48 47⟩,
   ⟨46,[.live 49,.assign (.slot 49 18986) (.use (.move (.field (.slot 43 28736) (.adt 525 (some 1)) 0 18986)) true),.live 50,.assign (.slot 50 18986) (.use (.move (.slot 49 18986)) true)],.call ⟨(.slot 0 18991),(.direct 664 "core::result::impl::from_residual"),[(.move (.slot 50 18986))]⟩ 49 47⟩,
   ⟨48,[.dead 41,.dead 39,.live 52,.assign (.slot 52 28760) (.aggregate (.data 529 none) [])],.call ⟨(.slot 37 8058),(.direct 739 "core::option::impl::ok_or_else"),[(.move (.slot 38 8901)),(.move (.slot 52 28760))]⟩ 50 47⟩,
   ⟨49,[.dead 50,.dead 49,.dead 42,.dead 41,.dead 39,.dead 38,.dead 37],.jump 51⟩,
   ⟨50,[.dead 52,.dead 38],.call ⟨(.slot 36 19004),(.direct 321 "core::result::impl::branch"),[(.move (.slot 37 8058))]⟩ 52 47⟩,
   ⟨51,[.assign (.slot 179 2140) (.discriminant (.slot 43 28736))],.switchInt (.move (.slot 179 2140)) [(1,53)] 53⟩,
   ⟨52,[.dead 37,.assign (.slot 53 2140) (.discriminant (.slot 36 19004))],.switchInt (.move (.slot 53 2140)) [(0,54),(1,55)] 7⟩,
   ⟨53,[.assign (.slot 160 2098) (.use (.lit (.bool false) 2098) true),.dead 43,.dead 36],.jump 56⟩,
   ⟨54,[.live 56,.assign (.slot 56 827) (.use (.copy (.field (.slot 36 19004) (.adt 319 (some 0)) 0 827)) true),.assign (.slot 35 827) (.use (.copy (.slot 56 827)) true),.dead 56,.assign (.slot 166 2140) (.discriminant (.slot 36 19004))],.switchInt (.move (.slot 166 2140)) [(1,57)] 57⟩,
   ⟨55,[.live 54,.assign (.slot 54 18986) (.use (.move (.field (.slot 36 19004) (.adt 319 (some 1)) 0 18986)) true),.live 55,.assign (.slot 55 18986) (.use (.move (.slot 54 18986)) true)],.call ⟨(.slot 0 18991),(.direct 664 "core::result::impl::from_residual"),[(.move (.slot 55 18986))]⟩ 59 58⟩,
   ⟨56,[.dead 35,.dead 33,.dead 29,.dead 190,.dead 189,.dead 188,.dead 187,.dead 186,.dead 185,.dead 184,.dead 183,.dead 182,.dead 181,.dead 180,.dead 179,.dead 178,.dead 177,.dead 176,.dead 175,.dead 174,.dead 173,.dead 172,.dead 171,.dead 170,.dead 169,.dead 168,.dead 167,.dead 166,.dead 165,.dead 164,.dead 163,.dead 162,.dead 161,.dead 160,.dead 159,.dead 158,.dead 152,.dead 143,.dead 122,.dead 71,.dead 66,.dead 53,.dead 48,.dead 32,.dead 31,.dead 22,.dead 9,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 192,.dead 191],.ret⟩,
   ⟨57,[.assign (.slot 167 2140) (.discriminant (.slot 43 28736))],.switchInt (.move (.slot 167 2140)) [(1,60)] 60⟩,
   ⟨59,[.dead 55,.dead 54,.assign (.slot 178 2140) (.discriminant (.slot 36 19004))],.switchInt (.move (.slot 178 2140)) [(1,51)] 51⟩,
   ⟨60,[.assign (.slot 160 2098) (.use (.lit (.bool false) 2098) true),.dead 43,.dead 36,.live 57,.live 58,.live 59,.live 60,.live 61,.live 62,.live 63,.live 64,.live 65,.assign (.slot 65 827) (.use (.copy (.slot 35 827)) true)],.call ⟨(.slot 64 28764),(.direct 740 "core::convert::num::ptr_try_from_impls::impl::try_from"),[(.move (.slot 65 827))]⟩ 62 61⟩,
   ⟨62,[.dead 65],.call ⟨(.slot 63 28740),(.direct 741 "core::result::impl::map_err"),[(.move (.slot 64 28764)),(.lit (.function 742) 28911)]⟩ 64 63⟩,
   ⟨64,[.dead 64],.call ⟨(.slot 62 28736),(.direct 737 "core::result::impl::branch"),[(.move (.slot 63 28740))]⟩ 65 3⟩,
   ⟨65,[.assign (.slot 159 2098) (.use (.lit (.bool true) 2098) true),.dead 63,.assign (.slot 66 2140) (.discriminant (.slot 62 28736))],.switchInt (.move (.slot 66 2140)) [(0,66),(1,67)] 7⟩,
   ⟨66,[.live 69,.assign (.slot 69 4475) (.use (.copy (.field (.slot 62 28736) (.adt 525 (some 0)) 0 4475)) true),.assign (.slot 61 4475) (.use (.copy (.slot 69 4475)) true),.dead 69],.call ⟨(.slot 60 8901),(.direct 325 "core::num::impl::checked_shl"),[(.lit (.uint .usize 1) 827),(.move (.slot 61 4475))]⟩ 69 68⟩,
   ⟨67,[.live 67,.assign (.slot 67 18986) (.use (.move (.field (.slot 62 28736) (.adt 525 (some 1)) 0 18986)) true),.live 68,.assign (.slot 68 18986) (.use (.move (.slot 67 18986)) true)],.call ⟨(.slot 0 18991),(.direct 664 "core::result::impl::from_residual"),[(.move (.slot 68 18986))]⟩ 70 68⟩,
   ⟨69,[.dead 61,.live 70,.assign (.slot 70 28772) (.aggregate (.data 531 none) [])],.call ⟨(.slot 59 8058),(.direct 743 "core::option::impl::ok_or_else"),[(.move (.slot 60 8901)),(.move (.slot 70 28772))]⟩ 71 68⟩,
   ⟨70,[.dead 68,.dead 67,.dead 61,.dead 60,.dead 59],.jump 72⟩,
   ⟨71,[.dead 70,.dead 60],.call ⟨(.slot 58 19004),(.direct 321 "core::result::impl::branch"),[(.move (.slot 59 8058))]⟩ 73 68⟩,
   ⟨72,[.assign (.slot 177 2140) (.discriminant (.slot 62 28736))],.switchInt (.move (.slot 177 2140)) [(1,74)] 74⟩,
   ⟨73,[.dead 59,.assign (.slot 71 2140) (.discriminant (.slot 58 19004))],.switchInt (.move (.slot 71 2140)) [(0,75),(1,76)] 7⟩,
   ⟨74,[.assign (.slot 159 2098) (.use (.lit (.bool false) 2098) true),.dead 62,.dead 58],.jump 77⟩,
   ⟨75,[.live 74,.assign (.slot 74 827) (.use (.copy (.field (.slot 58 19004) (.adt 319 (some 0)) 0 827)) true),.assign (.slot 57 827) (.use (.copy (.slot 74 827)) true),.dead 74,.assign (.slot 168 2140) (.discriminant (.slot 58 19004))],.switchInt (.move (.slot 168 2140)) [(1,78)] 78⟩,
   ⟨76,[.live 72,.assign (.slot 72 18986) (.use (.move (.field (.slot 58 19004) (.adt 319 (some 1)) 0 18986)) true),.live 73,.assign (.slot 73 18986) (.use (.move (.slot 72 18986)) true)],.call ⟨(.slot 0 18991),(.direct 664 "core::result::impl::from_residual"),[(.move (.slot 73 18986))]⟩ 80 79⟩,
   ⟨77,[.dead 57],.jump 56⟩,
   ⟨78,[.assign (.slot 169 2140) (.discriminant (.slot 62 28736))],.switchInt (.move (.slot 169 2140)) [(1,81)] 81⟩,
   ⟨80,[.dead 73,.dead 72,.assign (.slot 176 2140) (.discriminant (.slot 58 19004))],.switchInt (.move (.slot 176 2140)) [(1,72)] 72⟩,
   ⟨81,[.assign (.slot 159 2098) (.use (.lit (.bool false) 2098) true),.dead 62,.dead 58,.live 75,.live 76,.live 77,.assign (.slot 77 7946) (.ref .shared (.deref (.slot 29 7942) 829) (.lit (.unit) 1353))],.call ⟨(.slot 76 827),(.direct 120 "pcs::matrix_weighted::whir::impl::num_vars"),[(.move (.slot 77 7946))]⟩ 83 82⟩,
   ⟨83,[.dead 77,.assign (.slot 75 2098) (.binary .eq (.move (.slot 76 827)) (.lit (.uint .usize 0) 827))],.bool (.move (.slot 75 2098)) 84 85⟩,
   ⟨84,[.dead 76],.jump 86⟩,
   ⟨85,[.dead 76,.live 78,.live 79,.assign (.slot 79 827) (.use (.copy (.slot 33 827)) true)],.call ⟨(.slot 78 2098),(.direct 385 "core::num::impl::is_power_of_two"),[(.move (.slot 79 827))]⟩ 88 87⟩,
   ⟨86,[.live 114,.live 115,.live 116,.assign (.slot 116 28793) (.use (.lit (.text "virtual digit/borrow/helper dimensions") 27008) true),.assign (.slot 115 26990) (.ref .shared (.deref (.slot 116 28793) 2172) (.copy (.metadata (.slot 116 28793) 827)))],.call ⟨(.slot 114 8057),(.direct 324 "snarks::packed_decomposition::error"),[(.move (.slot 115 26990))]⟩ 90 89⟩,
   ⟨88,[],.bool (.move (.slot 78 2098)) 91 92⟩,
   ⟨90,[.dead 115,.assign (.slot 0 18991) (.aggregate (.data 316 (some 1)) [(.move (.slot 114 8057))]),.dead 114,.dead 116,.dead 107,.dead 102,.dead 98,.dead 94,.dead 91,.dead 87,.dead 83,.dead 82,.dead 80,.dead 78,.dead 75],.jump 77⟩,
   ⟨91,[.dead 79,.live 80,.live 81,.assign (.slot 81 827) (.use (.copy (.slot 33 827)) true),.assign (.slot 80 2098) (.binary .lt (.move (.slot 81 827)) (.copy (.global 5 827)))],.bool (.move (.slot 80 2098)) 93 94⟩,
   ⟨92,[.dead 79],.jump 86⟩,
   ⟨93,[.dead 81],.jump 86⟩,
   ⟨94,[.dead 81,.live 82,.assign (.slot 82 2098) (.binary .eq (.copy (.global 5 827)) (.lit (.uint .usize 0) 827))],.bool (.move (.slot 82 2098)) 86 95⟩,
   ⟨95,[.live 83,.live 84,.live 85,.assign (.slot 85 20060) (.ref .shared (.deref (.slot 2 19005) 8024) (.lit (.unit) 1353))],.call ⟨(.slot 84 827),(.direct 744 "snarks::packed_decomposition::impl::logical_len"),[(.move (.slot 85 20060))]⟩ 97 96⟩,
   ⟨97,[.dead 85,.live 86,.assign (.slot 86 827) (.use (.copy (.slot 57 827)) true),.assign (.slot 83 2098) (.binary .gt (.move (.slot 84 827)) (.move (.slot 86 827)))],.bool (.move (.slot 83 2098)) 98 99⟩,
   ⟨98,[.dead 86,.dead 84],.jump 86⟩,
   ⟨99,[.dead 86,.dead 84,.live 87,.live 88,.live 89,.assign (.slot 89 7949) (.ref .shared (.deref (.slot 4 7932) 829) (.lit (.unit) 1353))],.call ⟨(.slot 88 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 89 7949))]⟩ 101 100⟩,
   ⟨101,[.dead 89,.live 90,.assign (.slot 90 827) (.use (.copy (.slot 33 827)) true),.assign (.slot 87 2098) (.binary .ne (.move (.slot 88 827)) (.move (.slot 90 827)))],.bool (.move (.slot 87 2098)) 102 103⟩,
   ⟨102,[.dead 90,.dead 88,.live 91,.live 92,.live 93,.assign (.slot 93 7950) (.ref .shared (.deref (.slot 4 7932) 829) (.lit (.unit) 1353))],.call ⟨(.slot 92 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 93 7950))]⟩ 105 104⟩,
   ⟨103,[.dead 90,.dead 88],.jump 106⟩,
   ⟨105,[.dead 93,.assign (.slot 91 2098) (.binary .ne (.move (.slot 92 827)) (.copy (.global 5 827)))],.bool (.move (.slot 91 2098)) 107 108⟩,
   ⟨106,[.live 94,.live 95,.live 96,.assign (.slot 96 7951) (.ref .shared (.deref (.slot 4 7932) 829) (.lit (.unit) 1353))],.call ⟨(.slot 95 827),(.direct 120 "pcs::matrix_weighted::whir::impl::num_vars"),[(.move (.slot 96 7951))]⟩ 110 109⟩,
   ⟨107,[.dead 92],.jump 86⟩,
   ⟨108,[.dead 92],.jump 106⟩,
   ⟨110,[.dead 96,.live 97,.assign (.slot 97 827) (.use (.copy (.slot 35 827)) true),.assign (.slot 94 2098) (.binary .ne (.move (.slot 95 827)) (.move (.slot 97 827)))],.bool (.move (.slot 94 2098)) 111 112⟩,
   ⟨111,[.dead 97,.dead 95],.jump 86⟩,
   ⟨112,[.dead 97,.dead 95,.live 98,.live 99,.live 100,.assign (.slot 100 7952) (.ref .shared (.deref (.slot 3 7931) 829) (.lit (.unit) 1353))],.call ⟨(.slot 99 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 100 7952))]⟩ 114 113⟩,
   ⟨114,[.dead 100,.live 101,.assign (.slot 101 827) (.use (.copy (.slot 33 827)) true),.assign (.slot 98 2098) (.binary .ne (.move (.slot 99 827)) (.move (.slot 101 827)))],.bool (.move (.slot 98 2098)) 115 116⟩,
   ⟨115,[.dead 101,.dead 99],.jump 86⟩,
   ⟨116,[.dead 101,.dead 99,.live 102,.live 103,.live 104,.assign (.slot 104 7953) (.ref .shared (.deref (.slot 3 7931) 829) (.lit (.unit) 1353))],.call ⟨(.slot 103 827),(.direct 120 "pcs::matrix_weighted::whir::impl::num_vars"),[(.move (.slot 104 7953))]⟩ 118 117⟩,
   ⟨118,[.dead 104,.live 105,.live 106,.assign (.slot 106 7954) (.ref .shared (.deref (.slot 29 7942) 829) (.lit (.unit) 1353))],.call ⟨(.slot 105 827),(.direct 120 "pcs::matrix_weighted::whir::impl::num_vars"),[(.move (.slot 106 7954))]⟩ 120 119⟩,
   ⟨120,[.dead 106,.assign (.slot 102 2098) (.binary .ne (.move (.slot 103 827)) (.move (.slot 105 827)))],.bool (.move (.slot 102 2098)) 121 122⟩,
   ⟨121,[.dead 105,.dead 103],.jump 86⟩,
   ⟨122,[.dead 105,.dead 103,.live 107,.live 108,.live 109,.live 110,.assign (.slot 110 28776) (.ref .shared (.deref (.slot 5 20048) 8699) (.copy (.metadata (.slot 5 20048) 827)))],.call ⟨(.slot 109 28339),(.direct 723 "core::slice::impl::iter"),[(.move (.slot 110 28776))]⟩ 124 123⟩,
   ⟨124,[.assign (.slot 108 28775) (.ref .twoPhase (.slot 109 28339) (.lit (.unit) 1353)),.dead 110,.live 111,.live 112,.assign (.slot 112 28792) (.ref .shared (.slot 33 827) (.lit (.unit) 1353)),.live 113,.assign (.slot 113 18256) (.ref .shared (.deref (.slot 29 7942) 829) (.lit (.unit) 1353)),.assign (.slot 111 28790) (.aggregate (.data 532 none) [(.move (.slot 112 28792)),(.move (.slot 113 18256))]),.dead 113,.dead 112],.call ⟨(.slot 107 2098),(.direct 745 "core::slice::iter::impl::any"),[(.move (.slot 108 28775)),(.move (.slot 111 28790))]⟩ 126 125⟩,
   ⟨126,[],.bool (.move (.slot 107 2098)) 127 128⟩,
   ⟨127,[.dead 111,.dead 109,.dead 108],.jump 86⟩,
   ⟨128,[.dead 111,.dead 109,.dead 108,.dead 107,.dead 102,.dead 98,.dead 94,.dead 91,.dead 87,.dead 83,.dead 82,.dead 80,.dead 78,.dead 75,.live 117,.live 118,.live 119,.live 120,.live 121,.assign (.slot 121 28823) (.ref .shared (.deref (.slot 5 20048) 8699) (.copy (.metadata (.slot 5 20048) 827)))],.call ⟨(.slot 120 28822),(.direct 746 "snarks::packed_oracle::oracle_contexts"),[(.move (.slot 121 28823))]⟩ 130 129⟩,
   ⟨130,[.dead 121],.call ⟨(.slot 119 28818),(.direct 747 "core::result::impl::map_err"),[(.move (.slot 120 28822)),(.lit (.function 514) 23197)]⟩ 131 3⟩,
   ⟨131,[.dead 120],.call ⟨(.slot 118 28814),(.direct 748 "core::result::impl::branch"),[(.move (.slot 119 28818))]⟩ 132 3⟩,
   ⟨132,[.dead 119,.assign (.slot 122 2140) (.discriminant (.slot 118 28814))],.switchInt (.move (.slot 122 2140)) [(0,133),(1,134)] 7⟩,
   ⟨133,[.live 125,.assign (.slot 125 28806) (.use (.move (.field (.slot 118 28814) (.adt 534 (some 0)) 0 28806)) true),.assign (.slot 162 2098) (.use (.lit (.bool true) 2098) true),.assign (.slot 117 28806) (.use (.move (.slot 125 28806)) true),.dead 125,.assign (.slot 170 2140) (.discriminant (.slot 118 28814))],.switchInt (.move (.slot 170 2140)) [(0,135)] 135⟩,
   ⟨134,[.live 123,.assign (.slot 123 18986) (.use (.move (.field (.slot 118 28814) (.adt 534 (some 1)) 0 18986)) true),.live 124,.assign (.slot 124 18986) (.use (.move (.slot 123 18986)) true)],.call ⟨(.slot 0 18991),(.direct 664 "core::result::impl::from_residual"),[(.move (.slot 124 18986))]⟩ 137 136⟩,
   ⟨135,[.dead 118,.live 126,.live 127,.assign (.slot 127 28824) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 128,.live 129,.live 130,.live 191,.assign (.slot 191 11967) (.aggregate (.array 2167 48) [(.lit (.uint .u8 72) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 66) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 45) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 112) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 100) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 120) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 100) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 109) 2167),(.lit (.uint .u8 112) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 49) 2167),(.lit (.uint .u8 54) 2167)]),.live 192,.assign (.slot 192 99261) (.ref .shared (.slot 191 11967) (.lit (.unit) 1353)),.assign (.slot 130 28828) (.use (.move (.slot 192 99261)) true),.assign (.slot 129 28827) (.ref .shared (.deref (.slot 130 28828) 11967) (.lit (.unit) 1353)),.assign (.slot 128 28825) (.cast (.unsize 28827 109645 48) (.move (.slot 129 28827))),.dead 129,.live 131,.live 132,.live 133,.live 134,.assign (.slot 134 28848) (.use (.copy (.slot 2 19005)) true),.live 135,.live 136,.live 137,.assign (.slot 137 4652) (.use (.copy (.global 4 4652)) true),.assign (.slot 136 28850) (.ref .shared (.slot 137 4652) (.lit (.unit) 1353))],.call ⟨(.slot 135 2014),(.direct 46 "alloc::string::impl::to_string"),[(.move (.slot 136 28850))]⟩ 139 138⟩,
   ⟨137,[.dead 124,.dead 123,.assign (.slot 175 2140) (.discriminant (.slot 118 28814))],.switchInt (.move (.slot 175 2140)) [(0,140)] 140⟩,
   ⟨139,[.dead 136,.live 138,.live 139,.live 140,.live 141,.live 142,.assign (.slot 142 18813) (.ref .shared (.deref (.slot 3 7931) 829) (.lit (.unit) 1353))],.call ⟨(.slot 141 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 142 18813))]⟩ 143 142⟩,
   ⟨140,[.dead 118],.jump 144⟩,
   ⟨143,[.dead 142],.call ⟨(.slot 140 28858),(.direct 749 "core::result::impl::map_err"),[(.move (.slot 141 18216)),(.lit (.function 514) 23197)]⟩ 147 142⟩,
   ⟨144,[.assign (.slot 162 2098) (.use (.lit (.bool false) 2098) true),.dead 117],.jump 77⟩,
   ⟨147,[.dead 141],.call ⟨(.slot 139 28854),(.direct 750 "core::result::impl::branch"),[(.move (.slot 140 28858))]⟩ 148 142⟩,
   ⟨148,[.assign (.slot 158 2098) (.use (.lit (.bool true) 2098) true),.dead 140,.assign (.slot 143 2140) (.discriminant (.slot 139 28854))],.switchInt (.move (.slot 143 2140)) [(0,149),(1,150)] 7⟩,
   ⟨149,[.live 146,.assign (.slot 146 1221) (.use (.copy (.field (.slot 139 28854) (.adt 537 (some 0)) 0 1221)) true),.assign (.slot 138 1221) (.use (.copy (.slot 146 1221)) true),.dead 146,.live 147,.live 148,.live 149,.live 150,.live 151,.assign (.slot 151 19319) (.ref .shared (.deref (.slot 4 7932) 829) (.lit (.unit) 1353))],.call ⟨(.slot 150 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 151 19319))]⟩ 152 151⟩,
   ⟨150,[.live 144,.assign (.slot 144 18986) (.use (.move (.field (.slot 139 28854) (.adt 537 (some 1)) 0 18986)) true),.live 145,.assign (.slot 145 18986) (.use (.move (.slot 144 18986)) true)],.call ⟨(.slot 0 18991),(.direct 664 "core::result::impl::from_residual"),[(.move (.slot 145 18986))]⟩ 153 151⟩,
   ⟨152,[.dead 151],.call ⟨(.slot 149 28858),(.direct 749 "core::result::impl::map_err"),[(.move (.slot 150 18216)),(.lit (.function 514) 23197)]⟩ 156 151⟩,
   ⟨153,[.dead 145,.dead 144,.dead 138],.drop (.slot 135 2014) 234 157 154⟩,
   ⟨156,[.dead 150],.call ⟨(.slot 148 28854),(.direct 750 "core::result::impl::branch"),[(.move (.slot 149 28858))]⟩ 158 151⟩,
   ⟨157,[.dead 135,.dead 134,.dead 131,.dead 128,.dead 127],.jump 159⟩,
   ⟨158,[.assign (.slot 161 2098) (.use (.lit (.bool true) 2098) true),.dead 149,.assign (.slot 152 2140) (.discriminant (.slot 148 28854))],.switchInt (.move (.slot 152 2140)) [(0,160),(1,161)] 7⟩,
   ⟨159,[.assign (.slot 174 2140) (.discriminant (.slot 139 28854))],.switchInt (.move (.slot 174 2140)) [(1,162)] 162⟩,
   ⟨160,[.live 155,.assign (.slot 155 1221) (.use (.copy (.field (.slot 148 28854) (.adt 537 (some 0)) 0 1221)) true),.assign (.slot 147 1221) (.use (.copy (.slot 155 1221)) true),.dead 155,.live 156,.assign (.slot 162 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 156 28806) (.use (.move (.slot 117 28806)) true),.assign (.slot 133 28847) (.aggregate (.tuple) [(.move (.slot 134 28848)),(.move (.slot 135 2014)),(.copy (.global 5 827)),(.move (.slot 138 1221)),(.move (.slot 147 1221)),(.move (.slot 156 28806))]),.dead 156,.dead 147,.dead 138,.dead 135,.dead 134,.assign (.slot 132 28845) (.ref .shared (.slot 133 28847) (.lit (.unit) 1353)),.assign (.slot 131 28842) (.ref .shared (.deref (.slot 132 28845) 109647) (.lit (.unit) 1353))],.call ⟨(.slot 126 1353),(.direct 751 "helper::transcript::impl::append_message"),[(.move (.slot 127 28824)),(.move (.slot 128 28825)),(.move (.slot 131 28842))]⟩ 164 163⟩,
   ⟨161,[.live 153,.assign (.slot 153 18986) (.use (.move (.field (.slot 148 28854) (.adt 537 (some 1)) 0 18986)) true),.live 154,.assign (.slot 154 18986) (.use (.move (.slot 153 18986)) true)],.call ⟨(.slot 0 18991),(.direct 664 "core::result::impl::from_residual"),[(.move (.slot 154 18986))]⟩ 166 165⟩,
   ⟨162,[.assign (.slot 158 2098) (.use (.lit (.bool false) 2098) true),.dead 139,.dead 137,.dead 133,.dead 132,.dead 130,.dead 126],.drop (.slot 117 28806) 1167 144 3⟩,
   ⟨164,[.dead 131,.dead 128,.dead 127],.drop (.slot 133 28847) 1170 169 167⟩,
   ⟨166,[.dead 154,.dead 153,.dead 147,.dead 138],.drop (.slot 135 2014) 234 171 167⟩,
   ⟨169,[.assign (.slot 171 2140) (.discriminant (.slot 148 28854))],.switchInt (.move (.slot 171 2140)) [(1,172)] 172⟩,
   ⟨171,[.dead 135,.dead 134,.dead 131,.dead 128,.dead 127,.assign (.slot 173 2140) (.discriminant (.slot 148 28854))],.switchInt (.move (.slot 173 2140)) [(1,173)] 173⟩,
   ⟨172,[.assign (.slot 161 2098) (.use (.lit (.bool false) 2098) true),.dead 148,.assign (.slot 172 2140) (.discriminant (.slot 139 28854))],.switchInt (.move (.slot 172 2140)) [(1,174)] 174⟩,
   ⟨173,[.assign (.slot 161 2098) (.use (.lit (.bool false) 2098) true),.dead 148],.jump 159⟩,
   ⟨174,[.assign (.slot 158 2098) (.use (.lit (.bool false) 2098) true),.dead 139,.dead 137,.dead 133,.dead 132,.dead 130,.dead 126,.live 157,.assign (.slot 157 1353) (.aggregate (.tuple) []),.assign (.slot 0 18991) (.aggregate (.data 316 (some 0)) [(.move (.slot 157 1353))]),.dead 157,.assign (.slot 162 2098) (.use (.lit (.bool false) 2098) true),.dead 117,.dead 57,.dead 35,.dead 33,.dead 29,.dead 190,.dead 189,.dead 188,.dead 187,.dead 186,.dead 185,.dead 184,.dead 183,.dead 182,.dead 181,.dead 180,.dead 179,.dead 178,.dead 177,.dead 176,.dead 175,.dead 174,.dead 173,.dead 172,.dead 171,.dead 170,.dead 169,.dead 168,.dead 167,.dead 166,.dead 165,.dead 164,.dead 163,.dead 162,.dead 161,.dead 160,.dead 159,.dead 158,.dead 152,.dead 143,.dead 122,.dead 71,.dead 66,.dead 53,.dead 48,.dead 32,.dead 31,.dead 22,.dead 9,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 192,.dead 191],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 13 => .result ⟨5,0,26⟩
  | 23 => .result ⟨5,0,46⟩
  | 56 => .result ⟨5,0,112⟩
  | 128 => .call ⟨1,0,256⟩
  | 139 => .call ⟨2,0,278⟩
  | 149 => .call ⟨3,0,298⟩
  | 160 => .visit ⟨4,0,320⟩
  | 174 => .result ⟨5,0,348⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end virtualBind

namespace accBind
def ullbc : Body :=
  ⟨396,5,[20571,7828,20554,19109,19110,29490,2098,827,16256,827,827,2098,827,16257,827,19183,8795,16261,16262,7942,827,2098,29494,29498,29499,827,7944,827,7946,2140,20455,20455,1353,2098,827,7948,827,2098,827,7949,2098,827,7950,827,2098,827,7951,8795,3088,18761,4501,29503,29507,27377,3090,3092,29509,2014,29511,4652,2140,20455,20455,4501,2098,4501,4501,827,7960,4501,8795,8067,26989,29521,29523,1221,29527,29531,18216,18265,827,2098,2140,20455,20455,1221,29532,827,2098,29534,1221,29527,29531,18216,18268,827,2098,2140,20455,20455,1221,29535,827,2098,1353,29536,19393,29542,29543,29569,29576,29583,29584,29585,29586,29589,24432,24221,827,28412,827,18329,29590,29591,29592,8225,18333,18334,8253,29593,2098,2098,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,29540,99280,29540,99287],
  [⟨0,[.live 0,.live 21,.live 29,.live 37,.live 44,.live 60,.live 81,.live 82,.live 88,.live 96,.live 97,.live 103,.live 125,.live 126,.live 127,.live 128,.live 129,.live 130,.live 131,.live 132,.live 133,.live 134,.live 135,.live 136,.live 137,.live 138,.live 139,.live 140,.live 141,.live 142,.live 143,.assign (.slot 130 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 131 2098) (.use (.lit (.bool false) 2098) true),.live 6,.live 7,.live 8,.assign (.slot 8 16256) (.ref .shared (.deref (.slot 3 19109) 2201) (.copy (.metadata (.slot 3 19109) 827)))],.call ⟨(.slot 7 827),(.direct 245 "core::slice::impl::len"),[(.move (.slot 8 16256))]⟩ 2 1⟩,
   ⟨2,[.dead 8,.live 9,.live 10,.assign (.slot 10 827) (.use (.copy (.field (.deref (.slot 2 20554) 8806) (.adt 186 none) 0 827)) true),.assign (.slot 9 827) (.binary .wrapMul (.lit (.uint .usize 2) 827) (.move (.slot 10 827))),.dead 10,.assign (.slot 6 2098) (.binary .ne (.move (.slot 7 827)) (.move (.slot 9 827)))],.bool (.move (.slot 6 2098)) 3 4⟩,
   ⟨3,[.dead 9,.dead 7],.jump 5⟩,
   ⟨4,[.dead 9,.dead 7,.live 11,.live 12,.live 13,.assign (.slot 13 16257) (.ref .shared (.deref (.slot 4 19110) 2201) (.copy (.metadata (.slot 4 19110) 827)))],.call ⟨(.slot 12 827),(.direct 245 "core::slice::impl::len"),[(.move (.slot 13 16257))]⟩ 7 6⟩,
   ⟨5,[.live 16,.live 17,.live 18,.assign (.slot 18 16262) (.use (.lit (.text "virtual-cmux public endpoint lengths") 29594) true),.assign (.slot 17 16261) (.ref .shared (.deref (.slot 18 16262) 2172) (.copy (.metadata (.slot 18 16262) 827)))],.call ⟨(.slot 16 8795),(.direct 387 "snarks::packed_accumulator::error"),[(.move (.slot 17 16261))]⟩ 9 8⟩,
   ⟨7,[.dead 13,.live 14,.live 15,.assign (.slot 15 19183) (.ref .shared (.deref (.slot 3 19109) 2201) (.copy (.metadata (.slot 3 19109) 827)))],.call ⟨(.slot 14 827),(.direct 245 "core::slice::impl::len"),[(.move (.slot 15 19183))]⟩ 11 10⟩,
   ⟨9,[.dead 17,.assign (.slot 0 20571) (.aggregate (.data 352 (some 1)) [(.move (.slot 16 8795))]),.dead 16,.dead 18,.dead 11,.dead 6,.dead 143,.dead 142,.dead 141,.dead 140,.dead 139,.dead 138,.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 103,.dead 97,.dead 96,.dead 88,.dead 82,.dead 81,.dead 60,.dead 44,.dead 37,.dead 29,.dead 21,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 147,.dead 146,.dead 145,.dead 144],.ret⟩,
   ⟨11,[.dead 15,.assign (.slot 11 2098) (.binary .ne (.move (.slot 12 827)) (.move (.slot 14 827)))],.bool (.move (.slot 11 2098)) 12 13⟩,
   ⟨12,[.dead 14,.dead 12],.jump 5⟩,
   ⟨13,[.dead 14,.dead 12,.dead 11,.dead 6,.live 19,.live 20,.assign (.slot 20 827) (.use (.lit (.uint .usize 0) 827) true),.assign (.slot 21 2098) (.binary .lt (.copy (.slot 20 827)) (.lit (.uint .usize 2) 827))],.check (.move (.slot 21 2098)) true (.bounds (.lit (.uint .usize 2) 827) (.copy (.slot 22 827))) 15 14⟩,
   ⟨15,[.assign (.slot 19 7942) (.use (.copy (.field (.index (.deref (.slot 5 29490) 8836) (.copy 20 827) 8213) (.adt 161 none) 0 22428)) true),.dead 20,.live 22,.live 23,.live 24,.assign (.slot 24 29499) (.ref .shared (.deref (.slot 2 20554) 8806) (.lit (.unit) 1353)),.live 25,.live 26,.assign (.slot 26 7944) (.ref .shared (.deref (.slot 19 7942) 829) (.lit (.unit) 1353))],.call ⟨(.slot 25 827),(.direct 120 "pcs::matrix_weighted::whir::impl::num_vars"),[(.move (.slot 26 7944))]⟩ 17 16⟩,
   ⟨17,[.dead 26,.live 27,.live 28,.assign (.slot 28 7946) (.ref .shared (.deref (.slot 19 7942) 829) (.lit (.unit) 1353))],.call ⟨(.slot 27 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 28 7946))]⟩ 19 18⟩,
   ⟨19,[.dead 28],.call ⟨(.slot 23 29498),(.direct 777 "snarks::packed_accumulator::impl::validate_dimensions"),[(.move (.slot 24 29499)),(.move (.slot 25 827)),(.move (.slot 27 827))]⟩ 21 20⟩,
   ⟨21,[.dead 27,.dead 25,.dead 24],.call ⟨(.slot 22 29494),(.direct 778 "core::result::impl::branch"),[(.move (.slot 23 29498))]⟩ 23 22⟩,
   ⟨23,[.dead 23,.assign (.slot 29 2140) (.discriminant (.slot 22 29494))],.switchInt (.move (.slot 29 2140)) [(0,24),(1,25)] 26⟩,
   ⟨24,[.live 32,.assign (.slot 32 1353) (.use (.copy (.field (.slot 22 29494) (.adt 545 (some 0)) 0 1353)) true),.dead 32,.assign (.slot 132 2140) (.discriminant (.slot 22 29494))],.switchInt (.move (.slot 132 2140)) [(1,27)] 27⟩,
   ⟨25,[.live 30,.assign (.slot 30 20455) (.use (.move (.field (.slot 22 29494) (.adt 545 (some 1)) 0 20455)) true),.live 31,.assign (.slot 31 20455) (.use (.move (.slot 30 20455)) true)],.call ⟨(.slot 0 20571),(.direct 779 "core::result::impl::from_residual"),[(.move (.slot 31 20455))]⟩ 29 28⟩,
   ⟨26,[.dead 143,.dead 142,.dead 141,.dead 140,.dead 139,.dead 138,.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 103,.dead 97,.dead 96,.dead 88,.dead 82,.dead 81,.dead 60,.dead 44,.dead 37,.dead 29,.dead 21,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 147,.dead 146,.dead 145,.dead 144],.abort false⟩,
   ⟨27,[.dead 22,.live 33,.live 34,.live 35,.live 36,.assign (.slot 36 827) (.use (.lit (.uint .usize 1) 827) true),.assign (.slot 37 2098) (.binary .lt (.copy (.slot 36 827)) (.lit (.uint .usize 2) 827))],.check (.move (.slot 37 2098)) true (.bounds (.lit (.uint .usize 2) 827) (.copy (.slot 41 827))) 31 30⟩,
   ⟨29,[.dead 31,.dead 30,.assign (.slot 139 2140) (.discriminant (.slot 22 29494))],.switchInt (.move (.slot 139 2140)) [(1,32)] 32⟩,
   ⟨31,[.assign (.slot 125 8225) (.use (.copy (.field (.index (.deref (.slot 5 29490) 8836) (.copy 36 827) 8213) (.adt 161 none) 0 18365)) false),.assign (.slot 35 7948) (.ref .shared (.deref (.slot 125 8225) 829) (.lit (.unit) 1353))],.call ⟨(.slot 34 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 35 7948))]⟩ 34 33⟩,
   ⟨32,[.dead 22],.jump 35⟩,
   ⟨34,[.dead 35,.live 38,.live 39,.assign (.slot 39 7949) (.ref .shared (.deref (.slot 19 7942) 829) (.lit (.unit) 1353))],.call ⟨(.slot 38 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 39 7949))]⟩ 37 36⟩,
   ⟨35,[.dead 19,.dead 143,.dead 142,.dead 141,.dead 140,.dead 139,.dead 138,.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 103,.dead 97,.dead 96,.dead 88,.dead 82,.dead 81,.dead 60,.dead 44,.dead 37,.dead 29,.dead 21,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 147,.dead 146,.dead 145,.dead 144],.ret⟩,
   ⟨37,[.dead 39,.assign (.slot 33 2098) (.binary .ne (.move (.slot 34 827)) (.move (.slot 38 827)))],.bool (.move (.slot 33 2098)) 38 39⟩,
   ⟨38,[.dead 38,.dead 36,.dead 34],.jump 40⟩,
   ⟨39,[.dead 38,.dead 36,.dead 34,.live 40,.live 41,.live 42,.live 43,.assign (.slot 43 827) (.use (.lit (.uint .usize 1) 827) true),.assign (.slot 44 2098) (.binary .lt (.copy (.slot 43 827)) (.lit (.uint .usize 2) 827))],.check (.move (.slot 44 2098)) true (.bounds (.lit (.uint .usize 2) 827) (.copy (.slot 48 827))) 42 41⟩,
   ⟨40,[.live 47,.live 48,.live 49,.assign (.slot 49 18761) (.use (.lit (.text "incompatible virtual-cmux source dimensions") 27063) true),.assign (.slot 48 3088) (.ref .shared (.deref (.slot 49 18761) 2172) (.copy (.metadata (.slot 49 18761) 827)))],.call ⟨(.slot 47 8795),(.direct 387 "snarks::packed_accumulator::error"),[(.move (.slot 48 3088))]⟩ 44 43⟩,
   ⟨42,[.assign (.slot 126 18333) (.use (.copy (.field (.index (.deref (.slot 5 29490) 8836) (.copy 43 827) 8213) (.adt 161 none) 0 8705)) false),.assign (.slot 42 7950) (.ref .shared (.deref (.slot 126 18333) 829) (.lit (.unit) 1353))],.call ⟨(.slot 41 827),(.direct 120 "pcs::matrix_weighted::whir::impl::num_vars"),[(.move (.slot 42 7950))]⟩ 46 45⟩,
   ⟨44,[.dead 48,.assign (.slot 0 20571) (.aggregate (.data 352 (some 1)) [(.move (.slot 47 8795))]),.dead 47,.dead 49,.dead 40,.dead 33],.jump 35⟩,
   ⟨46,[.dead 42,.live 45,.live 46,.assign (.slot 46 7951) (.ref .shared (.deref (.slot 19 7942) 829) (.lit (.unit) 1353))],.call ⟨(.slot 45 827),(.direct 120 "pcs::matrix_weighted::whir::impl::num_vars"),[(.move (.slot 46 7951))]⟩ 48 47⟩,
   ⟨48,[.dead 46,.assign (.slot 40 2098) (.binary .ne (.move (.slot 41 827)) (.move (.slot 45 827)))],.bool (.move (.slot 40 2098)) 49 50⟩,
   ⟨49,[.dead 45,.dead 43,.dead 41],.jump 40⟩,
   ⟨50,[.dead 45,.dead 43,.dead 41,.dead 40,.dead 33,.live 50,.live 51,.live 52,.live 53,.live 54,.live 55,.live 56,.live 57,.live 58,.live 59,.assign (.slot 59 4652) (.use (.copy (.global 4 4652)) true),.assign (.slot 58 29511) (.ref .shared (.slot 59 4652) (.lit (.unit) 1353))],.call ⟨(.slot 57 2014),(.direct 46 "alloc::string::impl::to_string"),[(.move (.slot 58 29511))]⟩ 52 51⟩,
   ⟨52,[.assign (.slot 56 29509) (.ref .shared (.slot 57 2014) (.lit (.unit) 1353))],.call ⟨(.slot 55 3092),(.direct 666 "alloc::string::impl::deref"),[(.move (.slot 56 29509))]⟩ 54 53⟩,
   ⟨54,[.assign (.slot 54 3090) (.ref .shared (.deref (.slot 55 3092) 2172) (.copy (.metadata (.slot 55 3092) 827))),.dead 58,.dead 56],.call ⟨(.slot 53 27377),(.direct 667 "core::str::impl::parse"),[(.move (.slot 54 3090))]⟩ 56 53⟩,
   ⟨56,[.dead 54],.call ⟨(.slot 52 29507),(.direct 780 "core::result::impl::map_err"),[(.move (.slot 53 27377)),(.lit (.function 781) 29628)]⟩ 57 53⟩,
   ⟨57,[.dead 53],.call ⟨(.slot 51 29503),(.direct 782 "core::result::impl::branch"),[(.move (.slot 52 29507))]⟩ 58 53⟩,
   ⟨58,[.dead 52,.assign (.slot 60 2140) (.discriminant (.slot 51 29503))],.switchInt (.move (.slot 60 2140)) [(0,59),(1,60)] 26⟩,
   ⟨59,[.live 63,.assign (.slot 63 4501) (.use (.copy (.field (.slot 51 29503) (.adt 547 (some 0)) 0 4501)) true),.assign (.slot 50 4501) (.use (.copy (.slot 63 4501)) true),.dead 63,.assign (.slot 133 2140) (.discriminant (.slot 51 29503))],.switchInt (.move (.slot 133 2140)) [(1,61)] 61⟩,
   ⟨60,[.live 61,.assign (.slot 61 20455) (.use (.move (.field (.slot 51 29503) (.adt 547 (some 1)) 0 20455)) true),.live 62,.assign (.slot 62 20455) (.use (.move (.slot 61 20455)) true)],.call ⟨(.slot 0 20571),(.direct 779 "core::result::impl::from_residual"),[(.move (.slot 62 20455))]⟩ 63 62⟩,
   ⟨61,[],.drop (.slot 57 2014) 234 64 22⟩,
   ⟨63,[.dead 62,.dead 61,.assign (.slot 138 2140) (.discriminant (.slot 51 29503))],.switchInt (.move (.slot 138 2140)) [(1,65)] 65⟩,
   ⟨64,[.dead 59,.dead 57,.dead 55,.dead 51,.live 64,.live 65,.live 66,.live 67,.live 68,.assign (.slot 68 7960) (.ref .shared (.deref (.slot 19 7942) 829) (.lit (.unit) 1353))],.call ⟨(.slot 67 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 68 7960))]⟩ 67 66⟩,
   ⟨65,[],.drop (.slot 57 2014) 234 68 22⟩,
   ⟨67,[.dead 68,.assign (.slot 66 4501) (.cast (.scalar .usize .u128) (.move (.slot 67 827))),.dead 67,.assign (.slot 65 4501) (.binary .wrapMul (.lit (.uint .u128 2) 4501) (.move (.slot 66 4501))),.dead 66,.live 69,.assign (.slot 69 4501) (.use (.copy (.slot 50 4501)) true),.assign (.slot 64 2098) (.binary .ge (.move (.slot 65 4501)) (.move (.slot 69 4501)))],.bool (.move (.slot 64 2098)) 69 70⟩,
   ⟨68,[.dead 59,.dead 57,.dead 55,.dead 51],.jump 71⟩,
   ⟨69,[.dead 69,.dead 65,.live 70,.live 71,.live 72,.assign (.slot 72 26989) (.use (.lit (.text "field too small for lane interpolation") 109653) true),.assign (.slot 71 8067) (.ref .shared (.deref (.slot 72 26989) 2172) (.copy (.metadata (.slot 72 26989) 827)))],.call ⟨(.slot 70 8795),(.direct 387 "snarks::packed_accumulator::error"),[(.move (.slot 71 8067))]⟩ 73 72⟩,
   ⟨70,[.dead 69,.dead 65,.dead 64,.live 73,.live 74,.live 75,.live 76,.live 77,.live 78,.live 79,.live 80,.assign (.slot 80 827) (.use (.lit (.uint .usize 0) 827) true),.assign (.slot 81 2098) (.binary .lt (.copy (.slot 80 827)) (.lit (.uint .usize 2) 827))],.check (.move (.slot 81 2098)) true (.bounds (.lit (.uint .usize 2) 827) (.copy (.slot 89 827))) 75 74⟩,
   ⟨71,[.dead 50],.jump 35⟩,
   ⟨73,[.dead 71,.assign (.slot 0 20571) (.aggregate (.data 352 (some 1)) [(.move (.slot 70 8795))]),.dead 70,.dead 72,.dead 64],.jump 71⟩,
   ⟨75,[.assign (.slot 127 18334) (.use (.copy (.field (.index (.deref (.slot 5 29490) 8836) (.copy 80 827) 8213) (.adt 161 none) 0 18616)) false),.assign (.slot 79 18265) (.ref .shared (.deref (.slot 127 18334) 829) (.lit (.unit) 1353))],.call ⟨(.slot 78 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 79 18265))]⟩ 77 76⟩,
   ⟨77,[.dead 79],.call ⟨(.slot 77 29531),(.direct 783 "core::result::impl::map_err"),[(.move (.slot 78 18216)),(.lit (.function 784) 29657)]⟩ 78 22⟩,
   ⟨78,[.dead 78],.call ⟨(.slot 76 29527),(.direct 785 "core::result::impl::branch"),[(.move (.slot 77 29531))]⟩ 79 22⟩,
   ⟨79,[.assign (.slot 130 2098) (.use (.lit (.bool true) 2098) true),.dead 77,.assign (.slot 82 2140) (.discriminant (.slot 76 29527))],.switchInt (.move (.slot 82 2140)) [(0,80),(1,81)] 26⟩,
   ⟨80,[.live 85,.assign (.slot 85 1221) (.use (.copy (.field (.slot 76 29527) (.adt 549 (some 0)) 0 1221)) true),.assign (.slot 75 1221) (.use (.copy (.slot 85 1221)) true),.dead 85,.live 86,.live 87,.assign (.slot 87 827) (.use (.lit (.uint .usize 0) 827) true),.assign (.slot 88 2098) (.binary .lt (.copy (.slot 87 827)) (.lit (.uint .usize 2) 827))],.check (.move (.slot 88 2098)) true (.bounds (.lit (.uint .usize 2) 827) (.copy (.slot 97 827))) 83 82⟩,
   ⟨81,[.live 83,.assign (.slot 83 20455) (.use (.move (.field (.slot 76 29527) (.adt 549 (some 1)) 0 20455)) true),.live 84,.assign (.slot 84 20455) (.use (.move (.slot 83 20455)) true)],.call ⟨(.slot 0 20571),(.direct 779 "core::result::impl::from_residual"),[(.move (.slot 84 20455))]⟩ 84 82⟩,
   ⟨83,[.assign (.slot 86 29532) (.use (.copy (.field (.index (.deref (.slot 5 29490) 8836) (.copy 87 827) 8213) (.adt 161 none) 1 109654)) true),.assign (.slot 74 29523) (.aggregate (.tuple) [(.move (.slot 75 1221)),(.move (.slot 86 29532))]),.dead 86,.dead 75,.live 89,.live 90,.live 91,.live 92,.live 93,.live 94,.live 95,.assign (.slot 95 827) (.use (.lit (.uint .usize 1) 827) true),.assign (.slot 96 2098) (.binary .lt (.copy (.slot 95 827)) (.lit (.uint .usize 2) 827))],.check (.move (.slot 96 2098)) true (.bounds (.lit (.uint .usize 2) 827) (.copy (.slot 105 827))) 85 82⟩,
   ⟨84,[.dead 84,.dead 83,.dead 75,.dead 74],.jump 86⟩,
   ⟨85,[.assign (.slot 128 8253) (.use (.copy (.field (.index (.deref (.slot 5 29490) 8836) (.copy 95 827) 8213) (.adt 161 none) 0 27101)) false),.assign (.slot 94 18268) (.ref .shared (.deref (.slot 128 8253) 829) (.lit (.unit) 1353))],.call ⟨(.slot 93 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 94 18268))]⟩ 87 82⟩,
   ⟨86,[.assign (.slot 137 2140) (.discriminant (.slot 76 29527))],.switchInt (.move (.slot 137 2140)) [(1,88)] 88⟩,
   ⟨87,[.dead 94],.call ⟨(.slot 92 29531),(.direct 783 "core::result::impl::map_err"),[(.move (.slot 93 18216)),(.lit (.function 784) 29657)]⟩ 89 82⟩,
   ⟨88,[.dead 80,.assign (.slot 130 2098) (.use (.lit (.bool false) 2098) true),.dead 76,.dead 73],.jump 71⟩,
   ⟨89,[.dead 93],.call ⟨(.slot 91 29527),(.direct 785 "core::result::impl::branch"),[(.move (.slot 92 29531))]⟩ 90 82⟩,
   ⟨90,[.assign (.slot 131 2098) (.use (.lit (.bool true) 2098) true),.dead 92,.assign (.slot 97 2140) (.discriminant (.slot 91 29527))],.switchInt (.move (.slot 97 2140)) [(0,91),(1,92)] 26⟩,
   ⟨91,[.live 100,.assign (.slot 100 1221) (.use (.copy (.field (.slot 91 29527) (.adt 549 (some 0)) 0 1221)) true),.assign (.slot 90 1221) (.use (.copy (.slot 100 1221)) true),.dead 100,.live 101,.live 102,.assign (.slot 102 827) (.use (.lit (.uint .usize 1) 827) true),.assign (.slot 103 2098) (.binary .lt (.copy (.slot 102 827)) (.lit (.uint .usize 2) 827))],.check (.move (.slot 103 2098)) true (.bounds (.lit (.uint .usize 2) 827) (.copy (.slot 113 827))) 94 93⟩,
   ⟨92,[.live 98,.assign (.slot 98 20455) (.use (.move (.field (.slot 91 29527) (.adt 549 (some 1)) 0 20455)) true),.live 99,.assign (.slot 99 20455) (.use (.move (.slot 98 20455)) true)],.call ⟨(.slot 0 20571),(.direct 779 "core::result::impl::from_residual"),[(.move (.slot 99 20455))]⟩ 95 93⟩,
   ⟨94,[.assign (.slot 129 29593) (.use (.copy (.field (.index (.deref (.slot 5 29490) 8836) (.copy 102 827) 8213) (.adt 161 none) 1 109655)) false),.assign (.slot 101 29535) (.ref .shared (.deref (.slot 129 29593) 4591) (.lit (.unit) 1353)),.assign (.slot 89 29534) (.aggregate (.tuple) [(.move (.slot 90 1221)),(.move (.slot 101 29535))]),.dead 101,.dead 90,.assign (.slot 73 29521) (.aggregate (.array 109657 2) [(.move (.slot 74 29523)),(.move (.slot 89 29534))]),.dead 89,.dead 74,.dead 102,.assign (.slot 134 2140) (.discriminant (.slot 91 29527))],.switchInt (.move (.slot 134 2140)) [(1,96)] 96⟩,
   ⟨95,[.dead 99,.dead 98,.dead 90,.dead 89,.dead 74,.assign (.slot 136 2140) (.discriminant (.slot 91 29527))],.switchInt (.move (.slot 136 2140)) [(1,97)] 97⟩,
   ⟨96,[.dead 95,.assign (.slot 131 2098) (.use (.lit (.bool false) 2098) true),.dead 91,.dead 87,.assign (.slot 135 2140) (.discriminant (.slot 76 29527))],.switchInt (.move (.slot 135 2140)) [(1,98)] 98⟩,
   ⟨97,[.dead 95,.assign (.slot 131 2098) (.use (.lit (.bool false) 2098) true),.dead 91,.dead 87],.jump 86⟩,
   ⟨98,[.dead 80,.assign (.slot 130 2098) (.use (.lit (.bool false) 2098) true),.dead 76,.live 104,.live 105,.assign (.slot 105 29536) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 106,.live 107,.live 108,.live 144,.assign (.slot 144 29540) (.aggregate (.array 2167 39) [(.lit (.uint .u8 72) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 66) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 45) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 109) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 120) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 109) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 49) 2167),(.lit (.uint .u8 54) 2167)]),.live 145,.assign (.slot 145 99280) (.ref .shared (.slot 144 29540) (.lit (.unit) 1353)),.assign (.slot 108 29543) (.use (.move (.slot 145 99280)) true),.assign (.slot 107 29542) (.ref .shared (.deref (.slot 108 29543) 29540) (.lit (.unit) 1353)),.assign (.slot 106 19393) (.cast (.unsize 29542 109658 39) (.move (.slot 107 29542))),.dead 107,.live 109,.live 110,.live 111,.live 112,.assign (.slot 112 29584) (.use (.copy (.slot 2 20554)) true),.live 113,.assign (.slot 113 29585) (.use (.copy (.slot 3 19109)) true),.live 114,.assign (.slot 114 29586) (.use (.copy (.slot 4 19110)) true),.live 115,.assign (.slot 115 29589) (.use (.copy (.slot 73 29521)) true),.assign (.slot 111 29583) (.aggregate (.tuple) [(.copy (.global 96 7826)),(.move (.slot 112 29584)),(.move (.slot 113 29585)),(.move (.slot 114 29586)),(.move (.slot 115 29589))]),.dead 115,.dead 114,.dead 113,.dead 112,.assign (.slot 110 29576) (.ref .shared (.slot 111 29583) (.lit (.unit) 1353)),.assign (.slot 109 29569) (.ref .shared (.deref (.slot 110 29576) 109663) (.lit (.unit) 1353))],.call ⟨(.slot 104 1353),(.direct 786 "helper::transcript::impl::append_message"),[(.move (.slot 105 29536)),(.move (.slot 106 19393)),(.move (.slot 109 29569))]⟩ 100 99⟩,
   ⟨100,[.dead 109,.dead 106,.dead 105,.dead 111,.dead 110,.dead 108,.dead 104,.live 116,.live 117,.assign (.slot 117 24221) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 118,.live 119,.assign (.slot 119 28412) (.ref .shared (.deref (.slot 19 7942) 829) (.lit (.unit) 1353))],.call ⟨(.slot 118 827),(.direct 120 "pcs::matrix_weighted::whir::impl::num_vars"),[(.move (.slot 119 28412))]⟩ 102 101⟩,
   ⟨102,[.dead 119,.live 120,.live 121,.assign (.slot 121 18329) (.ref .shared (.deref (.slot 19 7942) 829) (.lit (.unit) 1353))],.call ⟨(.slot 120 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 121 18329))]⟩ 104 103⟩,
   ⟨104,[.dead 121,.live 122,.live 123,.live 124,.live 146,.assign (.slot 146 29540) (.aggregate (.array 2167 39) [(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 109) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 100) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 112) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 100) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 104) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 103) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 115) 2167)]),.live 147,.assign (.slot 147 99287) (.ref .shared (.slot 146 29540) (.lit (.unit) 1353)),.assign (.slot 124 29592) (.use (.move (.slot 147 99287)) true),.assign (.slot 123 29591) (.ref .shared (.deref (.slot 124 29592) 29540) (.lit (.unit) 1353)),.assign (.slot 122 29590) (.cast (.unsize 29591 29727 39) (.move (.slot 123 29591))),.dead 123],.call ⟨(.slot 116 24432),(.direct 585 "snarks::virtual_queries::point"),[(.move (.slot 117 24221)),(.move (.slot 118 827)),(.move (.slot 120 827)),(.move (.slot 122 29590))]⟩ 106 105⟩,
   ⟨106,[.dead 122,.dead 120,.dead 118,.dead 117],.call ⟨(.slot 0 20571),(.direct 787 "core::result::impl::map_err"),[(.move (.slot 116 24432)),(.lit (.function 788) 29739)]⟩ 107 22⟩,
   ⟨107,[.dead 124,.dead 116,.dead 73,.dead 50,.dead 19,.dead 143,.dead 142,.dead 141,.dead 140,.dead 139,.dead 138,.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 103,.dead 97,.dead 96,.dead 88,.dead 82,.dead 81,.dead 60,.dead 44,.dead 37,.dead 29,.dead 21,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 147,.dead 146,.dead 145,.dead 144],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 9 => .result ⟨5,0,18⟩
  | 35 => .result ⟨5,0,70⟩
  | 75 => .call ⟨1,0,150⟩
  | 85 => .call ⟨2,0,170⟩
  | 98 => .visit ⟨3,0,196⟩
  | 104 => .call ⟨4,0,208⟩
  | 107 => .result ⟨5,0,214⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end accBind

namespace helper13
def ullbc : Body :=
  ⟨403,7,[20793,7828,20772,7931,20774,20050,20775,780,2098,28731,2098,827,19992,827,29205,8875,7846,7848,827,7943,827,27565,27569,30015,827,2140,20788,20788,827,2098,827,7946,827,2098,827,7948,827,2098,827,7949,827,2098,30024,30022,28339,30025,28339,30026,30044,30045,30046,8875,8067,26989,780,30068,30069,30115,30113,30119,30123,827,2140,20788,20788,30113,29534,1221,30129,30133,18216,18268,2140,20788,20788,1221,29535,28806,30137,30141,28822,30142,2140,20788,20788,28806,28806,30137,30141,28822,20232,2140,20788,20788,28806,1353,30143,22565,30145,30146,30168,30173,30177,30178,780,780,1221,30129,30133,18216,19326,2140,20788,20788,1221,30180,28806,28806,1353,18293,18294,19327,2098,2098,2098,2098,2098,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,20594,99299],
  [⟨0,[.live 0,.live 25,.live 62,.live 72,.live 82,.live 91,.live 111,.live 119,.live 120,.live 121,.live 122,.live 123,.live 124,.live 125,.live 126,.live 127,.live 128,.live 129,.live 130,.live 131,.live 132,.live 133,.live 134,.live 135,.live 136,.live 137,.live 138,.live 139,.live 140,.live 141,.live 142,.live 143,.live 144,.assign (.slot 124 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 123 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 126 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 125 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 122 2098) (.use (.lit (.bool false) 2098) true),.live 8,.live 9,.assign (.slot 9 28731) (.ref .shared (.deref (.slot 5 20050) 8699) (.copy (.metadata (.slot 5 20050) 827)))],.call ⟨(.slot 8 2098),(.direct 713 "core::slice::impl::is_empty"),[(.move (.slot 9 28731))]⟩ 2 1⟩,
   ⟨2,[],.bool (.move (.slot 8 2098)) 3 4⟩,
   ⟨3,[.dead 9],.jump 5⟩,
   ⟨4,[.dead 9,.live 10,.live 11,.live 12,.assign (.slot 12 19992) (.ref .shared (.deref (.slot 5 20050) 8699) (.copy (.metadata (.slot 5 20050) 827)))],.call ⟨(.slot 11 827),(.direct 406 "core::slice::impl::len"),[(.move (.slot 12 19992))]⟩ 7 6⟩,
   ⟨5,[.live 15,.live 16,.live 17,.assign (.slot 17 7848) (.use (.lit (.text "expected matching non-empty digit slices for virtual-cmux monomial") 3479) true),.assign (.slot 16 7846) (.ref .shared (.deref (.slot 17 7848) 2172) (.copy (.metadata (.slot 17 7848) 827)))],.call ⟨(.slot 15 8875),(.direct 407 "snarks::packed_monomial::error"),[(.move (.slot 16 7846))]⟩ 9 8⟩,
   ⟨7,[.dead 12,.live 13,.live 14,.assign (.slot 14 29205) (.ref .shared (.deref (.slot 6 20775) 8699) (.copy (.metadata (.slot 6 20775) 827)))],.call ⟨(.slot 13 827),(.direct 406 "core::slice::impl::len"),[(.move (.slot 14 29205))]⟩ 11 10⟩,
   ⟨9,[.dead 16,.assign (.slot 0 20793) (.aggregate (.data 356 (some 1)) [(.move (.slot 15 8875))]),.dead 15,.dead 17,.dead 10,.dead 8,.dead 144,.dead 143,.dead 142,.dead 141,.dead 140,.dead 139,.dead 138,.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 111,.dead 91,.dead 82,.dead 72,.dead 62,.dead 25,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 146,.dead 145],.ret⟩,
   ⟨11,[.dead 14,.assign (.slot 10 2098) (.binary .ne (.move (.slot 11 827)) (.move (.slot 13 827)))],.bool (.move (.slot 10 2098)) 12 13⟩,
   ⟨12,[.dead 13,.dead 11],.jump 5⟩,
   ⟨13,[.dead 13,.dead 11,.dead 10,.dead 8,.live 18,.live 19,.assign (.slot 19 7943) (.ref .shared (.deref (.slot 3 7931) 829) (.lit (.unit) 1353))],.call ⟨(.slot 18 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 19 7943))]⟩ 15 14⟩,
   ⟨15,[.dead 19,.live 20,.live 21,.live 22,.live 23,.assign (.slot 23 30015) (.ref .shared (.deref (.slot 2 20772) 8089) (.lit (.unit) 1353)),.live 24,.assign (.slot 24 827) (.use (.copy (.slot 18 827)) true)],.call ⟨(.slot 22 27569),(.direct 804 "snarks::packed_monomial::impl::variables"),[(.move (.slot 23 30015)),(.move (.slot 24 827))]⟩ 17 16⟩,
   ⟨17,[.dead 24,.dead 23],.call ⟨(.slot 21 27565),(.direct 673 "core::result::impl::branch"),[(.move (.slot 22 27569))]⟩ 19 18⟩,
   ⟨19,[.dead 22,.assign (.slot 25 2140) (.discriminant (.slot 21 27565))],.switchInt (.move (.slot 25 2140)) [(0,20),(1,21)] 22⟩,
   ⟨20,[.live 28,.assign (.slot 28 827) (.use (.copy (.field (.slot 21 27565) (.adt 493 (some 0)) 0 827)) true),.assign (.slot 20 827) (.use (.copy (.slot 28 827)) true),.dead 28,.assign (.slot 127 2140) (.discriminant (.slot 21 27565))],.switchInt (.move (.slot 127 2140)) [(1,23)] 23⟩,
   ⟨21,[.live 26,.assign (.slot 26 20788) (.use (.move (.field (.slot 21 27565) (.adt 493 (some 1)) 0 20788)) true),.live 27,.assign (.slot 27 20788) (.use (.move (.slot 26 20788)) true)],.call ⟨(.slot 0 20793),(.direct 805 "core::result::impl::from_residual"),[(.move (.slot 27 20788))]⟩ 25 24⟩,
   ⟨22,[.dead 144,.dead 143,.dead 142,.dead 141,.dead 140,.dead 139,.dead 138,.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 111,.dead 91,.dead 82,.dead 72,.dead 62,.dead 25,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 146,.dead 145],.abort false⟩,
   ⟨23,[.dead 21,.live 29,.live 30,.live 31,.assign (.slot 31 7946) (.ref .shared (.deref (.slot 3 7931) 829) (.lit (.unit) 1353))],.call ⟨(.slot 30 827),(.direct 120 "pcs::matrix_weighted::whir::impl::num_vars"),[(.move (.slot 31 7946))]⟩ 27 26⟩,
   ⟨25,[.dead 27,.dead 26,.assign (.slot 138 2140) (.discriminant (.slot 21 27565))],.switchInt (.move (.slot 138 2140)) [(1,28)] 28⟩,
   ⟨27,[.dead 31,.live 32,.assign (.slot 32 827) (.use (.copy (.slot 20 827)) true),.assign (.slot 29 2098) (.binary .ne (.move (.slot 30 827)) (.move (.slot 32 827)))],.bool (.move (.slot 29 2098)) 29 30⟩,
   ⟨28,[.dead 21],.jump 31⟩,
   ⟨29,[.dead 32,.dead 30],.jump 32⟩,
   ⟨30,[.dead 32,.dead 30,.live 33,.live 34,.live 35,.assign (.slot 119 18293) (.use (.copy (.field (.deref (.slot 4 20774) 8213) (.adt 161 none) 0 18331)) false),.assign (.slot 35 7948) (.ref .shared (.deref (.slot 119 18293) 829) (.lit (.unit) 1353))],.call ⟨(.slot 34 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 35 7948))]⟩ 34 33⟩,
   ⟨31,[.dead 20,.dead 18,.dead 144,.dead 143,.dead 142,.dead 141,.dead 140,.dead 139,.dead 138,.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 111,.dead 91,.dead 82,.dead 72,.dead 62,.dead 25,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 146,.dead 145],.ret⟩,
   ⟨32,[.live 51,.live 52,.live 53,.assign (.slot 53 26989) (.use (.lit (.text "virtual-cmux canonical rotation table shape") 27018) true),.assign (.slot 52 8067) (.ref .shared (.deref (.slot 53 26989) 2172) (.copy (.metadata (.slot 53 26989) 827)))],.call ⟨(.slot 51 8875),(.direct 407 "snarks::packed_monomial::error"),[(.move (.slot 52 8067))]⟩ 36 35⟩,
   ⟨34,[.dead 35,.live 36,.assign (.slot 36 827) (.use (.copy (.slot 18 827)) true),.assign (.slot 33 2098) (.binary .ne (.move (.slot 34 827)) (.move (.slot 36 827)))],.bool (.move (.slot 33 2098)) 37 38⟩,
   ⟨36,[.dead 52,.assign (.slot 0 20793) (.aggregate (.data 356 (some 1)) [(.move (.slot 51 8875))]),.dead 51,.dead 53,.dead 41,.dead 37,.dead 33,.dead 29],.jump 31⟩,
   ⟨37,[.dead 36,.dead 34],.jump 32⟩,
   ⟨38,[.dead 36,.dead 34,.live 37,.live 38,.live 39,.assign (.slot 120 18294) (.use (.copy (.field (.deref (.slot 4 20774) 8213) (.adt 161 none) 0 18335)) false),.assign (.slot 39 7949) (.ref .shared (.deref (.slot 120 18294) 829) (.lit (.unit) 1353))],.call ⟨(.slot 38 827),(.direct 120 "pcs::matrix_weighted::whir::impl::num_vars"),[(.move (.slot 39 7949))]⟩ 40 39⟩,
   ⟨40,[.dead 39,.live 40,.assign (.slot 40 827) (.use (.copy (.slot 20 827)) true),.assign (.slot 37 2098) (.binary .ne (.move (.slot 38 827)) (.move (.slot 40 827)))],.bool (.move (.slot 37 2098)) 41 42⟩,
   ⟨41,[.dead 40,.dead 38],.jump 32⟩,
   ⟨42,[.dead 40,.dead 38,.live 41,.live 42,.live 43,.live 44,.live 45,.assign (.slot 45 30025) (.ref .shared (.deref (.slot 5 20050) 8699) (.copy (.metadata (.slot 5 20050) 827)))],.call ⟨(.slot 44 28339),(.direct 723 "core::slice::impl::iter"),[(.move (.slot 45 30025))]⟩ 44 43⟩,
   ⟨44,[.dead 45,.live 46,.live 47,.assign (.slot 47 30026) (.ref .shared (.deref (.slot 6 20775) 8699) (.copy (.metadata (.slot 6 20775) 827)))],.call ⟨(.slot 46 28339),(.direct 723 "core::slice::impl::iter"),[(.move (.slot 47 30026))]⟩ 46 45⟩,
   ⟨46,[.dead 47],.call ⟨(.slot 43 30022),(.direct 806 "core::iter::traits::iterator::Iterator::chain"),[(.move (.slot 44 28339)),(.move (.slot 46 28339))]⟩ 48 47⟩,
   ⟨48,[.assign (.slot 42 30024) (.ref .twoPhase (.slot 43 30022) (.lit (.unit) 1353)),.dead 46,.dead 44,.live 48,.live 49,.assign (.slot 49 30045) (.ref .shared (.slot 18 827) (.lit (.unit) 1353)),.live 50,.assign (.slot 50 30046) (.ref .shared (.slot 20 827) (.lit (.unit) 1353)),.assign (.slot 48 30044) (.aggregate (.data 554 none) [(.move (.slot 49 30045)),(.move (.slot 50 30046))]),.dead 50,.dead 49],.call ⟨(.slot 41 2098),(.direct 807 "core::iter::traits::iterator::Iterator::any"),[(.move (.slot 42 30024)),(.move (.slot 48 30044))]⟩ 50 49⟩,
   ⟨50,[],.bool (.move (.slot 41 2098)) 51 52⟩,
   ⟨51,[.dead 48,.dead 43,.dead 42],.jump 32⟩,
   ⟨52,[.dead 48,.dead 43,.dead 42,.dead 41,.dead 37,.dead 33,.dead 29,.live 54,.live 55,.live 56,.live 57,.live 58,.live 59,.live 60,.live 61,.assign (.slot 61 827) (.use (.copy (.field (.deref (.slot 2 20772) 8089) (.adt 155 none) 0 827)) true)],.call ⟨(.slot 60 30123),(.direct 808 "snarks::packed_monomial::ntt_table"),[(.move (.slot 61 827))]⟩ 54 53⟩,
   ⟨54,[.dead 61],.call ⟨(.slot 59 30119),(.direct 809 "core::result::impl::branch"),[(.move (.slot 60 30123))]⟩ 55 18⟩,
   ⟨55,[.assign (.slot 125 2098) (.use (.lit (.bool true) 2098) true),.assign (.slot 126 2098) (.use (.lit (.bool true) 2098) true),.dead 60,.assign (.slot 62 2140) (.discriminant (.slot 59 30119))],.switchInt (.move (.slot 62 2140)) [(0,56),(1,57)] 22⟩,
   ⟨56,[.live 65,.assign (.slot 65 30113) (.use (.move (.field (.slot 59 30119) (.adt 557 (some 0)) 0 30113)) true),.assign (.slot 58 30113) (.use (.move (.slot 65 30113)) true),.dead 65,.assign (.slot 57 30115) (.ref .shared (.slot 58 30113) (.lit (.unit) 1353))],.call ⟨(.slot 56 30069),(.direct 810 "alloc::sync::impl::deref"),[(.move (.slot 57 30115))]⟩ 59 58⟩,
   ⟨57,[.live 63,.assign (.slot 63 20788) (.use (.move (.field (.slot 59 30119) (.adt 557 (some 1)) 0 20788)) true),.live 64,.assign (.slot 64 20788) (.use (.move (.slot 63 20788)) true)],.call ⟨(.slot 0 20793),(.direct 805 "core::result::impl::from_residual"),[(.move (.slot 64 20788))]⟩ 61 60⟩,
   ⟨59,[.assign (.slot 55 30068) (.ref .shared (.deref (.slot 56 30069) 30066) (.lit (.unit) 1353)),.dead 57],.call ⟨(.slot 54 780),(.direct 811 "algebra::transformation::concrete::prime64::impl::root"),[(.move (.slot 55 30068))]⟩ 63 58⟩,
   ⟨61,[.dead 64,.dead 63,.dead 57,.dead 55,.assign (.slot 137 2140) (.discriminant (.slot 59 30119))],.switchInt (.move (.slot 137 2140)) [(0,64)] 64⟩,
   ⟨63,[.dead 55],.drop (.slot 58 30113) 1308 65 60⟩,
   ⟨64,[.assign (.slot 125 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 126 2098) (.use (.lit (.bool false) 2098) true),.dead 59,.dead 58,.dead 56],.jump 66⟩,
   ⟨65,[.assign (.slot 128 2140) (.discriminant (.slot 59 30119))],.switchInt (.move (.slot 128 2140)) [(0,67)] 67⟩,
   ⟨66,[.dead 54],.jump 31⟩,
   ⟨67,[.assign (.slot 125 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 126 2098) (.use (.lit (.bool false) 2098) true),.dead 59,.dead 58,.dead 56,.live 66,.live 67,.live 68,.live 69,.live 70,.live 71,.assign (.slot 121 19327) (.use (.copy (.field (.deref (.slot 4 20774) 8213) (.adt 161 none) 0 18365)) false),.assign (.slot 71 18268) (.ref .shared (.deref (.slot 121 19327) 829) (.lit (.unit) 1353))],.call ⟨(.slot 70 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 71 18268))]⟩ 69 68⟩,
   ⟨69,[.dead 71],.call ⟨(.slot 69 30133),(.direct 812 "core::result::impl::map_err"),[(.move (.slot 70 18216)),(.lit (.function 412) 21072)]⟩ 70 18⟩,
   ⟨70,[.dead 70],.call ⟨(.slot 68 30129),(.direct 813 "core::result::impl::branch"),[(.move (.slot 69 30133))]⟩ 71 18⟩,
   ⟨71,[.dead 69,.assign (.slot 72 2140) (.discriminant (.slot 68 30129))],.switchInt (.move (.slot 72 2140)) [(0,72),(1,73)] 22⟩,
   ⟨72,[.live 75,.assign (.slot 75 1221) (.use (.copy (.field (.slot 68 30129) (.adt 559 (some 0)) 0 1221)) true),.assign (.slot 67 1221) (.use (.copy (.slot 75 1221)) true),.dead 75,.live 76,.assign (.slot 76 29535) (.use (.copy (.field (.deref (.slot 4 20774) 8213) (.adt 161 none) 1 109674)) true),.assign (.slot 66 29534) (.aggregate (.tuple) [(.move (.slot 67 1221)),(.move (.slot 76 29535))]),.dead 76,.dead 67,.assign (.slot 129 2140) (.discriminant (.slot 68 30129))],.switchInt (.move (.slot 129 2140)) [(1,74)] 74⟩,
   ⟨73,[.live 73,.assign (.slot 73 20788) (.use (.move (.field (.slot 68 30129) (.adt 559 (some 1)) 0 20788)) true),.live 74,.assign (.slot 74 20788) (.use (.move (.slot 73 20788)) true)],.call ⟨(.slot 0 20793),(.direct 805 "core::result::impl::from_residual"),[(.move (.slot 74 20788))]⟩ 76 75⟩,
   ⟨74,[.dead 68,.live 77,.live 78,.live 79,.live 80,.live 81,.assign (.slot 81 30142) (.ref .shared (.deref (.slot 5 20050) 8699) (.copy (.metadata (.slot 5 20050) 827)))],.call ⟨(.slot 80 28822),(.direct 746 "snarks::packed_oracle::oracle_contexts"),[(.move (.slot 81 30142))]⟩ 78 77⟩,
   ⟨76,[.dead 74,.dead 73,.dead 67,.assign (.slot 136 2140) (.discriminant (.slot 68 30129))],.switchInt (.move (.slot 136 2140)) [(1,79)] 79⟩,
   ⟨78,[.dead 81],.call ⟨(.slot 79 30141),(.direct 814 "core::result::impl::map_err"),[(.move (.slot 80 28822)),(.lit (.function 412) 21072)]⟩ 80 18⟩,
   ⟨79,[.dead 68],.jump 81⟩,
   ⟨80,[.dead 80],.call ⟨(.slot 78 30137),(.direct 815 "core::result::impl::branch"),[(.move (.slot 79 30141))]⟩ 82 18⟩,
   ⟨81,[.dead 66],.jump 66⟩,
   ⟨82,[.dead 79,.assign (.slot 82 2140) (.discriminant (.slot 78 30137))],.switchInt (.move (.slot 82 2140)) [(0,83),(1,84)] 22⟩,
   ⟨83,[.live 85,.assign (.slot 85 28806) (.use (.move (.field (.slot 78 30137) (.adt 561 (some 0)) 0 28806)) true),.assign (.slot 124 2098) (.use (.lit (.bool true) 2098) true),.assign (.slot 77 28806) (.use (.move (.slot 85 28806)) true),.dead 85,.assign (.slot 130 2140) (.discriminant (.slot 78 30137))],.switchInt (.move (.slot 130 2140)) [(0,85)] 85⟩,
   ⟨84,[.live 83,.assign (.slot 83 20788) (.use (.move (.field (.slot 78 30137) (.adt 561 (some 1)) 0 20788)) true),.live 84,.assign (.slot 84 20788) (.use (.move (.slot 83 20788)) true)],.call ⟨(.slot 0 20793),(.direct 805 "core::result::impl::from_residual"),[(.move (.slot 84 20788))]⟩ 87 86⟩,
   ⟨85,[.dead 78,.live 86,.live 87,.live 88,.live 89,.live 90,.assign (.slot 90 20232) (.ref .shared (.deref (.slot 6 20775) 8699) (.copy (.metadata (.slot 6 20775) 827)))],.call ⟨(.slot 89 28822),(.direct 746 "snarks::packed_oracle::oracle_contexts"),[(.move (.slot 90 20232))]⟩ 89 88⟩,
   ⟨87,[.dead 84,.dead 83,.assign (.slot 135 2140) (.discriminant (.slot 78 30137))],.switchInt (.move (.slot 135 2140)) [(0,90)] 90⟩,
   ⟨89,[.dead 90],.call ⟨(.slot 88 30141),(.direct 814 "core::result::impl::map_err"),[(.move (.slot 89 28822)),(.lit (.function 412) 21072)]⟩ 92 88⟩,
   ⟨90,[.dead 78],.jump 93⟩,
   ⟨92,[.dead 89],.call ⟨(.slot 87 30137),(.direct 815 "core::result::impl::branch"),[(.move (.slot 88 30141))]⟩ 95 88⟩,
   ⟨93,[.assign (.slot 124 2098) (.use (.lit (.bool false) 2098) true),.dead 77],.jump 81⟩,
   ⟨95,[.dead 88,.assign (.slot 91 2140) (.discriminant (.slot 87 30137))],.switchInt (.move (.slot 91 2140)) [(0,96),(1,97)] 22⟩,
   ⟨96,[.live 94,.assign (.slot 94 28806) (.use (.move (.field (.slot 87 30137) (.adt 561 (some 0)) 0 28806)) true),.assign (.slot 123 2098) (.use (.lit (.bool true) 2098) true),.assign (.slot 86 28806) (.use (.move (.slot 94 28806)) true),.dead 94,.assign (.slot 131 2140) (.discriminant (.slot 87 30137))],.switchInt (.move (.slot 131 2140)) [(0,98)] 98⟩,
   ⟨97,[.live 92,.assign (.slot 92 20788) (.use (.move (.field (.slot 87 30137) (.adt 561 (some 1)) 0 20788)) true),.live 93,.assign (.slot 93 20788) (.use (.move (.slot 92 20788)) true)],.call ⟨(.slot 0 20793),(.direct 805 "core::result::impl::from_residual"),[(.move (.slot 93 20788))]⟩ 100 99⟩,
   ⟨98,[.dead 87,.live 95,.live 96,.assign (.slot 96 30143) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 97,.live 98,.live 99,.live 145,.assign (.slot 145 20594) (.aggregate (.array 2167 44) [(.lit (.uint .u8 72) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 66) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 45) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 109) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 120) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 109) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 109) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 112) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 100) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 49) 2167),(.lit (.uint .u8 54) 2167)]),.live 146,.assign (.slot 146 99299) (.ref .shared (.slot 145 20594) (.lit (.unit) 1353)),.assign (.slot 99 30146) (.use (.move (.slot 146 99299)) true),.assign (.slot 98 30145) (.ref .shared (.deref (.slot 99 30146) 20594) (.lit (.unit) 1353)),.assign (.slot 97 22565) (.cast (.unsize 30145 30323 44) (.move (.slot 98 30145))),.dead 98,.live 100,.live 101,.live 102,.live 103,.assign (.slot 103 30178) (.use (.copy (.slot 2 20772)) true),.live 104,.assign (.slot 104 780) (.use (.copy (.slot 54 780)) true),.live 105,.assign (.slot 105 780) (.use (.copy (.slot 7 780)) true),.live 106,.live 107,.live 108,.live 109,.live 110,.assign (.slot 110 19326) (.ref .shared (.deref (.slot 3 7931) 829) (.lit (.unit) 1353))],.call ⟨(.slot 109 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 110 19326))]⟩ 102 101⟩,
   ⟨100,[.dead 93,.dead 92,.assign (.slot 134 2140) (.discriminant (.slot 87 30137))],.switchInt (.move (.slot 134 2140)) [(0,103)] 103⟩,
   ⟨102,[.dead 110],.call ⟨(.slot 108 30133),(.direct 812 "core::result::impl::map_err"),[(.move (.slot 109 18216)),(.lit (.function 412) 21072)]⟩ 105 101⟩,
   ⟨103,[.dead 87],.jump 106⟩,
   ⟨105,[.dead 109],.call ⟨(.slot 107 30129),(.direct 813 "core::result::impl::branch"),[(.move (.slot 108 30133))]⟩ 108 101⟩,
   ⟨106,[.assign (.slot 123 2098) (.use (.lit (.bool false) 2098) true),.dead 86],.drop (.slot 77 28806) 1167 93 18⟩,
   ⟨108,[.assign (.slot 122 2098) (.use (.lit (.bool true) 2098) true),.dead 108,.assign (.slot 111 2140) (.discriminant (.slot 107 30129))],.switchInt (.move (.slot 111 2140)) [(0,109),(1,110)] 22⟩,
   ⟨109,[.live 114,.assign (.slot 114 1221) (.use (.copy (.field (.slot 107 30129) (.adt 559 (some 0)) 0 1221)) true),.assign (.slot 106 1221) (.use (.copy (.slot 114 1221)) true),.dead 114,.live 115,.assign (.slot 115 30180) (.use (.copy (.slot 66 29534)) true),.live 116,.assign (.slot 124 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 116 28806) (.use (.move (.slot 77 28806)) true),.live 117,.assign (.slot 123 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 117 28806) (.use (.move (.slot 86 28806)) true),.assign (.slot 102 30177) (.aggregate (.tuple) [(.move (.slot 103 30178)),(.move (.slot 104 780)),(.move (.slot 105 780)),(.move (.slot 106 1221)),(.move (.slot 115 30180)),(.move (.slot 116 28806)),(.move (.slot 117 28806))]),.dead 117,.dead 116,.dead 115,.dead 106,.dead 105,.dead 104,.dead 103,.assign (.slot 101 30173) (.ref .shared (.slot 102 30177) (.lit (.unit) 1353)),.assign (.slot 100 30168) (.ref .shared (.deref (.slot 101 30173) 109678) (.lit (.unit) 1353))],.call ⟨(.slot 95 1353),(.direct 816 "helper::transcript::impl::append_message"),[(.move (.slot 96 30143)),(.move (.slot 97 22565)),(.move (.slot 100 30168))]⟩ 112 111⟩,
   ⟨110,[.live 112,.assign (.slot 112 20788) (.use (.move (.field (.slot 107 30129) (.adt 559 (some 1)) 0 20788)) true),.live 113,.assign (.slot 113 20788) (.use (.move (.slot 112 20788)) true)],.call ⟨(.slot 0 20793),(.direct 805 "core::result::impl::from_residual"),[(.move (.slot 113 20788))]⟩ 114 113⟩,
   ⟨112,[.dead 100,.dead 97,.dead 96],.drop (.slot 102 30177) 1311 116 113⟩,
   ⟨114,[.dead 113,.dead 112,.dead 106,.dead 105,.dead 104,.dead 103,.dead 100,.dead 97,.dead 96,.assign (.slot 133 2140) (.discriminant (.slot 107 30129))],.switchInt (.move (.slot 133 2140)) [(1,117)] 117⟩,
   ⟨116,[.assign (.slot 132 2140) (.discriminant (.slot 107 30129))],.switchInt (.move (.slot 132 2140)) [(1,118)] 118⟩,
   ⟨117,[.assign (.slot 122 2098) (.use (.lit (.bool false) 2098) true),.dead 107,.dead 102,.dead 101,.dead 99,.dead 95],.drop (.slot 86 28806) 1167 106 88⟩,
   ⟨118,[.assign (.slot 122 2098) (.use (.lit (.bool false) 2098) true),.dead 107,.dead 102,.dead 101,.dead 99,.dead 95,.live 118,.assign (.slot 118 1353) (.aggregate (.tuple) []),.assign (.slot 0 20793) (.aggregate (.data 356 (some 0)) [(.move (.slot 118 1353))]),.dead 118,.assign (.slot 123 2098) (.use (.lit (.bool false) 2098) true),.dead 86,.assign (.slot 124 2098) (.use (.lit (.bool false) 2098) true),.dead 77,.dead 66,.dead 54,.dead 20,.dead 18,.dead 144,.dead 143,.dead 142,.dead 141,.dead 140,.dead 139,.dead 138,.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 111,.dead 91,.dead 82,.dead 72,.dead 62,.dead 25,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 146,.dead 145],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 9 => .result ⟨6,0,18⟩
  | 31 => .result ⟨6,0,62⟩
  | 67 => .call ⟨1,0,134⟩
  | 74 => .call ⟨2,0,148⟩
  | 85 => .call ⟨3,0,170⟩
  | 98 => .call ⟨4,0,196⟩
  | 109 => .visit ⟨5,0,218⟩
  | 118 => .result ⟨6,0,236⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end helper13

namespace rotationStep
def ullbc : Body :=
  ⟨470,2,[12524,32343,32286,827,32348,11898,32349,3990,32350,32351,780,1238,32352,28162,32293,827,8089,2095,8096,8104,8108,32353,32354,32355,2140,3056,3056,8096,8214,7949,32357,32358,22882,32359,22547,32360,827,8213,7959,827,2098,31204,32361,29514,11924,827,8771,8779,8783,8796,32362,32363,23360,29790,32364,19387,11934,32366,24051,32367,32368,32369,32370,827,8836,8213,19314,32371,8213,19315,32373,32375,827,827,30165,32376,32377,827,827,32379,32380,32381,32383,827,2140,3056,3056,8771,8214,32400,28339,32402,32403,32404,32410,827,32399,8214,32427,28339,20266,32428,32429,8480,827,827,827,32426,8851,8859,8863,8876,32430,32431,32433,32434,27011,32435,32436,32437,32438,32439,32440,32441,32442,32443,32444,780,32446,32447,32448,32450,827,2140,3056,3056,8851,12413,8771,8851,18340,18341,32451,22500,32452,32453,22429,32454,32455,27054,27055,27056,32456,18366,2098,2140,2140,2140,2140,2140,2140,2140,2140,2140],
  [⟨0,[.live 0,.live 3,.live 4,.live 5,.live 24,.live 40,.live 84,.live 133,.live 140,.live 141,.live 142,.live 143,.live 144,.live 145,.live 146,.live 147,.live 148,.live 149,.live 150,.live 151,.live 152,.live 153,.live 154,.live 155,.live 156,.live 157,.live 158,.live 159,.live 160,.live 161,.live 162,.live 163,.assign (.slot 3 827) (.use (.move (.field (.slot 2 32286) (.tuple 3) 0 827)) false),.assign (.slot 4 32348) (.use (.move (.field (.slot 2 32286) (.tuple 3) 1 32276)) false),.assign (.slot 5 11898) (.use (.move (.field (.slot 2 32286) (.tuple 3) 2 32277)) false),.assign (.slot 154 2098) (.use (.lit (.bool false) 2098) true),.mention (.deref (.slot 4 32348) 109739),.live 6,.assign (.slot 6 32349) (.use (.copy (.field (.deref (.slot 4 32348) 109744) (.tuple 5) 0 109745)) true),.live 7,.assign (.slot 7 3990) (.use (.copy (.field (.deref (.slot 4 32348) 109749) (.tuple 5) 1 109750)) true),.live 8,.assign (.slot 8 32350) (.use (.copy (.field (.deref (.slot 4 32348) 109755) (.tuple 5) 2 109756)) true),.live 9,.assign (.slot 9 32351) (.use (.copy (.field (.deref (.slot 4 32348) 109761) (.tuple 5) 3 109762)) true),.live 10,.assign (.slot 10 780) (.use (.copy (.field (.deref (.slot 4 32348) 109767) (.tuple 5) 4 780)) true),.live 11,.live 12,.live 13,.live 14,.assign (.slot 14 32293) (.ref .shared (.deref (.slot 8 32350) 11957) (.lit (.unit) 1353)),.live 15,.assign (.slot 15 827) (.use (.copy (.slot 3 827)) true)],.call ⟨(.slot 13 28162),(.direct 924 "alloc::vec::impl::index"),[(.move (.slot 14 32293)),(.move (.slot 15 827))]⟩ 2 1⟩,
   ⟨2,[.assign (.slot 12 32352) (.ref .shared (.deref (.slot 13 28162) 8078) (.lit (.unit) 1353)),.dead 15,.dead 14],.call ⟨(.slot 11 1238),(.direct 100 "snarks::packed_pbs::canonical::impl::borrowed"),[(.move (.slot 12 32352))]⟩ 4 3⟩,
   ⟨4,[.dead 12,.dead 13,.live 18,.live 19,.live 20,.live 21,.assign (.slot 21 32353) (.ref .shared (.deref (.slot 7 3990) 3988) (.lit (.unit) 1353)),.live 22,.live 23,.assign (.slot 23 32355) (.ref .shared (.slot 11 1238) (.lit (.unit) 1353)),.assign (.slot 22 32354) (.ref .shared (.deref (.slot 23 32355) 1238) (.lit (.unit) 1353))],.call ⟨(.slot 20 8108),(.direct 101 "snarks::packed_pbs::public_inputs"),[(.move (.slot 21 32353)),(.move (.slot 22 32354))]⟩ 6 5⟩,
   ⟨6,[.dead 22,.dead 21],.call ⟨(.slot 19 8104),(.direct 102 "core::result::impl::branch"),[(.move (.slot 20 8108))]⟩ 8 7⟩,
   ⟨8,[.dead 20,.assign (.slot 24 2140) (.discriminant (.slot 19 8104))],.switchInt (.move (.slot 24 2140)) [(0,9),(1,10)] 11⟩,
   ⟨9,[.live 27,.assign (.slot 27 8096) (.use (.move (.field (.slot 19 8104) (.adt 156 (some 0)) 0 8096)) true),.assign (.slot 18 8096) (.use (.move (.slot 27 8096)) true),.dead 27,.live 16,.assign (.slot 16 8089) (.use (.move (.field (.slot 18 8096) (.tuple 2) 0 8089)) true),.live 17,.assign (.slot 17 2095) (.use (.move (.field (.slot 18 8096) (.tuple 2) 1 2095)) true),.assign (.slot 155 2140) (.discriminant (.slot 19 8104))],.switchInt (.move (.slot 155 2140)) [(0,12)] 12⟩,
   ⟨10,[.live 25,.assign (.slot 25 3056) (.use (.move (.field (.slot 19 8104) (.adt 156 (some 1)) 0 3056)) true),.live 26,.assign (.slot 26 3056) (.use (.move (.slot 25 3056)) true)],.call ⟨(.slot 0 12524),(.direct 925 "core::result::impl::from_residual"),[(.move (.slot 26 3056))]⟩ 14 13⟩,
   ⟨11,[.dead 163,.dead 162,.dead 161,.dead 160,.dead 159,.dead 158,.dead 157,.dead 156,.dead 155,.dead 154,.dead 153,.dead 152,.dead 151,.dead 150,.dead 149,.dead 148,.dead 147,.dead 146,.dead 145,.dead 144,.dead 143,.dead 142,.dead 141,.dead 140,.dead 133,.dead 84,.dead 40,.dead 24,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨12,[.dead 23,.dead 19,.dead 18,.live 28,.live 29,.assign (.slot 140 18340) (.use (.copy (.field (.deref (.slot 6 32349) 3236) (.adt 48 none) 0 109768)) false),.assign (.slot 29 7949) (.ref .shared (.deref (.slot 140 18340) 829) (.lit (.unit) 1353)),.live 30,.live 31,.live 32,.live 33,.live 34,.live 35,.assign (.slot 35 32360) (.ref .shared (.field (.deref (.slot 5 11898) 3710) (.adt 51 none) 1 11823) (.lit (.unit) 1353)),.live 36,.assign (.slot 36 827) (.use (.copy (.slot 3 827)) true)],.call ⟨(.slot 34 22547),(.direct 166 "alloc::vec::impl::index"),[(.move (.slot 35 32360)),(.move (.slot 36 827))]⟩ 16 15⟩,
   ⟨14,[.dead 26,.dead 25,.assign (.slot 160 2140) (.discriminant (.slot 19 8104))],.switchInt (.move (.slot 160 2140)) [(0,17)] 17⟩,
   ⟨16,[.dead 36,.dead 35,.assign (.slot 33 32359) (.ref .shared (.deref (.slot 34 22547) 4891) (.lit (.unit) 1353)),.assign (.slot 32 22882) (.ref .shared (.deref (.slot 33 32359) 4891) (.lit (.unit) 1353))],.call ⟨(.slot 31 32358),(.direct 108 "alloc::vec::impl::deref"),[(.move (.slot 32 22882))]⟩ 20 15⟩,
   ⟨17,[.dead 23,.dead 19,.dead 18],.jump 21⟩,
   ⟨20,[.assign (.slot 30 32357) (.ref .shared (.deref (.slot 31 32358) 8219) (.copy (.metadata (.slot 31 32358) 827))),.dead 32],.call ⟨(.slot 28 8214),(.direct 109 "snarks::packed_pbs::canonical::public"),[(.move (.slot 29 7949)),(.move (.slot 30 32357))]⟩ 23 15⟩,
   ⟨21,[.dead 11,.dead 10,.dead 9,.dead 8,.dead 7,.dead 6,.dead 163,.dead 162,.dead 161,.dead 160,.dead 159,.dead 158,.dead 157,.dead 156,.dead 155,.dead 154,.dead 153,.dead 152,.dead 151,.dead 150,.dead 149,.dead 148,.dead 147,.dead 146,.dead 145,.dead 144,.dead 143,.dead 142,.dead 141,.dead 140,.dead 133,.dead 84,.dead 40,.dead 24,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨23,[.dead 30,.dead 29,.dead 34,.dead 33,.dead 31,.live 37,.live 38,.live 39,.assign (.slot 39 827) (.use (.lit (.uint .usize 0) 827) true),.assign (.slot 40 2098) (.binary .lt (.copy (.slot 39 827)) (.lit (.uint .usize 4) 827))],.check (.move (.slot 40 2098)) true (.bounds (.lit (.uint .usize 4) 827) (.copy (.slot 40 827))) 25 24⟩,
   ⟨25,[.assign (.slot 141 18341) (.use (.copy (.index (.field (.deref (.slot 6 32349) 3236) (.adt 48 none) 6 109769) (.copy 39 827) 109770)) false),.assign (.slot 38 7959) (.ref .shared (.deref (.slot 141 18341) 829) (.lit (.unit) 1353)),.live 41,.live 42,.live 43,.live 44,.assign (.slot 44 11924) (.ref .shared (.field (.deref (.slot 5 11898) 3710) (.adt 51 none) 2 4891) (.lit (.unit) 1353)),.live 45,.assign (.slot 45 827) (.use (.copy (.slot 3 827)) true)],.call ⟨(.slot 43 29514),(.direct 926 "alloc::vec::impl::index"),[(.move (.slot 44 11924)),(.move (.slot 45 827))]⟩ 27 24⟩,
   ⟨27,[.dead 45,.dead 44,.assign (.slot 42 32361) (.ref .shared (.deref (.slot 43 29514) 4591) (.lit (.unit) 1353)),.assign (.slot 41 31204) (.ref .shared (.deref (.slot 42 32361) 4591) (.lit (.unit) 1353)),.assign (.slot 37 8213) (.aggregate (.data 161 none) [(.move (.slot 38 7959)),(.move (.slot 41 31204))]),.dead 41,.dead 38,.dead 42,.dead 39,.live 46,.live 47,.live 48,.live 49,.live 50,.live 51,.assign (.slot 142 32451) (.use (.copy (.field (.deref (.slot 1 32343) 22279) (.adt 236 none) 0 109771)) false),.assign (.slot 51 32363) (.ref .exclusive (.deref (.slot 142 32451) 3173) (.lit (.unit) 1353)),.assign (.slot 50 32362) (.ref .twoPhase (.deref (.slot 51 32363) 3173) (.lit (.unit) 1353)),.live 52,.assign (.slot 52 23360) (.ref .shared (.deref (.slot 9 32351) 8806) (.lit (.unit) 1353)),.live 53,.live 54,.live 55,.live 56,.assign (.slot 56 11934) (.ref .shared (.slot 17 2095) (.lit (.unit) 1353)),.assign (.slot 55 19387) (.ref .shared (.deref (.slot 56 11934) 2095) (.lit (.unit) 1353))],.call ⟨(.slot 54 32364),(.direct 84 "alloc::vec::impl::deref"),[(.move (.slot 55 19387))]⟩ 28 24⟩,
   ⟨28,[.assign (.slot 53 29790) (.ref .shared (.deref (.slot 54 32364) 2201) (.copy (.metadata (.slot 54 32364) 827))),.dead 55,.live 57,.live 58,.live 59,.live 60,.live 61,.live 62,.assign (.slot 62 32370) (.ref .shared (.field (.deref (.slot 5 11898) 3710) (.adt 51 none) 3 4658) (.lit (.unit) 1353)),.live 63,.assign (.slot 63 827) (.use (.copy (.slot 3 827)) true)],.call ⟨(.slot 61 32369),(.direct 170 "alloc::vec::impl::index"),[(.move (.slot 62 32370)),(.move (.slot 63 827))]⟩ 29 24⟩,
   ⟨29,[.dead 63,.dead 62,.assign (.slot 60 32368) (.ref .shared (.deref (.slot 61 32369) 2095) (.lit (.unit) 1353)),.assign (.slot 59 32367) (.ref .shared (.deref (.slot 60 32368) 2095) (.lit (.unit) 1353))],.call ⟨(.slot 58 24051),(.direct 84 "alloc::vec::impl::deref"),[(.move (.slot 59 32367))]⟩ 30 24⟩,
   ⟨30,[.assign (.slot 57 32366) (.ref .shared (.deref (.slot 58 24051) 2201) (.copy (.metadata (.slot 58 24051) 827))),.dead 59,.live 64,.live 65,.live 66,.assign (.slot 143 22500) (.use (.copy (.field (.slot 37 8213) (.adt 161 none) 0 18666)) false),.assign (.slot 66 19314) (.ref .shared (.deref (.slot 143 22500) 829) (.lit (.unit) 1353)),.live 67,.assign (.slot 144 32452) (.use (.copy (.field (.slot 37 8213) (.adt 161 none) 1 109772)) false),.assign (.slot 67 32371) (.ref .shared (.deref (.slot 144 32452) 4591) (.lit (.unit) 1353)),.assign (.slot 65 8213) (.aggregate (.data 161 none) [(.move (.slot 66 19314)),(.move (.slot 67 32371))]),.dead 67,.dead 66,.live 68,.live 69,.live 70,.live 71,.assign (.slot 71 32375) (.ref .shared (.slot 28 8214) (.lit (.unit) 1353)),.live 72,.live 73,.assign (.slot 145 32453) (.use (.copy (.field (.deref (.slot 1 32343) 22279) (.adt 236 none) 1 109773)) false),.assign (.slot 73 827) (.use (.copy (.deref (.slot 145 32453) 827)) true),.assign (.slot 72 827) (.binary .wrapMul (.lit (.uint .usize 2) 827) (.move (.slot 73 827))),.dead 73],.call ⟨(.slot 70 32373),(.direct 115 "alloc::vec::impl::index"),[(.move (.slot 71 32375)),(.move (.slot 72 827))]⟩ 31 24⟩,
   ⟨31,[.dead 72,.dead 71,.assign (.slot 146 22429) (.use (.copy (.field (.deref (.slot 70 32373) 8213) (.adt 161 none) 0 27147)) false),.assign (.slot 69 19315) (.ref .shared (.deref (.slot 146 22429) 829) (.lit (.unit) 1353)),.live 74,.live 75,.live 76,.assign (.slot 76 32377) (.ref .shared (.slot 28 8214) (.lit (.unit) 1353)),.live 77,.live 78,.assign (.slot 147 32454) (.use (.copy (.field (.deref (.slot 1 32343) 22279) (.adt 236 none) 1 32653)) false),.assign (.slot 78 827) (.use (.copy (.deref (.slot 147 32454) 827)) true),.assign (.slot 77 827) (.binary .wrapMul (.lit (.uint .usize 2) 827) (.move (.slot 78 827))),.dead 78],.call ⟨(.slot 75 32376),(.direct 115 "alloc::vec::impl::index"),[(.move (.slot 76 32377)),(.move (.slot 77 827))]⟩ 32 24⟩,
   ⟨32,[.dead 77,.dead 76,.assign (.slot 148 32455) (.use (.copy (.field (.deref (.slot 75 32376) 8213) (.adt 161 none) 1 109774)) false),.assign (.slot 74 30165) (.ref .shared (.deref (.slot 148 32455) 4591) (.lit (.unit) 1353)),.assign (.slot 68 8213) (.aggregate (.data 161 none) [(.move (.slot 69 19315)),(.move (.slot 74 30165))]),.dead 74,.dead 69,.assign (.slot 64 8836) (.aggregate (.array 8213 2) [(.move (.slot 65 8213)),(.move (.slot 68 8213))]),.dead 68,.dead 65,.live 79,.live 80,.live 81,.live 82,.assign (.slot 82 32383) (.ref .shared (.field (.deref (.slot 5 11898) 3710) (.adt 51 none) 6 11857) (.lit (.unit) 1353)),.live 83,.assign (.slot 83 827) (.use (.copy (.slot 3 827)) true)],.call ⟨(.slot 81 32381),(.direct 927 "alloc::vec::impl::index"),[(.move (.slot 82 32383)),(.move (.slot 83 827))]⟩ 33 24⟩,
   ⟨33,[.dead 83,.dead 82,.assign (.slot 80 32380) (.ref .shared (.deref (.slot 81 32381) 5209) (.lit (.unit) 1353)),.assign (.slot 79 32379) (.ref .shared (.deref (.slot 80 32380) 5209) (.lit (.unit) 1353))],.call ⟨(.slot 49 8796),(.direct 133 "snarks::packed_accumulator::verify_virtual_cmux_deferred"),[(.move (.slot 50 32362)),(.move (.slot 52 23360)),(.move (.slot 53 29790)),(.move (.slot 57 32366)),(.move (.slot 64 8836)),(.move (.slot 79 32379))]⟩ 34 24⟩,
   ⟨34,[.dead 79,.dead 64,.dead 57,.dead 53,.dead 52,.dead 50],.call ⟨(.slot 48 8783),(.direct 134 "core::result::impl::map_err"),[(.move (.slot 49 8796)),(.lit (.function 131) 11337)]⟩ 35 24⟩,
   ⟨35,[.dead 49],.call ⟨(.slot 47 8779),(.direct 135 "core::result::impl::branch"),[(.move (.slot 48 8783))]⟩ 36 24⟩,
   ⟨36,[.dead 48,.assign (.slot 84 2140) (.discriminant (.slot 47 8779))],.switchInt (.move (.slot 84 2140)) [(0,37),(1,38)] 11⟩,
   ⟨37,[.live 87,.assign (.slot 87 8771) (.use (.move (.field (.slot 47 8779) (.adt 182 (some 0)) 0 8771)) true),.assign (.slot 154 2098) (.use (.lit (.bool true) 2098) true),.assign (.slot 46 8771) (.use (.move (.slot 87 8771)) true),.dead 87,.assign (.slot 156 2140) (.discriminant (.slot 47 8779))],.switchInt (.move (.slot 156 2140)) [(0,39)] 39⟩,
   ⟨38,[.live 85,.assign (.slot 85 3056) (.use (.move (.field (.slot 47 8779) (.adt 182 (some 1)) 0 3056)) true),.live 86,.assign (.slot 86 3056) (.use (.move (.slot 85 3056)) true)],.call ⟨(.slot 0 12524),(.direct 925 "core::result::impl::from_residual"),[(.move (.slot 86 3056))]⟩ 41 40⟩,
   ⟨39,[.dead 81,.dead 80,.dead 75,.dead 70,.dead 61,.dead 60,.dead 58,.dead 56,.dead 54,.dead 51,.dead 47,.live 88,.live 89,.live 90,.live 91,.live 92,.live 93,.assign (.slot 93 32404) (.ref .shared (.slot 28 8214) (.lit (.unit) 1353)),.live 94,.live 95,.assign (.slot 149 27054) (.use (.copy (.field (.deref (.slot 1 32343) 22279) (.adt 236 none) 1 32655)) false),.assign (.slot 95 827) (.use (.copy (.deref (.slot 149 27054) 827)) true),.assign (.slot 94 32410) (.aggregate (.data 616 none) [(.move (.slot 95 827))]),.dead 95],.call ⟨(.slot 92 32403),(.direct 928 "alloc::vec::impl::index"),[(.move (.slot 93 32404)),(.move (.slot 94 32410))]⟩ 43 42⟩,
   ⟨41,[.dead 86,.dead 85,.assign (.slot 159 2140) (.discriminant (.slot 47 8779))],.switchInt (.move (.slot 159 2140)) [(0,44)] 44⟩,
   ⟨43,[.assign (.slot 91 32402) (.ref .shared (.deref (.slot 92 32403) 8699) (.copy (.metadata (.slot 92 32403) 827))),.dead 94,.dead 93],.call ⟨(.slot 90 28339),(.direct 723 "core::slice::impl::iter"),[(.move (.slot 91 32402))]⟩ 46 42⟩,
   ⟨44,[.dead 81,.dead 80,.dead 75,.dead 70,.dead 61,.dead 60,.dead 58,.dead 56,.dead 54,.dead 51,.dead 47],.jump 47⟩,
   ⟨46,[.dead 91,.live 96,.assign (.slot 96 32399) (.aggregate (.data 615 none) [])],.call ⟨(.slot 89 32400),(.direct 929 "core::iter::traits::iterator::Iterator::map"),[(.move (.slot 90 28339)),(.move (.slot 96 32399))]⟩ 49 42⟩,
   ⟨47,[.assign (.slot 154 2098) (.use (.lit (.bool false) 2098) true),.dead 46,.dead 43,.dead 37],.drop (.slot 28 8214) 354 50 15⟩,
   ⟨49,[.dead 96,.dead 90],.call ⟨(.slot 88 8214),(.direct 930 "core::iter::traits::iterator::Iterator::collect"),[(.move (.slot 89 32400))]⟩ 51 42⟩,
   ⟨50,[.dead 28],.drop (.slot 17 2095) 344 52 18⟩,
   ⟨51,[.dead 89,.dead 92,.live 97,.live 98,.live 99,.live 100,.live 101,.live 102,.assign (.slot 102 32429) (.ref .shared (.slot 28 8214) (.lit (.unit) 1353)),.live 103,.live 104,.assign (.slot 150 27055) (.use (.copy (.field (.deref (.slot 1 32343) 22279) (.adt 236 none) 1 109775)) false),.assign (.slot 104 827) (.use (.copy (.deref (.slot 150 27055) 827)) true),.live 105,.live 106,.assign (.slot 151 27056) (.use (.copy (.field (.deref (.slot 1 32343) 22279) (.adt 236 none) 1 32657)) false),.assign (.slot 106 827) (.use (.copy (.deref (.slot 151 27056) 827)) true),.assign (.slot 105 827) (.binary .wrapMul (.lit (.uint .usize 2) 827) (.move (.slot 106 827))),.dead 106,.assign (.slot 103 8480) (.aggregate (.data 169 none) [(.move (.slot 104 827)),(.move (.slot 105 827))]),.dead 105,.dead 104],.call ⟨(.slot 101 32428),(.direct 931 "alloc::vec::impl::index"),[(.move (.slot 102 32429)),(.move (.slot 103 8480))]⟩ 54 53⟩,
   ⟨52,[.dead 17],.drop (.slot 16 8089) 347 55 7⟩,
   ⟨54,[.assign (.slot 100 20266) (.ref .shared (.deref (.slot 101 32428) 8699) (.copy (.metadata (.slot 101 32428) 827))),.dead 103,.dead 102],.call ⟨(.slot 99 28339),(.direct 723 "core::slice::impl::iter"),[(.move (.slot 100 20266))]⟩ 57 53⟩,
   ⟨55,[.dead 16],.jump 21⟩,
   ⟨57,[.dead 100,.live 107,.assign (.slot 107 32426) (.aggregate (.data 618 none) [])],.call ⟨(.slot 98 32427),(.direct 932 "core::iter::traits::iterator::Iterator::map"),[(.move (.slot 99 28339)),(.move (.slot 107 32426))]⟩ 58 53⟩,
   ⟨58,[.dead 107,.dead 99],.call ⟨(.slot 97 8214),(.direct 933 "core::iter::traits::iterator::Iterator::collect"),[(.move (.slot 98 32427))]⟩ 59 53⟩,
   ⟨59,[.dead 98,.dead 101,.live 108,.live 109,.live 110,.live 111,.live 112,.live 113,.assign (.slot 152 32456) (.use (.copy (.field (.deref (.slot 1 32343) 22279) (.adt 236 none) 0 109776)) false),.assign (.slot 113 32431) (.ref .exclusive (.deref (.slot 152 32456) 3173) (.lit (.unit) 1353)),.assign (.slot 112 32430) (.ref .twoPhase (.deref (.slot 113 32431) 3173) (.lit (.unit) 1353)),.live 114,.live 115,.assign (.slot 115 32434) (.ref .shared (.slot 16 8089) (.lit (.unit) 1353)),.assign (.slot 114 32433) (.ref .shared (.deref (.slot 115 32434) 8089) (.lit (.unit) 1353)),.live 116,.assign (.slot 153 18366) (.use (.copy (.field (.deref (.slot 6 32349) 3236) (.adt 48 none) 7 109777)) false),.assign (.slot 116 27011) (.ref .shared (.deref (.slot 153 18366) 829) (.lit (.unit) 1353)),.live 117,.live 118,.assign (.slot 118 32436) (.ref .shared (.slot 37 8213) (.lit (.unit) 1353)),.assign (.slot 117 32435) (.ref .shared (.deref (.slot 118 32436) 8213) (.lit (.unit) 1353)),.live 119,.live 120,.live 121,.live 122,.assign (.slot 122 32440) (.ref .shared (.slot 88 8214) (.lit (.unit) 1353)),.assign (.slot 121 32439) (.ref .shared (.deref (.slot 122 32440) 8214) (.lit (.unit) 1353))],.call ⟨(.slot 120 32438),(.direct 122 "alloc::vec::impl::deref"),[(.move (.slot 121 32439))]⟩ 61 60⟩,
   ⟨61,[.assign (.slot 119 32437) (.ref .shared (.deref (.slot 120 32438) 8699) (.copy (.metadata (.slot 120 32438) 827))),.dead 121,.live 123,.live 124,.live 125,.live 126,.assign (.slot 126 32444) (.ref .shared (.slot 97 8214) (.lit (.unit) 1353)),.assign (.slot 125 32443) (.ref .shared (.deref (.slot 126 32444) 8214) (.lit (.unit) 1353))],.call ⟨(.slot 124 32442),(.direct 122 "alloc::vec::impl::deref"),[(.move (.slot 125 32443))]⟩ 63 60⟩,
   ⟨63,[.assign (.slot 123 32441) (.ref .shared (.deref (.slot 124 32442) 8699) (.copy (.metadata (.slot 124 32442) 827))),.dead 125,.live 127,.assign (.slot 127 780) (.use (.copy (.slot 10 780)) true),.live 128,.live 129,.live 130,.live 131,.assign (.slot 131 32450) (.ref .shared (.field (.deref (.slot 5 11898) 3710) (.adt 51 none) 7 11863) (.lit (.unit) 1353)),.live 132,.assign (.slot 132 827) (.use (.copy (.slot 3 827)) true)],.call ⟨(.slot 130 32448),(.direct 934 "alloc::vec::impl::index"),[(.move (.slot 131 32450)),(.move (.slot 132 827))]⟩ 64 60⟩,
   ⟨64,[.dead 132,.dead 131,.assign (.slot 129 32447) (.ref .shared (.deref (.slot 130 32448) 5314) (.lit (.unit) 1353)),.assign (.slot 128 32446) (.ref .shared (.deref (.slot 129 32447) 5314) (.lit (.unit) 1353))],.call ⟨(.slot 111 8876),(.direct 136 "snarks::packed_monomial::canonical::verify_virtual_cmux_deferred"),[(.move (.slot 112 32430)),(.move (.slot 114 32433)),(.move (.slot 116 27011)),(.move (.slot 117 32435)),(.move (.slot 119 32437)),(.move (.slot 123 32441)),(.move (.slot 127 780)),(.move (.slot 128 32446))]⟩ 65 60⟩,
   ⟨65,[.dead 128,.dead 127,.dead 123,.dead 119,.dead 117,.dead 116,.dead 114,.dead 112],.call ⟨(.slot 110 8863),(.direct 137 "core::result::impl::map_err"),[(.move (.slot 111 8876)),(.lit (.function 138) 11469)]⟩ 66 60⟩,
   ⟨66,[.dead 111],.call ⟨(.slot 109 8859),(.direct 139 "core::result::impl::branch"),[(.move (.slot 110 8863))]⟩ 67 60⟩,
   ⟨67,[.dead 110,.assign (.slot 133 2140) (.discriminant (.slot 109 8859))],.switchInt (.move (.slot 133 2140)) [(0,68),(1,69)] 11⟩,
   ⟨68,[.live 136,.assign (.slot 136 8851) (.use (.move (.field (.slot 109 8859) (.adt 190 (some 0)) 0 8851)) true),.assign (.slot 108 8851) (.use (.move (.slot 136 8851)) true),.dead 136,.assign (.slot 157 2140) (.discriminant (.slot 109 8859))],.switchInt (.move (.slot 157 2140)) [(0,70)] 70⟩,
   ⟨69,[.live 134,.assign (.slot 134 3056) (.use (.move (.field (.slot 109 8859) (.adt 190 (some 1)) 0 3056)) true),.live 135,.assign (.slot 135 3056) (.use (.move (.slot 134 3056)) true)],.call ⟨(.slot 0 12524),(.direct 925 "core::result::impl::from_residual"),[(.move (.slot 135 3056))]⟩ 72 71⟩,
   ⟨70,[.dead 130,.dead 129,.dead 126,.dead 124,.dead 122,.dead 120,.dead 118,.dead 115,.dead 113,.dead 109,.live 137,.live 138,.assign (.slot 154 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 138 8771) (.use (.move (.slot 46 8771)) true),.live 139,.assign (.slot 139 8851) (.use (.move (.slot 108 8851)) true),.assign (.slot 137 12413) (.aggregate (.tuple) [(.move (.slot 138 8771)),(.move (.slot 139 8851))]),.dead 139,.dead 138,.assign (.slot 0 12524) (.aggregate (.data 237 (some 0)) [(.move (.slot 137 12413))]),.dead 137,.dead 108],.drop (.slot 97 8214) 354 73 53⟩,
   ⟨72,[.dead 135,.dead 134,.assign (.slot 158 2140) (.discriminant (.slot 109 8859))],.switchInt (.move (.slot 158 2140)) [(0,74)] 74⟩,
   ⟨73,[.dead 97],.drop (.slot 88 8214) 354 75 42⟩,
   ⟨74,[.dead 130,.dead 129,.dead 126,.dead 124,.dead 122,.dead 120,.dead 118,.dead 115,.dead 113,.dead 109,.dead 108],.drop (.slot 97 8214) 354 76 53⟩,
   ⟨75,[.dead 88,.assign (.slot 154 2098) (.use (.lit (.bool false) 2098) true),.dead 46,.dead 43,.dead 37],.drop (.slot 28 8214) 354 77 15⟩,
   ⟨76,[.dead 97],.drop (.slot 88 8214) 354 78 42⟩,
   ⟨77,[.dead 28],.drop (.slot 17 2095) 344 79 18⟩,
   ⟨78,[.dead 88],.drop (.slot 46 8771) 402 47 24⟩,
   ⟨79,[.dead 17],.drop (.slot 16 8089) 347 80 7⟩,
   ⟨80,[.dead 16,.dead 11,.dead 10,.dead 9,.dead 8,.dead 7,.dead 6,.dead 163,.dead 162,.dead 161,.dead 160,.dead 159,.dead 158,.dead 157,.dead 156,.dead 155,.dead 154,.dead 153,.dead 152,.dead 151,.dead 150,.dead 149,.dead 148,.dead 147,.dead 146,.dead 145,.dead 144,.dead 143,.dead 142,.dead 141,.dead 140,.dead 133,.dead 84,.dead 40,.dead 24,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 2 => .visit ⟨3,0,4⟩
  | 4 => .call ⟨4,0,8⟩
  | 21 => .result ⟨5,0,42⟩
  | 33 => .call ⟨1,0,66⟩
  | 64 => .call ⟨2,0,128⟩
  | 80 => .result ⟨5,0,160⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end rotationStep

namespace matrixPoint
def ullbc : Body :=
  ⟨585,4,[24432,7828,827,827,7830,8617,827,827,2098,827,827,2095,22596,22597,827,1353,42339,8616,42343,24450,16256,16257,30581,19119,2140,40144,40144,8616,8617,2098,2098,2140,2140,2140],
  [⟨0,[.live 0,.live 24,.live 29,.live 30,.live 31,.live 32,.live 33,.assign (.slot 30 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 29 2098) (.use (.lit (.bool false) 2098) true),.live 5,.live 6,.assign (.slot 6 827) (.use (.copy (.slot 2 827)) true)],.call ⟨(.slot 5 8617),(.direct 603 "alloc::vec::impl::with_capacity"),[(.move (.slot 6 827))]⟩ 2 1⟩,
   ⟨2,[.dead 6,.live 7,.assign (.slot 7 827) (.use (.lit (.uint .usize 0) 827) true)],.jump 3⟩,
   ⟨3,[.live 8,.live 9,.assign (.slot 9 827) (.use (.copy (.slot 7 827)) true),.live 10,.assign (.slot 10 827) (.use (.copy (.slot 2 827)) true),.assign (.slot 8 2098) (.binary .lt (.move (.slot 9 827)) (.move (.slot 10 827)))],.bool (.move (.slot 8 2098)) 4 5⟩,
   ⟨4,[.dead 10,.dead 9,.live 11,.live 12,.assign (.slot 12 22596) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 13,.assign (.slot 13 22597) (.use (.copy (.slot 4 7830)) true),.live 14,.assign (.slot 14 827) (.use (.copy (.slot 3 827)) true)],.call ⟨(.slot 11 2095),(.direct 489 "helper::transcript::impl::get_vec_challenge"),[(.move (.slot 12 22596)),(.move (.slot 13 22597)),(.move (.slot 14 827))]⟩ 7 6⟩,
   ⟨5,[.dead 10,.dead 9,.dead 8,.live 28,.assign (.slot 28 8617) (.use (.move (.slot 5 8617)) true),.assign (.slot 0 24432) (.aggregate (.data 424 (some 0)) [(.move (.slot 28 8617))]),.dead 28,.dead 7,.dead 5,.dead 33,.dead 32,.dead 31,.dead 30,.dead 29,.dead 24,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨7,[.dead 14,.dead 13,.dead 12,.live 15,.live 16,.assign (.slot 16 42339) (.ref .twoPhase (.slot 5 8617) (.lit (.unit) 1353)),.live 17,.live 18,.live 19,.live 20,.live 21,.live 22,.live 23,.assign (.slot 23 19119) (.ref .shared (.slot 11 2095) (.lit (.unit) 1353)),.assign (.slot 22 30581) (.ref .shared (.deref (.slot 23 19119) 2095) (.lit (.unit) 1353))],.call ⟨(.slot 21 16257),(.direct 84 "alloc::vec::impl::deref"),[(.move (.slot 22 30581))]⟩ 11 10⟩,
   ⟨11,[.assign (.slot 20 16256) (.ref .shared (.deref (.slot 21 16257) 2201) (.copy (.metadata (.slot 21 16257) 827))),.dead 22],.call ⟨(.slot 19 24450),(.direct 588 "sumcheck::packed::challenge_pair"),[(.move (.slot 20 16256))]⟩ 13 10⟩,
   ⟨13,[.dead 20],.call ⟨(.slot 18 42343),(.direct 1068 "core::result::impl::branch"),[(.move (.slot 19 24450))]⟩ 14 10⟩,
   ⟨14,[.assign (.slot 29 2098) (.use (.lit (.bool true) 2098) true),.assign (.slot 30 2098) (.use (.lit (.bool true) 2098) true),.dead 19,.assign (.slot 24 2140) (.discriminant (.slot 18 42343))],.switchInt (.move (.slot 24 2140)) [(0,15),(1,16)] 17⟩,
   ⟨15,[.live 27,.assign (.slot 27 8616) (.use (.move (.field (.slot 18 42343) (.adt 660 (some 0)) 0 8616)) true),.assign (.slot 17 8616) (.use (.move (.slot 27 8616)) true),.dead 27],.call ⟨(.slot 15 1353),(.direct 605 "alloc::vec::impl::push"),[(.move (.slot 16 42339)),(.move (.slot 17 8616))]⟩ 19 18⟩,
   ⟨16,[.live 25,.assign (.slot 25 40144) (.use (.move (.field (.slot 18 42343) (.adt 660 (some 1)) 0 40144)) true),.live 26,.assign (.slot 26 40144) (.use (.move (.slot 25 40144)) true)],.call ⟨(.slot 0 24432),(.direct 1069 "core::result::impl::from_residual"),[(.move (.slot 26 40144))]⟩ 20 18⟩,
   ⟨17,[.dead 33,.dead 32,.dead 31,.dead 30,.dead 29,.dead 24,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨19,[.dead 17,.dead 16,.assign (.slot 32 2140) (.discriminant (.slot 18 42343))],.switchInt (.move (.slot 32 2140)) [(0,21)] 21⟩,
   ⟨20,[.dead 26,.dead 25,.dead 17,.dead 16,.assign (.slot 31 2140) (.discriminant (.slot 18 42343))],.switchInt (.move (.slot 31 2140)) [(0,22)] 22⟩,
   ⟨21,[.dead 23,.dead 21,.assign (.slot 29 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 30 2098) (.use (.lit (.bool false) 2098) true),.dead 18,.dead 15,.assign (.slot 7 827) (.binary .wrapAdd (.copy (.slot 7 827)) (.lit (.uint .usize 1) 827))],.drop (.slot 11 2095) 344 23 6⟩,
   ⟨22,[.dead 23,.dead 21,.assign (.slot 29 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 30 2098) (.use (.lit (.bool false) 2098) true),.dead 18,.dead 15],.drop (.slot 11 2095) 344 24 6⟩,
   ⟨23,[.dead 11,.dead 8],.jump 3⟩,
   ⟨24,[.dead 11,.dead 8,.dead 7],.drop (.slot 5 8617) 525 25 8⟩,
   ⟨25,[.dead 5,.dead 33,.dead 32,.dead 31,.dead 30,.dead 29,.dead 24,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 4 => .visit ⟨1,0,8⟩
  | 5 => .result ⟨2,0,10⟩
  | 25 => .result ⟨2,0,50⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end matrixPoint


end FormalProof4FHE.HasteBoots.HayateRustSource
