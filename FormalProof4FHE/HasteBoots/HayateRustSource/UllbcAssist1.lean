module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation
public import FormalProof4FHE.HasteBoots.HayateRustSource.UllbcLayout
public import FormalProof4FHE.HasteBoots.HayateRustSource.BlocksAssist1

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

namespace matrixDigest
def ullbc : Body :=
  ⟨641,1,[1221,18836,6361,6425,42947,42948,7845,42950,42951,7943,6497,22842,22843,1664,1353,42953,6535,6536,6538,22846,42954,8119,42955],
  [⟨0,[.live 0,.live 2,.live 3,.live 4,.live 5,.live 6,.live 7,.live 8,.live 21,.assign (.slot 21 8119) (.aggregate (.array 2167 34) [(.lit (.uint .u8 72) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 66) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 109) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 120) 2167),(.lit (.uint .u8 45) 2167),(.lit (.uint .u8 119) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 103) 2167),(.lit (.uint .u8 104) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 100) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 87) 2167),(.lit (.uint .u8 72) 2167),(.lit (.uint .u8 73) 2167),(.lit (.uint .u8 82) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 49) 2167)]),.live 22,.assign (.slot 22 42955) (.ref .shared (.slot 21 8119) (.lit (.unit) 1353)),.assign (.slot 8 42951) (.use (.move (.slot 22 42955)) true),.assign (.slot 7 42950) (.ref .shared (.deref (.slot 8 42951) 8119) (.lit (.unit) 1353))],.call ⟨(.slot 6 7845),(.direct 1102 "core::array::impl::as_slice"),[(.move (.slot 7 42950))]⟩ 2 1⟩,
   ⟨2,[.dead 7,.live 9,.assign (.slot 9 7943) (.use (.copy (.slot 1 18836)) true),.assign (.slot 5 42948) (.aggregate (.tuple) [(.move (.slot 6 7845)),(.move (.slot 9 7943))]),.dead 9,.dead 6,.assign (.slot 4 42947) (.ref .shared (.slot 5 42948) (.lit (.unit) 1353)),.live 10],.call ⟨(.slot 10 6497),(.direct 53 "bincode::config::standard"),[]⟩ 4 3⟩,
   ⟨4,[],.call ⟨(.slot 3 6425),(.direct 1103 "bincode::features::serde::ser::encode_to_vec"),[(.move (.slot 4 42947)),(.move (.slot 10 6497))]⟩ 6 5⟩,
   ⟨6,[.dead 10,.dead 4,.live 11,.live 12,.assign (.slot 12 22843) (.use (.lit (.text "WHIR context serialization") 7866) true),.assign (.slot 11 22842) (.ref .shared (.deref (.slot 12 22843) 2172) (.copy (.metadata (.slot 12 22843) 827)))],.call ⟨(.slot 2 6361),(.direct 55 "core::result::impl::expect"),[(.move (.slot 3 6425)),(.move (.slot 11 22842))]⟩ 8 7⟩,
   ⟨8,[.dead 11,.dead 3,.dead 12,.dead 8,.dead 5,.live 13],.call ⟨(.slot 13 1664),(.direct 57 "pcs::utils::hash::Hash::new"),[]⟩ 10 9⟩,
   ⟨10,[.live 14,.live 15,.assign (.slot 15 42953) (.ref .twoPhase (.slot 13 1664) (.lit (.unit) 1353)),.live 16,.live 17,.live 18,.live 19,.assign (.slot 19 22846) (.ref .shared (.slot 2 6361) (.lit (.unit) 1353)),.assign (.slot 18 6538) (.ref .shared (.deref (.slot 19 22846) 6361) (.lit (.unit) 1353))],.call ⟨(.slot 17 6536),(.direct 60 "alloc::vec::impl::deref"),[(.move (.slot 18 6538))]⟩ 13 12⟩,
   ⟨13,[.assign (.slot 16 6535) (.ref .shared (.deref (.slot 17 6536) 3196) (.copy (.metadata (.slot 17 6536) 827))),.dead 18],.call ⟨(.slot 14 1353),(.direct 62 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 15 42953)),(.move (.slot 16 6535))]⟩ 15 12⟩,
   ⟨15,[.dead 16,.dead 15,.dead 19,.dead 17,.dead 14,.live 20,.assign (.slot 20 42954) (.ref .twoPhase (.slot 13 1664) (.lit (.unit) 1353))],.call ⟨(.slot 0 1221),(.direct 64 "pcs::utils::hash::impl::output_reset"),[(.move (.slot 20 42954))]⟩ 16 12⟩,
   ⟨16,[.dead 20],.drop (.slot 13 1664) 1591 17 9⟩,
   ⟨17,[.dead 13],.drop (.slot 2 6361) 255 18 7⟩,
   ⟨18,[.dead 2,.dead 1,.dead 22,.dead 21],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 8 => .visit ⟨1,0,16⟩
  | 13 => .visit ⟨2,0,26⟩
  | 15 => .visit ⟨3,0,30⟩
  | 18 => .result ⟨4,0,36⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end matrixDigest

namespace helper17
def ullbc : Body :=
  ⟨644,2,[1357,26848,26915,827,7931,18113,18121,18125,18126,827,2140,3056,3056,18113,43040,43040,43039,18192,43042,7935,7936,7937,7938,18113,43040,43053,43056,43057,2140,827,7942,827,2098,2098,827,827,2098,827,7943,827,2098,827,7944,827,7946,827,2098,2098,827,7948,827,1356,3086,11914,1221,18210,18214,18216,7952,2140,3056,3056,1221,1353,7953,7954,7955,7956,2140,2140,2140,2140,2140,2140],
  [⟨0,[.live 0,.live 10,.live 28,.live 36,.live 59,.live 64,.live 65,.live 66,.live 67,.live 68,.live 69,.live 70,.live 71,.live 72,.live 73,.live 3,.live 4,.assign (.slot 64 7953) (.use (.copy (.field (.deref (.slot 1 26848) 18318) (.adt 308 none) 0 7957)) false),.assign (.slot 4 7931) (.ref .shared (.deref (.slot 64 7953) 829) (.lit (.unit) 1353))],.call ⟨(.slot 3 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 4 7931))]⟩ 2 1⟩,
   ⟨2,[.dead 4,.live 5,.live 6,.live 7,.live 8,.assign (.slot 8 18126) (.ref .shared (.deref (.slot 2 26915) 3988) (.lit (.unit) 1353)),.live 9,.assign (.slot 9 827) (.use (.copy (.slot 3 827)) true)],.call ⟨(.slot 7 18125),(.direct 284 "snarks::packed_pbs::impl::variables"),[(.move (.slot 8 18126)),(.move (.slot 9 827))]⟩ 4 3⟩,
   ⟨4,[.dead 9,.dead 8],.call ⟨(.slot 6 18121),(.direct 285 "core::result::impl::branch"),[(.move (.slot 7 18125))]⟩ 6 5⟩,
   ⟨6,[.dead 7,.assign (.slot 10 2140) (.discriminant (.slot 6 18121))],.switchInt (.move (.slot 10 2140)) [(0,7),(1,8)] 9⟩,
   ⟨7,[.live 13,.assign (.slot 13 18113) (.use (.copy (.field (.slot 6 18121) (.adt 297 (some 0)) 0 18113)) true),.assign (.slot 5 18113) (.use (.copy (.slot 13 18113)) true),.dead 13,.assign (.slot 68 2140) (.discriminant (.slot 6 18121))],.switchInt (.move (.slot 68 2140)) [(1,10)] 10⟩,
   ⟨8,[.live 11,.assign (.slot 11 3056) (.use (.move (.field (.slot 6 18121) (.adt 297 (some 1)) 0 3056)) true),.live 12,.assign (.slot 12 3056) (.use (.move (.slot 11 3056)) true)],.call ⟨(.slot 0 1357),(.direct 21 "core::result::impl::from_residual"),[(.move (.slot 12 3056))]⟩ 12 11⟩,
   ⟨9,[.dead 73,.dead 72,.dead 71,.dead 70,.dead 69,.dead 68,.dead 67,.dead 66,.dead 65,.dead 64,.dead 59,.dead 36,.dead 28,.dead 10,.dead 2,.dead 1],.abort false⟩,
   ⟨10,[.dead 6,.live 14,.live 15,.live 16,.live 17,.live 18,.live 19,.assign (.slot 19 7935) (.use (.copy (.field (.deref (.slot 1 26848) 18318) (.adt 308 none) 0 7962)) true),.live 20,.assign (.slot 65 7954) (.use (.copy (.field (.deref (.slot 1 26848) 18318) (.adt 308 none) 1 7963)) false),.assign (.slot 20 7936) (.ref .shared (.deref (.slot 65 7954) 829) (.lit (.unit) 1353)),.live 21,.assign (.slot 66 7955) (.use (.copy (.field (.deref (.slot 1 26848) 18318) (.adt 308 none) 2 18256)) false),.assign (.slot 21 7937) (.ref .shared (.deref (.slot 66 7955) 829) (.lit (.unit) 1353)),.live 22,.assign (.slot 67 7956) (.use (.copy (.field (.deref (.slot 1 26848) 18318) (.adt 308 none) 3 19313)) false),.assign (.slot 22 7938) (.ref .shared (.deref (.slot 67 7956) 829) (.lit (.unit) 1353)),.assign (.slot 18 43042) (.aggregate (.array 18762 4) [(.move (.slot 19 7935)),(.move (.slot 20 7936)),(.move (.slot 21 7937)),(.move (.slot 22 7938))]),.dead 22,.dead 21,.dead 20,.dead 19],.call ⟨(.slot 17 18192),(.direct 300 "core::array::iter::impl::into_iter"),[(.move (.slot 18 43042))]⟩ 14 13⟩,
   ⟨12,[.dead 12,.dead 11,.assign (.slot 71 2140) (.discriminant (.slot 6 18121))],.switchInt (.move (.slot 71 2140)) [(1,15)] 15⟩,
   ⟨14,[.dead 18,.live 23,.assign (.slot 23 18113) (.use (.copy (.slot 5 18113)) true)],.call ⟨(.slot 16 43039),(.direct 1104 "core::iter::traits::iterator::Iterator::zip"),[(.move (.slot 17 18192)),(.move (.slot 23 18113))]⟩ 16 5⟩,
   ⟨15,[.dead 6],.jump 17⟩,
   ⟨16,[.dead 23,.dead 17],.call ⟨(.slot 15 43040),(.direct 1105 "core::iter::traits::iterator::Iterator::enumerate"),[(.move (.slot 16 43039))]⟩ 18 5⟩,
   ⟨17,[.dead 5,.dead 3,.dead 73,.dead 72,.dead 71,.dead 70,.dead 69,.dead 68,.dead 67,.dead 66,.dead 65,.dead 64,.dead 59,.dead 36,.dead 28,.dead 10,.dead 2,.dead 1],.ret⟩,
   ⟨18,[.dead 16],.call ⟨(.slot 14 43040),(.direct 1106 "core::iter::traits::collect::impl::into_iter"),[(.move (.slot 15 43040))]⟩ 19 5⟩,
   ⟨19,[.dead 15,.live 24,.assign (.slot 24 43040) (.use (.move (.slot 14 43040)) true)],.jump 20⟩,
   ⟨20,[.live 25,.live 26,.live 27,.assign (.slot 27 43057) (.ref .exclusive (.slot 24 43040) (.lit (.unit) 1353)),.assign (.slot 26 43056) (.ref .twoPhase (.deref (.slot 27 43057) 43040) (.lit (.unit) 1353))],.call ⟨(.slot 25 43053),(.direct 1107 "core::iter::adapters::enumerate::impl::next"),[(.move (.slot 26 43056))]⟩ 22 21⟩,
   ⟨22,[.dead 26,.assign (.slot 28 2140) (.discriminant (.slot 25 43053))],.switchInt (.move (.slot 28 2140)) [(0,24),(1,25)] 9⟩,
   ⟨24,[.dead 27,.dead 25],.drop (.slot 24 43040) 1592 26 5⟩,
   ⟨25,[.live 29,.assign (.slot 29 827) (.use (.copy (.field (.field (.slot 25 43053) (.adt 673 (some 1)) 0 109905) (.tuple 2) 0 827)) true),.live 30,.assign (.slot 30 7942) (.use (.copy (.field (.field (.field (.slot 25 43053) (.adt 673 (some 1)) 0 109907) (.tuple 2) 1 109908) (.tuple 2) 0 18770)) true),.live 31,.assign (.slot 31 827) (.use (.copy (.field (.field (.field (.slot 25 43053) (.adt 673 (some 1)) 0 109910) (.tuple 2) 1 109911) (.tuple 2) 1 827)) true),.live 32,.live 33,.live 34,.live 35,.assign (.slot 35 827) (.use (.copy (.slot 29 827)) true),.assign (.slot 36 2098) (.binary .eq (.lit (.uint .usize 2) 827) (.lit (.uint .usize 0) 827))],.check (.move (.slot 36 2098)) false (.remainder (.copy (.slot 40 827))) 27 21⟩,
   ⟨26,[.dead 24,.dead 14,.live 63,.assign (.slot 63 1353) (.aggregate (.tuple) []),.assign (.slot 0 1357) (.aggregate (.data 10 (some 0)) [(.move (.slot 63 1353))]),.dead 63,.dead 5,.dead 3,.dead 73,.dead 72,.dead 71,.dead 70,.dead 69,.dead 68,.dead 67,.dead 66,.dead 65,.dead 64,.dead 59,.dead 36,.dead 28,.dead 10,.dead 2,.dead 1],.ret⟩,
   ⟨27,[.assign (.slot 34 827) (.binary .rem (.move (.slot 35 827)) (.lit (.uint .usize 2) 827)),.dead 35,.assign (.slot 33 2098) (.binary .eq (.move (.slot 34 827)) (.lit (.uint .usize 0) 827))],.bool (.move (.slot 33 2098)) 28 29⟩,
   ⟨28,[.dead 34,.live 37,.live 38,.assign (.slot 38 7943) (.ref .shared (.deref (.slot 30 7942) 829) (.lit (.unit) 1353))],.call ⟨(.slot 37 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 38 7943))]⟩ 30 21⟩,
   ⟨29,[.dead 34,.live 40,.live 41,.live 42,.assign (.slot 42 7944) (.ref .shared (.deref (.slot 30 7942) 829) (.lit (.unit) 1353))],.call ⟨(.slot 41 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 42 7944))]⟩ 31 21⟩,
   ⟨30,[.dead 38,.live 39,.assign (.slot 39 827) (.use (.copy (.slot 3 827)) true),.assign (.slot 32 2098) (.binary .eq (.move (.slot 37 827)) (.move (.slot 39 827))),.dead 39,.dead 37],.jump 32⟩,
   ⟨31,[.dead 42,.assign (.slot 40 2098) (.binary .gt (.move (.slot 41 827)) (.lit (.uint .usize 0) 827))],.bool (.move (.slot 40 2098)) 33 34⟩,
   ⟨32,[.dead 33,.live 46,.assign (.slot 46 2098) (.use (.copy (.slot 32 2098)) true)],.bool (.move (.slot 46 2098)) 35 36⟩,
   ⟨33,[.dead 41,.live 43,.live 44,.assign (.slot 44 7946) (.ref .shared (.deref (.slot 30 7942) 829) (.lit (.unit) 1353))],.call ⟨(.slot 43 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 44 7946))]⟩ 37 21⟩,
   ⟨34,[.dead 41,.assign (.slot 32 2098) (.use (.lit (.bool false) 2098) true)],.jump 38⟩,
   ⟨35,[.live 47,.live 48,.live 49,.assign (.slot 49 7948) (.ref .shared (.deref (.slot 30 7942) 829) (.lit (.unit) 1353))],.call ⟨(.slot 48 827),(.direct 120 "pcs::matrix_weighted::whir::impl::num_vars"),[(.move (.slot 49 7948))]⟩ 39 21⟩,
   ⟨36,[.live 51,.live 52,.live 53,.assign (.slot 53 11914) (.use (.lit (.text "incompatible trusted PCS geometry") 3256) true),.assign (.slot 52 3086) (.ref .shared (.deref (.slot 53 11914) 2172) (.copy (.metadata (.slot 53 11914) 827)))],.call ⟨(.slot 51 1356),(.direct 24 "snarks::packed_pbs::error"),[(.move (.slot 52 3086))]⟩ 40 21⟩,
   ⟨37,[.dead 44,.live 45,.assign (.slot 45 827) (.use (.copy (.slot 3 827)) true),.assign (.slot 32 2098) (.binary .le (.move (.slot 43 827)) (.move (.slot 45 827))),.dead 45,.dead 43],.jump 38⟩,
   ⟨38,[.dead 40],.jump 32⟩,
   ⟨39,[.dead 49,.live 50,.assign (.slot 50 827) (.use (.copy (.slot 31 827)) true),.assign (.slot 47 2098) (.binary .ne (.move (.slot 48 827)) (.move (.slot 50 827)))],.bool (.move (.slot 47 2098)) 41 42⟩,
   ⟨40,[.dead 52,.assign (.slot 0 1357) (.aggregate (.data 10 (some 1)) [(.move (.slot 51 1356))]),.dead 51,.dead 53,.dead 47,.dead 46],.jump 43⟩,
   ⟨41,[.dead 50,.dead 48],.jump 36⟩,
   ⟨42,[.dead 50,.dead 48,.dead 47,.dead 46,.live 54,.live 55,.live 56,.live 57,.live 58,.assign (.slot 58 7952) (.ref .shared (.deref (.slot 30 7942) 829) (.lit (.unit) 1353))],.call ⟨(.slot 57 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 58 7952))]⟩ 44 21⟩,
   ⟨43,[.dead 32,.dead 31,.dead 30,.dead 29,.dead 27,.dead 25],.drop (.slot 24 43040) 1592 45 5⟩,
   ⟨44,[.dead 58],.call ⟨(.slot 56 18214),(.direct 293 "core::result::impl::map_err"),[(.move (.slot 57 18216)),(.lit (.function 87) 9315)]⟩ 46 21⟩,
   ⟨45,[.dead 24,.dead 14],.jump 17⟩,
   ⟨46,[.dead 57],.call ⟨(.slot 55 18210),(.direct 294 "core::result::impl::branch"),[(.move (.slot 56 18214))]⟩ 47 21⟩,
   ⟨47,[.dead 56,.assign (.slot 59 2140) (.discriminant (.slot 55 18210))],.switchInt (.move (.slot 59 2140)) [(0,48),(1,49)] 9⟩,
   ⟨48,[.live 62,.assign (.slot 62 1221) (.use (.copy (.field (.slot 55 18210) (.adt 303 (some 0)) 0 1221)) true),.assign (.slot 54 1221) (.use (.copy (.slot 62 1221)) true),.dead 62,.assign (.slot 69 2140) (.discriminant (.slot 55 18210))],.switchInt (.move (.slot 69 2140)) [(1,50)] 50⟩,
   ⟨49,[.live 60,.assign (.slot 60 3056) (.use (.move (.field (.slot 55 18210) (.adt 303 (some 1)) 0 3056)) true),.live 61,.assign (.slot 61 3056) (.use (.move (.slot 60 3056)) true)],.call ⟨(.slot 0 1357),(.direct 21 "core::result::impl::from_residual"),[(.move (.slot 61 3056))]⟩ 52 51⟩,
   ⟨50,[.dead 55,.dead 54,.dead 32,.dead 31,.dead 30,.dead 29,.dead 27,.dead 25],.jump 20⟩,
   ⟨52,[.dead 61,.dead 60,.assign (.slot 70 2140) (.discriminant (.slot 55 18210))],.switchInt (.move (.slot 70 2140)) [(1,53)] 53⟩,
   ⟨53,[.dead 55,.dead 54],.jump 43⟩]⟩

def labels : Nat → Hook := fun
  | 17 => .result ⟨2,0,34⟩
  | 26 => .result ⟨2,0,52⟩
  | 42 => .call ⟨1,0,84⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end helper17

namespace helper18
def ullbc : Body :=
  ⟨645,2,[8239,18836,7990,8252,18110,43201,43202],
  [⟨0,[.live 0,.live 3,.live 4,.assign (.slot 4 18110) (.ref .shared (.deref (.slot 1 18836) 829) (.lit (.unit) 1353)),.live 5,.live 6,.assign (.slot 6 43202) (.ref .shared (.field (.deref (.slot 2 7990) 2198) (.adt 24 none) 1 4530) (.lit (.unit) 1353)),.assign (.slot 5 43201) (.ref .shared (.deref (.slot 6 43202) 4530) (.lit (.unit) 1353))],.call ⟨(.slot 3 8252),(.direct 110 "snarks::packed_bootstrap_key::canonical::public_oracles"),[(.move (.slot 4 18110)),(.move (.slot 5 43201))]⟩ 2 1⟩,
   ⟨2,[.dead 5,.dead 4],.call ⟨(.slot 0 8239),(.direct 111 "core::result::impl::map_err"),[(.move (.slot 3 8252)),(.lit (.function 112) 10427)]⟩ 4 3⟩,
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
end helper18

namespace helper19
def ullbc : Body :=
  ⟨646,2,[8239,18836,7990,31364,18110,43204,43205],
  [⟨0,[.live 0,.live 3,.live 4,.assign (.slot 4 18110) (.ref .shared (.deref (.slot 1 18836) 829) (.lit (.unit) 1353)),.live 5,.live 6,.assign (.slot 6 43205) (.ref .shared (.field (.deref (.slot 2 7990) 2198) (.adt 24 none) 2 4584) (.lit (.unit) 1353)),.assign (.slot 5 43204) (.ref .shared (.deref (.slot 6 43205) 4584) (.lit (.unit) 1353))],.call ⟨(.slot 3 31364),(.direct 894 "snarks::packed_key_switch::canonical::public_oracles"),[(.move (.slot 4 18110)),(.move (.slot 5 43204))]⟩ 2 1⟩,
   ⟨2,[.dead 5,.dead 4],.call ⟨(.slot 0 8239),(.direct 1108 "core::result::impl::map_err"),[(.move (.slot 3 31364)),(.lit (.function 158) 11813)]⟩ 4 3⟩,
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
end helper19

namespace helper20
def ullbc : Body :=
  ⟨727,4,[28372,7828,19981,19983,2098,827,28281,28285,28289,30579,2140,19504,19504,827,2098,827,20047,827,2098,20048,2098,44301,28339,28731,44313,44314,8251,2014,7848,7849,8951,44334,28339,20798,44333,2098,1353,44335,7854,44337,44338,44353,44356,44358,44359,8951,4687,827,44360,28339,20073,28339,44362,44363,44364,2140,28358,1353,44366,1221,19505,19509,18216,18268,2140,19504,19504,1221,1353,20231,44377,44380,44382,44383,4687,8951,1353,11943,2098,2098,2098,2140,2140,2140,2140,2140,2140,26592,99555],
  [⟨0,[.live 0,.live 10,.live 55,.live 64,.live 77,.live 78,.live 79,.live 80,.live 81,.live 82,.live 83,.live 84,.live 85,.live 86,.assign (.slot 80 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 79 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 78 2098) (.use (.lit (.bool false) 2098) true),.live 5,.live 6,.live 7,.live 8,.live 9,.assign (.slot 9 30579) (.ref .shared (.deref (.slot 2 19981) 8691) (.lit (.unit) 1353))],.call ⟨(.slot 8 28289),(.direct 718 "sumcheck::packed::impl::validate"),[(.move (.slot 9 30579))]⟩ 2 1⟩,
   ⟨2,[.dead 9],.call ⟨(.slot 7 28285),(.direct 719 "core::result::impl::map_err"),[(.move (.slot 8 28289)),(.lit (.function 720) 28463)]⟩ 4 3⟩,
   ⟨4,[.dead 8],.call ⟨(.slot 6 28281),(.direct 721 "core::result::impl::branch"),[(.move (.slot 7 28285))]⟩ 5 3⟩,
   ⟨5,[.dead 7,.assign (.slot 10 2140) (.discriminant (.slot 6 28281))],.switchInt (.move (.slot 10 2140)) [(0,6),(1,7)] 8⟩,
   ⟨6,[.live 13,.assign (.slot 13 827) (.use (.copy (.field (.slot 6 28281) (.adt 512 (some 0)) 0 827)) true),.assign (.slot 5 827) (.use (.copy (.slot 13 827)) true),.dead 13,.assign (.slot 81 2140) (.discriminant (.slot 6 28281))],.switchInt (.move (.slot 81 2140)) [(1,9)] 9⟩,
   ⟨7,[.live 11,.assign (.slot 11 19504) (.use (.move (.field (.slot 6 28281) (.adt 512 (some 1)) 0 19504)) true),.live 12,.assign (.slot 12 19504) (.use (.move (.slot 11 19504)) true)],.call ⟨(.slot 0 28372),(.direct 1149 "core::result::impl::from_residual"),[(.move (.slot 12 19504))]⟩ 11 10⟩,
   ⟨8,[.dead 86,.dead 85,.dead 84,.dead 83,.dead 82,.dead 81,.dead 80,.dead 79,.dead 78,.dead 77,.dead 64,.dead 55,.dead 10,.dead 4,.dead 3,.dead 2,.dead 1,.dead 88,.dead 87],.abort false⟩,
   ⟨9,[.dead 6,.dead 5,.live 14,.live 15,.live 16,.assign (.slot 16 20047) (.ref .shared (.deref (.slot 3 19983) 8699) (.copy (.metadata (.slot 3 19983) 827)))],.call ⟨(.slot 15 827),(.direct 406 "core::slice::impl::len"),[(.move (.slot 16 20047))]⟩ 13 12⟩,
   ⟨11,[.dead 12,.dead 11,.assign (.slot 84 2140) (.discriminant (.slot 6 28281))],.switchInt (.move (.slot 84 2140)) [(1,14)] 14⟩,
   ⟨13,[.dead 16,.live 17,.assign (.slot 17 827) (.use (.copy (.field (.deref (.slot 2 19981) 8691) (.adt 178 none) 2 827)) true),.assign (.slot 14 2098) (.binary .ne (.move (.slot 15 827)) (.move (.slot 17 827)))],.bool (.move (.slot 14 2098)) 15 16⟩,
   ⟨14,[.dead 6,.dead 5,.dead 86,.dead 85,.dead 84,.dead 83,.dead 82,.dead 81,.dead 80,.dead 79,.dead 78,.dead 77,.dead 64,.dead 55,.dead 10,.dead 4,.dead 3,.dead 2,.dead 1,.dead 88,.dead 87],.ret⟩,
   ⟨15,[.dead 17,.dead 15],.jump 17⟩,
   ⟨16,[.dead 17,.dead 15,.live 18,.live 19,.assign (.slot 19 20048) (.ref .shared (.deref (.slot 3 19983) 8699) (.copy (.metadata (.slot 3 19983) 827)))],.call ⟨(.slot 18 2098),(.direct 713 "core::slice::impl::is_empty"),[(.move (.slot 19 20048))]⟩ 19 18⟩,
   ⟨17,[.live 26,.live 27,.live 28,.live 29,.assign (.slot 29 7849) (.use (.lit (.text "relation source dimensions") 44386) true),.assign (.slot 28 7848) (.ref .shared (.deref (.slot 29 7849) 2172) (.copy (.metadata (.slot 29 7849) 827)))],.call ⟨(.slot 27 2014),(.direct 66 "core::convert::impl::into"),[(.move (.slot 28 7848))]⟩ 21 20⟩,
   ⟨19,[],.bool (.move (.slot 18 2098)) 22 23⟩,
   ⟨21,[.dead 28,.assign (.slot 26 8251) (.aggregate (.data 165 none) [(.move (.slot 27 2014))]),.dead 27,.assign (.slot 0 28372) (.aggregate (.data 520 (some 1)) [(.move (.slot 26 8251))]),.dead 26,.dead 29,.dead 20,.dead 18,.dead 14,.dead 86,.dead 85,.dead 84,.dead 83,.dead 82,.dead 81,.dead 80,.dead 79,.dead 78,.dead 77,.dead 64,.dead 55,.dead 10,.dead 4,.dead 3,.dead 2,.dead 1,.dead 88,.dead 87],.ret⟩,
   ⟨22,[.dead 19],.jump 17⟩,
   ⟨23,[.dead 19,.live 20,.live 21,.live 22,.live 23,.assign (.slot 23 28731) (.ref .shared (.deref (.slot 3 19983) 8699) (.copy (.metadata (.slot 3 19983) 827)))],.call ⟨(.slot 22 28339),(.direct 723 "core::slice::impl::iter"),[(.move (.slot 23 28731))]⟩ 25 24⟩,
   ⟨25,[.assign (.slot 21 44301) (.ref .twoPhase (.slot 22 28339) (.lit (.unit) 1353)),.dead 23,.live 24,.live 25,.assign (.slot 25 44314) (.ref .shared (.deref (.slot 2 19981) 8691) (.lit (.unit) 1353)),.assign (.slot 24 44313) (.aggregate (.data 697 none) [(.move (.slot 25 44314))]),.dead 25],.call ⟨(.slot 20 2098),(.direct 1150 "core::slice::iter::impl::any"),[(.move (.slot 21 44301)),(.move (.slot 24 44313))]⟩ 27 26⟩,
   ⟨27,[],.bool (.move (.slot 20 2098)) 28 29⟩,
   ⟨28,[.dead 24,.dead 22,.dead 21],.jump 17⟩,
   ⟨29,[.dead 24,.dead 22,.dead 21,.dead 20,.dead 18,.dead 14,.live 30,.live 31,.live 32,.live 33,.assign (.slot 33 20798) (.ref .shared (.deref (.slot 3 19983) 8699) (.copy (.metadata (.slot 3 19983) 827)))],.call ⟨(.slot 32 28339),(.direct 723 "core::slice::impl::iter"),[(.move (.slot 33 20798))]⟩ 31 30⟩,
   ⟨31,[.dead 33,.live 34,.assign (.slot 34 44333) (.aggregate (.data 699 none) [])],.call ⟨(.slot 31 44334),(.direct 1151 "core::iter::traits::iterator::Iterator::map"),[(.move (.slot 32 28339)),(.move (.slot 34 44333))]⟩ 33 32⟩,
   ⟨33,[.dead 34,.dead 32,.assign (.slot 80 2098) (.use (.lit (.bool true) 2098) true)],.call ⟨(.slot 30 8951),(.direct 1152 "core::iter::traits::iterator::Iterator::collect"),[(.move (.slot 31 44334))]⟩ 35 34⟩,
   ⟨35,[.dead 31,.live 35,.assign (.slot 35 2098) (.use (.copy (.slot 4 2098)) true)],.bool (.move (.slot 35 2098)) 36 37⟩,
   ⟨36,[.live 36,.live 37,.assign (.slot 37 44335) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 38,.live 39,.live 40,.live 87,.assign (.slot 87 26592) (.aggregate (.array 2167 29) [(.lit (.uint .u8 72) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 66) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 112) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 107) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 100) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 49) 2167)]),.live 88,.assign (.slot 88 99555) (.ref .shared (.slot 87 26592) (.lit (.unit) 1353)),.assign (.slot 40 44338) (.use (.move (.slot 88 99555)) true),.assign (.slot 39 44337) (.ref .shared (.deref (.slot 40 44338) 26592) (.lit (.unit) 1353)),.assign (.slot 38 7854) (.cast (.unsize 44337 44407 29) (.move (.slot 39 44337))),.dead 39,.live 41,.live 42,.live 43,.live 44,.assign (.slot 44 44359) (.use (.copy (.slot 2 19981)) true),.live 45,.assign (.slot 80 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 45 8951) (.use (.move (.slot 30 8951)) true),.assign (.slot 43 44358) (.aggregate (.tuple) [(.move (.slot 44 44359)),(.move (.slot 45 8951))]),.dead 45,.dead 44,.assign (.slot 42 44356) (.ref .shared (.slot 43 44358) (.lit (.unit) 1353)),.assign (.slot 41 44353) (.ref .shared (.deref (.slot 42 44356) 109927) (.lit (.unit) 1353))],.call ⟨(.slot 36 1353),(.direct 1153 "helper::transcript::impl::append_message"),[(.move (.slot 37 44335)),(.move (.slot 38 7854)),(.move (.slot 41 44353))]⟩ 39 38⟩,
   ⟨37,[.live 46,.live 47,.live 48,.assign (.slot 48 44360) (.ref .shared (.deref (.slot 3 19983) 8699) (.copy (.metadata (.slot 3 19983) 827)))],.call ⟨(.slot 47 827),(.direct 406 "core::slice::impl::len"),[(.move (.slot 48 44360))]⟩ 41 40⟩,
   ⟨39,[.dead 41,.dead 38,.dead 37],.drop (.slot 43 44358) 1629 43 40⟩,
   ⟨41,[.dead 48],.call ⟨(.slot 46 4687),(.direct 702 "alloc::vec::impl::with_capacity"),[(.move (.slot 47 827))]⟩ 45 40⟩,
   ⟨43,[.dead 43,.dead 42,.dead 40,.dead 36],.jump 46⟩,
   ⟨45,[.assign (.slot 79 2098) (.use (.lit (.bool true) 2098) true),.dead 47,.live 49,.live 50,.assign (.slot 50 20073) (.use (.copy (.slot 3 19983)) true)],.call ⟨(.slot 49 28339),(.direct 1154 "core::slice::iter::impl::into_iter"),[(.move (.slot 50 20073))]⟩ 49 48⟩,
   ⟨46,[.dead 35,.live 76,.assign (.slot 76 1353) (.aggregate (.tuple) []),.assign (.slot 0 28372) (.aggregate (.data 520 (some 0)) [(.move (.slot 76 1353))]),.dead 76,.assign (.slot 80 2098) (.use (.lit (.bool false) 2098) true),.dead 30,.dead 86,.dead 85,.dead 84,.dead 83,.dead 82,.dead 81,.dead 80,.dead 79,.dead 78,.dead 77,.dead 64,.dead 55,.dead 10,.dead 4,.dead 3,.dead 2,.dead 1,.dead 88,.dead 87],.ret⟩,
   ⟨49,[.dead 50,.live 51,.assign (.slot 51 28339) (.use (.move (.slot 49 28339)) true)],.jump 51⟩,
   ⟨51,[.live 52,.live 53,.live 54,.assign (.slot 54 44364) (.ref .exclusive (.slot 51 28339) (.lit (.unit) 1353)),.assign (.slot 53 44363) (.ref .twoPhase (.deref (.slot 54 44364) 28339) (.lit (.unit) 1353))],.call ⟨(.slot 52 44362),(.direct 1155 "core::slice::iter::impl::next"),[(.move (.slot 53 44363))]⟩ 53 48⟩,
   ⟨53,[.dead 53,.assign (.slot 55 2140) (.discriminant (.slot 52 44362))],.switchInt (.move (.slot 55 2140)) [(0,54),(1,55)] 8⟩,
   ⟨54,[.dead 54,.dead 52,.dead 51,.dead 49,.live 68,.live 69,.assign (.slot 69 20231) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 70,.live 71,.live 72,.live 73,.assign (.slot 73 44383) (.use (.copy (.slot 2 19981)) true),.live 74,.assign (.slot 79 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 74 4687) (.use (.move (.slot 46 4687)) true),.live 75,.assign (.slot 80 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 75 8951) (.use (.move (.slot 30 8951)) true),.assign (.slot 72 44382) (.aggregate (.tuple) [(.move (.slot 73 44383)),(.move (.slot 74 4687)),(.move (.slot 75 8951))]),.dead 75,.dead 74,.dead 73,.assign (.slot 71 44380) (.ref .shared (.slot 72 44382) (.lit (.unit) 1353)),.assign (.slot 70 44377) (.ref .shared (.deref (.slot 71 44380) 109929) (.lit (.unit) 1353))],.call ⟨(.slot 68 1353),(.direct 1156 "helper::transcript::impl::append_message"),[(.move (.slot 69 20231)),(.copy (.global 156 7826)),(.move (.slot 70 44377))]⟩ 57 56⟩,
   ⟨55,[.live 56,.assign (.slot 56 28358) (.use (.copy (.field (.slot 52 44362) (.adt 700 (some 1)) 0 109930)) true),.live 57,.live 58,.assign (.slot 58 44366) (.ref .twoPhase (.slot 46 4687) (.lit (.unit) 1353)),.live 59,.live 60,.live 61,.live 62,.live 63,.assign (.slot 77 11943) (.use (.copy (.field (.deref (.slot 56 28358) 8213) (.adt 161 none) 0 18338)) false),.assign (.slot 63 18268) (.ref .shared (.deref (.slot 77 11943) 829) (.lit (.unit) 1353))],.call ⟨(.slot 62 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 63 18268))]⟩ 58 48⟩,
   ⟨57,[.dead 70,.dead 69],.drop (.slot 72 44382) 1633 60 48⟩,
   ⟨58,[.dead 63],.call ⟨(.slot 61 19509),(.direct 714 "core::result::impl::map_err"),[(.move (.slot 62 18216)),(.lit (.function 715) 28427)]⟩ 61 48⟩,
   ⟨60,[.dead 72,.dead 71,.dead 68,.assign (.slot 79 2098) (.use (.lit (.bool false) 2098) true),.dead 46],.jump 46⟩,
   ⟨61,[.dead 62],.call ⟨(.slot 60 19505),(.direct 357 "core::result::impl::branch"),[(.move (.slot 61 19509))]⟩ 62 48⟩,
   ⟨62,[.assign (.slot 78 2098) (.use (.lit (.bool true) 2098) true),.dead 61,.assign (.slot 64 2140) (.discriminant (.slot 60 19505))],.switchInt (.move (.slot 64 2140)) [(0,63),(1,64)] 8⟩,
   ⟨63,[.live 67,.assign (.slot 67 1221) (.use (.copy (.field (.slot 60 19505) (.adt 330 (some 0)) 0 1221)) true),.assign (.slot 59 1221) (.use (.copy (.slot 67 1221)) true),.dead 67],.call ⟨(.slot 57 1353),(.direct 706 "alloc::vec::impl::push"),[(.move (.slot 58 44366)),(.move (.slot 59 1221))]⟩ 66 65⟩,
   ⟨64,[.live 65,.assign (.slot 65 19504) (.use (.move (.field (.slot 60 19505) (.adt 330 (some 1)) 0 19504)) true),.live 66,.assign (.slot 66 19504) (.use (.move (.slot 65 19504)) true)],.call ⟨(.slot 0 28372),(.direct 1149 "core::result::impl::from_residual"),[(.move (.slot 66 19504))]⟩ 67 65⟩,
   ⟨66,[.dead 59,.dead 58,.assign (.slot 82 2140) (.discriminant (.slot 60 19505))],.switchInt (.move (.slot 82 2140)) [(1,68)] 68⟩,
   ⟨67,[.dead 66,.dead 65,.dead 59,.dead 58,.assign (.slot 83 2140) (.discriminant (.slot 60 19505))],.switchInt (.move (.slot 83 2140)) [(1,69)] 69⟩,
   ⟨68,[.assign (.slot 78 2098) (.use (.lit (.bool false) 2098) true),.dead 60,.dead 57,.dead 56,.dead 54,.dead 52],.jump 51⟩,
   ⟨69,[.assign (.slot 78 2098) (.use (.lit (.bool false) 2098) true),.dead 60,.dead 57,.dead 56,.dead 54,.dead 52,.dead 51,.dead 49],.drop (.slot 46 4687) 1129 70 40⟩,
   ⟨70,[.assign (.slot 79 2098) (.use (.lit (.bool false) 2098) true),.dead 46,.dead 35],.drop (.slot 30 8951) 441 71 3⟩,
   ⟨71,[.assign (.slot 80 2098) (.use (.lit (.bool false) 2098) true),.dead 30,.dead 86,.dead 85,.dead 84,.dead 83,.dead 82,.dead 81,.dead 80,.dead 79,.dead 78,.dead 77,.dead 64,.dead 55,.dead 10,.dead 4,.dead 3,.dead 2,.dead 1,.dead 88,.dead 87],.ret⟩]⟩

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
end helper20

namespace helper21
def ullbc : Body :=
  ⟨746,1,[28822,29200,28806,827,21590,28339,21591,28339,44362,44576,44577,2140,26693,1353,44580,44582,1221,27989,18216,7941,2140,27988,27988,1221,28163,28806,7943,2098,2140,2140,2140],
  [⟨0,[.live 0,.live 11,.live 20,.live 26,.live 27,.live 28,.live 29,.live 30,.assign (.slot 27 2098) (.use (.lit (.bool false) 2098) true),.live 2,.live 3,.live 4,.assign (.slot 4 21590) (.ref .shared (.deref (.slot 1 29200) 8699) (.copy (.metadata (.slot 1 29200) 827)))],.call ⟨(.slot 3 827),(.direct 406 "core::slice::impl::len"),[(.move (.slot 4 21590))]⟩ 2 1⟩,
   ⟨2,[.dead 4],.call ⟨(.slot 2 28806),(.direct 1164 "alloc::vec::impl::with_capacity"),[(.move (.slot 3 827))]⟩ 4 3⟩,
   ⟨4,[.dead 3,.live 5,.live 6,.assign (.slot 6 21591) (.use (.copy (.slot 1 29200)) true)],.call ⟨(.slot 5 28339),(.direct 1154 "core::slice::iter::impl::into_iter"),[(.move (.slot 6 21591))]⟩ 6 5⟩,
   ⟨6,[.dead 6,.live 7,.assign (.slot 7 28339) (.use (.move (.slot 5 28339)) true)],.jump 9⟩,
   ⟨9,[.live 8,.live 9,.live 10,.assign (.slot 10 44577) (.ref .exclusive (.slot 7 28339) (.lit (.unit) 1353)),.assign (.slot 9 44576) (.ref .twoPhase (.deref (.slot 10 44577) 28339) (.lit (.unit) 1353))],.call ⟨(.slot 8 44362),(.direct 1155 "core::slice::iter::impl::next"),[(.move (.slot 9 44576))]⟩ 10 5⟩,
   ⟨10,[.dead 9,.assign (.slot 11 2140) (.discriminant (.slot 8 44362))],.switchInt (.move (.slot 11 2140)) [(0,11),(1,12)] 13⟩,
   ⟨11,[.dead 10,.dead 8,.dead 7,.dead 5,.live 25,.assign (.slot 25 28806) (.use (.move (.slot 2 28806)) true),.assign (.slot 0 28822) (.aggregate (.data 536 (some 0)) [(.move (.slot 25 28806))]),.dead 25,.dead 2,.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 20,.dead 11,.dead 1],.ret⟩,
   ⟨12,[.live 12,.assign (.slot 12 26693) (.use (.copy (.field (.slot 8 44362) (.adt 700 (some 1)) 0 109931)) true),.live 13,.live 14,.assign (.slot 14 44580) (.ref .twoPhase (.slot 2 28806) (.lit (.unit) 1353)),.live 15,.live 16,.live 17,.live 18,.live 19,.assign (.slot 26 7943) (.use (.copy (.field (.deref (.slot 12 26693) 8213) (.adt 161 none) 0 7952)) false),.assign (.slot 19 7941) (.ref .shared (.deref (.slot 26 7943) 829) (.lit (.unit) 1353))],.call ⟨(.slot 18 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 19 7941))]⟩ 14 5⟩,
   ⟨13,[.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 20,.dead 11,.dead 1],.abort false⟩,
   ⟨14,[.dead 19],.call ⟨(.slot 17 27989),(.direct 705 "core::result::impl::branch"),[(.move (.slot 18 18216))]⟩ 15 5⟩,
   ⟨15,[.assign (.slot 27 2098) (.use (.lit (.bool true) 2098) true),.dead 18,.assign (.slot 20 2140) (.discriminant (.slot 17 27989))],.switchInt (.move (.slot 20 2140)) [(0,16),(1,17)] 13⟩,
   ⟨16,[.live 23,.assign (.slot 23 1221) (.use (.copy (.field (.slot 17 27989) (.adt 508 (some 0)) 0 1221)) true),.assign (.slot 16 1221) (.use (.copy (.slot 23 1221)) true),.dead 23,.live 24,.assign (.slot 24 28163) (.use (.copy (.field (.deref (.slot 12 26693) 8213) (.adt 161 none) 1 44586)) true),.assign (.slot 15 44582) (.aggregate (.tuple) [(.move (.slot 16 1221)),(.move (.slot 24 28163))]),.dead 24,.dead 16],.call ⟨(.slot 13 1353),(.direct 1165 "alloc::vec::impl::push"),[(.move (.slot 14 44580)),(.move (.slot 15 44582))]⟩ 19 18⟩,
   ⟨17,[.live 21,.assign (.slot 21 27988) (.use (.move (.field (.slot 17 27989) (.adt 508 (some 1)) 0 27988)) true),.live 22,.assign (.slot 22 27988) (.use (.move (.slot 21 27988)) true)],.call ⟨(.slot 0 28822),(.direct 1166 "core::result::impl::from_residual"),[(.move (.slot 22 27988))]⟩ 20 18⟩,
   ⟨19,[.dead 15,.dead 14,.assign (.slot 28 2140) (.discriminant (.slot 17 27989))],.switchInt (.move (.slot 28 2140)) [(1,21)] 21⟩,
   ⟨20,[.dead 22,.dead 21,.dead 16,.dead 15,.dead 14,.assign (.slot 29 2140) (.discriminant (.slot 17 27989))],.switchInt (.move (.slot 29 2140)) [(1,22)] 22⟩,
   ⟨21,[.assign (.slot 27 2098) (.use (.lit (.bool false) 2098) true),.dead 17,.dead 13,.dead 12,.dead 10,.dead 8],.jump 9⟩,
   ⟨22,[.assign (.slot 27 2098) (.use (.lit (.bool false) 2098) true),.dead 17,.dead 13,.dead 12,.dead 10,.dead 8,.dead 7,.dead 5],.drop (.slot 2 28806) 1167 23 7⟩,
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
end helper21

namespace helper22
def ullbc : Body :=
  ⟨879,1,[9153,50180,1221,50275,50279,18216,18733,2140,31255,31255,1221,18192,50281,7932,7933,7934,7935,18192,18202,50283,50284,2140,7939,2098,3079,1221,50275,50279,18216,7942,2140,31255,31255,1221,3081,9152,22842,22843,1353,7949,7950,7951,7952,2098,2140,2140,2140,2140,2140,2140,2140],
  [⟨0,[.live 0,.live 7,.live 21,.live 30,.live 39,.live 40,.live 41,.live 42,.live 43,.live 44,.live 45,.live 46,.live 47,.live 48,.live 49,.live 50,.assign (.slot 43 2098) (.use (.lit (.bool false) 2098) true),.live 2,.live 3,.live 4,.live 5,.live 6,.assign (.slot 39 7949) (.use (.copy (.field (.deref (.slot 1 50180) 5587) (.adt 116 none) 0 7953)) false),.assign (.slot 6 18733) (.ref .shared (.deref (.slot 39 7949) 829) (.lit (.unit) 1353))],.call ⟨(.slot 5 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 6 18733))]⟩ 2 1⟩,
   ⟨2,[.dead 6],.call ⟨(.slot 4 50279),(.direct 1428 "core::result::impl::map_err"),[(.move (.slot 5 18216)),(.lit (.function 887) 31795)]⟩ 4 3⟩,
   ⟨4,[.dead 5],.call ⟨(.slot 3 50275),(.direct 1429 "core::result::impl::branch"),[(.move (.slot 4 50279))]⟩ 5 3⟩,
   ⟨5,[.dead 4,.assign (.slot 7 2140) (.discriminant (.slot 3 50275))],.switchInt (.move (.slot 7 2140)) [(0,6),(1,7)] 8⟩,
   ⟨6,[.live 10,.assign (.slot 10 1221) (.use (.copy (.field (.slot 3 50275) (.adt 862 (some 0)) 0 1221)) true),.assign (.slot 2 1221) (.use (.copy (.slot 10 1221)) true),.dead 10,.assign (.slot 44 2140) (.discriminant (.slot 3 50275))],.switchInt (.move (.slot 44 2140)) [(1,9)] 9⟩,
   ⟨7,[.live 8,.assign (.slot 8 31255) (.use (.move (.field (.slot 3 50275) (.adt 862 (some 1)) 0 31255)) true),.live 9,.assign (.slot 9 31255) (.use (.move (.slot 8 31255)) true)],.call ⟨(.slot 0 9153),(.direct 878 "core::result::impl::from_residual"),[(.move (.slot 9 31255))]⟩ 11 10⟩,
   ⟨8,[.dead 50,.dead 49,.dead 48,.dead 47,.dead 46,.dead 45,.dead 44,.dead 43,.dead 42,.dead 41,.dead 40,.dead 39,.dead 30,.dead 21,.dead 7,.dead 1],.abort false⟩,
   ⟨9,[.dead 3,.live 11,.live 12,.live 13,.assign (.slot 13 7932) (.use (.copy (.field (.deref (.slot 1 50180) 5587) (.adt 116 none) 1 7956)) true),.live 14,.assign (.slot 40 7950) (.use (.copy (.field (.deref (.slot 1 50180) 5587) (.adt 116 none) 2 7957)) false),.assign (.slot 14 7933) (.ref .shared (.deref (.slot 40 7950) 829) (.lit (.unit) 1353)),.live 15,.assign (.slot 41 7951) (.use (.copy (.field (.deref (.slot 1 50180) 5587) (.adt 116 none) 3 7958)) false),.assign (.slot 15 7934) (.ref .shared (.deref (.slot 41 7951) 829) (.lit (.unit) 1353)),.live 16,.assign (.slot 42 7952) (.use (.copy (.field (.deref (.slot 1 50180) 5587) (.adt 116 none) 4 7959)) false),.assign (.slot 16 7935) (.ref .shared (.deref (.slot 42 7952) 829) (.lit (.unit) 1353)),.assign (.slot 12 50281) (.aggregate (.array 7960 4) [(.move (.slot 13 7932)),(.move (.slot 14 7933)),(.move (.slot 15 7934)),(.move (.slot 16 7935))]),.dead 16,.dead 15,.dead 14,.dead 13],.call ⟨(.slot 11 18192),(.direct 300 "core::array::iter::impl::into_iter"),[(.move (.slot 12 50281))]⟩ 13 12⟩,
   ⟨11,[.dead 9,.dead 8,.assign (.slot 48 2140) (.discriminant (.slot 3 50275))],.switchInt (.move (.slot 48 2140)) [(1,14)] 14⟩,
   ⟨13,[.dead 12,.live 17,.assign (.slot 17 18192) (.use (.move (.slot 11 18192)) true)],.jump 15⟩,
   ⟨14,[.dead 3],.jump 16⟩,
   ⟨15,[.live 18,.live 19,.live 20,.assign (.slot 20 50284) (.ref .exclusive (.slot 17 18192) (.lit (.unit) 1353)),.assign (.slot 19 50283) (.ref .twoPhase (.deref (.slot 20 50284) 18192) (.lit (.unit) 1353))],.call ⟨(.slot 18 18202),(.direct 301 "core::array::iter::impl::next"),[(.move (.slot 19 50283))]⟩ 18 17⟩,
   ⟨16,[.dead 2,.dead 50,.dead 49,.dead 48,.dead 47,.dead 46,.dead 45,.dead 44,.dead 43,.dead 42,.dead 41,.dead 40,.dead 39,.dead 30,.dead 21,.dead 7,.dead 1],.ret⟩,
   ⟨18,[.dead 19,.assign (.slot 21 2140) (.discriminant (.slot 18 18202))],.switchInt (.move (.slot 21 2140)) [(0,20),(1,21)] 8⟩,
   ⟨20,[.dead 20,.dead 18],.drop (.slot 17 18192) 643 22 3⟩,
   ⟨21,[.live 22,.assign (.slot 22 7939) (.use (.copy (.field (.slot 18 18202) (.adt 302 (some 1)) 0 19313)) true),.live 23,.live 24,.live 25,.live 26,.live 27,.live 28,.live 29,.assign (.slot 29 7942) (.ref .shared (.deref (.slot 22 7939) 829) (.lit (.unit) 1353))],.call ⟨(.slot 28 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 29 7942))]⟩ 23 17⟩,
   ⟨22,[.dead 17,.dead 11,.live 38,.assign (.slot 38 1353) (.aggregate (.tuple) []),.assign (.slot 0 9153) (.aggregate (.data 207 (some 0)) [(.move (.slot 38 1353))]),.dead 38,.dead 2,.dead 50,.dead 49,.dead 48,.dead 47,.dead 46,.dead 45,.dead 44,.dead 43,.dead 42,.dead 41,.dead 40,.dead 39,.dead 30,.dead 21,.dead 7,.dead 1],.ret⟩,
   ⟨23,[.dead 29],.call ⟨(.slot 27 50279),(.direct 1428 "core::result::impl::map_err"),[(.move (.slot 28 18216)),(.lit (.function 887) 31795)]⟩ 24 17⟩,
   ⟨24,[.dead 28],.call ⟨(.slot 26 50275),(.direct 1429 "core::result::impl::branch"),[(.move (.slot 27 50279))]⟩ 25 17⟩,
   ⟨25,[.assign (.slot 43 2098) (.use (.lit (.bool true) 2098) true),.dead 27,.assign (.slot 30 2140) (.discriminant (.slot 26 50275))],.switchInt (.move (.slot 30 2140)) [(0,26),(1,27)] 8⟩,
   ⟨26,[.live 33,.assign (.slot 33 1221) (.use (.copy (.field (.slot 26 50275) (.adt 862 (some 0)) 0 1221)) true),.assign (.slot 25 1221) (.use (.copy (.slot 33 1221)) true),.dead 33,.assign (.slot 24 3079) (.ref .shared (.slot 25 1221) (.lit (.unit) 1353)),.live 34,.assign (.slot 34 3081) (.ref .shared (.slot 2 1221) (.lit (.unit) 1353))],.call ⟨(.slot 23 2098),(.direct 23 "core::cmp::PartialEq::ne"),[(.move (.slot 24 3079)),(.move (.slot 34 3081))]⟩ 29 28⟩,
   ⟨27,[.live 31,.assign (.slot 31 31255) (.use (.move (.field (.slot 26 50275) (.adt 862 (some 1)) 0 31255)) true),.live 32,.assign (.slot 32 31255) (.use (.move (.slot 31 31255)) true)],.call ⟨(.slot 0 9153),(.direct 878 "core::result::impl::from_residual"),[(.move (.slot 32 31255))]⟩ 30 28⟩,
   ⟨29,[],.bool (.move (.slot 23 2098)) 31 32⟩,
   ⟨30,[.dead 32,.dead 31,.assign (.slot 47 2140) (.discriminant (.slot 26 50275))],.switchInt (.move (.slot 47 2140)) [(1,33)] 33⟩,
   ⟨31,[.dead 34,.assign (.slot 45 2140) (.discriminant (.slot 26 50275))],.switchInt (.move (.slot 45 2140)) [(1,34)] 34⟩,
   ⟨32,[.dead 34,.assign (.slot 46 2140) (.discriminant (.slot 26 50275))],.switchInt (.move (.slot 46 2140)) [(1,35)] 35⟩,
   ⟨33,[.assign (.slot 43 2098) (.use (.lit (.bool false) 2098) true),.dead 26,.dead 25,.dead 24],.jump 36⟩,
   ⟨34,[.assign (.slot 43 2098) (.use (.lit (.bool false) 2098) true),.dead 26,.dead 25,.dead 24,.live 35,.live 36,.live 37,.assign (.slot 37 22843) (.use (.lit (.text "deferred Role-2 key-switch opening requires uniform Role-2 PCS context") 3210) true),.assign (.slot 36 22842) (.ref .shared (.deref (.slot 37 22843) 2172) (.copy (.metadata (.slot 37 22843) 827)))],.call ⟨(.slot 35 9152),(.direct 884 "snarks::packed_key_switch::error"),[(.move (.slot 36 22842))]⟩ 37 17⟩,
   ⟨35,[.assign (.slot 43 2098) (.use (.lit (.bool false) 2098) true),.dead 26,.dead 25,.dead 24,.dead 23,.dead 22,.dead 20,.dead 18],.jump 15⟩,
   ⟨36,[.dead 23,.dead 22,.dead 20,.dead 18],.drop (.slot 17 18192) 643 38 3⟩,
   ⟨37,[.dead 36,.assign (.slot 0 9153) (.aggregate (.data 207 (some 1)) [(.move (.slot 35 9152))]),.dead 35,.dead 37],.jump 36⟩,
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
end helper22

namespace inputBind
def ullbc : Body :=
  ⟨881,7,[9153,7828,22056,22058,19182,16255,780,50307,31266,9153,50308,50309,19178,19196,2140,31255,31255,1353,827,31280,31284,50311,2140,31255,31255,827,2098,827,29208,827,827,9152,22842,22843,4687,40566,40570,19293,50316,50321,50323,50324,7963,18256,19313,18762,18763,18265,2140,31255,31255,4687,1353,8112,8114,50326,50327,50340,50344,50346,50347,4687,24185,24186,780,50348,1353,22409,19330,22968,18322,18323,18324,2098,2140,2140,2140,2140,2140,2140,2140,2140,2140,29540,99685],
  [⟨0,[.live 0,.live 14,.live 22,.live 48,.live 67,.live 68,.live 69,.live 70,.live 71,.live 72,.live 73,.live 74,.live 75,.live 76,.live 77,.live 78,.live 79,.live 80,.live 81,.live 82,.assign (.slot 73 2098) (.use (.lit (.bool false) 2098) true),.live 8,.live 9,.live 10,.assign (.slot 10 50308) (.ref .shared (.deref (.slot 2 22056) 5587) (.lit (.unit) 1353)),.live 11,.assign (.slot 11 50309) (.ref .shared (.deref (.slot 3 22058) 4584) (.lit (.unit) 1353)),.live 12,.assign (.slot 12 19178) (.ref .shared (.deref (.slot 4 19182) 2201) (.copy (.metadata (.slot 4 19182) 827))),.live 13,.assign (.slot 13 19196) (.ref .shared (.deref (.slot 5 16255) 2201) (.copy (.metadata (.slot 5 16255) 827)))],.call ⟨(.slot 9 9153),(.direct 994 "snarks::packed_key_switch::canonical::protocol::preflight"),[(.move (.slot 10 50308)),(.move (.slot 11 50309)),(.move (.slot 12 19178)),(.move (.slot 13 19196))]⟩ 2 1⟩,
   ⟨2,[.dead 13,.dead 12,.dead 11,.dead 10],.call ⟨(.slot 8 31266),(.direct 880 "core::result::impl::branch"),[(.move (.slot 9 9153))]⟩ 4 3⟩,
   ⟨4,[.dead 9,.assign (.slot 14 2140) (.discriminant (.slot 8 31266))],.switchInt (.move (.slot 14 2140)) [(0,5),(1,6)] 7⟩,
   ⟨5,[.live 17,.assign (.slot 17 1353) (.use (.copy (.field (.slot 8 31266) (.adt 584 (some 0)) 0 1353)) true),.dead 17,.assign (.slot 74 2140) (.discriminant (.slot 8 31266))],.switchInt (.move (.slot 74 2140)) [(1,8)] 8⟩,
   ⟨6,[.live 15,.assign (.slot 15 31255) (.use (.move (.field (.slot 8 31266) (.adt 584 (some 1)) 0 31255)) true),.live 16,.assign (.slot 16 31255) (.use (.move (.slot 15 31255)) true)],.call ⟨(.slot 0 9153),(.direct 878 "core::result::impl::from_residual"),[(.move (.slot 16 31255))]⟩ 10 9⟩,
   ⟨7,[.dead 82,.dead 81,.dead 80,.dead 79,.dead 78,.dead 77,.dead 76,.dead 75,.dead 74,.dead 73,.dead 72,.dead 71,.dead 70,.dead 69,.dead 68,.dead 67,.dead 48,.dead 22,.dead 14,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 84,.dead 83],.abort false⟩,
   ⟨8,[.dead 8,.live 18,.live 19,.live 20,.live 21,.assign (.slot 21 50311) (.ref .shared (.field (.deref (.slot 3 22058) 4584) (.adt 72 none) 0 14869) (.lit (.unit) 1353))],.call ⟨(.slot 20 31284),(.direct 882 "snarks::packed_key_switch::impl::digits"),[(.move (.slot 21 50311))]⟩ 12 11⟩,
   ⟨10,[.dead 16,.dead 15,.assign (.slot 79 2140) (.discriminant (.slot 8 31266))],.switchInt (.move (.slot 79 2140)) [(1,13)] 13⟩,
   ⟨12,[.dead 21],.call ⟨(.slot 19 31280),(.direct 883 "core::result::impl::branch"),[(.move (.slot 20 31284))]⟩ 14 3⟩,
   ⟨13,[.dead 8,.dead 82,.dead 81,.dead 80,.dead 79,.dead 78,.dead 77,.dead 76,.dead 75,.dead 74,.dead 73,.dead 72,.dead 71,.dead 70,.dead 69,.dead 68,.dead 67,.dead 48,.dead 22,.dead 14,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 84,.dead 83],.ret⟩,
   ⟨14,[.dead 20,.assign (.slot 22 2140) (.discriminant (.slot 19 31280))],.switchInt (.move (.slot 22 2140)) [(0,15),(1,16)] 7⟩,
   ⟨15,[.live 25,.assign (.slot 25 827) (.use (.copy (.field (.slot 19 31280) (.adt 585 (some 0)) 0 827)) true),.assign (.slot 18 827) (.use (.copy (.slot 25 827)) true),.dead 25,.assign (.slot 75 2140) (.discriminant (.slot 19 31280))],.switchInt (.move (.slot 75 2140)) [(1,17)] 17⟩,
   ⟨16,[.live 23,.assign (.slot 23 31255) (.use (.move (.field (.slot 19 31280) (.adt 585 (some 1)) 0 31255)) true),.live 24,.assign (.slot 24 31255) (.use (.move (.slot 23 31255)) true)],.call ⟨(.slot 0 9153),(.direct 878 "core::result::impl::from_residual"),[(.move (.slot 24 31255))]⟩ 19 18⟩,
   ⟨17,[.dead 19,.live 26,.live 27,.live 28,.assign (.slot 28 29208) (.ref .shared (.deref (.slot 7 50307) 8219) (.copy (.metadata (.slot 7 50307) 827)))],.call ⟨(.slot 27 827),(.direct 296 "core::slice::impl::len"),[(.move (.slot 28 29208))]⟩ 21 20⟩,
   ⟨19,[.dead 24,.dead 23,.assign (.slot 78 2140) (.discriminant (.slot 19 31280))],.switchInt (.move (.slot 78 2140)) [(1,22)] 22⟩,
   ⟨21,[.dead 28,.live 29,.live 30,.assign (.slot 30 827) (.use (.copy (.slot 18 827)) true),.assign (.slot 29 827) (.binary .wrapAdd (.move (.slot 30 827)) (.lit (.uint .usize 1) 827)),.dead 30,.assign (.slot 26 2098) (.binary .ne (.move (.slot 27 827)) (.move (.slot 29 827)))],.bool (.move (.slot 26 2098)) 23 24⟩,
   ⟨22,[.dead 19],.jump 25⟩,
   ⟨23,[.dead 29,.dead 27,.live 31,.live 32,.live 33,.assign (.slot 33 22843) (.use (.lit (.text "virtual-input key-switch private source counts") 3554) true),.assign (.slot 32 22842) (.ref .shared (.deref (.slot 33 22843) 2172) (.copy (.metadata (.slot 33 22843) 827)))],.call ⟨(.slot 31 9152),(.direct 884 "snarks::packed_key_switch::error"),[(.move (.slot 32 22842))]⟩ 27 26⟩,
   ⟨24,[.dead 29,.dead 27,.dead 26,.live 34,.live 35,.live 36,.live 37,.live 38,.live 39,.live 40,.live 41,.live 42,.assign (.slot 67 22409) (.use (.copy (.field (.deref (.slot 2 22056) 5587) (.adt 116 none) 0 18339)) false),.assign (.slot 42 7963) (.ref .shared (.deref (.slot 67 22409) 829) (.lit (.unit) 1353)),.live 43,.assign (.slot 68 19330) (.use (.copy (.field (.deref (.slot 2 22056) 5587) (.adt 116 none) 1 18340)) false),.assign (.slot 43 18256) (.ref .shared (.deref (.slot 68 19330) 829) (.lit (.unit) 1353)),.live 44,.assign (.slot 69 22968) (.use (.copy (.field (.deref (.slot 2 22056) 5587) (.adt 116 none) 2 18341)) false),.assign (.slot 44 19313) (.ref .shared (.deref (.slot 69 22968) 829) (.lit (.unit) 1353)),.live 45,.assign (.slot 70 18322) (.use (.copy (.field (.deref (.slot 2 22056) 5587) (.adt 116 none) 3 110055)) false),.assign (.slot 45 18762) (.ref .shared (.deref (.slot 70 18322) 829) (.lit (.unit) 1353)),.live 46,.assign (.slot 71 18323) (.use (.copy (.field (.deref (.slot 2 22056) 5587) (.adt 116 none) 4 22500)) false),.assign (.slot 46 18763) (.ref .shared (.deref (.slot 71 18323) 829) (.lit (.unit) 1353)),.live 47,.assign (.slot 72 18324) (.use (.copy (.field (.deref (.slot 2 22056) 5587) (.adt 116 none) 5 27030)) false),.assign (.slot 47 18265) (.ref .shared (.deref (.slot 72 18324) 829) (.lit (.unit) 1353)),.assign (.slot 41 50324) (.aggregate (.array 22428 6) [(.move (.slot 42 7963)),(.move (.slot 43 18256)),(.move (.slot 44 19313)),(.move (.slot 45 18762)),(.move (.slot 46 18763)),(.move (.slot 47 18265))]),.dead 47,.dead 46,.dead 45,.dead 44,.dead 43,.dead 42,.assign (.slot 40 50323) (.ref .shared (.slot 41 50324) (.lit (.unit) 1353)),.assign (.slot 39 50321) (.ref .shared (.deref (.slot 40 50323) 110056) (.lit (.unit) 1353)),.assign (.slot 38 50316) (.cast (.unsize 50321 110058 6) (.move (.slot 39 50321))),.dead 39],.call ⟨(.slot 37 19293),(.direct 345 "snarks::packed_oracle::parameter_contexts"),[(.move (.slot 38 50316))]⟩ 29 28⟩,
   ⟨25,[.dead 18,.dead 82,.dead 81,.dead 80,.dead 79,.dead 78,.dead 77,.dead 76,.dead 75,.dead 74,.dead 73,.dead 72,.dead 71,.dead 70,.dead 69,.dead 68,.dead 67,.dead 48,.dead 22,.dead 14,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 84,.dead 83],.ret⟩,
   ⟨27,[.dead 32,.assign (.slot 0 9153) (.aggregate (.data 207 (some 1)) [(.move (.slot 31 9152))]),.dead 31,.dead 33,.dead 26],.jump 25⟩,
   ⟨29,[.dead 38],.call ⟨(.slot 36 40570),(.direct 992 "core::result::impl::map_err"),[(.move (.slot 37 19293)),(.lit (.function 887) 31795)]⟩ 30 3⟩,
   ⟨30,[.dead 37],.call ⟨(.slot 35 40566),(.direct 993 "core::result::impl::branch"),[(.move (.slot 36 40570))]⟩ 31 3⟩,
   ⟨31,[.dead 36,.assign (.slot 48 2140) (.discriminant (.slot 35 40566))],.switchInt (.move (.slot 48 2140)) [(0,32),(1,33)] 7⟩,
   ⟨32,[.live 51,.assign (.slot 51 4687) (.use (.move (.field (.slot 35 40566) (.adt 642 (some 0)) 0 4687)) true),.assign (.slot 73 2098) (.use (.lit (.bool true) 2098) true),.assign (.slot 34 4687) (.use (.move (.slot 51 4687)) true),.dead 51,.assign (.slot 76 2140) (.discriminant (.slot 35 40566))],.switchInt (.move (.slot 76 2140)) [(0,34)] 34⟩,
   ⟨33,[.live 49,.assign (.slot 49 31255) (.use (.move (.field (.slot 35 40566) (.adt 642 (some 1)) 0 31255)) true),.live 50,.assign (.slot 50 31255) (.use (.move (.slot 49 31255)) true)],.call ⟨(.slot 0 9153),(.direct 878 "core::result::impl::from_residual"),[(.move (.slot 50 31255))]⟩ 36 35⟩,
   ⟨34,[.dead 41,.dead 40,.dead 35,.live 52,.live 53,.assign (.slot 53 8112) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 54,.live 55,.live 56,.live 83,.assign (.slot 83 29540) (.aggregate (.array 2167 39) [(.lit (.uint .u8 72) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 66) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 45) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 112) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 107) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 121) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 119) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 104) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 49) 2167),(.lit (.uint .u8 54) 2167)]),.live 84,.assign (.slot 84 99685) (.ref .shared (.slot 83 29540) (.lit (.unit) 1353)),.assign (.slot 56 50327) (.use (.move (.slot 84 99685)) true),.assign (.slot 55 50326) (.ref .shared (.deref (.slot 56 50327) 29540) (.lit (.unit) 1353)),.assign (.slot 54 8114) (.cast (.unsize 50326 110059 39) (.move (.slot 55 50326))),.dead 55,.live 57,.live 58,.live 59,.live 60,.assign (.slot 60 50347) (.use (.copy (.slot 3 22058)) true),.live 61,.assign (.slot 73 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 61 4687) (.use (.move (.slot 34 4687)) true),.live 62,.assign (.slot 62 24185) (.use (.copy (.slot 4 19182)) true),.live 63,.assign (.slot 63 24186) (.use (.copy (.slot 5 16255)) true),.live 64,.assign (.slot 64 780) (.use (.copy (.slot 6 780)) true),.live 65,.assign (.slot 65 50348) (.use (.copy (.slot 7 50307)) true),.assign (.slot 59 50346) (.aggregate (.tuple) [(.move (.slot 60 50347)),(.copy (.global 5 827)),(.move (.slot 61 4687)),(.move (.slot 62 24185)),(.move (.slot 63 24186)),(.move (.slot 64 780)),(.move (.slot 65 50348))]),.dead 65,.dead 64,.dead 63,.dead 62,.dead 61,.dead 60,.assign (.slot 58 50344) (.ref .shared (.slot 59 50346) (.lit (.unit) 1353)),.assign (.slot 57 50340) (.ref .shared (.deref (.slot 58 50344) 110063) (.lit (.unit) 1353))],.call ⟨(.slot 52 1353),(.direct 1431 "helper::transcript::impl::append_message"),[(.move (.slot 53 8112)),(.move (.slot 54 8114)),(.move (.slot 57 50340))]⟩ 38 37⟩,
   ⟨36,[.dead 50,.dead 49,.assign (.slot 77 2140) (.discriminant (.slot 35 40566))],.switchInt (.move (.slot 77 2140)) [(0,39)] 39⟩,
   ⟨38,[.dead 57,.dead 54,.dead 53],.drop (.slot 59 50346) 1916 42 40⟩,
   ⟨39,[.dead 41,.dead 40,.dead 35,.assign (.slot 73 2098) (.use (.lit (.bool false) 2098) true),.dead 34],.jump 25⟩,
   ⟨42,[.dead 59,.dead 58,.dead 56,.dead 52,.live 66,.assign (.slot 66 1353) (.aggregate (.tuple) []),.assign (.slot 0 9153) (.aggregate (.data 207 (some 0)) [(.move (.slot 66 1353))]),.dead 66,.assign (.slot 73 2098) (.use (.lit (.bool false) 2098) true),.dead 34,.dead 18,.dead 82,.dead 81,.dead 80,.dead 79,.dead 78,.dead 77,.dead 76,.dead 75,.dead 74,.dead 73,.dead 72,.dead 71,.dead 70,.dead 69,.dead 68,.dead 67,.dead 48,.dead 22,.dead 14,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 84,.dead 83],.ret⟩]⟩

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
  ⟨890,3,[31325,7828,18733,50423,1353,30393,17369,50425,50426,50432,50433,50430,1221,50275,50279,18216,7941,2140,31255,31255,1221,2095,7942,2095,8011,16277,50434,24432,32755,827,7950,827,7951,6536,50436,50437,2098,2140,2140,2140,20594,99692,23073,99693],
  [⟨0,[.live 0,.live 17,.live 36,.live 37,.live 38,.live 39,.assign (.slot 36 2098) (.use (.lit (.bool false) 2098) true),.live 4,.live 5,.assign (.slot 5 30393) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 6,.live 7,.live 8,.live 40,.assign (.slot 40 20594) (.aggregate (.array 2167 44) [(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 107) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 121) 2167),(.lit (.uint .u8 45) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 119) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 104) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 107) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 119) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 112) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 49) 2167),(.lit (.uint .u8 54) 2167)]),.live 41,.assign (.slot 41 99692) (.ref .shared (.slot 40 20594) (.lit (.unit) 1353)),.assign (.slot 8 50426) (.use (.move (.slot 41 99692)) true),.assign (.slot 7 50425) (.ref .shared (.deref (.slot 8 50426) 20594) (.lit (.unit) 1353)),.assign (.slot 6 17369) (.cast (.unsize 50425 7673 44) (.move (.slot 7 50425))),.dead 7,.live 9,.live 10,.live 11,.live 12,.live 13,.live 14,.live 15,.live 16,.assign (.slot 16 7941) (.ref .shared (.deref (.slot 2 18733) 829) (.lit (.unit) 1353))],.call ⟨(.slot 15 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 16 7941))]⟩ 2 1⟩,
   ⟨2,[.dead 16],.call ⟨(.slot 14 50279),(.direct 1428 "core::result::impl::map_err"),[(.move (.slot 15 18216)),(.lit (.function 887) 31795)]⟩ 4 3⟩,
   ⟨4,[.dead 15],.call ⟨(.slot 13 50275),(.direct 1429 "core::result::impl::branch"),[(.move (.slot 14 50279))]⟩ 5 3⟩,
   ⟨5,[.assign (.slot 36 2098) (.use (.lit (.bool true) 2098) true),.dead 14,.assign (.slot 17 2140) (.discriminant (.slot 13 50275))],.switchInt (.move (.slot 17 2140)) [(0,6),(1,7)] 8⟩,
   ⟨6,[.live 20,.assign (.slot 20 1221) (.use (.copy (.field (.slot 13 50275) (.adt 862 (some 0)) 0 1221)) true),.assign (.slot 12 1221) (.use (.copy (.slot 20 1221)) true),.dead 20,.live 21,.live 22,.assign (.slot 22 7942) (.ref .shared (.deref (.slot 2 18733) 829) (.lit (.unit) 1353)),.live 23,.live 24,.live 25,.live 26,.assign (.slot 26 50434) (.ref .shared (.deref (.slot 3 50423) 31236) (.lit (.unit) 1353))],.call ⟨(.slot 25 16277),(.direct 1435 "algebra::matrix_weighted::impl::values"),[(.move (.slot 26 50434))]⟩ 10 9⟩,
   ⟨7,[.live 18,.assign (.slot 18 31255) (.use (.move (.field (.slot 13 50275) (.adt 862 (some 1)) 0 31255)) true),.live 19,.assign (.slot 19 31255) (.use (.move (.slot 18 31255)) true)],.call ⟨(.slot 0 31325),(.direct 1436 "core::result::impl::from_residual"),[(.move (.slot 19 31255))]⟩ 11 9⟩,
   ⟨8,[.dead 39,.dead 38,.dead 37,.dead 36,.dead 17,.dead 3,.dead 2,.dead 1,.dead 43,.dead 42,.dead 41,.dead 40],.abort false⟩,
   ⟨10,[.assign (.slot 24 8011) (.ref .shared (.deref (.slot 25 16277) 2201) (.copy (.metadata (.slot 25 16277) 827))),.dead 26],.call ⟨(.slot 23 2095),(.direct 330 "alloc::slice::impl::to_vec"),[(.move (.slot 24 8011))]⟩ 12 9⟩,
   ⟨11,[.dead 19,.dead 18,.dead 12,.dead 9,.dead 6,.dead 5,.assign (.slot 38 2140) (.discriminant (.slot 13 50275))],.switchInt (.move (.slot 38 2140)) [(1,13)] 13⟩,
   ⟨12,[.dead 24],.call ⟨(.slot 21 2095),(.direct 331 "pcs::matrix_weighted::backend::CanonicalPcs::normalize_values"),[(.move (.slot 22 7942)),(.move (.slot 23 2095))]⟩ 14 9⟩,
   ⟨13,[.assign (.slot 36 2098) (.use (.lit (.bool false) 2098) true),.dead 13,.dead 11,.dead 10,.dead 8,.dead 4,.dead 39,.dead 38,.dead 37,.dead 36,.dead 17,.dead 3,.dead 2,.dead 1,.dead 43,.dead 42,.dead 41,.dead 40],.ret⟩,
   ⟨14,[.dead 23,.dead 22,.assign (.slot 11 50430) (.aggregate (.tuple) [(.move (.slot 12 1221)),(.move (.slot 21 2095))]),.dead 21,.dead 12,.assign (.slot 10 50433) (.ref .shared (.slot 11 50430) (.lit (.unit) 1353)),.assign (.slot 9 50432) (.ref .shared (.deref (.slot 10 50433) 50430) (.lit (.unit) 1353))],.call ⟨(.slot 4 1353),(.direct 1437 "helper::transcript::impl::append_message"),[(.move (.slot 5 30393)),(.move (.slot 6 17369)),(.move (.slot 9 50432))]⟩ 16 15⟩,
   ⟨16,[.dead 9,.dead 6,.dead 5],.drop (.slot 11 50430) 1919 18 9⟩,
   ⟨18,[.dead 25,.assign (.slot 37 2140) (.discriminant (.slot 13 50275))],.switchInt (.move (.slot 37 2140)) [(1,19)] 19⟩,
   ⟨19,[.assign (.slot 36 2098) (.use (.lit (.bool false) 2098) true),.dead 13,.dead 11,.dead 10,.dead 8,.dead 4,.live 27,.live 28,.assign (.slot 28 32755) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 29,.live 30,.assign (.slot 30 7950) (.ref .shared (.deref (.slot 2 18733) 829) (.lit (.unit) 1353))],.call ⟨(.slot 29 827),(.direct 120 "pcs::matrix_weighted::whir::impl::num_vars"),[(.move (.slot 30 7950))]⟩ 21 20⟩,
   ⟨21,[.dead 30,.live 31,.live 32,.assign (.slot 32 7951) (.ref .shared (.deref (.slot 2 18733) 829) (.lit (.unit) 1353))],.call ⟨(.slot 31 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 32 7951))]⟩ 23 22⟩,
   ⟨23,[.dead 32,.live 33,.live 34,.live 35,.live 42,.assign (.slot 42 23073) (.aggregate (.array 2167 49) [(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 107) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 121) 2167),(.lit (.uint .u8 45) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 119) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 104) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 112) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 104) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 103) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 49) 2167),(.lit (.uint .u8 54) 2167)]),.live 43,.assign (.slot 43 99693) (.ref .shared (.slot 42 23073) (.lit (.unit) 1353)),.assign (.slot 35 50437) (.use (.move (.slot 43 99693)) true),.assign (.slot 34 50436) (.ref .shared (.deref (.slot 35 50437) 23073) (.lit (.unit) 1353)),.assign (.slot 33 6536) (.cast (.unsize 50436 22565 49) (.move (.slot 34 50436))),.dead 34],.call ⟨(.slot 27 24432),(.direct 585 "snarks::virtual_queries::point"),[(.move (.slot 28 32755)),(.move (.slot 29 827)),(.move (.slot 31 827)),(.move (.slot 33 6536))]⟩ 25 24⟩,
   ⟨25,[.dead 33,.dead 31,.dead 29,.dead 28],.call ⟨(.slot 0 31325),(.direct 1438 "core::result::impl::map_err"),[(.move (.slot 27 24432)),(.lit (.function 1439) 50486)]⟩ 26 3⟩,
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
  ⟨894,2,[31364,18836,50602,2098,19493,1221,50275,50279,18216,7932,2140,31255,31255,1221,19510,9152,3758,4374,8214,7937,19512,19513,19514,19515,2098,2140,2140,2140,2140],
  [⟨0,[.live 0,.live 10,.live 24,.live 25,.live 26,.live 27,.live 28,.assign (.slot 24 2098) (.use (.lit (.bool false) 2098) true),.live 3,.live 4,.live 5,.live 6,.live 7,.live 8,.live 9,.assign (.slot 9 7932) (.ref .shared (.deref (.slot 1 18836) 829) (.lit (.unit) 1353))],.call ⟨(.slot 8 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 9 7932))]⟩ 2 1⟩,
   ⟨2,[.dead 9],.call ⟨(.slot 7 50279),(.direct 1428 "core::result::impl::map_err"),[(.move (.slot 8 18216)),(.lit (.function 887) 31795)]⟩ 4 3⟩,
   ⟨4,[.dead 8],.call ⟨(.slot 6 50275),(.direct 1429 "core::result::impl::branch"),[(.move (.slot 7 50279))]⟩ 5 3⟩,
   ⟨5,[.assign (.slot 24 2098) (.use (.lit (.bool true) 2098) true),.dead 7,.assign (.slot 10 2140) (.discriminant (.slot 6 50275))],.switchInt (.move (.slot 10 2140)) [(0,6),(1,7)] 8⟩,
   ⟨6,[.live 13,.assign (.slot 13 1221) (.use (.copy (.field (.slot 6 50275) (.adt 862 (some 0)) 0 1221)) true),.assign (.slot 5 1221) (.use (.copy (.slot 13 1221)) true),.dead 13,.assign (.slot 4 19493) (.ref .shared (.slot 5 1221) (.lit (.unit) 1353)),.live 14,.assign (.slot 14 19510) (.ref .shared (.field (.deref (.slot 2 50602) 4584) (.adt 72 none) 1 1221) (.lit (.unit) 1353))],.call ⟨(.slot 3 2098),(.direct 23 "core::cmp::PartialEq::ne"),[(.move (.slot 4 19493)),(.move (.slot 14 19510))]⟩ 10 9⟩,
   ⟨7,[.live 11,.assign (.slot 11 31255) (.use (.move (.field (.slot 6 50275) (.adt 862 (some 1)) 0 31255)) true),.live 12,.assign (.slot 12 31255) (.use (.move (.slot 11 31255)) true)],.call ⟨(.slot 0 31364),(.direct 1449 "core::result::impl::from_residual"),[(.move (.slot 12 31255))]⟩ 11 9⟩,
   ⟨8,[.dead 28,.dead 27,.dead 26,.dead 25,.dead 24,.dead 10,.dead 2,.dead 1],.abort false⟩,
   ⟨10,[],.bool (.move (.slot 3 2098)) 12 13⟩,
   ⟨11,[.dead 12,.dead 11,.assign (.slot 27 2140) (.discriminant (.slot 6 50275))],.switchInt (.move (.slot 27 2140)) [(1,14)] 14⟩,
   ⟨12,[.dead 14,.assign (.slot 25 2140) (.discriminant (.slot 6 50275))],.switchInt (.move (.slot 25 2140)) [(1,15)] 15⟩,
   ⟨13,[.dead 14,.assign (.slot 26 2140) (.discriminant (.slot 6 50275))],.switchInt (.move (.slot 26 2140)) [(1,16)] 16⟩,
   ⟨14,[.assign (.slot 24 2098) (.use (.lit (.bool false) 2098) true),.dead 6,.dead 5,.dead 4],.jump 17⟩,
   ⟨15,[.assign (.slot 24 2098) (.use (.lit (.bool false) 2098) true),.dead 6,.dead 5,.dead 4,.live 15,.live 16,.live 17,.assign (.slot 17 4374) (.use (.lit (.text "switching key context mismatch") 3088) true),.assign (.slot 16 3758) (.ref .shared (.deref (.slot 17 4374) 2172) (.copy (.metadata (.slot 17 4374) 827)))],.call ⟨(.slot 15 9152),(.direct 884 "snarks::packed_key_switch::error"),[(.move (.slot 16 3758))]⟩ 19 18⟩,
   ⟨16,[.assign (.slot 24 2098) (.use (.lit (.bool false) 2098) true),.dead 6,.dead 5,.dead 4,.dead 3,.live 18,.live 19,.assign (.slot 19 7937) (.ref .shared (.deref (.slot 1 18836) 829) (.lit (.unit) 1353)),.live 20,.live 21,.live 22,.live 23,.assign (.slot 23 19515) (.ref .shared (.field (.deref (.slot 2 50602) 4584) (.adt 72 none) 2 4891) (.lit (.unit) 1353)),.assign (.slot 22 19514) (.ref .shared (.deref (.slot 23 19515) 4891) (.lit (.unit) 1353))],.call ⟨(.slot 21 19513),(.direct 108 "alloc::vec::impl::deref"),[(.move (.slot 22 19514))]⟩ 21 20⟩,
   ⟨17,[.dead 3,.dead 28,.dead 27,.dead 26,.dead 25,.dead 24,.dead 10,.dead 2,.dead 1],.ret⟩,
   ⟨19,[.dead 16,.assign (.slot 0 31364) (.aggregate (.data 593 (some 1)) [(.move (.slot 15 9152))]),.dead 15,.dead 17],.jump 17⟩,
   ⟨21,[.assign (.slot 20 19512) (.ref .shared (.deref (.slot 21 19513) 8219) (.copy (.metadata (.slot 21 19513) 827))),.dead 22],.call ⟨(.slot 18 8214),(.direct 359 "snarks::packed_oracle::key_columns"),[(.move (.slot 19 7937)),(.move (.slot 20 19512))]⟩ 23 22⟩,
   ⟨23,[.dead 20,.dead 19,.assign (.slot 0 31364) (.aggregate (.data 593 (some 0)) [(.move (.slot 18 8214))]),.dead 23,.dead 21,.dead 18,.dead 28,.dead 27,.dead 26,.dead 25,.dead 24,.dead 10,.dead 2,.dead 1],.ret⟩]⟩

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
  ⟨951,1,[39833,51072,1221,39829,39833,18216,18733,2140,29315,29315,1221,1664,1353,51074,17049,51076,51077,1353,51078,17737,7845,3079,1353,51079,17391,51081,42721,26585,4652,827,1353,42952,7855,51082,51083,26585,4652,827,1221,51084,7954,2140,2140,2140,45553,99707],
  [⟨0,[.live 0,.live 7,.live 40,.live 41,.live 42,.live 43,.live 2,.live 3,.live 4,.live 5,.live 6,.assign (.slot 40 7954) (.use (.copy (.field (.deref (.slot 1 51072) 39825) (.adt 627 none) 0 7955)) false),.assign (.slot 6 18733) (.ref .shared (.deref (.slot 40 7954) 829) (.lit (.unit) 1353))],.call ⟨(.slot 5 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 6 18733))]⟩ 2 1⟩,
   ⟨2,[.dead 6],.call ⟨(.slot 4 39833),(.direct 1484 "core::result::impl::map_err"),[(.move (.slot 5 18216)),(.lit (.function 1258) 46651)]⟩ 4 3⟩,
   ⟨4,[.dead 5],.call ⟨(.slot 3 39829),(.direct 952 "core::result::impl::branch"),[(.move (.slot 4 39833))]⟩ 5 3⟩,
   ⟨5,[.dead 4,.assign (.slot 7 2140) (.discriminant (.slot 3 39829))],.switchInt (.move (.slot 7 2140)) [(0,6),(1,7)] 8⟩,
   ⟨6,[.live 10,.assign (.slot 10 1221) (.use (.copy (.field (.slot 3 39829) (.adt 628 (some 0)) 0 1221)) true),.assign (.slot 2 1221) (.use (.copy (.slot 10 1221)) true),.dead 10,.assign (.slot 41 2140) (.discriminant (.slot 3 39829))],.switchInt (.move (.slot 41 2140)) [(1,9)] 9⟩,
   ⟨7,[.live 8,.assign (.slot 8 29315) (.use (.move (.field (.slot 3 39829) (.adt 628 (some 1)) 0 29315)) true),.live 9,.assign (.slot 9 29315) (.use (.move (.slot 8 29315)) true)],.call ⟨(.slot 0 39833),(.direct 1485 "core::result::impl::from_residual"),[(.move (.slot 9 29315))]⟩ 11 10⟩,
   ⟨8,[.dead 43,.dead 42,.dead 41,.dead 40,.dead 7,.dead 1,.dead 45,.dead 44],.abort false⟩,
   ⟨9,[.dead 3,.live 11],.call ⟨(.slot 11 1664),(.direct 57 "pcs::utils::hash::Hash::new"),[]⟩ 13 12⟩,
   ⟨11,[.dead 9,.dead 8,.assign (.slot 42 2140) (.discriminant (.slot 3 39829))],.switchInt (.move (.slot 42 2140)) [(1,14)] 14⟩,
   ⟨13,[.live 12,.live 13,.assign (.slot 13 51074) (.ref .twoPhase (.slot 11 1664) (.lit (.unit) 1353)),.live 14,.live 15,.live 16,.live 44,.assign (.slot 44 45553) (.aggregate (.array 2167 36) [(.lit (.uint .u8 72) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 66) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 83) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 107) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 100) 2167),(.lit (.uint .u8 86) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 80) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 120) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 49) 2167),(.lit (.uint .u8 54) 2167)]),.live 45,.assign (.slot 45 99707) (.ref .shared (.slot 44 45553) (.lit (.unit) 1353)),.assign (.slot 16 51077) (.use (.move (.slot 45 99707)) true),.assign (.slot 15 51076) (.ref .shared (.deref (.slot 16 51077) 45553) (.lit (.unit) 1353)),.assign (.slot 14 17049) (.cast (.unsize 51076 7863 36) (.move (.slot 15 51076))),.dead 15],.call ⟨(.slot 12 1353),(.direct 62 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 13 51074)),(.move (.slot 14 17049))]⟩ 16 15⟩,
   ⟨14,[.dead 3,.dead 2,.dead 43,.dead 42,.dead 41,.dead 40,.dead 7,.dead 1,.dead 45,.dead 44],.ret⟩,
   ⟨16,[.dead 14,.dead 13,.dead 16,.dead 12,.live 17,.live 18,.assign (.slot 18 51078) (.ref .twoPhase (.slot 11 1664) (.lit (.unit) 1353)),.live 19,.live 20,.live 21,.assign (.slot 21 3079) (.ref .shared (.slot 2 1221) (.lit (.unit) 1353))],.call ⟨(.slot 20 7845),(.direct 1486 "pcs::utils::hash::impl::as_ref"),[(.move (.slot 21 3079))]⟩ 18 15⟩,
   ⟨18,[.assign (.slot 19 17737) (.ref .shared (.deref (.slot 20 7845) 3196) (.copy (.metadata (.slot 20 7845) 827))),.dead 21],.call ⟨(.slot 17 1353),(.direct 62 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 18 51078)),(.move (.slot 19 17737))]⟩ 19 15⟩,
   ⟨19,[.dead 19,.dead 18,.dead 20,.dead 17,.live 22,.live 23,.assign (.slot 23 51079) (.ref .twoPhase (.slot 11 1664) (.lit (.unit) 1353)),.live 24,.live 25,.live 26,.live 27,.live 28,.live 29,.assign (.slot 29 827) (.use (.copy (.field (.deref (.slot 1 51072) 39825) (.adt 627 none) 1 827)) true),.assign (.slot 28 4652) (.cast (.scalar .usize .u64) (.move (.slot 29 827))),.dead 29],.call ⟨(.slot 27 26585),(.direct 1098 "core::num::impl::to_le_bytes"),[(.move (.slot 28 4652))]⟩ 20 15⟩,
   ⟨20,[.dead 28,.assign (.slot 26 42721) (.ref .shared (.slot 27 26585) (.lit (.unit) 1353)),.assign (.slot 25 51081) (.ref .shared (.deref (.slot 26 42721) 26585) (.lit (.unit) 1353)),.assign (.slot 24 17391) (.cast (.unsize 51081 8114 8) (.move (.slot 25 51081))),.dead 25],.call ⟨(.slot 22 1353),(.direct 62 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 23 51079)),(.move (.slot 24 17391))]⟩ 21 15⟩,
   ⟨21,[.dead 24,.dead 23,.dead 27,.dead 26,.dead 22,.live 30,.live 31,.assign (.slot 31 42952) (.ref .twoPhase (.slot 11 1664) (.lit (.unit) 1353)),.live 32,.live 33,.live 34,.live 35,.live 36,.live 37,.assign (.slot 37 827) (.use (.copy (.field (.deref (.slot 1 51072) 39825) (.adt 627 none) 2 827)) true),.assign (.slot 36 4652) (.cast (.scalar .usize .u64) (.move (.slot 37 827))),.dead 37],.call ⟨(.slot 35 26585),(.direct 1098 "core::num::impl::to_le_bytes"),[(.move (.slot 36 4652))]⟩ 22 15⟩,
   ⟨22,[.dead 36,.assign (.slot 34 51083) (.ref .shared (.slot 35 26585) (.lit (.unit) 1353)),.assign (.slot 33 51082) (.ref .shared (.deref (.slot 34 51083) 26585) (.lit (.unit) 1353)),.assign (.slot 32 7855) (.cast (.unsize 51082 19396 8) (.move (.slot 33 51082))),.dead 33],.call ⟨(.slot 30 1353),(.direct 62 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 31 42952)),(.move (.slot 32 7855))]⟩ 23 15⟩,
   ⟨23,[.dead 32,.dead 31,.dead 35,.dead 34,.dead 30,.live 38,.live 39,.assign (.slot 39 51084) (.ref .twoPhase (.slot 11 1664) (.lit (.unit) 1353))],.call ⟨(.slot 38 1221),(.direct 64 "pcs::utils::hash::impl::output_reset"),[(.move (.slot 39 51084))]⟩ 24 15⟩,
   ⟨24,[.dead 39,.assign (.slot 0 39833) (.aggregate (.data 629 (some 0)) [(.move (.slot 38 1221))]),.dead 38],.drop (.slot 11 1664) 1591 25 3⟩,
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
  ⟨953,2,[4891,51104,827,4891,827,8480,8480,827,8480,8901,16250,16251,2140,827,1664,1353,51105,17369,51107,51108,1353,6514,7845,6516,3079,1353,51079,17391,51081,42721,26585,4652,827,1353,51111,4591,1221,51112,43736,99708],
  [⟨0,[.live 0,.live 12,.live 3,.live 4,.assign (.slot 4 827) (.use (.copy (.slot 2 827)) true)],.call ⟨(.slot 3 4891),(.direct 1487 "alloc::vec::impl::with_capacity"),[(.move (.slot 4 827))]⟩ 2 1⟩,
   ⟨2,[.dead 4,.live 5,.live 6,.live 7,.assign (.slot 7 827) (.use (.copy (.slot 2 827)) true),.assign (.slot 6 8480) (.aggregate (.data 169 none) [(.lit (.uint .usize 0) 827),(.move (.slot 7 827))]),.dead 7],.call ⟨(.slot 5 8480),(.direct 167 "core::iter::traits::collect::impl::into_iter"),[(.move (.slot 6 8480))]⟩ 4 3⟩,
   ⟨4,[.dead 6,.live 8,.assign (.slot 8 8480) (.use (.move (.slot 5 8480)) true)],.jump 7⟩,
   ⟨7,[.live 9,.live 10,.live 11,.assign (.slot 11 16251) (.ref .exclusive (.slot 8 8480) (.lit (.unit) 1353)),.assign (.slot 10 16250) (.ref .twoPhase (.deref (.slot 11 16251) 8480) (.lit (.unit) 1353))],.call ⟨(.slot 9 8901),(.direct 168 "core::iter::range::impl::next"),[(.move (.slot 10 16250))]⟩ 8 3⟩,
   ⟨8,[.dead 10,.assign (.slot 12 2140) (.discriminant (.slot 9 8901))],.switchInt (.move (.slot 12 2140)) [(0,9),(1,10)] 11⟩,
   ⟨9,[.dead 11,.dead 9,.dead 8,.dead 5,.assign (.slot 0 4891) (.use (.move (.slot 3 4891)) true),.dead 3,.dead 12,.dead 2,.dead 1,.dead 39,.dead 38],.ret⟩,
   ⟨10,[.live 13,.assign (.slot 13 827) (.use (.copy (.field (.slot 9 8901) (.adt 194 (some 1)) 0 827)) true),.live 14],.call ⟨(.slot 14 1664),(.direct 57 "pcs::utils::hash::Hash::new"),[]⟩ 12 3⟩,
   ⟨11,[.dead 12,.dead 2,.dead 1,.dead 39,.dead 38],.abort false⟩,
   ⟨12,[.live 15,.live 16,.assign (.slot 16 51105) (.ref .twoPhase (.slot 14 1664) (.lit (.unit) 1353)),.live 17,.live 18,.live 19,.live 38,.assign (.slot 38 43736) (.aggregate (.array 2167 37) [(.lit (.uint .u8 72) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 66) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 83) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 107) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 100) 2167),(.lit (.uint .u8 86) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 80) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 49) 2167),(.lit (.uint .u8 54) 2167)]),.live 39,.assign (.slot 39 99708) (.ref .shared (.slot 38 43736) (.lit (.unit) 1353)),.assign (.slot 19 51108) (.use (.move (.slot 39 99708)) true),.assign (.slot 18 51107) (.ref .shared (.deref (.slot 19 51108) 43736) (.lit (.unit) 1353)),.assign (.slot 17 17369) (.cast (.unsize 51107 7859 37) (.move (.slot 18 51107))),.dead 18],.call ⟨(.slot 15 1353),(.direct 62 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 16 51105)),(.move (.slot 17 17369))]⟩ 14 13⟩,
   ⟨14,[.dead 17,.dead 16,.dead 19,.dead 15,.live 20,.live 21,.assign (.slot 21 6514) (.ref .twoPhase (.slot 14 1664) (.lit (.unit) 1353)),.live 22,.live 23,.live 24,.assign (.slot 24 3079) (.ref .shared (.deref (.slot 1 51104) 1221) (.lit (.unit) 1353))],.call ⟨(.slot 23 6516),(.direct 1486 "pcs::utils::hash::impl::as_ref"),[(.move (.slot 24 3079))]⟩ 16 13⟩,
   ⟨16,[.assign (.slot 22 7845) (.ref .shared (.deref (.slot 23 6516) 3196) (.copy (.metadata (.slot 23 6516) 827))),.dead 24],.call ⟨(.slot 20 1353),(.direct 62 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 21 6514)),(.move (.slot 22 7845))]⟩ 17 13⟩,
   ⟨17,[.dead 22,.dead 21,.dead 23,.dead 20,.live 25,.live 26,.assign (.slot 26 51079) (.ref .twoPhase (.slot 14 1664) (.lit (.unit) 1353)),.live 27,.live 28,.live 29,.live 30,.live 31,.live 32,.assign (.slot 32 827) (.use (.copy (.slot 13 827)) true),.assign (.slot 31 4652) (.cast (.scalar .usize .u64) (.move (.slot 32 827))),.dead 32],.call ⟨(.slot 30 26585),(.direct 1098 "core::num::impl::to_le_bytes"),[(.move (.slot 31 4652))]⟩ 18 13⟩,
   ⟨18,[.dead 31,.assign (.slot 29 42721) (.ref .shared (.slot 30 26585) (.lit (.unit) 1353)),.assign (.slot 28 51081) (.ref .shared (.deref (.slot 29 42721) 26585) (.lit (.unit) 1353)),.assign (.slot 27 17391) (.cast (.unsize 51081 30639 8) (.move (.slot 28 51081))),.dead 28],.call ⟨(.slot 25 1353),(.direct 62 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 26 51079)),(.move (.slot 27 17391))]⟩ 19 13⟩,
   ⟨19,[.dead 27,.dead 26,.dead 30,.dead 29,.dead 25,.live 33,.live 34,.assign (.slot 34 51111) (.ref .twoPhase (.slot 3 4891) (.lit (.unit) 1353)),.live 35,.live 36,.live 37,.assign (.slot 37 51112) (.ref .twoPhase (.slot 14 1664) (.lit (.unit) 1353))],.call ⟨(.slot 36 1221),(.direct 64 "pcs::utils::hash::impl::output_reset"),[(.move (.slot 37 51112))]⟩ 20 13⟩,
   ⟨20,[.dead 37,.assign (.slot 35 4591) (.aggregate (.data 74 none) [(.move (.slot 36 1221))]),.dead 36],.call ⟨(.slot 33 1353),(.direct 1488 "alloc::vec::impl::push"),[(.move (.slot 34 51111)),(.move (.slot 35 4591))]⟩ 21 13⟩,
   ⟨21,[.dead 35,.dead 34,.dead 33],.drop (.slot 14 1664) 1591 22 3⟩,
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

namespace helper28
def ullbc : Body :=
  ⟨994,4,[9153,50180,50602,19109,19110,50673,827,7936,51754,51758,7939,7940,7941,7942,7943,51754,18202,51761,51762,2140,7949,31266,9153,51763,827,7951,827,7952,2140,31255,31255,1353,2098,827,7953,827,9152,3092,3093,1221,50275,50279,18216,7957,2140,31255,31255,1221,2098,827,2098,2098,827,7958,827,2098,827,7959,2098,827,7960,827,827,7961,827,4475,827,2098,827,31276,827,31280,31284,31285,2140,31255,31255,827,2098,827,47574,827,827,2098,827,47575,827,9152,7892,20846,8214,31360,31364,18266,51764,2140,31255,31255,8214,1221,50275,50279,18216,18268,2140,31255,31255,1221,1353,18765,18767,18270,18769,18770,18772,18773,18775,18776,19314,11943,2098,2098,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140,2140],
  [⟨0,[.live 0,.live 19,.live 28,.live 44,.live 74,.live 95,.live 104,.live 109,.live 110,.live 111,.live 112,.live 113,.live 114,.live 115,.live 116,.live 117,.live 118,.live 119,.live 120,.live 121,.live 122,.live 123,.live 124,.live 125,.live 126,.live 127,.live 128,.live 129,.live 130,.live 131,.live 132,.live 133,.live 134,.live 135,.live 136,.live 137,.assign (.slot 121 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 120 2098) (.use (.lit (.bool false) 2098) true),.live 5,.assign (.slot 5 50673) (.ref .shared (.field (.deref (.slot 2 50602) 4584) (.adt 72 none) 0 14869) (.lit (.unit) 1353)),.live 6,.live 7,.assign (.slot 109 18765) (.use (.copy (.field (.deref (.slot 1 50180) 5587) (.adt 116 none) 0 19315)) false),.assign (.slot 7 7936) (.ref .shared (.deref (.slot 109 18765) 829) (.lit (.unit) 1353))],.call ⟨(.slot 6 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 7 7936))]⟩ 2 1⟩,
   ⟨2,[.dead 7,.live 8,.live 9,.live 10,.assign (.slot 10 7939) (.use (.copy (.field (.deref (.slot 1 50180) 5587) (.adt 116 none) 0 19319)) true),.live 11,.assign (.slot 110 18767) (.use (.copy (.field (.deref (.slot 1 50180) 5587) (.adt 116 none) 1 19320)) false),.assign (.slot 11 7940) (.ref .shared (.deref (.slot 110 18767) 829) (.lit (.unit) 1353)),.live 12,.assign (.slot 111 18270) (.use (.copy (.field (.deref (.slot 1 50180) 5587) (.adt 116 none) 2 18283)) false),.assign (.slot 12 7941) (.ref .shared (.deref (.slot 111 18270) 829) (.lit (.unit) 1353)),.live 13,.assign (.slot 112 18769) (.use (.copy (.field (.deref (.slot 1 50180) 5587) (.adt 116 none) 3 18285)) false),.assign (.slot 13 7942) (.ref .shared (.deref (.slot 112 18769) 829) (.lit (.unit) 1353)),.live 14,.assign (.slot 113 18770) (.use (.copy (.field (.deref (.slot 1 50180) 5587) (.adt 116 none) 4 11958)) false),.assign (.slot 14 7943) (.ref .shared (.deref (.slot 113 18770) 829) (.lit (.unit) 1353)),.assign (.slot 9 51758) (.aggregate (.array 18286 5) [(.move (.slot 10 7939)),(.move (.slot 11 7940)),(.move (.slot 12 7941)),(.move (.slot 13 7942)),(.move (.slot 14 7943))]),.dead 14,.dead 13,.dead 12,.dead 11,.dead 10],.call ⟨(.slot 8 51754),(.direct 1543 "core::array::iter::impl::into_iter"),[(.move (.slot 9 51758))]⟩ 4 3⟩,
   ⟨4,[.dead 9,.live 15,.assign (.slot 15 51754) (.use (.move (.slot 8 51754)) true)],.jump 5⟩,
   ⟨5,[.live 16,.live 17,.live 18,.assign (.slot 18 51762) (.ref .exclusive (.slot 15 51754) (.lit (.unit) 1353)),.assign (.slot 17 51761) (.ref .twoPhase (.deref (.slot 18 51762) 51754) (.lit (.unit) 1353))],.call ⟨(.slot 16 18202),(.direct 1544 "core::array::iter::impl::next"),[(.move (.slot 17 51761))]⟩ 7 6⟩,
   ⟨7,[.dead 17,.assign (.slot 19 2140) (.discriminant (.slot 16 18202))],.switchInt (.move (.slot 19 2140)) [(0,10),(1,11)] 12⟩,
   ⟨10,[.dead 18,.dead 16],.drop (.slot 15 51754) 1976 13 8⟩,
   ⟨11,[.live 20,.assign (.slot 20 7949) (.use (.copy (.field (.slot 16 18202) (.adt 302 (some 1)) 0 18292)) true),.live 21,.live 22,.live 23,.assign (.slot 23 51763) (.ref .shared (.deref (.slot 5 50673) 14869) (.lit (.unit) 1353)),.live 24,.live 25,.assign (.slot 25 7951) (.ref .shared (.deref (.slot 20 7949) 829) (.lit (.unit) 1353))],.call ⟨(.slot 24 827),(.direct 120 "pcs::matrix_weighted::whir::impl::num_vars"),[(.move (.slot 25 7951))]⟩ 14 6⟩,
   ⟨12,[.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 118,.dead 117,.dead 116,.dead 115,.dead 114,.dead 113,.dead 112,.dead 111,.dead 110,.dead 109,.dead 104,.dead 95,.dead 74,.dead 44,.dead 28,.dead 19,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨13,[.dead 15,.dead 8,.live 48,.live 49,.assign (.slot 49 827) (.use (.copy (.slot 6 827)) true),.assign (.slot 48 2098) (.binary .lt (.move (.slot 49 827)) (.copy (.global 5 827)))],.bool (.move (.slot 48 2098)) 15 16⟩,
   ⟨14,[.dead 25,.live 26,.live 27,.assign (.slot 27 7952) (.ref .shared (.deref (.slot 20 7949) 829) (.lit (.unit) 1353))],.call ⟨(.slot 26 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 27 7952))]⟩ 17 6⟩,
   ⟨15,[.dead 49],.jump 18⟩,
   ⟨16,[.dead 49,.live 50,.assign (.slot 50 2098) (.binary .eq (.copy (.global 5 827)) (.lit (.uint .usize 0) 827))],.bool (.move (.slot 50 2098)) 18 19⟩,
   ⟨17,[.dead 27],.call ⟨(.slot 22 9153),(.direct 1545 "snarks::packed_key_switch::impl::validate_geometry"),[(.move (.slot 23 51763)),(.move (.slot 24 827)),(.move (.slot 26 827))]⟩ 20 6⟩,
   ⟨18,[.live 87,.live 88,.live 89,.assign (.slot 89 20846) (.use (.lit (.text "key, endpoint or helper dimensions") 27007) true),.assign (.slot 88 7892) (.ref .shared (.deref (.slot 89 20846) 2172) (.copy (.metadata (.slot 89 20846) 827)))],.call ⟨(.slot 87 9152),(.direct 884 "snarks::packed_key_switch::error"),[(.move (.slot 88 7892))]⟩ 22 21⟩,
   ⟨19,[.live 51,.live 52,.live 53,.assign (.slot 114 18772) (.use (.copy (.field (.deref (.slot 1 50180) 5587) (.adt 116 none) 5 18323)) false),.assign (.slot 53 7958) (.ref .shared (.deref (.slot 114 18772) 829) (.lit (.unit) 1353))],.call ⟨(.slot 52 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 53 7958))]⟩ 24 23⟩,
   ⟨20,[.dead 26,.dead 24,.dead 23],.call ⟨(.slot 21 31266),(.direct 880 "core::result::impl::branch"),[(.move (.slot 22 9153))]⟩ 25 6⟩,
   ⟨22,[.dead 88,.assign (.slot 0 9153) (.aggregate (.data 207 (some 1)) [(.move (.slot 87 9152))]),.dead 87,.dead 89,.dead 83,.dead 78],.jump 26⟩,
   ⟨24,[.dead 53,.live 54,.assign (.slot 54 827) (.use (.copy (.slot 6 827)) true),.assign (.slot 51 2098) (.binary .ne (.move (.slot 52 827)) (.move (.slot 54 827)))],.bool (.move (.slot 51 2098)) 27 28⟩,
   ⟨25,[.dead 22,.assign (.slot 28 2140) (.discriminant (.slot 21 31266))],.switchInt (.move (.slot 28 2140)) [(0,29),(1,30)] 12⟩,
   ⟨26,[.dead 67,.dead 58,.dead 55,.dead 51,.dead 50,.dead 48],.jump 31⟩,
   ⟨27,[.dead 54,.dead 52,.live 55,.live 56,.live 57,.assign (.slot 115 18773) (.use (.copy (.field (.deref (.slot 1 50180) 5587) (.adt 116 none) 5 27011)) false),.assign (.slot 57 7959) (.ref .shared (.deref (.slot 115 18773) 829) (.lit (.unit) 1353))],.call ⟨(.slot 56 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 57 7959))]⟩ 33 32⟩,
   ⟨28,[.dead 54,.dead 52],.jump 34⟩,
   ⟨29,[.live 31,.assign (.slot 31 1353) (.use (.copy (.field (.slot 21 31266) (.adt 584 (some 0)) 0 1353)) true),.dead 31,.assign (.slot 122 2140) (.discriminant (.slot 21 31266))],.switchInt (.move (.slot 122 2140)) [(1,35)] 35⟩,
   ⟨30,[.live 29,.assign (.slot 29 31255) (.use (.move (.field (.slot 21 31266) (.adt 584 (some 1)) 0 31255)) true),.live 30,.assign (.slot 30 31255) (.use (.move (.slot 29 31255)) true)],.call ⟨(.slot 0 9153),(.direct 878 "core::result::impl::from_residual"),[(.move (.slot 30 31255))]⟩ 37 36⟩,
   ⟨31,[.dead 6,.dead 5,.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 118,.dead 117,.dead 116,.dead 115,.dead 114,.dead 113,.dead 112,.dead 111,.dead 110,.dead 109,.dead 104,.dead 95,.dead 74,.dead 44,.dead 28,.dead 19,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨33,[.dead 57,.assign (.slot 55 2098) (.binary .ne (.move (.slot 56 827)) (.copy (.global 5 827)))],.bool (.move (.slot 55 2098)) 38 39⟩,
   ⟨34,[.live 58,.live 59,.live 60,.assign (.slot 116 18775) (.use (.copy (.field (.deref (.slot 1 50180) 5587) (.adt 116 none) 5 28412)) false),.assign (.slot 60 7960) (.ref .shared (.deref (.slot 116 18775) 829) (.lit (.unit) 1353))],.call ⟨(.slot 59 827),(.direct 120 "pcs::matrix_weighted::whir::impl::num_vars"),[(.move (.slot 60 7960))]⟩ 41 40⟩,
   ⟨35,[.dead 21,.live 32,.live 33,.live 34,.assign (.slot 34 7953) (.ref .shared (.deref (.slot 20 7949) 829) (.lit (.unit) 1353))],.call ⟨(.slot 33 827),(.direct 88 "pcs::matrix_weighted::whir::impl::width"),[(.move (.slot 34 7953))]⟩ 42 6⟩,
   ⟨37,[.dead 30,.dead 29,.assign (.slot 132 2140) (.discriminant (.slot 21 31266))],.switchInt (.move (.slot 132 2140)) [(1,43)] 43⟩,
   ⟨38,[.dead 56],.jump 18⟩,
   ⟨39,[.dead 56],.jump 34⟩,
   ⟨41,[.dead 60,.live 61,.live 62,.live 63,.assign (.slot 117 18776) (.use (.copy (.field (.deref (.slot 1 50180) 5587) (.adt 116 none) 0 8225)) false),.assign (.slot 63 7961) (.ref .shared (.deref (.slot 117 18776) 829) (.lit (.unit) 1353))],.call ⟨(.slot 62 827),(.direct 120 "pcs::matrix_weighted::whir::impl::num_vars"),[(.move (.slot 63 7961))]⟩ 45 44⟩,
   ⟨42,[.dead 34,.live 35,.assign (.slot 35 827) (.use (.copy (.slot 6 827)) true),.assign (.slot 32 2098) (.binary .ne (.move (.slot 33 827)) (.move (.slot 35 827)))],.bool (.move (.slot 32 2098)) 46 47⟩,
   ⟨43,[.dead 21],.jump 48⟩,
   ⟨45,[.dead 63,.live 64,.live 65,.live 66,.assign (.slot 66 827) (.use (.copy (.slot 6 827)) true)],.call ⟨(.slot 65 4475),(.direct 504 "core::num::impl::ilog2"),[(.move (.slot 66 827))]⟩ 50 49⟩,
   ⟨46,[.dead 35,.dead 33,.live 36,.live 37,.live 38,.assign (.slot 38 3093) (.use (.lit (.text "incompatible source widths") 27019) true),.assign (.slot 37 3092) (.ref .shared (.deref (.slot 38 3093) 2172) (.copy (.metadata (.slot 38 3093) 827)))],.call ⟨(.slot 36 9152),(.direct 884 "snarks::packed_key_switch::error"),[(.move (.slot 37 3092))]⟩ 51 6⟩,
   ⟨47,[.dead 35,.dead 33,.dead 32,.live 39,.live 40,.live 41,.live 42,.live 43,.assign (.slot 43 7957) (.ref .shared (.deref (.slot 20 7949) 829) (.lit (.unit) 1353))],.call ⟨(.slot 42 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 43 7957))]⟩ 52 6⟩,
   ⟨48,[.dead 20,.dead 18,.dead 16],.drop (.slot 15 51754) 1976 53 8⟩,
   ⟨50,[.dead 66,.assign (.slot 64 827) (.cast (.scalar .u32 .usize) (.move (.slot 65 4475))),.dead 65,.assign (.slot 61 827) (.binary .wrapAdd (.move (.slot 62 827)) (.move (.slot 64 827))),.dead 64,.dead 62,.assign (.slot 58 2098) (.binary .ne (.move (.slot 59 827)) (.move (.slot 61 827)))],.bool (.move (.slot 58 2098)) 54 55⟩,
   ⟨51,[.dead 37,.assign (.slot 0 9153) (.aggregate (.data 207 (some 1)) [(.move (.slot 36 9152))]),.dead 36,.dead 38,.dead 32],.jump 48⟩,
   ⟨52,[.dead 43],.call ⟨(.slot 41 50279),(.direct 1428 "core::result::impl::map_err"),[(.move (.slot 42 18216)),(.lit (.function 887) 31795)]⟩ 56 6⟩,
   ⟨53,[.dead 15,.dead 8],.jump 31⟩,
   ⟨54,[.dead 61,.dead 59],.jump 18⟩,
   ⟨55,[.dead 61,.dead 59,.live 67,.live 68,.live 69,.assign (.slot 69 31276) (.ref .shared (.field (.deref (.slot 2 50602) 4584) (.adt 72 none) 2 4891) (.lit (.unit) 1353))],.call ⟨(.slot 68 827),(.direct 97 "alloc::vec::impl::len"),[(.move (.slot 69 31276))]⟩ 58 57⟩,
   ⟨56,[.dead 42],.call ⟨(.slot 40 50275),(.direct 1429 "core::result::impl::branch"),[(.move (.slot 41 50279))]⟩ 59 6⟩,
   ⟨58,[.dead 69,.live 70,.live 71,.live 72,.live 73,.assign (.slot 73 31285) (.ref .shared (.deref (.slot 5 50673) 14869) (.lit (.unit) 1353))],.call ⟨(.slot 72 31284),(.direct 882 "snarks::packed_key_switch::impl::digits"),[(.move (.slot 73 31285))]⟩ 61 60⟩,
   ⟨59,[.dead 41,.assign (.slot 44 2140) (.discriminant (.slot 40 50275))],.switchInt (.move (.slot 44 2140)) [(0,62),(1,63)] 12⟩,
   ⟨61,[.dead 73],.call ⟨(.slot 71 31280),(.direct 883 "core::result::impl::branch"),[(.move (.slot 72 31284))]⟩ 64 8⟩,
   ⟨62,[.live 47,.assign (.slot 47 1221) (.use (.copy (.field (.slot 40 50275) (.adt 862 (some 0)) 0 1221)) true),.assign (.slot 39 1221) (.use (.copy (.slot 47 1221)) true),.dead 47,.assign (.slot 123 2140) (.discriminant (.slot 40 50275))],.switchInt (.move (.slot 123 2140)) [(1,65)] 65⟩,
   ⟨63,[.live 45,.assign (.slot 45 31255) (.use (.move (.field (.slot 40 50275) (.adt 862 (some 1)) 0 31255)) true),.live 46,.assign (.slot 46 31255) (.use (.move (.slot 45 31255)) true)],.call ⟨(.slot 0 9153),(.direct 878 "core::result::impl::from_residual"),[(.move (.slot 46 31255))]⟩ 67 66⟩,
   ⟨64,[.dead 72,.assign (.slot 74 2140) (.discriminant (.slot 71 31280))],.switchInt (.move (.slot 74 2140)) [(0,68),(1,69)] 12⟩,
   ⟨65,[.dead 40,.dead 39,.dead 20,.dead 18,.dead 16],.jump 5⟩,
   ⟨67,[.dead 46,.dead 45,.assign (.slot 131 2140) (.discriminant (.slot 40 50275))],.switchInt (.move (.slot 131 2140)) [(1,70)] 70⟩,
   ⟨68,[.live 77,.assign (.slot 77 827) (.use (.copy (.field (.slot 71 31280) (.adt 585 (some 0)) 0 827)) true),.assign (.slot 70 827) (.use (.copy (.slot 77 827)) true),.dead 77,.assign (.slot 67 2098) (.binary .ne (.move (.slot 68 827)) (.move (.slot 70 827)))],.bool (.move (.slot 67 2098)) 71 72⟩,
   ⟨69,[.live 75,.assign (.slot 75 31255) (.use (.move (.field (.slot 71 31280) (.adt 585 (some 1)) 0 31255)) true),.live 76,.assign (.slot 76 31255) (.use (.move (.slot 75 31255)) true)],.call ⟨(.slot 0 9153),(.direct 878 "core::result::impl::from_residual"),[(.move (.slot 76 31255))]⟩ 74 73⟩,
   ⟨70,[.dead 40,.dead 39],.jump 48⟩,
   ⟨71,[.assign (.slot 124 2140) (.discriminant (.slot 71 31280))],.switchInt (.move (.slot 124 2140)) [(1,75)] 75⟩,
   ⟨72,[.assign (.slot 125 2140) (.discriminant (.slot 71 31280))],.switchInt (.move (.slot 125 2140)) [(1,76)] 76⟩,
   ⟨74,[.dead 76,.dead 75,.assign (.slot 130 2140) (.discriminant (.slot 71 31280))],.switchInt (.move (.slot 130 2140)) [(1,77)] 77⟩,
   ⟨75,[.dead 71,.dead 70,.dead 68],.jump 18⟩,
   ⟨76,[.dead 71,.dead 70,.dead 68,.live 78,.live 79,.live 80,.assign (.slot 80 47574) (.ref .shared (.deref (.slot 3 19109) 2201) (.copy (.metadata (.slot 3 19109) 827)))],.call ⟨(.slot 79 827),(.direct 245 "core::slice::impl::len"),[(.move (.slot 80 47574))]⟩ 79 78⟩,
   ⟨77,[.dead 71,.dead 70,.dead 68],.jump 26⟩,
   ⟨79,[.dead 80,.live 81,.live 82,.assign (.slot 82 827) (.use (.copy (.field (.deref (.slot 5 50673) 14869) (.adt 265 none) 0 827)) true),.assign (.slot 81 827) (.binary .wrapMul (.lit (.uint .usize 2) 827) (.move (.slot 82 827))),.dead 82,.assign (.slot 78 2098) (.binary .ne (.move (.slot 79 827)) (.move (.slot 81 827)))],.bool (.move (.slot 78 2098)) 80 81⟩,
   ⟨80,[.dead 81,.dead 79],.jump 18⟩,
   ⟨81,[.dead 81,.dead 79,.live 83,.live 84,.live 85,.assign (.slot 85 47575) (.ref .shared (.deref (.slot 4 19110) 2201) (.copy (.metadata (.slot 4 19110) 827)))],.call ⟨(.slot 84 827),(.direct 245 "core::slice::impl::len"),[(.move (.slot 85 47575))]⟩ 83 82⟩,
   ⟨83,[.dead 85,.live 86,.assign (.slot 86 827) (.use (.copy (.field (.deref (.slot 5 50673) 14869) (.adt 265 none) 1 827)) true),.assign (.slot 83 2098) (.binary .ne (.move (.slot 84 827)) (.move (.slot 86 827)))],.bool (.move (.slot 83 2098)) 84 85⟩,
   ⟨84,[.dead 86,.dead 84],.jump 18⟩,
   ⟨85,[.dead 86,.dead 84,.dead 83,.dead 78,.dead 67,.dead 58,.dead 55,.dead 51,.dead 50,.dead 48,.live 90,.live 91,.live 92,.live 93,.assign (.slot 118 19314) (.use (.copy (.field (.deref (.slot 1 50180) 5587) (.adt 116 none) 2 50351)) false),.assign (.slot 93 18266) (.ref .shared (.deref (.slot 118 19314) 829) (.lit (.unit) 1353)),.live 94,.assign (.slot 94 51764) (.ref .shared (.deref (.slot 2 50602) 4584) (.lit (.unit) 1353))],.call ⟨(.slot 92 31364),(.direct 894 "snarks::packed_key_switch::canonical::public_oracles"),[(.move (.slot 93 18266)),(.move (.slot 94 51764))]⟩ 87 86⟩,
   ⟨87,[.dead 94,.dead 93],.call ⟨(.slot 91 31360),(.direct 895 "core::result::impl::branch"),[(.move (.slot 92 31364))]⟩ 88 8⟩,
   ⟨88,[.assign (.slot 120 2098) (.use (.lit (.bool true) 2098) true),.assign (.slot 121 2098) (.use (.lit (.bool true) 2098) true),.dead 92,.assign (.slot 95 2140) (.discriminant (.slot 91 31360))],.switchInt (.move (.slot 95 2140)) [(0,89),(1,90)] 12⟩,
   ⟨89,[.live 98,.assign (.slot 98 8214) (.use (.move (.field (.slot 91 31360) (.adt 592 (some 0)) 0 8214)) true),.assign (.slot 90 8214) (.use (.move (.slot 98 8214)) true),.dead 98],.drop (.slot 90 8214) 354 91 92⟩,
   ⟨90,[.live 96,.assign (.slot 96 31255) (.use (.move (.field (.slot 91 31360) (.adt 592 (some 1)) 0 31255)) true),.live 97,.assign (.slot 97 31255) (.use (.move (.slot 96 31255)) true)],.call ⟨(.slot 0 9153),(.direct 878 "core::result::impl::from_residual"),[(.move (.slot 97 31255))]⟩ 93 92⟩,
   ⟨91,[.assign (.slot 126 2140) (.discriminant (.slot 91 31360))],.switchInt (.move (.slot 126 2140)) [(0,94)] 94⟩,
   ⟨93,[.dead 97,.dead 96,.assign (.slot 129 2140) (.discriminant (.slot 91 31360))],.switchInt (.move (.slot 129 2140)) [(0,95)] 95⟩,
   ⟨94,[.assign (.slot 120 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 121 2098) (.use (.lit (.bool false) 2098) true),.dead 91,.dead 90,.live 99,.live 100,.live 101,.live 102,.live 103,.assign (.slot 119 11943) (.use (.copy (.field (.deref (.slot 1 50180) 5587) (.adt 116 none) 5 18365)) false),.assign (.slot 103 18268) (.ref .shared (.deref (.slot 119 11943) 829) (.lit (.unit) 1353))],.call ⟨(.slot 102 18216),(.direct 292 "pcs::matrix_weighted::whir::impl::context"),[(.move (.slot 103 18268))]⟩ 97 96⟩,
   ⟨95,[.assign (.slot 120 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 121 2098) (.use (.lit (.bool false) 2098) true),.dead 91,.dead 90],.jump 31⟩,
   ⟨97,[.dead 103],.call ⟨(.slot 101 50279),(.direct 1428 "core::result::impl::map_err"),[(.move (.slot 102 18216)),(.lit (.function 887) 31795)]⟩ 98 8⟩,
   ⟨98,[.dead 102],.call ⟨(.slot 100 50275),(.direct 1429 "core::result::impl::branch"),[(.move (.slot 101 50279))]⟩ 99 8⟩,
   ⟨99,[.dead 101,.assign (.slot 104 2140) (.discriminant (.slot 100 50275))],.switchInt (.move (.slot 104 2140)) [(0,100),(1,101)] 12⟩,
   ⟨100,[.live 107,.assign (.slot 107 1221) (.use (.copy (.field (.slot 100 50275) (.adt 862 (some 0)) 0 1221)) true),.assign (.slot 99 1221) (.use (.copy (.slot 107 1221)) true),.dead 107,.assign (.slot 127 2140) (.discriminant (.slot 100 50275))],.switchInt (.move (.slot 127 2140)) [(1,102)] 102⟩,
   ⟨101,[.live 105,.assign (.slot 105 31255) (.use (.move (.field (.slot 100 50275) (.adt 862 (some 1)) 0 31255)) true),.live 106,.assign (.slot 106 31255) (.use (.move (.slot 105 31255)) true)],.call ⟨(.slot 0 9153),(.direct 878 "core::result::impl::from_residual"),[(.move (.slot 106 31255))]⟩ 104 103⟩,
   ⟨102,[.dead 100,.dead 99,.live 108,.assign (.slot 108 1353) (.aggregate (.tuple) []),.assign (.slot 0 9153) (.aggregate (.data 207 (some 0)) [(.move (.slot 108 1353))]),.dead 108,.dead 6,.dead 5,.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 118,.dead 117,.dead 116,.dead 115,.dead 114,.dead 113,.dead 112,.dead 111,.dead 110,.dead 109,.dead 104,.dead 95,.dead 74,.dead 44,.dead 28,.dead 19,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨104,[.dead 106,.dead 105,.assign (.slot 128 2140) (.discriminant (.slot 100 50275))],.switchInt (.move (.slot 128 2140)) [(1,105)] 105⟩,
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
end helper28

namespace knownLoop
def ullbc : Body :=
  ⟨996,4,[40644,827,18836,51831,51835,8618,827,827,2098,827,827,1353,47040,8617,31321,31325,51838,51842,827,7942,51843,2140,31255,31255,8617,8618,2098,2098,2140,2140,2140],
  [⟨0,[.live 0,.live 21,.live 26,.live 27,.live 28,.live 29,.live 30,.assign (.slot 27 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 26 2098) (.use (.lit (.bool false) 2098) true),.live 5,.live 6,.assign (.slot 6 827) (.use (.copy (.slot 1 827)) true)],.call ⟨(.slot 5 8618),(.direct 492 "alloc::vec::impl::with_capacity"),[(.move (.slot 6 827))]⟩ 2 1⟩,
   ⟨2,[.dead 6,.live 7,.assign (.slot 7 827) (.use (.lit (.uint .usize 0) 827) true)],.jump 3⟩,
   ⟨3,[.live 8,.live 9,.assign (.slot 9 827) (.use (.copy (.slot 7 827)) true),.live 10,.assign (.slot 10 827) (.use (.copy (.slot 1 827)) true),.assign (.slot 8 2098) (.binary .lt (.move (.slot 9 827)) (.move (.slot 10 827)))],.bool (.move (.slot 8 2098)) 4 5⟩,
   ⟨4,[.dead 10,.dead 9,.live 11,.live 12,.assign (.slot 12 47040) (.ref .twoPhase (.slot 5 8618) (.lit (.unit) 1353)),.live 13,.live 14,.live 15,.live 16,.assign (.slot 16 51838) (.ref .exclusive (.deref (.slot 4 51835) 110120) (.lit (.unit) 1353)),.live 17,.live 18,.assign (.slot 18 827) (.use (.copy (.slot 7 827)) true),.live 19,.assign (.slot 19 7942) (.ref .shared (.deref (.slot 2 18836) 829) (.lit (.unit) 1353)),.live 20,.assign (.slot 20 51843) (.ref .shared (.deref (.slot 3 51831) 40479) (.lit (.unit) 1353)),.assign (.slot 17 51842) (.aggregate (.tuple) [(.move (.slot 18 827)),(.move (.slot 19 7942)),(.move (.slot 20 51843))])],.call ⟨(.slot 15 31325),(.trait 9 0 "core::ops::function::FnMut::call_mut"),[(.move (.slot 16 51838)),(.move (.slot 17 51842))]⟩ 7 6⟩,
   ⟨5,[.dead 10,.dead 9,.dead 8,.live 25,.assign (.slot 25 8618) (.use (.move (.slot 5 8618)) true),.assign (.slot 0 40644) (.aggregate (.data 645 (some 0)) [(.move (.slot 25 8618))]),.dead 25,.dead 7,.dead 5,.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 21,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨7,[.dead 20,.dead 19,.dead 18,.dead 17,.dead 16],.call ⟨(.slot 14 31321),(.direct 891 "core::result::impl::branch"),[(.move (.slot 15 31325))]⟩ 10 6⟩,
   ⟨10,[.assign (.slot 26 2098) (.use (.lit (.bool true) 2098) true),.assign (.slot 27 2098) (.use (.lit (.bool true) 2098) true),.dead 15,.assign (.slot 21 2140) (.discriminant (.slot 14 31321))],.switchInt (.move (.slot 21 2140)) [(0,11),(1,12)] 13⟩,
   ⟨11,[.live 24,.assign (.slot 24 8617) (.use (.move (.field (.slot 14 31321) (.adt 590 (some 0)) 0 8617)) true),.assign (.slot 13 8617) (.use (.move (.slot 24 8617)) true),.dead 24],.call ⟨(.slot 11 1353),(.direct 498 "alloc::vec::impl::push"),[(.move (.slot 12 47040)),(.move (.slot 13 8617))]⟩ 15 14⟩,
   ⟨12,[.live 22,.assign (.slot 22 31255) (.use (.move (.field (.slot 14 31321) (.adt 590 (some 1)) 0 31255)) true),.live 23,.assign (.slot 23 31255) (.use (.move (.slot 22 31255)) true)],.call ⟨(.slot 0 40644),(.direct 1549 "core::result::impl::from_residual"),[(.move (.slot 23 31255))]⟩ 16 14⟩,
   ⟨13,[.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 21,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨15,[.dead 13,.dead 12,.assign (.slot 28 2140) (.discriminant (.slot 14 31321))],.switchInt (.move (.slot 28 2140)) [(0,17)] 17⟩,
   ⟨16,[.dead 23,.dead 22,.dead 13,.dead 12,.assign (.slot 29 2140) (.discriminant (.slot 14 31321))],.switchInt (.move (.slot 29 2140)) [(0,18)] 18⟩,
   ⟨17,[.assign (.slot 26 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 27 2098) (.use (.lit (.bool false) 2098) true),.dead 14,.dead 11,.assign (.slot 7 827) (.binary .wrapAdd (.copy (.slot 7 827)) (.lit (.uint .usize 1) 827)),.dead 8],.jump 3⟩,
   ⟨18,[.assign (.slot 26 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 27 2098) (.use (.lit (.bool false) 2098) true),.dead 14,.dead 11,.dead 8,.dead 7],.drop (.slot 5 8618) 524 19 8⟩,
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
  ⟨1008,4,[40644,827,52013,52015,52019,8618,827,827,2098,827,827,1353,47043,8617,31321,31325,52021,52033,827,52037,40468,2140,31255,31255,8617,8618,2098,2098,2140,2140,2140],
  [⟨0,[.live 0,.live 21,.live 26,.live 27,.live 28,.live 29,.live 30,.assign (.slot 27 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 26 2098) (.use (.lit (.bool false) 2098) true),.live 5,.live 6,.assign (.slot 6 827) (.use (.copy (.slot 1 827)) true)],.call ⟨(.slot 5 8618),(.direct 492 "alloc::vec::impl::with_capacity"),[(.move (.slot 6 827))]⟩ 2 1⟩,
   ⟨2,[.dead 6,.live 7,.assign (.slot 7 827) (.use (.lit (.uint .usize 0) 827) true)],.jump 3⟩,
   ⟨3,[.live 8,.live 9,.assign (.slot 9 827) (.use (.copy (.slot 7 827)) true),.live 10,.assign (.slot 10 827) (.use (.copy (.slot 1 827)) true),.assign (.slot 8 2098) (.binary .lt (.move (.slot 9 827)) (.move (.slot 10 827)))],.bool (.move (.slot 8 2098)) 4 5⟩,
   ⟨4,[.dead 10,.dead 9,.live 11,.live 12,.assign (.slot 12 47043) (.ref .twoPhase (.slot 5 8618) (.lit (.unit) 1353)),.live 13,.live 14,.live 15,.live 16,.assign (.slot 16 52021) (.ref .exclusive (.deref (.slot 4 52019) 110145) (.lit (.unit) 1353)),.live 17,.live 18,.assign (.slot 18 827) (.use (.copy (.slot 7 827)) true),.live 19,.assign (.slot 19 52037) (.ref .shared (.deref (.slot 2 52013) 110148) (.lit (.unit) 1353)),.live 20,.assign (.slot 20 40468) (.ref .shared (.deref (.slot 3 52015) 22168) (.lit (.unit) 1353)),.assign (.slot 17 52033) (.aggregate (.tuple) [(.move (.slot 18 827)),(.move (.slot 19 52037)),(.move (.slot 20 40468))])],.call ⟨(.slot 15 31325),(.trait 9 0 "core::ops::function::FnMut::call_mut"),[(.move (.slot 16 52021)),(.move (.slot 17 52033))]⟩ 7 6⟩,
   ⟨5,[.dead 10,.dead 9,.dead 8,.live 25,.assign (.slot 25 8618) (.use (.move (.slot 5 8618)) true),.assign (.slot 0 40644) (.aggregate (.data 645 (some 0)) [(.move (.slot 25 8618))]),.dead 25,.dead 7,.dead 5,.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 21,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨7,[.dead 20,.dead 19,.dead 18,.dead 17,.dead 16],.call ⟨(.slot 14 31321),(.direct 891 "core::result::impl::branch"),[(.move (.slot 15 31325))]⟩ 10 6⟩,
   ⟨10,[.assign (.slot 26 2098) (.use (.lit (.bool true) 2098) true),.assign (.slot 27 2098) (.use (.lit (.bool true) 2098) true),.dead 15,.assign (.slot 21 2140) (.discriminant (.slot 14 31321))],.switchInt (.move (.slot 21 2140)) [(0,11),(1,12)] 13⟩,
   ⟨11,[.live 24,.assign (.slot 24 8617) (.use (.move (.field (.slot 14 31321) (.adt 590 (some 0)) 0 8617)) true),.assign (.slot 13 8617) (.use (.move (.slot 24 8617)) true),.dead 24],.call ⟨(.slot 11 1353),(.direct 498 "alloc::vec::impl::push"),[(.move (.slot 12 47043)),(.move (.slot 13 8617))]⟩ 15 14⟩,
   ⟨12,[.live 22,.assign (.slot 22 31255) (.use (.move (.field (.slot 14 31321) (.adt 590 (some 1)) 0 31255)) true),.live 23,.assign (.slot 23 31255) (.use (.move (.slot 22 31255)) true)],.call ⟨(.slot 0 40644),(.direct 1549 "core::result::impl::from_residual"),[(.move (.slot 23 31255))]⟩ 16 14⟩,
   ⟨13,[.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 21,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨15,[.dead 13,.dead 12,.assign (.slot 28 2140) (.discriminant (.slot 14 31321))],.switchInt (.move (.slot 28 2140)) [(0,17)] 17⟩,
   ⟨16,[.dead 23,.dead 22,.dead 13,.dead 12,.assign (.slot 29 2140) (.discriminant (.slot 14 31321))],.switchInt (.move (.slot 29 2140)) [(0,18)] 18⟩,
   ⟨17,[.assign (.slot 26 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 27 2098) (.use (.lit (.bool false) 2098) true),.dead 14,.dead 11,.assign (.slot 7 827) (.binary .wrapAdd (.copy (.slot 7 827)) (.lit (.uint .usize 1) 827)),.dead 8],.jump 3⟩,
   ⟨18,[.assign (.slot 26 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 27 2098) (.use (.lit (.bool false) 2098) true),.dead 14,.dead 11,.dead 8,.dead 7],.drop (.slot 5 8618) 524 19 8⟩,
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
  ⟨1221,4,[45575,7828,18733,19983,29293,2098,20048,2098,53756,2098,44698,44685,45423,53782,50616,20229,7849,16947,2098,53784,28339,53785,53797,30025,20229,18761,3090,1353,7671,7673,53799,53800,53804,53806,53807,18265,53808,53809,29540,53824],
  [⟨0,[.live 0,.live 5,.live 6,.assign (.slot 6 20048) (.ref .shared (.deref (.slot 3 19983) 8699) (.copy (.metadata (.slot 3 19983) 827)))],.call ⟨(.slot 5 2098),(.direct 713 "core::slice::impl::is_empty"),[(.move (.slot 6 20048))]⟩ 2 1⟩,
   ⟨2,[],.bool (.move (.slot 5 2098)) 3 4⟩,
   ⟨3,[.dead 6],.jump 5⟩,
   ⟨4,[.dead 6,.live 7,.live 8,.assign (.slot 8 53756) (.ref .shared (.deref (.slot 4 29293) 20240) (.copy (.metadata (.slot 4 29293) 827)))],.call ⟨(.slot 7 2098),(.direct 1669 "core::slice::impl::is_empty"),[(.move (.slot 8 53756))]⟩ 7 6⟩,
   ⟨5,[.live 15,.live 16,.live 17,.assign (.slot 17 16947) (.use (.lit (.text "mult-gkr lookup registry/request dimensions") 26994) true),.assign (.slot 16 7849) (.ref .shared (.deref (.slot 17 16947) 2172) (.copy (.metadata (.slot 17 16947) 827)))],.call ⟨(.slot 15 20229),(.direct 1224 "snarks::packed_extension_lookup::error"),[(.move (.slot 16 7849))]⟩ 9 8⟩,
   ⟨7,[],.bool (.move (.slot 7 2098)) 10 11⟩,
   ⟨9,[.dead 16,.assign (.slot 0 45575) (.aggregate (.data 760 (some 1)) [(.move (.slot 15 20229))]),.dead 15,.dead 17,.dead 9,.dead 7,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 39,.dead 38],.ret⟩,
   ⟨10,[.dead 8],.jump 5⟩,
   ⟨11,[.dead 8,.live 9,.live 10,.live 11,.live 12,.assign (.slot 12 45423) (.ref .shared (.deref (.slot 4 29293) 20240) (.copy (.metadata (.slot 4 29293) 827)))],.call ⟨(.slot 11 44685),(.direct 1225 "core::slice::impl::iter"),[(.move (.slot 12 45423))]⟩ 13 12⟩,
   ⟨13,[.assign (.slot 10 44698) (.ref .twoPhase (.slot 11 44685) (.lit (.unit) 1353)),.dead 12,.live 13,.live 14,.assign (.slot 14 50616) (.ref .shared (.deref (.slot 3 19983) 8699) (.copy (.metadata (.slot 3 19983) 827))),.assign (.slot 13 53782) (.aggregate (.data 919 none) [(.move (.slot 14 50616))]),.dead 14],.call ⟨(.slot 9 2098),(.direct 1670 "core::slice::iter::impl::any"),[(.move (.slot 10 44698)),(.move (.slot 13 53782))]⟩ 15 14⟩,
   ⟨15,[],.bool (.move (.slot 9 2098)) 16 17⟩,
   ⟨16,[.dead 13,.dead 11,.dead 10],.jump 5⟩,
   ⟨17,[.dead 13,.dead 11,.dead 10,.dead 9,.dead 7,.dead 5,.live 18,.live 19,.live 20,.live 21,.assign (.slot 21 53785) (.ref .shared (.deref (.slot 3 19983) 8699) (.copy (.metadata (.slot 3 19983) 827)))],.call ⟨(.slot 20 28339),(.direct 723 "core::slice::impl::iter"),[(.move (.slot 21 53785))]⟩ 19 18⟩,
   ⟨19,[.assign (.slot 19 53784) (.ref .twoPhase (.slot 20 28339) (.lit (.unit) 1353)),.dead 21,.live 22,.live 23,.assign (.slot 23 30025) (.ref .shared (.deref (.slot 3 19983) 8699) (.copy (.metadata (.slot 3 19983) 827))),.assign (.slot 22 53797) (.aggregate (.data 920 none) [(.move (.slot 23 30025))]),.dead 23],.call ⟨(.slot 18 2098),(.direct 1671 "core::slice::iter::impl::any"),[(.move (.slot 19 53784)),(.move (.slot 22 53797))]⟩ 21 20⟩,
   ⟨21,[],.bool (.move (.slot 18 2098)) 22 23⟩,
   ⟨22,[.dead 22,.dead 20,.dead 19,.live 24,.live 25,.live 26,.assign (.slot 26 3090) (.use (.lit (.text "mult-gkr lookup registry geometry") 19403) true),.assign (.slot 25 18761) (.ref .shared (.deref (.slot 26 3090) 2172) (.copy (.metadata (.slot 26 3090) 827)))],.call ⟨(.slot 24 20229),(.direct 1224 "snarks::packed_extension_lookup::error"),[(.move (.slot 25 18761))]⟩ 25 24⟩,
   ⟨23,[.dead 22,.dead 20,.dead 19,.dead 18,.live 27,.live 28,.assign (.slot 28 7671) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 29,.live 30,.live 31,.live 38,.assign (.slot 38 29540) (.aggregate (.array 2167 39) [(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 109) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 45) 2167),(.lit (.uint .u8 103) 2167),(.lit (.uint .u8 107) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 120) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 107) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 112) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 49) 2167)]),.live 39,.assign (.slot 39 53824) (.ref .shared (.slot 38 29540) (.lit (.unit) 1353)),.assign (.slot 31 53800) (.use (.move (.slot 39 53824)) true),.assign (.slot 30 53799) (.ref .shared (.deref (.slot 31 53800) 29540) (.lit (.unit) 1353)),.assign (.slot 29 7673) (.cast (.unsize 53799 53825 39) (.move (.slot 30 53799))),.dead 30,.live 32,.live 33,.assign (.slot 33 53806) (.ref .shared (.slot 4 29293) (.lit (.unit) 1353)),.assign (.slot 32 53804) (.ref .shared (.deref (.slot 33 53806) 53826) (.lit (.unit) 1353))],.call ⟨(.slot 27 1353),(.direct 1672 "helper::transcript::impl::append_message"),[(.move (.slot 28 7671)),(.move (.slot 29 7673)),(.move (.slot 32 53804))]⟩ 27 26⟩,
   ⟨25,[.dead 25,.assign (.slot 0 45575) (.aggregate (.data 760 (some 1)) [(.move (.slot 24 20229))]),.dead 24,.dead 26,.dead 18,.dead 4,.dead 3,.dead 2,.dead 1,.dead 39,.dead 38],.ret⟩,
   ⟨27,[.dead 32,.dead 29,.dead 28,.dead 33,.dead 31,.dead 27,.live 34,.assign (.slot 34 53807) (.ref .twoPhase (.deref (.slot 1 7828) 3173) (.lit (.unit) 1353)),.live 35,.assign (.slot 35 18265) (.ref .shared (.deref (.slot 2 18733) 829) (.lit (.unit) 1353)),.live 36,.assign (.slot 36 53808) (.ref .shared (.deref (.slot 3 19983) 8699) (.copy (.metadata (.slot 3 19983) 827))),.live 37,.assign (.slot 37 53809) (.ref .shared (.deref (.slot 4 29293) 20240) (.copy (.metadata (.slot 4 29293) 827)))],.call ⟨(.slot 0 45575),(.direct 1673 "snarks::packed_extension_lookup::canonical::mult_gkr::issue_requests"),[(.move (.slot 34 53807)),(.move (.slot 35 18265)),(.move (.slot 36 53808)),(.move (.slot 37 53809))]⟩ 29 28⟩,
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


end FormalProof4FHE.HasteBoots.HayateRustSource
