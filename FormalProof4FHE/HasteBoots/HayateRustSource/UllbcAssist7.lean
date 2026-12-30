module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation
public import FormalProof4FHE.HasteBoots.HayateRustSource.UllbcLayout
public import FormalProof4FHE.HasteBoots.HayateRustSource.BlocksAssist7

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

namespace helper112
def ullbc : Body :=
  ⟨3063,1,[1221,85542,77464,1664,80399,6497,77468,85545,63106,77474,77475,80399,2140,827,1353,77476,17391,17392,17450,80404,32410,827,6361,6425,85547,80399,3090,3092,1353,42954,7673,7674,30632,58150,80408],
  [⟨0,[.live 0,.live 12,.live 2,.assign (.slot 2 77464) (.repeatValue (.lit (.uint .u8 0) 2167) 2167 2048),.live 3],.call ⟨(.slot 3 1664),(.direct 57 "pcs::utils::hash::Hash::new"),[]⟩ 2 1⟩,
   ⟨2,[.live 4,.live 5],.call ⟨(.slot 5 6497),(.direct 53 "bincode::config::standard"),[]⟩ 4 3⟩,
   ⟨4,[],.call ⟨(.slot 4 80399),(.direct 2931 "bincode::config::impl::with_fixed_int_encoding"),[(.move (.slot 5 6497))]⟩ 7 3⟩,
   ⟨7,[.dead 5,.live 6,.live 7,.assign (.slot 7 85545) (.use (.copy (.slot 1 85542)) true),.live 8,.live 9,.live 10,.assign (.slot 10 77475) (.ref .exclusive (.slot 2 77464) (.lit (.unit) 1353)),.assign (.slot 9 77474) (.ref .exclusive (.deref (.slot 10 77475) 77464) (.lit (.unit) 1353)),.assign (.slot 8 63106) (.cast (.unsize 77474 60870 2048) (.move (.slot 9 77474))),.dead 9,.live 11,.assign (.slot 11 80399) (.use (.copy (.slot 4 80399)) true)],.call ⟨(.slot 6 77468),(.direct 3219 "bincode::features::serde::ser::encode_into_slice"),[(.move (.slot 7 85545)),(.move (.slot 8 63106)),(.move (.slot 11 80399))]⟩ 8 3⟩,
   ⟨8,[.dead 11,.dead 8,.dead 7,.assign (.slot 12 2140) (.discriminant (.slot 6 77468))],.switchInt (.move (.slot 12 2140)) [(0,9)] 10⟩,
   ⟨9,[.live 13,.assign (.slot 13 827) (.use (.copy (.field (.slot 6 77468) (.adt 1270 (some 0)) 0 827)) true),.live 14,.live 15,.assign (.slot 15 77476) (.ref .twoPhase (.slot 3 1664) (.lit (.unit) 1353)),.live 16,.live 17,.live 18,.live 19,.assign (.slot 19 80404) (.ref .shared (.slot 2 77464) (.lit (.unit) 1353)),.live 20,.live 21,.assign (.slot 21 827) (.use (.copy (.slot 13 827)) true),.assign (.slot 20 32410) (.aggregate (.data 616 none) [(.move (.slot 21 827))]),.dead 21],.call ⟨(.slot 18 17450),(.direct 2838 "core::array::impl::index"),[(.move (.slot 19 80404)),(.move (.slot 20 32410))]⟩ 12 11⟩,
   ⟨10,[],.drop (.slot 6 77468) 3038 13 3⟩,
   ⟨12,[.dead 20,.dead 19,.assign (.slot 17 17392) (.ref .shared (.deref (.slot 18 17450) 3196) (.copy (.metadata (.slot 18 17450) 827))),.assign (.slot 16 17391) (.ref .shared (.deref (.slot 17 17392) 3196) (.copy (.metadata (.slot 17 17392) 827)))],.call ⟨(.slot 14 1353),(.direct 62 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 15 77476)),(.move (.slot 16 17391))]⟩ 15 11⟩,
   ⟨13,[.dead 10,.dead 6,.live 22,.live 23,.live 24,.assign (.slot 24 85547) (.use (.copy (.slot 1 85542)) true),.live 25,.assign (.slot 25 80399) (.use (.copy (.slot 4 80399)) true)],.call ⟨(.slot 23 6425),(.direct 3220 "bincode::features::serde::ser::encode_to_vec"),[(.move (.slot 24 85547)),(.move (.slot 25 80399))]⟩ 16 3⟩,
   ⟨15,[.dead 16,.dead 15,.dead 18,.dead 17,.dead 14,.dead 13],.drop (.slot 6 77468) 3038 17 3⟩,
   ⟨16,[.dead 25,.dead 24,.live 26,.live 27,.assign (.slot 27 3092) (.use (.lit (.text "WHIR hash serialization") 80465) true),.assign (.slot 26 3090) (.ref .shared (.deref (.slot 27 3092) 2172) (.copy (.metadata (.slot 27 3092) 827)))],.call ⟨(.slot 22 6361),(.direct 55 "core::result::impl::expect"),[(.move (.slot 23 6425)),(.move (.slot 26 3090))]⟩ 18 3⟩,
   ⟨17,[.dead 10,.dead 6],.jump 19⟩,
   ⟨18,[.dead 26,.dead 23,.dead 27,.live 28,.live 29,.assign (.slot 29 42954) (.ref .twoPhase (.slot 3 1664) (.lit (.unit) 1353)),.live 30,.live 31,.live 32,.live 33,.assign (.slot 33 58150) (.ref .shared (.slot 22 6361) (.lit (.unit) 1353)),.assign (.slot 32 30632) (.ref .shared (.deref (.slot 33 58150) 6361) (.lit (.unit) 1353))],.call ⟨(.slot 31 7674),(.direct 60 "alloc::vec::impl::deref"),[(.move (.slot 32 30632))]⟩ 21 20⟩,
   ⟨19,[.live 34,.assign (.slot 34 80408) (.ref .twoPhase (.slot 3 1664) (.lit (.unit) 1353))],.call ⟨(.slot 0 1221),(.direct 64 "pcs::utils::hash::impl::output_reset"),[(.move (.slot 34 80408))]⟩ 22 3⟩,
   ⟨21,[.assign (.slot 30 7673) (.ref .shared (.deref (.slot 31 7674) 3196) (.copy (.metadata (.slot 31 7674) 827))),.dead 32],.call ⟨(.slot 28 1353),(.direct 62 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 29 42954)),(.move (.slot 30 7673))]⟩ 24 20⟩,
   ⟨22,[.dead 34,.dead 4],.drop (.slot 3 1664) 1591 26 5⟩,
   ⟨24,[.dead 30,.dead 29,.dead 33,.dead 31,.dead 28],.drop (.slot 22 6361) 255 25 3⟩,
   ⟨25,[.dead 22],.jump 19⟩,
   ⟨26,[.dead 3,.dead 2,.dead 12,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .visit ⟨1,0,0⟩
  | 12 => .visit ⟨2,0,24⟩
  | 19 => .visit ⟨3,0,38⟩
  | 21 => .visit ⟨4,0,42⟩
  | 26 => .result ⟨5,0,52⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end helper112

namespace helper113
def ullbc : Body :=
  ⟨3093,2,[1221,85771,85742,85779,85782,85784],
  [⟨0,[.live 0,.live 3,.assign (.slot 3 85779) (.use (.move (.field (.slot 2 85742) (.tuple 1) 0 78853)) false),.live 4,.live 5,.assign (.slot 5 85784) (.ref .shared (.slot 3 85779) (.lit (.unit) 1353)),.assign (.slot 4 85782) (.ref .shared (.deref (.slot 5 85784) 112039) (.lit (.unit) 1353))],.call ⟨(.slot 0 1221),(.direct 3235 "pcs::whir::hash_value_fixed"),[(.move (.slot 4 85782))]⟩ 2 1⟩,
   ⟨2,[.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .visit ⟨1,0,0⟩
  | 2 => .result ⟨2,0,4⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end helper113

namespace helper114
def ullbc : Body :=
  ⟨3096,2,[1221,85830,85801,85839,85842,85844],
  [⟨0,[.live 0,.live 3,.assign (.slot 3 85839) (.use (.move (.field (.slot 2 85801) (.tuple 1) 0 78895)) false),.live 4,.live 5,.assign (.slot 5 85844) (.ref .shared (.slot 3 85839) (.lit (.unit) 1353)),.assign (.slot 4 85842) (.ref .shared (.deref (.slot 5 85844) 112047) (.lit (.unit) 1353))],.call ⟨(.slot 0 1221),(.direct 2874 "pcs::whir::hash_value_fixed"),[(.move (.slot 4 85842))]⟩ 2 1⟩,
   ⟨2,[.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .visit ⟨1,0,0⟩
  | 2 => .result ⟨2,0,4⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end helper114

namespace tableWorker
def ullbc : Body :=
  ⟨3111,5,[8008,73996,30710,827,827,827,19493,25674,80170,827,85870,827,2098,4687,64892,19293,55708,42451,49976,2098,49977,827,44725,44726,49979,2140,27988,27988,4687,2098,3082,827,69449,85872,85873,66119,64841,85875,85876,827,85878,827,2098,8007,4439,2098,1353,85880,85881,83334,56514,56234,85883,85884,2140,2140,2140],
  [⟨0,[.live 0,.live 10,.live 11,.live 12,.live 25,.live 40,.live 41,.live 42,.live 47,.live 48,.live 49,.live 50,.live 51,.live 52,.live 53,.live 54,.live 55,.live 56,.live 8,.live 9,.assign (.slot 9 827) (.use (.copy (.slot 5 827)) true),.assign (.slot 47 85880) (.use (.copy (.field (.deref (.slot 1 73996) 65129) (.adt 1108 none) 2 112057)) false),.assign (.slot 10 85870) (.rawShared (.deref (.slot 47 85880) 65134) (.copy (.metadata (.slot 47 85880) 827))),.assign (.slot 11 827) (.use (.copy (.metadata (.slot 10 85870) 827)) false),.assign (.slot 12 2098) (.binary .lt (.copy (.slot 9 827)) (.copy (.slot 11 827)))],.check (.move (.slot 12 2098)) true (.bounds (.move (.slot 11 827)) (.copy (.slot 9 827))) 2 1⟩,
   ⟨2,[.assign (.slot 48 85881) (.use (.copy (.field (.deref (.slot 1 73996) 65129) (.adt 1108 none) 2 112058)) false),.assign (.slot 8 80170) (.ref .shared (.index (.deref (.slot 48 85881) 65134) (.copy 9 827) 64856) (.lit (.unit) 1353)),.live 6,.assign (.slot 6 19493) (.ref .shared (.field (.deref (.slot 8 80170) 64856) (.tuple 2) 0 1221) (.lit (.unit) 1353)),.live 7,.assign (.slot 7 25674) (.ref .shared (.field (.deref (.slot 8 80170) 64856) (.tuple 2) 1 4199) (.lit (.unit) 1353)),.dead 9,.dead 8,.live 13,.live 14,.live 15,.live 16,.assign (.slot 49 83334) (.use (.copy (.field (.deref (.slot 1 73996) 65129) (.adt 1108 none) 1 28361)) false),.assign (.slot 16 55708) (.ref .shared (.deref (.slot 49 83334) 1221) (.lit (.unit) 1353)),.live 17,.assign (.slot 50 56514) (.use (.copy (.field (.deref (.slot 1 73996) 65129) (.adt 1108 none) 3 112059)) false),.assign (.slot 17 42451) (.ref .shared (.deref (.slot 50 56514) 12115) (.copy (.metadata (.slot 50 56514) 827))),.live 18,.assign (.slot 51 56234) (.use (.copy (.field (.deref (.slot 1 73996) 65129) (.adt 1108 none) 5 78043)) false),.assign (.slot 18 49976) (.ref .shared (.deref (.slot 51 56234) 30708) (.copy (.metadata (.slot 51 56234) 827))),.live 19,.assign (.slot 19 2098) (.use (.copy (.field (.deref (.slot 1 73996) 65129) (.adt 1108 none) 6 2098)) true),.live 20,.assign (.slot 20 49977) (.ref .shared (.deref (.slot 2 30710) 30708) (.copy (.metadata (.slot 2 30710) 827))),.live 21,.assign (.slot 21 827) (.use (.copy (.slot 4 827)) true),.live 22,.live 23,.live 24,.assign (.slot 24 49979) (.ref .shared (.deref (.slot 7 25674) 4199) (.lit (.unit) 1353))],.call ⟨(.slot 23 44726),(.direct 836 "alloc::vec::impl::deref"),[(.move (.slot 24 49979))]⟩ 4 3⟩,
   ⟨4,[.assign (.slot 22 44725) (.ref .shared (.deref (.slot 23 44726) 30708) (.copy (.metadata (.slot 23 44726) 827))),.dead 24],.call ⟨(.slot 15 19293),(.direct 3240 "pcs::whir::table_hashes"),[(.move (.slot 16 55708)),(.move (.slot 17 42451)),(.move (.slot 18 49976)),(.move (.slot 19 2098)),(.move (.slot 20 49977)),(.move (.slot 21 827)),(.move (.slot 22 44725))]⟩ 6 5⟩,
   ⟨6,[.dead 22,.dead 21,.dead 20,.dead 19,.dead 18,.dead 17,.dead 16],.call ⟨(.slot 14 64892),(.direct 2275 "core::result::impl::branch"),[(.move (.slot 15 19293))]⟩ 8 7⟩,
   ⟨8,[.dead 15,.assign (.slot 25 2140) (.discriminant (.slot 14 64892))],.switchInt (.move (.slot 25 2140)) [(0,9),(1,10)] 11⟩,
   ⟨9,[.live 28,.assign (.slot 28 4687) (.use (.move (.field (.slot 14 64892) (.adt 1100 (some 0)) 0 4687)) true),.assign (.slot 13 4687) (.use (.move (.slot 28 4687)) true),.dead 28,.assign (.slot 55 2140) (.discriminant (.slot 14 64892))],.switchInt (.move (.slot 55 2140)) [(0,12)] 12⟩,
   ⟨10,[.live 26,.assign (.slot 26 27988) (.use (.move (.field (.slot 14 64892) (.adt 1100 (some 1)) 0 27988)) true),.live 27,.assign (.slot 27 27988) (.use (.move (.slot 26 27988)) true)],.call ⟨(.slot 0 8008),(.direct 1350 "core::result::impl::from_residual"),[(.move (.slot 27 27988))]⟩ 14 13⟩,
   ⟨11,[.dead 56,.dead 55,.dead 54,.dead 53,.dead 52,.dead 51,.dead 50,.dead 49,.dead 48,.dead 47,.dead 42,.dead 41,.dead 40,.dead 25,.dead 12,.dead 11,.dead 10,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨12,[.dead 23,.dead 14,.live 29,.live 30,.assign (.slot 30 3082) (.ref .shared (.deref (.slot 6 19493) 1221) (.lit (.unit) 1353)),.live 31,.assign (.slot 31 827) (.use (.copy (.slot 3 827)) true),.live 32,.assign (.slot 32 69449) (.ref .shared (.deref (.slot 2 30710) 30708) (.copy (.metadata (.slot 2 30710) 827))),.live 33,.live 34,.live 35,.live 36,.assign (.slot 36 64841) (.ref .shared (.slot 13 4687) (.lit (.unit) 1353)),.assign (.slot 35 66119) (.ref .shared (.deref (.slot 36 64841) 4687) (.lit (.unit) 1353))],.call ⟨(.slot 34 85873),(.direct 1344 "alloc::vec::impl::deref"),[(.move (.slot 35 66119))]⟩ 16 15⟩,
   ⟨14,[.dead 27,.dead 26,.assign (.slot 54 2140) (.discriminant (.slot 14 64892))],.switchInt (.move (.slot 54 2140)) [(0,17)] 17⟩,
   ⟨16,[.assign (.slot 33 85872) (.ref .shared (.deref (.slot 34 85873) 48112) (.copy (.metadata (.slot 34 85873) 827))),.dead 35,.live 37,.live 38,.live 39,.assign (.slot 39 827) (.use (.copy (.slot 5 827)) true),.assign (.slot 52 85883) (.use (.copy (.field (.deref (.slot 1 73996) 65129) (.adt 1108 none) 4 112060)) false),.assign (.slot 40 85878) (.rawShared (.deref (.slot 52 85883) 65144) (.copy (.metadata (.slot 52 85883) 827))),.assign (.slot 41 827) (.use (.copy (.metadata (.slot 40 85878) 827)) false),.assign (.slot 42 2098) (.binary .lt (.copy (.slot 39 827)) (.copy (.slot 41 827)))],.check (.move (.slot 42 2098)) true (.bounds (.move (.slot 43 827)) (.copy (.slot 41 827))) 19 15⟩,
   ⟨17,[.dead 23,.dead 14],.jump 20⟩,
   ⟨19,[.assign (.slot 53 85884) (.use (.copy (.field (.deref (.slot 1 73996) 65129) (.adt 1108 none) 4 112061)) false),.assign (.slot 38 85876) (.ref .shared (.index (.deref (.slot 53 85884) 65144) (.copy 39 827) 4740) (.lit (.unit) 1353)),.assign (.slot 37 85875) (.ref .shared (.deref (.slot 38 85876) 4740) (.lit (.unit) 1353))],.call ⟨(.slot 29 2098),(.direct 2340 "pcs::utils::merkle_tree::impl::check_multi"),[(.move (.slot 30 3082)),(.move (.slot 31 827)),(.move (.slot 32 69449)),(.move (.slot 33 85872)),(.move (.slot 37 85875))]⟩ 21 15⟩,
   ⟨20,[.dead 13,.dead 7,.dead 6,.dead 56,.dead 55,.dead 54,.dead 53,.dead 52,.dead 51,.dead 50,.dead 49,.dead 48,.dead 47,.dead 42,.dead 41,.dead 40,.dead 25,.dead 12,.dead 11,.dead 10,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨21,[],.bool (.move (.slot 29 2098)) 22 23⟩,
   ⟨22,[.dead 37,.dead 33,.dead 32,.dead 31,.dead 30,.dead 39,.dead 38,.dead 36,.dead 34,.dead 29,.live 46,.assign (.slot 46 1353) (.aggregate (.tuple) []),.assign (.slot 0 8008) (.aggregate (.data 145 (some 0)) [(.move (.slot 46 1353))]),.dead 46],.drop (.slot 13 4687) 1129 24 7⟩,
   ⟨23,[.dead 37,.dead 33,.dead 32,.dead 31,.dead 30,.dead 39,.dead 38,.dead 36,.dead 34,.live 43,.live 44,.live 45,.assign (.slot 45 2098) (.use (.copy (.field (.deref (.slot 1 73996) 65129) (.adt 1108 none) 6 2098)) true)],.bool (.move (.slot 45 2098)) 25 26⟩,
   ⟨24,[.dead 13,.dead 7,.dead 6,.dead 56,.dead 55,.dead 54,.dead 53,.dead 52,.dead 51,.dead 50,.dead 49,.dead 48,.dead 47,.dead 42,.dead 41,.dead 40,.dead 25,.dead 12,.dead 11,.dead 10,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨25,[.assign (.slot 44 4439) (.use (.lit (.text "invalid LiftWHIR multi-root Merkle multiproof") 18295) true)],.jump 27⟩,
   ⟨26,[.assign (.slot 44 4439) (.use (.lit (.text "invalid shared multi-root round-0 Merkle multiproof") 18296) true)],.jump 27⟩,
   ⟨27,[.dead 45,.assign (.slot 43 8007) (.aggregate (.data 146 none) [(.move (.slot 44 4439))]),.dead 44,.assign (.slot 0 8008) (.aggregate (.data 145 (some 1)) [(.move (.slot 43 8007))]),.dead 43,.dead 29],.drop (.slot 13 4687) 1129 20 7⟩]⟩

def labels : Nat → Hook := fun
  | 4 => .call ⟨1,0,8⟩
  | 19 => .predicate ⟨2,0,38⟩
  | 20 => .result ⟨3,0,40⟩
  | 24 => .result ⟨3,0,48⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end tableWorker

namespace helper116
def ullbc : Body :=
  ⟨3217,1,[1221,86815,77464,1664,80399,6497,77468,86816,75138,80506,80507,80399,2140,827,1353,80494,7853,7854,7855,80510,32410,827,6361,6425,86817,80399,4439,3953,1353,80512,19380,17421,19381,19382,80513],
  [⟨0,[.live 0,.live 12,.live 2,.assign (.slot 2 77464) (.repeatValue (.lit (.uint .u8 0) 2167) 2167 2048),.live 3],.call ⟨(.slot 3 1664),(.direct 57 "pcs::utils::hash::Hash::new"),[]⟩ 2 1⟩,
   ⟨2,[.live 4,.live 5],.call ⟨(.slot 5 6497),(.direct 53 "bincode::config::standard"),[]⟩ 4 3⟩,
   ⟨4,[],.call ⟨(.slot 4 80399),(.direct 2931 "bincode::config::impl::with_fixed_int_encoding"),[(.move (.slot 5 6497))]⟩ 7 3⟩,
   ⟨7,[.dead 5,.live 6,.live 7,.assign (.slot 7 86816) (.use (.copy (.slot 1 86815)) true),.live 8,.live 9,.live 10,.assign (.slot 10 80507) (.ref .exclusive (.slot 2 77464) (.lit (.unit) 1353)),.assign (.slot 9 80506) (.ref .exclusive (.deref (.slot 10 80507) 77464) (.lit (.unit) 1353)),.assign (.slot 8 75138) (.cast (.unsize 80506 32768 2048) (.move (.slot 9 80506))),.dead 9,.live 11,.assign (.slot 11 80399) (.use (.copy (.slot 4 80399)) true)],.call ⟨(.slot 6 77468),(.direct 3330 "bincode::features::serde::ser::encode_into_slice"),[(.move (.slot 7 86816)),(.move (.slot 8 75138)),(.move (.slot 11 80399))]⟩ 8 3⟩,
   ⟨8,[.dead 11,.dead 8,.dead 7,.assign (.slot 12 2140) (.discriminant (.slot 6 77468))],.switchInt (.move (.slot 12 2140)) [(0,9)] 10⟩,
   ⟨9,[.live 13,.assign (.slot 13 827) (.use (.copy (.field (.slot 6 77468) (.adt 1270 (some 0)) 0 827)) true),.live 14,.live 15,.assign (.slot 15 80494) (.ref .twoPhase (.slot 3 1664) (.lit (.unit) 1353)),.live 16,.live 17,.live 18,.live 19,.assign (.slot 19 80510) (.ref .shared (.slot 2 77464) (.lit (.unit) 1353)),.live 20,.live 21,.assign (.slot 21 827) (.use (.copy (.slot 13 827)) true),.assign (.slot 20 32410) (.aggregate (.data 616 none) [(.move (.slot 21 827))]),.dead 21],.call ⟨(.slot 18 7855),(.direct 2838 "core::array::impl::index"),[(.move (.slot 19 80510)),(.move (.slot 20 32410))]⟩ 12 11⟩,
   ⟨10,[],.drop (.slot 6 77468) 3038 13 3⟩,
   ⟨12,[.dead 20,.dead 19,.assign (.slot 17 7854) (.ref .shared (.deref (.slot 18 7855) 3196) (.copy (.metadata (.slot 18 7855) 827))),.assign (.slot 16 7853) (.ref .shared (.deref (.slot 17 7854) 3196) (.copy (.metadata (.slot 17 7854) 827)))],.call ⟨(.slot 14 1353),(.direct 62 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 15 80494)),(.move (.slot 16 7853))]⟩ 15 11⟩,
   ⟨13,[.dead 10,.dead 6,.live 22,.live 23,.live 24,.assign (.slot 24 86817) (.use (.copy (.slot 1 86815)) true),.live 25,.assign (.slot 25 80399) (.use (.copy (.slot 4 80399)) true)],.call ⟨(.slot 23 6425),(.direct 3331 "bincode::features::serde::ser::encode_to_vec"),[(.move (.slot 24 86817)),(.move (.slot 25 80399))]⟩ 16 3⟩,
   ⟨15,[.dead 16,.dead 15,.dead 18,.dead 17,.dead 14,.dead 13],.drop (.slot 6 77468) 3038 17 3⟩,
   ⟨16,[.dead 25,.dead 24,.live 26,.live 27,.assign (.slot 27 3953) (.use (.lit (.text "WHIR hash serialization") 11941) true),.assign (.slot 26 4439) (.ref .shared (.deref (.slot 27 3953) 2172) (.copy (.metadata (.slot 27 3953) 827)))],.call ⟨(.slot 22 6361),(.direct 55 "core::result::impl::expect"),[(.move (.slot 23 6425)),(.move (.slot 26 4439))]⟩ 18 3⟩,
   ⟨17,[.dead 10,.dead 6],.jump 19⟩,
   ⟨18,[.dead 26,.dead 23,.dead 27,.live 28,.live 29,.assign (.slot 29 80512) (.ref .twoPhase (.slot 3 1664) (.lit (.unit) 1353)),.live 30,.live 31,.live 32,.live 33,.assign (.slot 33 19382) (.ref .shared (.slot 22 6361) (.lit (.unit) 1353)),.assign (.slot 32 19381) (.ref .shared (.deref (.slot 33 19382) 6361) (.lit (.unit) 1353))],.call ⟨(.slot 31 17421),(.direct 60 "alloc::vec::impl::deref"),[(.move (.slot 32 19381))]⟩ 21 20⟩,
   ⟨19,[.live 34,.assign (.slot 34 80513) (.ref .twoPhase (.slot 3 1664) (.lit (.unit) 1353))],.call ⟨(.slot 0 1221),(.direct 64 "pcs::utils::hash::impl::output_reset"),[(.move (.slot 34 80513))]⟩ 22 3⟩,
   ⟨21,[.assign (.slot 30 19380) (.ref .shared (.deref (.slot 31 17421) 3196) (.copy (.metadata (.slot 31 17421) 827))),.dead 32],.call ⟨(.slot 28 1353),(.direct 62 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 29 80512)),(.move (.slot 30 19380))]⟩ 24 20⟩,
   ⟨22,[.dead 34,.dead 4],.drop (.slot 3 1664) 1591 26 5⟩,
   ⟨24,[.dead 30,.dead 29,.dead 33,.dead 31,.dead 28],.drop (.slot 22 6361) 255 25 3⟩,
   ⟨25,[.dead 22],.jump 19⟩,
   ⟨26,[.dead 3,.dead 2,.dead 12,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .visit ⟨1,0,0⟩
  | 12 => .visit ⟨2,0,24⟩
  | 19 => .visit ⟨3,0,38⟩
  | 21 => .visit ⟨4,0,42⟩
  | 26 => .result ⟨5,0,52⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end helper116

namespace helper117
def ullbc : Body :=
  ⟨3235,1,[1221,86928,77464,1664,80399,6497,77468,86929,75138,80506,80507,80399,2140,827,1353,80494,17450,7853,7854,80509,32410,827,6361,6425,86931,80399,3094,4439,1353,83410,17660,19380,47001,19381,83411],
  [⟨0,[.live 0,.live 12,.live 2,.assign (.slot 2 77464) (.repeatValue (.lit (.uint .u8 0) 2167) 2167 2048),.live 3],.call ⟨(.slot 3 1664),(.direct 57 "pcs::utils::hash::Hash::new"),[]⟩ 2 1⟩,
   ⟨2,[.live 4,.live 5],.call ⟨(.slot 5 6497),(.direct 53 "bincode::config::standard"),[]⟩ 4 3⟩,
   ⟨4,[],.call ⟨(.slot 4 80399),(.direct 2931 "bincode::config::impl::with_fixed_int_encoding"),[(.move (.slot 5 6497))]⟩ 7 3⟩,
   ⟨7,[.dead 5,.live 6,.live 7,.assign (.slot 7 86929) (.use (.copy (.slot 1 86928)) true),.live 8,.live 9,.live 10,.assign (.slot 10 80507) (.ref .exclusive (.slot 2 77464) (.lit (.unit) 1353)),.assign (.slot 9 80506) (.ref .exclusive (.deref (.slot 10 80507) 77464) (.lit (.unit) 1353)),.assign (.slot 8 75138) (.cast (.unsize 80506 32767 2048) (.move (.slot 9 80506))),.dead 9,.live 11,.assign (.slot 11 80399) (.use (.copy (.slot 4 80399)) true)],.call ⟨(.slot 6 77468),(.direct 3336 "bincode::features::serde::ser::encode_into_slice"),[(.move (.slot 7 86929)),(.move (.slot 8 75138)),(.move (.slot 11 80399))]⟩ 8 3⟩,
   ⟨8,[.dead 11,.dead 8,.dead 7,.assign (.slot 12 2140) (.discriminant (.slot 6 77468))],.switchInt (.move (.slot 12 2140)) [(0,9)] 10⟩,
   ⟨9,[.live 13,.assign (.slot 13 827) (.use (.copy (.field (.slot 6 77468) (.adt 1270 (some 0)) 0 827)) true),.live 14,.live 15,.assign (.slot 15 80494) (.ref .twoPhase (.slot 3 1664) (.lit (.unit) 1353)),.live 16,.live 17,.live 18,.live 19,.assign (.slot 19 80509) (.ref .shared (.slot 2 77464) (.lit (.unit) 1353)),.live 20,.live 21,.assign (.slot 21 827) (.use (.copy (.slot 13 827)) true),.assign (.slot 20 32410) (.aggregate (.data 616 none) [(.move (.slot 21 827))]),.dead 21],.call ⟨(.slot 18 7854),(.direct 2838 "core::array::impl::index"),[(.move (.slot 19 80509)),(.move (.slot 20 32410))]⟩ 12 11⟩,
   ⟨10,[],.drop (.slot 6 77468) 3038 13 3⟩,
   ⟨12,[.dead 20,.dead 19,.assign (.slot 17 7853) (.ref .shared (.deref (.slot 18 7854) 3196) (.copy (.metadata (.slot 18 7854) 827))),.assign (.slot 16 17450) (.ref .shared (.deref (.slot 17 7853) 3196) (.copy (.metadata (.slot 17 7853) 827)))],.call ⟨(.slot 14 1353),(.direct 62 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 15 80494)),(.move (.slot 16 17450))]⟩ 15 11⟩,
   ⟨13,[.dead 10,.dead 6,.live 22,.live 23,.live 24,.assign (.slot 24 86931) (.use (.copy (.slot 1 86928)) true),.live 25,.assign (.slot 25 80399) (.use (.copy (.slot 4 80399)) true)],.call ⟨(.slot 23 6425),(.direct 3337 "bincode::features::serde::ser::encode_to_vec"),[(.move (.slot 24 86931)),(.move (.slot 25 80399))]⟩ 16 3⟩,
   ⟨15,[.dead 16,.dead 15,.dead 18,.dead 17,.dead 14,.dead 13],.drop (.slot 6 77468) 3038 17 3⟩,
   ⟨16,[.dead 25,.dead 24,.live 26,.live 27,.assign (.slot 27 4439) (.use (.lit (.text "WHIR hash serialization") 31301) true),.assign (.slot 26 3094) (.ref .shared (.deref (.slot 27 4439) 2172) (.copy (.metadata (.slot 27 4439) 827)))],.call ⟨(.slot 22 6361),(.direct 55 "core::result::impl::expect"),[(.move (.slot 23 6425)),(.move (.slot 26 3094))]⟩ 18 3⟩,
   ⟨17,[.dead 10,.dead 6],.jump 19⟩,
   ⟨18,[.dead 26,.dead 23,.dead 27,.live 28,.live 29,.assign (.slot 29 83410) (.ref .twoPhase (.slot 3 1664) (.lit (.unit) 1353)),.live 30,.live 31,.live 32,.live 33,.assign (.slot 33 19381) (.ref .shared (.slot 22 6361) (.lit (.unit) 1353)),.assign (.slot 32 47001) (.ref .shared (.deref (.slot 33 19381) 6361) (.lit (.unit) 1353))],.call ⟨(.slot 31 19380),(.direct 60 "alloc::vec::impl::deref"),[(.move (.slot 32 47001))]⟩ 21 20⟩,
   ⟨19,[.live 34,.assign (.slot 34 83411) (.ref .twoPhase (.slot 3 1664) (.lit (.unit) 1353))],.call ⟨(.slot 0 1221),(.direct 64 "pcs::utils::hash::impl::output_reset"),[(.move (.slot 34 83411))]⟩ 22 3⟩,
   ⟨21,[.assign (.slot 30 17660) (.ref .shared (.deref (.slot 31 19380) 3196) (.copy (.metadata (.slot 31 19380) 827))),.dead 32],.call ⟨(.slot 28 1353),(.direct 62 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 29 83410)),(.move (.slot 30 17660))]⟩ 24 20⟩,
   ⟨22,[.dead 34,.dead 4],.drop (.slot 3 1664) 1591 26 5⟩,
   ⟨24,[.dead 30,.dead 29,.dead 33,.dead 31,.dead 28],.drop (.slot 22 6361) 255 25 3⟩,
   ⟨25,[.dead 22],.jump 19⟩,
   ⟨26,[.dead 3,.dead 2,.dead 12,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .visit ⟨1,0,0⟩
  | 12 => .visit ⟨2,0,24⟩
  | 19 => .visit ⟨3,0,38⟩
  | 21 => .visit ⟨4,0,42⟩
  | 26 => .result ⟨5,0,52⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end helper117

namespace tableLeaves
def ullbc : Body :=
  ⟨3240,7,[19293,51104,23696,43438,2098,43439,827,56190,48468,8008,30714,2098,54849,827,60089,2140,27988,27988,1353,4687,827,56194,2095,827,2098,827,827,60708,2095,69656,69660,30717,49977,2098,44725,827,827,2095,2140,27988,27988,2095,1353,27976,1221,2098,3082,827,827,827,2098,827,69449,20574,19207,20576,22719,4687,2098,2098,2140,2140,2140],
  [⟨0,[.live 0,.live 15,.live 38,.live 49,.live 50,.live 58,.live 59,.live 60,.live 61,.live 62,.assign (.slot 59 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 58 2098) (.use (.lit (.bool false) 2098) true),.live 8,.live 9,.live 10,.assign (.slot 10 30714) (.ref .shared (.deref (.slot 2 23696) 12115) (.copy (.metadata (.slot 2 23696) 827))),.live 11,.assign (.slot 11 2098) (.use (.copy (.slot 4 2098)) true),.live 12,.assign (.slot 12 54849) (.ref .shared (.deref (.slot 7 56190) 30708) (.copy (.metadata (.slot 7 56190) 827))),.live 13,.live 14,.assign (.slot 14 60089) (.ref .shared (.deref (.slot 5 43439) 30708) (.copy (.metadata (.slot 5 43439) 827)))],.call ⟨(.slot 13 827),(.direct 1056 "core::slice::impl::len"),[(.move (.slot 14 60089))]⟩ 2 1⟩,
   ⟨2,[.dead 14],.call ⟨(.slot 9 8008),(.direct 3338 "pcs::whir::check_table_counts"),[(.move (.slot 10 30714)),(.move (.slot 11 2098)),(.move (.slot 12 54849)),(.move (.slot 13 827))]⟩ 4 3⟩,
   ⟨4,[.dead 13,.dead 12,.dead 11,.dead 10],.call ⟨(.slot 8 48468),(.direct 1372 "core::result::impl::branch"),[(.move (.slot 9 8008))]⟩ 6 5⟩,
   ⟨6,[.dead 9,.assign (.slot 15 2140) (.discriminant (.slot 8 48468))],.switchInt (.move (.slot 15 2140)) [(0,7),(1,8)] 9⟩,
   ⟨7,[.live 18,.assign (.slot 18 1353) (.use (.copy (.field (.slot 8 48468) (.adt 832 (some 0)) 0 1353)) true),.dead 18,.dead 8,.live 19,.live 20,.live 21,.assign (.slot 21 56194) (.ref .shared (.deref (.slot 5 43439) 30708) (.copy (.metadata (.slot 5 43439) 827)))],.call ⟨(.slot 20 827),(.direct 1056 "core::slice::impl::len"),[(.move (.slot 21 56194))]⟩ 11 10⟩,
   ⟨8,[.live 16,.assign (.slot 16 27988) (.use (.move (.field (.slot 8 48468) (.adt 832 (some 1)) 0 27988)) true),.live 17,.assign (.slot 17 27988) (.use (.move (.slot 16 27988)) true)],.call ⟨(.slot 0 19293),(.direct 707 "core::result::impl::from_residual"),[(.move (.slot 17 27988))]⟩ 13 12⟩,
   ⟨9,[.dead 62,.dead 61,.dead 60,.dead 59,.dead 58,.dead 50,.dead 49,.dead 38,.dead 15,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨11,[.dead 21,.assign (.slot 59 2098) (.use (.lit (.bool true) 2098) true)],.call ⟨(.slot 19 4687),(.direct 702 "alloc::vec::impl::with_capacity"),[(.move (.slot 20 827))]⟩ 15 14⟩,
   ⟨13,[.dead 17,.dead 16,.dead 8,.dead 62,.dead 61,.dead 60,.dead 59,.dead 58,.dead 50,.dead 49,.dead 38,.dead 15,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨15,[.dead 20,.live 22],.call ⟨(.slot 22 2095),(.direct 2986 "alloc::vec::impl::new"),[]⟩ 17 16⟩,
   ⟨17,[.assign (.slot 58 2098) (.use (.lit (.bool true) 2098) true),.live 23,.assign (.slot 23 827) (.use (.lit (.uint .usize 0) 827) true)],.jump 20⟩,
   ⟨20,[.live 24,.live 25,.assign (.slot 25 827) (.use (.copy (.slot 23 827)) true),.live 26,.live 27,.assign (.slot 27 60708) (.ref .shared (.deref (.slot 5 43439) 30708) (.copy (.metadata (.slot 5 43439) 827)))],.call ⟨(.slot 26 827),(.direct 1056 "core::slice::impl::len"),[(.move (.slot 27 60708))]⟩ 23 22⟩,
   ⟨23,[.dead 27,.assign (.slot 24 2098) (.binary .lt (.move (.slot 25 827)) (.move (.slot 26 827)))],.bool (.move (.slot 24 2098)) 25 26⟩,
   ⟨25,[.dead 26,.dead 25,.live 28,.live 29,.live 30,.live 31,.assign (.slot 31 30717) (.ref .shared (.deref (.slot 2 23696) 12115) (.copy (.metadata (.slot 2 23696) 827))),.live 32,.assign (.slot 32 49977) (.ref .shared (.deref (.slot 3 43438) 30708) (.copy (.metadata (.slot 3 43438) 827))),.live 33,.assign (.slot 33 2098) (.use (.copy (.slot 4 2098)) true),.live 34,.assign (.slot 34 44725) (.ref .shared (.deref (.slot 7 56190) 30708) (.copy (.metadata (.slot 7 56190) 827))),.live 35,.assign (.slot 35 827) (.use (.copy (.slot 23 827)) true),.live 36,.assign (.slot 36 827) (.use (.copy (.slot 6 827)) true),.live 37,.assign (.slot 58 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 37 2095) (.use (.move (.slot 22 2095)) true)],.call ⟨(.slot 30 69660),(.direct 3339 "pcs::whir::join_table_blocks"),[(.move (.slot 31 30717)),(.move (.slot 32 49977)),(.move (.slot 33 2098)),(.move (.slot 34 44725)),(.move (.slot 35 827)),(.move (.slot 36 827)),(.move (.slot 37 2095))]⟩ 28 22⟩,
   ⟨26,[.dead 26,.dead 25,.dead 24,.live 57,.assign (.slot 59 2098) (.use (.lit (.bool false) 2098) true),.assign (.slot 57 4687) (.use (.move (.slot 19 4687)) true),.assign (.slot 0 19293) (.aggregate (.data 326 (some 0)) [(.move (.slot 57 4687))]),.dead 57,.dead 23],.drop (.slot 22 2095) 344 29 16⟩,
   ⟨28,[.dead 37,.dead 36,.dead 35,.dead 34,.dead 33,.dead 32,.dead 31],.call ⟨(.slot 29 69656),(.direct 2495 "core::result::impl::branch"),[(.move (.slot 30 69660))]⟩ 30 22⟩,
   ⟨29,[.assign (.slot 58 2098) (.use (.lit (.bool false) 2098) true),.dead 22,.assign (.slot 59 2098) (.use (.lit (.bool false) 2098) true),.dead 19,.dead 62,.dead 61,.dead 60,.dead 59,.dead 58,.dead 50,.dead 49,.dead 38,.dead 15,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨30,[.dead 30,.assign (.slot 38 2140) (.discriminant (.slot 29 69656))],.switchInt (.move (.slot 38 2140)) [(0,31),(1,32)] 9⟩,
   ⟨31,[.live 41,.assign (.slot 41 2095) (.use (.move (.field (.slot 29 69656) (.adt 1158 (some 0)) 0 2095)) true),.assign (.slot 28 2095) (.use (.move (.slot 41 2095)) true),.dead 41,.assign (.slot 58 2098) (.use (.lit (.bool true) 2098) true),.assign (.slot 22 2095) (.use (.move (.slot 28 2095)) true),.dead 28,.assign (.slot 61 2140) (.discriminant (.slot 29 69656))],.switchInt (.move (.slot 61 2140)) [(0,33)] 33⟩,
   ⟨32,[.live 39,.assign (.slot 39 27988) (.use (.move (.field (.slot 29 69656) (.adt 1158 (some 1)) 0 27988)) true),.live 40,.assign (.slot 40 27988) (.use (.move (.slot 39 27988)) true)],.call ⟨(.slot 0 19293),(.direct 707 "core::result::impl::from_residual"),[(.move (.slot 40 27988))]⟩ 35 34⟩,
   ⟨33,[.dead 29,.live 42,.live 43,.assign (.slot 43 27976) (.ref .twoPhase (.slot 19 4687) (.lit (.unit) 1353)),.live 44,.live 45,.assign (.slot 45 2098) (.use (.copy (.slot 4 2098)) true),.live 46,.assign (.slot 46 3082) (.ref .shared (.deref (.slot 1 51104) 1221) (.lit (.unit) 1353)),.live 47,.live 48,.assign (.slot 48 827) (.use (.copy (.slot 23 827)) true),.assign (.slot 49 827) (.use (.copy (.metadata (.slot 5 43439) 827)) false),.assign (.slot 50 2098) (.binary .lt (.copy (.slot 48 827)) (.copy (.slot 49 827)))],.check (.move (.slot 50 2098)) true (.bounds (.move (.slot 54 827)) (.copy (.slot 53 827))) 36 22⟩,
   ⟨35,[.dead 40,.dead 39,.dead 28,.assign (.slot 60 2140) (.discriminant (.slot 29 69656))],.switchInt (.move (.slot 60 2140)) [(0,37)] 37⟩,
   ⟨36,[.assign (.slot 47 827) (.use (.copy (.index (.deref (.slot 5 43439) 30708) (.copy 48 827) 827)) true),.live 51,.live 52,.assign (.slot 52 69449) (.ref .shared (.deref (.slot 7 56190) 30708) (.copy (.metadata (.slot 7 56190) 827)))],.call ⟨(.slot 51 827),(.direct 1056 "core::slice::impl::len"),[(.move (.slot 52 69449))]⟩ 38 22⟩,
   ⟨37,[.dead 29,.dead 24,.dead 23,.assign (.slot 58 2098) (.use (.lit (.bool false) 2098) true),.dead 22],.drop (.slot 19 4687) 1129 39 19⟩,
   ⟨38,[.dead 52,.live 53,.live 54,.live 55,.live 56,.assign (.slot 56 22719) (.ref .shared (.slot 22 2095) (.lit (.unit) 1353)),.assign (.slot 55 20576) (.ref .shared (.deref (.slot 56 22719) 2095) (.lit (.unit) 1353))],.call ⟨(.slot 54 19207),(.direct 84 "alloc::vec::impl::deref"),[(.move (.slot 55 20576))]⟩ 40 22⟩,
   ⟨39,[.assign (.slot 59 2098) (.use (.lit (.bool false) 2098) true),.dead 19,.dead 62,.dead 61,.dead 60,.dead 59,.dead 58,.dead 50,.dead 49,.dead 38,.dead 15,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨40,[.assign (.slot 53 20574) (.ref .shared (.deref (.slot 54 19207) 2201) (.copy (.metadata (.slot 54 19207) 827))),.dead 55],.call ⟨(.slot 44 1221),(.direct 3340 "pcs::whir::hash_table_block"),[(.move (.slot 45 2098)),(.move (.slot 46 3082)),(.move (.slot 47 827)),(.move (.slot 51 827)),(.move (.slot 53 20574))]⟩ 41 22⟩,
   ⟨41,[.dead 53,.dead 51,.dead 47,.dead 46,.dead 45],.call ⟨(.slot 42 1353),(.direct 706 "alloc::vec::impl::push"),[(.move (.slot 43 27976)),(.move (.slot 44 1221))]⟩ 42 22⟩,
   ⟨42,[.dead 44,.dead 43,.dead 56,.dead 54,.dead 48,.dead 42,.assign (.slot 23 827) (.binary .wrapAdd (.copy (.slot 23 827)) (.lit (.uint .usize 1) 827)),.dead 24],.jump 20⟩]⟩

def labels : Nat → Hook := fun
  | 13 => .result ⟨2,0,26⟩
  | 29 => .result ⟨2,0,58⟩
  | 39 => .result ⟨2,0,78⟩
  | 40 => .visit ⟨1,0,80⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end tableLeaves

namespace tableBlock
def ullbc : Body :=
  ⟨3340,5,[1221,2098,51104,827,827,18838,2098,19492,827,19109,2098,827,78949,827,19182,74937,87703,87705,73970,4652,827,24035,74925,101685],
  [⟨0,[.live 0,.live 6,.assign (.slot 6 2098) (.use (.copy (.slot 1 2098)) true)],.bool (.move (.slot 6 2098)) 1 2⟩,
   ⟨1,[.live 7,.assign (.slot 7 19492) (.ref .shared (.deref (.slot 2 51104) 1221) (.lit (.unit) 1353)),.live 8,.assign (.slot 8 827) (.use (.copy (.slot 3 827)) true),.live 9,.assign (.slot 9 19109) (.ref .shared (.deref (.slot 5 18838) 2201) (.copy (.metadata (.slot 5 18838) 827)))],.call ⟨(.slot 0 1221),(.direct 2342 "pcs::whir::hash_lift_column_leaf"),[(.move (.slot 7 19492)),(.move (.slot 8 827)),(.move (.slot 9 19109))]⟩ 4 3⟩,
   ⟨2,[.live 10,.live 11,.assign (.slot 11 827) (.use (.copy (.slot 4 827)) true),.assign (.slot 10 2098) (.binary .eq (.move (.slot 11 827)) (.lit (.uint .usize 1) 827))],.bool (.move (.slot 10 2098)) 5 6⟩,
   ⟨4,[.dead 9,.dead 8,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 23,.dead 22],.ret⟩,
   ⟨5,[.dead 11,.live 12,.assign (.slot 12 78949) (.ref .shared (.deref (.slot 2 51104) 1221) (.lit (.unit) 1353)),.live 13,.assign (.slot 13 827) (.use (.copy (.slot 3 827)) true),.live 14,.assign (.slot 14 19182) (.ref .shared (.deref (.slot 5 18838) 2201) (.copy (.metadata (.slot 5 18838) 827)))],.call ⟨(.slot 0 1221),(.direct 3055 "pcs::whir::hash_base_block"),[(.move (.slot 12 78949)),(.lit (.uint .usize 0) 827),(.move (.slot 13 827)),(.move (.slot 14 19182))]⟩ 8 7⟩,
   ⟨6,[.dead 11,.live 15,.live 16,.live 17,.live 18,.assign (.slot 18 73970) (.use (.copy (.slot 2 51104)) true),.live 19,.live 20,.assign (.slot 20 827) (.use (.copy (.slot 3 827)) true),.assign (.slot 19 4652) (.cast (.scalar .usize .u64) (.move (.slot 20 827))),.dead 20,.live 21,.assign (.slot 21 24035) (.use (.copy (.slot 5 18838)) true),.live 22,.assign (.slot 22 74925) (.aggregate (.array 2167 4) [(.lit (.uint .u8 87) 2167),(.lit (.uint .u8 72) 2167),(.lit (.uint .u8 71) 2167),(.lit (.uint .u8 49) 2167)]),.live 23,.assign (.slot 23 101685) (.ref .shared (.slot 22 74925) (.lit (.unit) 1353)),.assign (.slot 17 87705) (.aggregate (.tuple) [(.move (.slot 23 101685)),(.move (.slot 18 73970)),(.move (.slot 19 4652)),(.move (.slot 21 24035))]),.dead 21,.dead 19,.dead 18,.assign (.slot 16 87703) (.ref .shared (.slot 17 87705) (.lit (.unit) 1353)),.assign (.slot 15 74937) (.ref .shared (.deref (.slot 16 87703) 112339) (.lit (.unit) 1353))],.call ⟨(.slot 0 1221),(.direct 2679 "pcs::whir::hash_value_fixed"),[(.move (.slot 15 74937))]⟩ 10 9⟩,
   ⟨8,[.dead 14,.dead 13,.dead 12],.jump 11⟩,
   ⟨10,[.dead 17,.dead 16,.dead 15],.jump 11⟩,
   ⟨11,[.dead 10,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 23,.dead 22],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 1 => .visit ⟨1,0,2⟩
  | 4 => .result ⟨4,0,8⟩
  | 5 => .visit ⟨2,0,10⟩
  | 6 => .visit ⟨3,0,12⟩
  | 11 => .result ⟨4,0,22⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end tableBlock


end FormalProof4FHE.HasteBoots.HayateRustSource
