module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceUllbcLayout
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBlocksHelpers0

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-joint-surface.py.
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

namespace profileHash
def ullbc : Body :=
  ⟨14,1,[393,3923,4725,4795,4811,4812,4874,4875,3962,4889,4890,1295,955,603,4893,4895,4896,4899,4900,4901,4909,603,4912,4913,4914,4915,4916,4917,1336,5089,4725,1848,1984,96860],
  [⟨0,[.live 0,.live 11,.live 31,.assign (.slot 31 1848) (.use (.lit (.bool false) 1848) true),.live 2,.live 3,.live 4,.live 5,.assign (.slot 5 4812) (.use (.copy (.slot 1 3923)) true),.live 32,.assign (.slot 32 1984) (.aggregate (.array 1335 31) [(.lit (.uint .u8 72) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 66) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 102) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 49) 1335)]),.live 33,.assign (.slot 33 96860) (.ref .shared (.slot 32 1984) (.lit (.unit) 603)),.assign (.slot 4 4811) (.aggregate (.tuple) [(.move (.slot 33 96860)),(.move (.slot 5 4812))]),.dead 5,.live 6],.call ⟨(.slot 6 4874),(.direct 42 "bincode::config::standard"),[]⟩ 2 1⟩,
   ⟨2,[],.call ⟨(.slot 3 4795),(.direct 43 "bincode::features::serde::ser::encode_to_vec"),[(.move (.slot 4 4811)),(.move (.slot 6 4874))]⟩ 4 3⟩,
   ⟨4,[.dead 6,.dead 4,.live 7,.live 8,.assign (.slot 8 3962) (.use (.lit (.text "serializable profile") 1865) true),.assign (.slot 7 4875) (.ref .shared (.deref (.slot 8 3962) 1340) (.copy (.metadata (.slot 8 3962) 533)))],.call ⟨(.slot 2 4725),(.direct 44 "core::result::impl::expect"),[(.move (.slot 3 4795)),(.move (.slot 7 4875))]⟩ 6 5⟩,
   ⟨6,[.assign (.slot 31 1848) (.use (.lit (.bool true) 1848) true),.dead 7,.dead 3,.dead 8,.live 9,.live 10,.assign (.slot 10 4890) (.ref .shared (.deref (.slot 1 3923) 1329) (.lit (.unit) 603))],.call ⟨(.slot 9 4889),(.direct 45 "pcs::classical_profile::impl::hash_suite"),[(.move (.slot 10 4890))]⟩ 8 7⟩,
   ⟨8,[.dead 10,.assign (.slot 11 1295) (.discriminant (.slot 9 4889))],.switchInt (.move (.slot 11 1295)) [(0,10),(1,11),(2,10),(3,11),(4,12)] 13⟩,
   ⟨10,[.live 12],.call ⟨(.slot 12 955),(.direct 46 "pcs::utils::hash::Hash::new"),[]⟩ 15 7⟩,
   ⟨11,[.live 20],.call ⟨(.slot 20 4909),(.direct 47 "pcs::utils::hash::Hash::new"),[]⟩ 16 7⟩,
   ⟨12,[.live 28,.live 29,.live 30,.assign (.slot 31 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 30 4725) (.use (.move (.slot 2 4725)) true)],.call ⟨(.slot 29 5089),(.direct 48 "digest::digest::impl::digest"),[(.move (.slot 30 4725))]⟩ 17 7⟩,
   ⟨13,[.dead 31,.dead 11,.dead 1,.dead 33,.dead 32],.abort false⟩,
   ⟨15,[.live 13,.live 14,.assign (.slot 14 4893) (.ref .twoPhase (.slot 12 955) (.lit (.unit) 603)),.live 15,.live 16,.live 17,.live 18,.assign (.slot 18 4900) (.ref .shared (.slot 2 4725) (.lit (.unit) 603)),.assign (.slot 17 4899) (.ref .shared (.deref (.slot 18 4900) 4725) (.lit (.unit) 603))],.call ⟨(.slot 16 4896),(.direct 49 "alloc::vec::impl::deref"),[(.move (.slot 17 4899))]⟩ 18 7⟩,
   ⟨16,[.live 21,.live 22,.assign (.slot 22 4912) (.ref .twoPhase (.slot 20 4909) (.lit (.unit) 603)),.live 23,.live 24,.live 25,.live 26,.assign (.slot 26 4916) (.ref .shared (.slot 2 4725) (.lit (.unit) 603)),.assign (.slot 25 4915) (.ref .shared (.deref (.slot 26 4916) 4725) (.lit (.unit) 603))],.call ⟨(.slot 24 4914),(.direct 49 "alloc::vec::impl::deref"),[(.move (.slot 25 4915))]⟩ 20 19⟩,
   ⟨17,[.dead 30],.call ⟨(.slot 28 1336),(.direct 50 "core::convert::impl::into"),[(.move (.slot 29 5089))]⟩ 21 7⟩,
   ⟨18,[.assign (.slot 15 4895) (.ref .shared (.deref (.slot 16 4896) 1978) (.copy (.metadata (.slot 16 4896) 533))),.dead 17],.call ⟨(.slot 13 603),(.direct 51 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 14 4893)),(.move (.slot 15 4895))]⟩ 22 7⟩,
   ⟨20,[.assign (.slot 23 4913) (.ref .shared (.deref (.slot 24 4914) 1978) (.copy (.metadata (.slot 24 4914) 533))),.dead 25],.call ⟨(.slot 21 603),(.direct 52 "pcs::utils::hash::impl::update_hash_value"),[(.move (.slot 22 4912)),(.move (.slot 23 4913))]⟩ 24 19⟩,
   ⟨21,[.dead 29,.assign (.slot 0 393) (.aggregate (.data 3 none) [(.move (.slot 28 1336))]),.dead 28],.jump 25⟩,
   ⟨22,[.dead 15,.dead 14,.dead 18,.dead 16,.dead 13,.live 19,.assign (.slot 19 4901) (.ref .twoPhase (.slot 12 955) (.lit (.unit) 603))],.call ⟨(.slot 0 393),(.direct 53 "pcs::utils::hash::impl::output_reset"),[(.move (.slot 19 4901))]⟩ 26 7⟩,
   ⟨24,[.dead 23,.dead 22,.dead 26,.dead 24,.dead 21,.live 27,.assign (.slot 27 4917) (.ref .twoPhase (.slot 20 4909) (.lit (.unit) 603))],.call ⟨(.slot 0 393),(.direct 54 "pcs::utils::hash::impl::output_reset"),[(.move (.slot 27 4917))]⟩ 27 19⟩,
   ⟨25,[.dead 9],.bool (.copy (.slot 31 1848)) 28 29⟩,
   ⟨26,[.dead 19,.dead 12],.jump 25⟩,
   ⟨27,[.dead 27],.drop (.slot 20 4909) 252 30 7⟩,
   ⟨28,[],.drop (.slot 2 4725) 248 29 5⟩,
   ⟨29,[.assign (.slot 31 1848) (.use (.lit (.bool false) 1848) true),.dead 2,.dead 31,.dead 11,.dead 1,.dead 33,.dead 32],.ret⟩,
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
  ⟨18,1,[1971,3923,1848,3930,3931,1624,3935,3933,4670,4875,1954,1848,3061,6202,6203,393,1846,1848,3061,6204,6205,393,6206,1848,3061,6207,6208,393,6209,1848,3061,6210,6211,393,6212,6213,6214,393,6215,603,6217,6218,6220,6226,6227,6228,1954,6224,96861],
  [⟨0,[.live 0,.live 2,.live 3,.assign (.slot 3 3930) (.ref .shared (.field (.deref (.slot 1 3923) 1329) (.adt 20 none) 2 1624) (.lit (.unit) 603)),.live 4,.live 5,.live 6,.live 7,.assign (.slot 7 3933) (.use (.copy (.global 4 3933)) true),.assign (.slot 6 3935) (.ref .shared (.slot 7 3933) (.lit (.unit) 603))],.call ⟨(.slot 5 1624),(.direct 35 "alloc::string::impl::to_string"),[(.move (.slot 6 3935))]⟩ 2 1⟩,
   ⟨2,[.assign (.slot 4 3931) (.ref .shared (.slot 5 1624) (.lit (.unit) 603)),.dead 6],.call ⟨(.slot 2 1848),(.direct 36 "core::cmp::PartialEq::ne"),[(.move (.slot 3 3930)),(.move (.slot 4 3931))]⟩ 4 3⟩,
   ⟨4,[],.bool (.move (.slot 2 1848)) 7 8⟩,
   ⟨7,[],.drop (.slot 5 1624) 225 9 5⟩,
   ⟨8,[],.drop (.slot 5 1624) 225 10 5⟩,
   ⟨9,[.dead 7,.dead 5,.dead 4,.dead 3,.live 8,.live 9,.assign (.slot 9 4875) (.use (.lit (.text "profile prime field mismatch") 1992) true),.assign (.slot 8 4670) (.ref .shared (.deref (.slot 9 4875) 1340) (.copy (.metadata (.slot 9 4875) 533))),.assign (.slot 0 1971) (.aggregate (.data 42 (some 1)) [(.move (.slot 8 4670))]),.dead 8,.dead 9,.dead 2,.dead 1,.dead 48,.dead 47],.ret⟩,
   ⟨10,[.dead 7,.dead 5,.dead 4,.dead 3,.dead 2,.live 10,.live 11,.live 12,.assign (.slot 12 3061) (.use (.copy (.field (.deref (.slot 1 3923) 1329) (.adt 20 none) 0 3061)) true),.assign (.slot 11 1848) (.binary .eq (.move (.slot 12 3061)) (.lit (.uint .u32 5) 3061))],.bool (.move (.slot 11 1848)) 11 12⟩,
   ⟨11,[.dead 12,.live 13,.live 14,.live 15,.live 16,.assign (.slot 16 1846) (.ref .shared (.deref (.slot 1 3923) 1329) (.lit (.unit) 603))],.call ⟨(.slot 15 393),(.direct 14 "pcs::classical_profile::impl::id"),[(.move (.slot 16 1846))]⟩ 14 13⟩,
   ⟨12,[.dead 12,.live 17,.live 18,.assign (.slot 18 3061) (.use (.copy (.field (.deref (.slot 1 3923) 1329) (.adt 20 none) 0 3061)) true),.assign (.slot 17 1848) (.binary .eq (.move (.slot 18 3061)) (.lit (.uint .u32 4) 3061))],.bool (.move (.slot 17 1848)) 15 16⟩,
   ⟨14,[.dead 16,.assign (.slot 14 6203) (.ref .shared (.field (.slot 15 393) (.adt 3 none) 0 1336) (.lit (.unit) 603)),.assign (.slot 13 6202) (.ref .shared (.deref (.slot 14 6203) 1336) (.lit (.unit) 603))],.call ⟨(.slot 10 1954),(.direct 57 "helper::transcript::impl::new_classical_atomic_columns"),[(.move (.slot 13 6202))]⟩ 18 17⟩,
   ⟨15,[.dead 18,.live 19,.live 20,.live 21,.live 22,.assign (.slot 22 6206) (.ref .shared (.deref (.slot 1 3923) 1329) (.lit (.unit) 603))],.call ⟨(.slot 21 393),(.direct 14 "pcs::classical_profile::impl::id"),[(.move (.slot 22 6206))]⟩ 20 19⟩,
   ⟨16,[.dead 18,.live 23,.live 24,.assign (.slot 24 3061) (.use (.copy (.field (.deref (.slot 1 3923) 1329) (.adt 20 none) 0 3061)) true),.assign (.slot 23 1848) (.binary .eq (.move (.slot 24 3061)) (.lit (.uint .u32 3) 3061))],.bool (.move (.slot 23 1848)) 21 22⟩,
   ⟨18,[.dead 15,.dead 14,.dead 13],.jump 23⟩,
   ⟨20,[.dead 22,.assign (.slot 20 6205) (.ref .shared (.field (.slot 21 393) (.adt 3 none) 0 1336) (.lit (.unit) 603)),.assign (.slot 19 6204) (.ref .shared (.deref (.slot 20 6205) 1336) (.lit (.unit) 603))],.call ⟨(.slot 10 1954),(.direct 58 "helper::transcript::impl::new_classical_atomic_zerocheck"),[(.move (.slot 19 6204))]⟩ 25 24⟩,
   ⟨21,[.dead 24,.live 25,.live 26,.live 27,.live 28,.assign (.slot 28 6209) (.ref .shared (.deref (.slot 1 3923) 1329) (.lit (.unit) 603))],.call ⟨(.slot 27 393),(.direct 14 "pcs::classical_profile::impl::id"),[(.move (.slot 28 6209))]⟩ 27 26⟩,
   ⟨22,[.dead 24,.live 29,.live 30,.assign (.slot 30 3061) (.use (.copy (.field (.deref (.slot 1 3923) 1329) (.adt 20 none) 0 3061)) true),.assign (.slot 29 1848) (.binary .eq (.move (.slot 30 3061)) (.lit (.uint .u32 2) 3061))],.bool (.move (.slot 29 1848)) 28 29⟩,
   ⟨23,[.dead 11,.live 39,.live 40,.live 41,.assign (.slot 41 6218) (.ref .exclusive (.slot 10 1954) (.lit (.unit) 603)),.assign (.slot 40 6217) (.ref .twoPhase (.deref (.slot 41 6218) 1954) (.lit (.unit) 603)),.live 42,.live 43,.live 44,.live 47,.assign (.slot 47 6224) (.aggregate (.array 1335 25) [(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 102) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 101) 1335)]),.live 48,.assign (.slot 48 96861) (.ref .shared (.slot 47 6224) (.lit (.unit) 603)),.assign (.slot 44 6227) (.use (.move (.slot 48 96861)) true),.assign (.slot 43 6226) (.ref .shared (.deref (.slot 44 6227) 6224) (.lit (.unit) 603)),.assign (.slot 42 6220) (.cast (.unsize 6226 6258 25) (.move (.slot 43 6226))),.dead 43,.live 45,.assign (.slot 45 6228) (.ref .shared (.deref (.slot 1 3923) 1329) (.lit (.unit) 603))],.call ⟨(.slot 39 603),(.direct 59 "helper::transcript::impl::append_message"),[(.move (.slot 40 6217)),(.move (.slot 42 6220)),(.move (.slot 45 6228))]⟩ 31 30⟩,
   ⟨25,[.dead 21,.dead 20,.dead 19],.jump 32⟩,
   ⟨27,[.dead 28,.assign (.slot 26 6208) (.ref .shared (.field (.slot 27 393) (.adt 3 none) 0 1336) (.lit (.unit) 603)),.assign (.slot 25 6207) (.ref .shared (.deref (.slot 26 6208) 1336) (.lit (.unit) 603))],.call ⟨(.slot 10 1954),(.direct 60 "helper::transcript::impl::new_classical_atomic_phases"),[(.move (.slot 25 6207))]⟩ 34 33⟩,
   ⟨28,[.dead 30,.live 31,.live 32,.live 33,.live 34,.assign (.slot 34 6212) (.ref .shared (.deref (.slot 1 3923) 1329) (.lit (.unit) 603))],.call ⟨(.slot 33 393),(.direct 14 "pcs::classical_profile::impl::id"),[(.move (.slot 34 6212))]⟩ 36 35⟩,
   ⟨29,[.dead 30,.live 35,.live 36,.live 37,.live 38,.assign (.slot 38 6215) (.ref .shared (.deref (.slot 1 3923) 1329) (.lit (.unit) 603))],.call ⟨(.slot 37 393),(.direct 14 "pcs::classical_profile::impl::id"),[(.move (.slot 38 6215))]⟩ 38 37⟩,
   ⟨31,[.dead 45,.dead 42,.dead 40,.dead 44,.dead 41,.dead 39,.live 46,.assign (.slot 46 1954) (.use (.move (.slot 10 1954)) true),.assign (.slot 0 1971) (.aggregate (.data 42 (some 0)) [(.move (.slot 46 1954))]),.dead 46,.dead 10,.dead 1,.dead 48,.dead 47],.ret⟩,
   ⟨32,[.dead 17],.jump 23⟩,
   ⟨34,[.dead 27,.dead 26,.dead 25],.jump 40⟩,
   ⟨36,[.dead 34,.assign (.slot 32 6211) (.ref .shared (.field (.slot 33 393) (.adt 3 none) 0 1336) (.lit (.unit) 603)),.assign (.slot 31 6210) (.ref .shared (.deref (.slot 32 6211) 1336) (.lit (.unit) 603))],.call ⟨(.slot 10 1954),(.direct 61 "helper::transcript::impl::new_classical_atomic_ntt"),[(.move (.slot 31 6210))]⟩ 42 41⟩,
   ⟨38,[.dead 38,.assign (.slot 36 6214) (.ref .shared (.field (.slot 37 393) (.adt 3 none) 0 1336) (.lit (.unit) 603)),.assign (.slot 35 6213) (.ref .shared (.deref (.slot 36 6214) 1336) (.lit (.unit) 603))],.call ⟨(.slot 10 1954),(.direct 62 "helper::transcript::impl::new_classical"),[(.move (.slot 35 6213))]⟩ 44 43⟩,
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
  ⟨71,2,[609,6544,6546,533,6485,17426,17436,17440,13531,533,1295,1824,1824,17426,1848,1848,533,608,4875,3962,17520,17520,17501,17524,6493,6494,6495,6496,6497,6498,17525,17520,17529,17532,17533,1295,6506,1848,533,6507,533,1848,533,6508,533,533,1848,608,1863,1864,393,17537,17541,17543,6511,1295,1824,1824,393,17581,17588,17589,6516,533,533,1848,17590,17591,533,533,1848,17581,17595,17598,17599,1295,17600,533,1848,533,17601,533,1848,533,17602,1848,533,17603,533,608,1992,17604,393,17537,17541,17543,17605,1295,1824,1824,393,533,6862,6866,6880,17607,6844,6853,6857,17608,1295,1824,1824,6844,1295,1824,1824,533,1848,533,17610,17611,17613,533,533,1848,533,17614,533,1848,533,17615,533,1848,3061,17616,3061,608,17617,2056,17519,17619,17620,10847,17621,17622,17519,17529,17625,17626,1295,17627,1848,533,17628,533,1848,533,17629,533,533,1848,608,17630,17631,393,17537,17541,17543,17632,1295,1824,1824,393,1825,609,17655,17656,17653,17657,17658,17659,17660,17661,1295,1824,1824,603,1825,609,17662,13883,17663,1295,1824,1824,603,603,17664,17665,17666,17667,7061,17668,17669,7091,17670,17671,17672,17673,17674,17675,1848,1848,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295],
  [⟨0,[.live 0,.live 10,.live 35,.live 46,.live 55,.live 65,.live 70,.live 75,.live 97,.live 110,.live 114,.live 150,.live 161,.live 170,.live 184,.live 193,.live 198,.live 199,.live 200,.live 201,.live 202,.live 203,.live 204,.live 205,.live 206,.live 207,.live 208,.live 209,.live 210,.live 211,.live 212,.live 213,.live 214,.live 215,.live 216,.live 217,.live 218,.live 219,.live 220,.live 221,.live 222,.live 223,.live 224,.live 225,.live 226,.live 227,.live 228,.live 229,.live 230,.live 231,.live 232,.live 233,.live 234,.live 235,.live 236,.live 237,.assign (.slot 213 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 212 1848) (.use (.lit (.bool false) 1848) true),.live 3,.live 4,.assign (.slot 198 17664) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 0 17676)) false),.assign (.slot 4 6485) (.ref .shared (.deref (.slot 198 17664) 0) (.lit (.unit) 603))],.call ⟨(.slot 3 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 4 6485))]⟩ 2 1⟩,
   ⟨2,[.dead 4,.live 5,.live 6,.live 7,.live 8,.assign (.slot 8 13531) (.ref .shared (.field (.deref (.slot 2 6546) 1368) (.adt 21 none) 0 2597) (.lit (.unit) 603)),.live 9,.assign (.slot 9 533) (.use (.copy (.slot 3 533)) true)],.call ⟨(.slot 7 17440),(.direct 279 "snarks::packed_pbs::impl::variables"),[(.move (.slot 8 13531)),(.move (.slot 9 533))]⟩ 4 3⟩,
   ⟨4,[.dead 9,.dead 8],.call ⟨(.slot 6 17436),(.direct 280 "core::result::impl::branch"),[(.move (.slot 7 17440))]⟩ 6 5⟩,
   ⟨6,[.dead 7,.assign (.slot 10 1295) (.discriminant (.slot 6 17436))],.switchInt (.move (.slot 10 1295)) [(0,7),(1,8)] 9⟩,
   ⟨7,[.live 13,.assign (.slot 13 17426) (.use (.copy (.field (.slot 6 17436) (.adt 271 (some 0)) 0 17426)) true),.assign (.slot 5 17426) (.use (.copy (.slot 13 17426)) true),.dead 13,.assign (.slot 214 1295) (.discriminant (.slot 6 17436))],.switchInt (.move (.slot 214 1295)) [(1,10)] 10⟩,
   ⟨8,[.live 11,.assign (.slot 11 1824) (.use (.move (.field (.slot 6 17436) (.adt 271 (some 1)) 0 1824)) true),.live 12,.assign (.slot 12 1824) (.use (.move (.slot 11 1824)) true)],.call ⟨(.slot 0 609),(.direct 13 "core::result::impl::from_residual"),[(.move (.slot 12 1824))]⟩ 12 11⟩,
   ⟨9,[.dead 237,.dead 236,.dead 235,.dead 234,.dead 233,.dead 232,.dead 231,.dead 230,.dead 229,.dead 228,.dead 227,.dead 226,.dead 225,.dead 224,.dead 223,.dead 222,.dead 221,.dead 220,.dead 219,.dead 218,.dead 217,.dead 216,.dead 215,.dead 214,.dead 213,.dead 212,.dead 211,.dead 210,.dead 209,.dead 208,.dead 207,.dead 206,.dead 205,.dead 204,.dead 203,.dead 202,.dead 201,.dead 200,.dead 199,.dead 198,.dead 193,.dead 184,.dead 170,.dead 161,.dead 150,.dead 114,.dead 110,.dead 97,.dead 75,.dead 70,.dead 65,.dead 55,.dead 46,.dead 35,.dead 10,.dead 2,.dead 1],.abort false⟩,
   ⟨10,[.dead 6,.live 14,.assign (.slot 14 1848) (.binary .eq (.copy (.global 5 533)) (.lit (.uint .usize 0) 533))],.bool (.move (.slot 14 1848)) 13 14⟩,
   ⟨12,[.dead 12,.dead 11,.assign (.slot 229 1295) (.discriminant (.slot 6 17436))],.switchInt (.move (.slot 229 1295)) [(1,15)] 15⟩,
   ⟨13,[.live 17,.live 18,.live 19,.assign (.slot 19 3962) (.use (.lit (.text "extension degree/packed width") 17697) true),.assign (.slot 18 4875) (.ref .shared (.deref (.slot 19 3962) 1340) (.copy (.metadata (.slot 19 3962) 533)))],.call ⟨(.slot 17 608),(.direct 16 "snarks::packed_pbs::error"),[(.move (.slot 18 4875))]⟩ 17 16⟩,
   ⟨14,[.live 15,.live 16,.assign (.slot 16 533) (.use (.copy (.slot 3 533)) true),.assign (.slot 15 1848) (.binary .lt (.move (.slot 16 533)) (.copy (.global 5 533)))],.bool (.move (.slot 15 1848)) 18 19⟩,
   ⟨15,[.dead 6],.jump 20⟩,
   ⟨17,[.dead 18,.assign (.slot 0 609) (.aggregate (.data 9 (some 1)) [(.move (.slot 17 608))]),.dead 17,.dead 19,.dead 15,.dead 14],.jump 20⟩,
   ⟨18,[.dead 16],.jump 13⟩,
   ⟨19,[.dead 16,.dead 15,.dead 14,.live 20,.live 21,.live 22,.live 23,.live 24,.assign (.slot 24 6493) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 0 17698)) true),.live 25,.assign (.slot 199 17665) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 1 17699)) false),.assign (.slot 25 6494) (.ref .shared (.deref (.slot 199 17665) 0) (.lit (.unit) 603)),.live 26,.assign (.slot 200 17666) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 2 108785)) false),.assign (.slot 26 6495) (.ref .shared (.deref (.slot 200 17666) 0) (.lit (.unit) 603)),.live 27,.assign (.slot 201 17667) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 3 17701)) false),.assign (.slot 27 6496) (.ref .shared (.deref (.slot 201 17667) 0) (.lit (.unit) 603)),.live 28,.assign (.slot 202 7061) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 4 17702)) false),.assign (.slot 28 6497) (.ref .shared (.deref (.slot 202 7061) 0) (.lit (.unit) 603)),.live 29,.assign (.slot 203 17668) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 7 7562)) false),.assign (.slot 29 6498) (.ref .shared (.deref (.slot 203 17668) 0) (.lit (.unit) 603)),.assign (.slot 23 17524) (.aggregate (.array 17703 6) [(.move (.slot 24 6493)),(.move (.slot 25 6494)),(.move (.slot 26 6495)),(.move (.slot 27 6496)),(.move (.slot 28 6497)),(.move (.slot 29 6498))]),.dead 29,.dead 28,.dead 27,.dead 26,.dead 25,.dead 24],.call ⟨(.slot 22 17501),(.direct 281 "core::array::iter::impl::into_iter"),[(.move (.slot 23 17524))]⟩ 22 21⟩,
   ⟨20,[.dead 5,.dead 3,.dead 237,.dead 236,.dead 235,.dead 234,.dead 233,.dead 232,.dead 231,.dead 230,.dead 229,.dead 228,.dead 227,.dead 226,.dead 225,.dead 224,.dead 223,.dead 222,.dead 221,.dead 220,.dead 219,.dead 218,.dead 217,.dead 216,.dead 215,.dead 214,.dead 213,.dead 212,.dead 211,.dead 210,.dead 209,.dead 208,.dead 207,.dead 206,.dead 205,.dead 204,.dead 203,.dead 202,.dead 201,.dead 200,.dead 199,.dead 198,.dead 193,.dead 184,.dead 170,.dead 161,.dead 150,.dead 114,.dead 110,.dead 97,.dead 75,.dead 70,.dead 65,.dead 55,.dead 46,.dead 35,.dead 10,.dead 2,.dead 1],.ret⟩,
   ⟨22,[.dead 23,.live 30,.assign (.slot 30 17525) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 6 108787)) true)],.call ⟨(.slot 21 17520),(.direct 282 "core::iter::traits::iterator::Iterator::chain"),[(.move (.slot 22 17501)),(.move (.slot 30 17525))]⟩ 23 5⟩,
   ⟨23,[.dead 30,.dead 22],.call ⟨(.slot 20 17520),(.direct 283 "core::iter::traits::collect::impl::into_iter"),[(.move (.slot 21 17520))]⟩ 24 5⟩,
   ⟨24,[.dead 21,.live 31,.assign (.slot 31 17520) (.use (.move (.slot 20 17520)) true)],.jump 25⟩,
   ⟨25,[.live 32,.live 33,.live 34,.assign (.slot 34 17533) (.ref .exclusive (.slot 31 17520) (.lit (.unit) 603)),.assign (.slot 33 17532) (.ref .twoPhase (.deref (.slot 34 17533) 17520) (.lit (.unit) 603))],.call ⟨(.slot 32 17529),(.direct 284 "core::iter::adapters::chain::impl::next"),[(.move (.slot 33 17532))]⟩ 27 26⟩,
   ⟨27,[.dead 33,.assign (.slot 35 1295) (.discriminant (.slot 32 17529))],.switchInt (.move (.slot 35 1295)) [(0,29),(1,30)] 9⟩,
   ⟨29,[.dead 34,.dead 32],.drop (.slot 31 17520) 656 31 5⟩,
   ⟨30,[.live 36,.assign (.slot 36 6506) (.use (.copy (.field (.slot 32 17529) (.adt 276 (some 1)) 0 17880)) true),.live 37,.live 38,.live 39,.assign (.slot 39 6507) (.ref .shared (.deref (.slot 36 6506) 0) (.lit (.unit) 603))],.call ⟨(.slot 38 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 39 6507))]⟩ 32 26⟩,
   ⟨31,[.dead 31,.dead 20,.live 59,.live 60,.live 61,.live 62,.assign (.slot 62 6516) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 5 7580)) true),.live 63,.live 64,.assign (.slot 64 533) (.use (.lit (.uint .usize 1) 533) true),.assign (.slot 65 1848) (.binary .lt (.copy (.slot 64 533)) (.lit (.uint .usize 4) 533))],.check (.move (.slot 65 1848)) true (.bounds (.lit (.uint .usize 4) 533) (.copy (.slot 75 533))) 34 33⟩,
   ⟨32,[.dead 39,.live 40,.assign (.slot 40 533) (.use (.copy (.slot 3 533)) true),.assign (.slot 37 1848) (.binary .ne (.move (.slot 38 533)) (.move (.slot 40 533)))],.bool (.move (.slot 37 1848)) 35 36⟩,
   ⟨34,[.assign (.slot 63 533) (.use (.copy (.index (.slot 5 17426) (.copy 64 533) 533)) true),.assign (.slot 61 17589) (.aggregate (.tuple) [(.move (.slot 62 6516)),(.move (.slot 63 533))]),.dead 63,.dead 62,.live 66,.live 67,.assign (.slot 204 17669) (.use (.copy (.field (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 8 3914) (.adt 91 none) 5 17881)) false),.assign (.slot 67 17591) (.ref .shared (.deref (.slot 204 17669) 0) (.lit (.unit) 603)),.live 68,.live 69,.assign (.slot 69 533) (.use (.lit (.uint .usize 3) 533) true),.assign (.slot 70 1848) (.binary .lt (.copy (.slot 69 533)) (.lit (.uint .usize 4) 533))],.check (.move (.slot 70 1848)) true (.bounds (.lit (.uint .usize 4) 533) (.copy (.slot 80 533))) 38 37⟩,
   ⟨35,[.dead 40,.dead 38],.jump 39⟩,
   ⟨36,[.dead 40,.dead 38,.live 41,.live 42,.live 43,.assign (.slot 43 6508) (.ref .shared (.deref (.slot 36 6506) 0) (.lit (.unit) 603))],.call ⟨(.slot 42 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 43 6508))]⟩ 40 26⟩,
   ⟨38,[.assign (.slot 68 533) (.use (.copy (.index (.slot 5 17426) (.copy 69 533) 533)) true),.assign (.slot 66 17590) (.aggregate (.tuple) [(.move (.slot 67 17591)),(.move (.slot 68 533))]),.dead 68,.dead 67,.assign (.slot 60 17588) (.aggregate (.array 108788 2) [(.move (.slot 61 17589)),(.move (.slot 66 17590))]),.dead 66,.dead 61],.call ⟨(.slot 59 17581),(.direct 285 "core::array::iter::impl::into_iter"),[(.move (.slot 60 17588))]⟩ 42 41⟩,
   ⟨39,[.live 47,.live 48,.live 49,.assign (.slot 49 1864) (.use (.lit (.text "incompatible trusted source geometry") 17904) true),.assign (.slot 48 1863) (.ref .shared (.deref (.slot 49 1864) 1340) (.copy (.metadata (.slot 49 1864) 533)))],.call ⟨(.slot 47 608),(.direct 16 "snarks::packed_pbs::error"),[(.move (.slot 48 1863))]⟩ 43 26⟩,
   ⟨40,[.dead 43,.live 44,.live 45,.assign (.slot 45 533) (.use (.lit (.uint .usize 0) 533) true),.assign (.slot 46 1848) (.binary .lt (.copy (.slot 45 533)) (.lit (.uint .usize 4) 533))],.check (.move (.slot 46 1848)) true (.bounds (.lit (.uint .usize 4) 533) (.copy (.slot 53 533))) 44 26⟩,
   ⟨42,[.dead 60,.live 71,.assign (.slot 71 17581) (.use (.move (.slot 59 17581)) true)],.jump 45⟩,
   ⟨43,[.dead 48,.assign (.slot 0 609) (.aggregate (.data 9 (some 1)) [(.move (.slot 47 608))]),.dead 47,.dead 49,.dead 41,.dead 37],.jump 46⟩,
   ⟨44,[.assign (.slot 44 533) (.use (.copy (.index (.slot 5 17426) (.copy 45 533) 533)) true),.assign (.slot 41 1848) (.binary .ne (.move (.slot 42 533)) (.move (.slot 44 533)))],.bool (.move (.slot 41 1848)) 47 48⟩,
   ⟨45,[.live 72,.live 73,.live 74,.assign (.slot 74 17599) (.ref .exclusive (.slot 71 17581) (.lit (.unit) 603)),.assign (.slot 73 17598) (.ref .twoPhase (.deref (.slot 74 17599) 17581) (.lit (.unit) 603))],.call ⟨(.slot 72 17595),(.direct 286 "core::array::iter::impl::next"),[(.move (.slot 73 17598))]⟩ 50 49⟩,
   ⟨46,[.dead 36,.dead 34,.dead 32],.drop (.slot 31 17520) 656 51 5⟩,
   ⟨47,[.dead 45,.dead 44,.dead 42],.jump 39⟩,
   ⟨48,[.dead 45,.dead 44,.dead 42,.dead 41,.dead 37,.live 50,.live 51,.live 52,.live 53,.live 54,.assign (.slot 54 6511) (.ref .shared (.deref (.slot 36 6506) 0) (.lit (.unit) 603))],.call ⟨(.slot 53 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 54 6511))]⟩ 52 26⟩,
   ⟨50,[.dead 73,.assign (.slot 75 1295) (.discriminant (.slot 72 17595))],.switchInt (.move (.slot 75 1295)) [(0,54),(1,55)] 9⟩,
   ⟨51,[.dead 31,.dead 20],.jump 20⟩,
   ⟨52,[.dead 54],.call ⟨(.slot 52 17541),(.direct 288 "core::result::impl::map_err"),[(.move (.slot 53 17543)),(.lit (.function 76) 8213)]⟩ 56 26⟩,
   ⟨54,[.dead 74,.dead 72],.drop (.slot 71 17581) 657 57 5⟩,
   ⟨55,[.live 76,.assign (.slot 76 17600) (.use (.copy (.field (.field (.slot 72 17595) (.adt 281 (some 1)) 0 108789) (.tuple 2) 0 17979)) true),.live 77,.assign (.slot 77 533) (.use (.copy (.field (.field (.slot 72 17595) (.adt 281 (some 1)) 0 108790) (.tuple 2) 1 533)) true),.live 78,.live 79,.live 80,.assign (.slot 80 17601) (.ref .shared (.deref (.slot 76 17600) 0) (.lit (.unit) 603))],.call ⟨(.slot 79 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 80 17601))]⟩ 58 49⟩,
   ⟨56,[.dead 53],.call ⟨(.slot 51 17537),(.direct 289 "core::result::impl::branch"),[(.move (.slot 52 17541))]⟩ 59 26⟩,
   ⟨57,[.dead 71,.dead 69,.dead 64,.dead 59,.live 101,.live 102,.live 103,.live 104,.live 105,.live 106,.live 107,.live 108,.live 109,.assign (.slot 109 17608) (.ref .shared (.field (.deref (.slot 2 6546) 1368) (.adt 21 none) 0 2597) (.lit (.unit) 603))],.call ⟨(.slot 108 6857),(.direct 78 "snarks::packed_pbs::impl::decomposition"),[(.move (.slot 109 17608))]⟩ 61 60⟩,
   ⟨58,[.dead 80,.live 81,.assign (.slot 81 533) (.use (.copy (.slot 3 533)) true),.assign (.slot 78 1848) (.binary .ne (.move (.slot 79 533)) (.move (.slot 81 533)))],.bool (.move (.slot 78 1848)) 62 63⟩,
   ⟨59,[.dead 52,.assign (.slot 55 1295) (.discriminant (.slot 51 17537))],.switchInt (.move (.slot 55 1295)) [(0,64),(1,65)] 9⟩,
   ⟨61,[.dead 109],.call ⟨(.slot 107 6853),(.direct 79 "core::result::impl::branch"),[(.move (.slot 108 6857))]⟩ 66 5⟩,
   ⟨62,[.dead 81,.dead 79,.live 82,.live 83,.live 84,.assign (.slot 84 17602) (.ref .shared (.deref (.slot 76 17600) 0) (.lit (.unit) 603))],.call ⟨(.slot 83 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 84 17602))]⟩ 67 49⟩,
   ⟨63,[.dead 81,.dead 79],.jump 68⟩,
   ⟨64,[.live 58,.assign (.slot 58 393) (.use (.copy (.field (.slot 51 17537) (.adt 277 (some 0)) 0 393)) true),.assign (.slot 50 393) (.use (.copy (.slot 58 393)) true),.dead 58,.assign (.slot 215 1295) (.discriminant (.slot 51 17537))],.switchInt (.move (.slot 215 1295)) [(1,69)] 69⟩,
   ⟨65,[.live 56,.assign (.slot 56 1824) (.use (.move (.field (.slot 51 17537) (.adt 277 (some 1)) 0 1824)) true),.live 57,.assign (.slot 57 1824) (.use (.move (.slot 56 1824)) true)],.call ⟨(.slot 0 609),(.direct 13 "core::result::impl::from_residual"),[(.move (.slot 57 1824))]⟩ 71 70⟩,
   ⟨66,[.assign (.slot 212 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 213 1848) (.use (.lit (.bool true) 1848) true),.dead 108,.assign (.slot 110 1295) (.discriminant (.slot 107 6853))],.switchInt (.move (.slot 110 1295)) [(0,72),(1,73)] 9⟩,
   ⟨67,[.dead 84,.assign (.slot 82 1848) (.binary .ne (.move (.slot 83 533)) (.copy (.global 5 533)))],.bool (.move (.slot 82 1848)) 74 75⟩,
   ⟨68,[.live 85,.live 86,.live 87,.assign (.slot 87 17603) (.ref .shared (.deref (.slot 76 17600) 0) (.lit (.unit) 603))],.call ⟨(.slot 86 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 87 17603))]⟩ 76 49⟩,
   ⟨69,[.dead 51,.dead 50,.dead 36,.dead 34,.dead 32],.jump 25⟩,
   ⟨71,[.dead 57,.dead 56,.assign (.slot 228 1295) (.discriminant (.slot 51 17537))],.switchInt (.move (.slot 228 1295)) [(1,77)] 77⟩,
   ⟨72,[.live 113,.assign (.slot 113 6844) (.use (.move (.field (.slot 107 6853) (.adt 123 (some 0)) 0 6844)) true),.assign (.slot 106 6844) (.use (.move (.slot 113 6844)) true),.dead 113,.assign (.slot 105 17607) (.ref .shared (.slot 106 6844) (.lit (.unit) 603))],.call ⟨(.slot 104 6880),(.direct 80 "snarks::packed_decomposition::impl::num_digits"),[(.move (.slot 105 17607))]⟩ 79 78⟩,
   ⟨73,[.live 111,.assign (.slot 111 1824) (.use (.move (.field (.slot 107 6853) (.adt 123 (some 1)) 0 1824)) true),.live 112,.assign (.slot 112 1824) (.use (.move (.slot 111 1824)) true)],.call ⟨(.slot 0 609),(.direct 13 "core::result::impl::from_residual"),[(.move (.slot 112 1824))]⟩ 80 78⟩,
   ⟨74,[.dead 83],.jump 81⟩,
   ⟨75,[.dead 83],.jump 68⟩,
   ⟨76,[.dead 87,.live 88,.assign (.slot 88 533) (.use (.copy (.slot 77 533)) true),.assign (.slot 85 1848) (.binary .ne (.move (.slot 86 533)) (.move (.slot 88 533)))],.bool (.move (.slot 85 1848)) 82 83⟩,
   ⟨77,[.dead 51,.dead 50],.jump 46⟩,
   ⟨79,[.dead 105],.call ⟨(.slot 103 6866),(.direct 81 "core::result::impl::map_err"),[(.move (.slot 104 6880)),(.lit (.function 82) 8729)]⟩ 84 78⟩,
   ⟨80,[.dead 112,.dead 111,.dead 105,.dead 104,.dead 103],.jump 85⟩,
   ⟨81,[.live 89,.live 90,.live 91,.assign (.slot 91 17604) (.use (.lit (.text "incompatible trusted helper geometry") 108791) true),.assign (.slot 90 1992) (.ref .shared (.deref (.slot 91 17604) 1340) (.copy (.metadata (.slot 91 17604) 533)))],.call ⟨(.slot 89 608),(.direct 16 "snarks::packed_pbs::error"),[(.move (.slot 90 1992))]⟩ 86 49⟩,
   ⟨82,[.dead 88,.dead 86],.jump 81⟩,
   ⟨83,[.dead 88,.dead 86,.dead 85,.dead 82,.dead 78,.live 92,.live 93,.live 94,.live 95,.live 96,.assign (.slot 96 17605) (.ref .shared (.deref (.slot 76 17600) 0) (.lit (.unit) 603))],.call ⟨(.slot 95 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 96 17605))]⟩ 87 49⟩,
   ⟨84,[.dead 104],.call ⟨(.slot 102 6862),(.direct 83 "core::result::impl::branch"),[(.move (.slot 103 6866))]⟩ 88 78⟩,
   ⟨85,[.assign (.slot 226 1295) (.discriminant (.slot 107 6853))],.switchInt (.move (.slot 226 1295)) [(0,89)] 89⟩,
   ⟨86,[.dead 90,.assign (.slot 0 609) (.aggregate (.data 9 (some 1)) [(.move (.slot 89 608))]),.dead 89,.dead 91,.dead 85,.dead 82,.dead 78],.jump 90⟩,
   ⟨87,[.dead 96],.call ⟨(.slot 94 17541),(.direct 288 "core::result::impl::map_err"),[(.move (.slot 95 17543)),(.lit (.function 76) 8213)]⟩ 91 49⟩,
   ⟨88,[.dead 103,.assign (.slot 114 1295) (.discriminant (.slot 102 6862))],.switchInt (.move (.slot 114 1295)) [(0,92),(1,93)] 9⟩,
   ⟨89,[.assign (.slot 212 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 213 1848) (.use (.lit (.bool false) 1848) true),.dead 107,.dead 106,.dead 102],.jump 94⟩,
   ⟨90,[.dead 77,.dead 76,.dead 74,.dead 72],.drop (.slot 71 17581) 657 95 5⟩,
   ⟨91,[.dead 95],.call ⟨(.slot 93 17537),(.direct 289 "core::result::impl::branch"),[(.move (.slot 94 17541))]⟩ 96 49⟩,
   ⟨92,[.live 117,.assign (.slot 117 533) (.use (.copy (.field (.slot 102 6862) (.adt 125 (some 0)) 0 533)) true),.assign (.slot 101 533) (.use (.copy (.slot 117 533)) true),.dead 117,.assign (.slot 217 1295) (.discriminant (.slot 102 6862))],.switchInt (.move (.slot 217 1295)) [(1,97)] 97⟩,
   ⟨93,[.live 115,.assign (.slot 115 1824) (.use (.move (.field (.slot 102 6862) (.adt 125 (some 1)) 0 1824)) true),.live 116,.assign (.slot 116 1824) (.use (.move (.slot 115 1824)) true)],.call ⟨(.slot 0 609),(.direct 13 "core::result::impl::from_residual"),[(.move (.slot 116 1824))]⟩ 99 98⟩,
   ⟨94,[.dead 101],.jump 20⟩,
   ⟨95,[.dead 71,.dead 69,.dead 64,.dead 59],.jump 20⟩,
   ⟨96,[.dead 94,.assign (.slot 97 1295) (.discriminant (.slot 93 17537))],.switchInt (.move (.slot 97 1295)) [(0,100),(1,101)] 9⟩,
   ⟨97,[.assign (.slot 218 1295) (.discriminant (.slot 107 6853))],.switchInt (.move (.slot 218 1295)) [(0,102)] 102⟩,
   ⟨99,[.dead 116,.dead 115,.assign (.slot 225 1295) (.discriminant (.slot 102 6862))],.switchInt (.move (.slot 225 1295)) [(1,85)] 85⟩,
   ⟨100,[.live 100,.assign (.slot 100 393) (.use (.copy (.field (.slot 93 17537) (.adt 277 (some 0)) 0 393)) true),.assign (.slot 92 393) (.use (.copy (.slot 100 393)) true),.dead 100,.assign (.slot 216 1295) (.discriminant (.slot 93 17537))],.switchInt (.move (.slot 216 1295)) [(1,103)] 103⟩,
   ⟨101,[.live 98,.assign (.slot 98 1824) (.use (.move (.field (.slot 93 17537) (.adt 277 (some 1)) 0 1824)) true),.live 99,.assign (.slot 99 1824) (.use (.move (.slot 98 1824)) true)],.call ⟨(.slot 0 609),(.direct 13 "core::result::impl::from_residual"),[(.move (.slot 99 1824))]⟩ 105 104⟩,
   ⟨102,[.assign (.slot 212 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 213 1848) (.use (.lit (.bool false) 1848) true),.dead 107,.dead 106,.dead 102,.live 118,.live 119,.live 120,.live 121,.live 122,.assign (.slot 122 17613) (.ref .shared (.field (.deref (.slot 2 6546) 1368) (.adt 21 none) 1 3122) (.lit (.unit) 603))],.call ⟨(.slot 121 17611),(.direct 290 "snarks::packed_bootstrap_key::impl::roots"),[(.move (.slot 122 17613))]⟩ 107 106⟩,
   ⟨103,[.dead 93,.dead 92,.dead 77,.dead 76,.dead 74,.dead 72],.jump 45⟩,
   ⟨105,[.dead 99,.dead 98,.assign (.slot 227 1295) (.discriminant (.slot 93 17537))],.switchInt (.move (.slot 227 1295)) [(1,108)] 108⟩,
   ⟨107,[.assign (.slot 120 17610) (.ref .shared (.deref (.slot 121 17611) 7055) (.copy (.metadata (.slot 121 17611) 533))),.dead 122],.call ⟨(.slot 119 533),(.direct 291 "core::slice::impl::len"),[(.move (.slot 120 17610))]⟩ 110 109⟩,
   ⟨108,[.dead 93,.dead 92],.jump 90⟩,
   ⟨110,[.dead 120,.live 123,.live 124,.assign (.slot 124 533) (.use (.copy (.slot 101 533)) true),.assign (.slot 123 533) (.binary .wrapMul (.lit (.uint .usize 2) 533) (.move (.slot 124 533))),.dead 124,.assign (.slot 118 1848) (.binary .ne (.move (.slot 119 533)) (.move (.slot 123 533)))],.bool (.move (.slot 118 1848)) 111 112⟩,
   ⟨111,[.dead 123,.dead 121,.dead 119],.jump 113⟩,
   ⟨112,[.dead 123,.dead 121,.dead 119,.live 125,.live 126,.live 127,.assign (.slot 127 17614) (.ref .shared (.field (.deref (.slot 2 6546) 1368) (.adt 21 none) 1 3122) (.lit (.unit) 603))],.call ⟨(.slot 126 533),(.direct 292 "snarks::packed_bootstrap_key::impl::polynomial_size"),[(.move (.slot 127 17614))]⟩ 115 114⟩,
   ⟨113,[.live 137,.live 138,.live 139,.assign (.slot 139 2056) (.use (.lit (.text "bootstrapping key/configuration mismatch") 18018) true),.assign (.slot 138 17617) (.ref .shared (.deref (.slot 139 2056) 1340) (.copy (.metadata (.slot 139 2056) 533)))],.call ⟨(.slot 137 608),(.direct 16 "snarks::packed_pbs::error"),[(.move (.slot 138 17617))]⟩ 117 116⟩,
   ⟨115,[.dead 127,.live 128,.assign (.slot 128 533) (.use (.copy (.field (.field (.deref (.slot 2 6546) 1368) (.adt 21 none) 0 2597) (.adt 47 none) 0 533)) true),.assign (.slot 125 1848) (.binary .ne (.move (.slot 126 533)) (.move (.slot 128 533)))],.bool (.move (.slot 125 1848)) 118 119⟩,
   ⟨117,[.dead 138,.assign (.slot 0 609) (.aggregate (.data 9 (some 1)) [(.move (.slot 137 608))]),.dead 137,.dead 139,.dead 133,.dead 129,.dead 125,.dead 118],.jump 94⟩,
   ⟨118,[.dead 128,.dead 126],.jump 113⟩,
   ⟨119,[.dead 128,.dead 126,.live 129,.live 130,.live 131,.assign (.slot 131 17615) (.ref .shared (.field (.deref (.slot 2 6546) 1368) (.adt 21 none) 1 3122) (.lit (.unit) 603))],.call ⟨(.slot 130 533),(.direct 293 "snarks::packed_bootstrap_key::impl::rounds"),[(.move (.slot 131 17615))]⟩ 121 120⟩,
   ⟨121,[.dead 131,.live 132,.assign (.slot 132 533) (.use (.copy (.field (.field (.deref (.slot 2 6546) 1368) (.adt 21 none) 0 2597) (.adt 47 none) 1 533)) true),.assign (.slot 129 1848) (.binary .ne (.move (.slot 130 533)) (.move (.slot 132 533)))],.bool (.move (.slot 129 1848)) 122 123⟩,
   ⟨122,[.dead 132,.dead 130],.jump 113⟩,
   ⟨123,[.dead 132,.dead 130,.live 133,.live 134,.live 135,.assign (.slot 135 17616) (.ref .shared (.field (.deref (.slot 2 6546) 1368) (.adt 21 none) 1 3122) (.lit (.unit) 603))],.call ⟨(.slot 134 3061),(.direct 294 "snarks::packed_bootstrap_key::impl::basis_bits"),[(.move (.slot 135 17616))]⟩ 125 124⟩,
   ⟨125,[.dead 135,.live 136,.assign (.slot 136 3061) (.use (.copy (.field (.field (.deref (.slot 2 6546) 1368) (.adt 21 none) 0 2597) (.adt 47 none) 2 3061)) true),.assign (.slot 133 1848) (.binary .ne (.move (.slot 134 3061)) (.move (.slot 136 3061)))],.bool (.move (.slot 133 1848)) 126 127⟩,
   ⟨126,[.dead 136,.dead 134],.jump 113⟩,
   ⟨127,[.dead 136,.dead 134,.dead 133,.dead 129,.dead 125,.dead 118,.live 140,.live 141,.live 142,.assign (.slot 142 17620) (.use (.copy (.field (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 8 3914) (.adt 91 none) 0 18025)) true),.live 143,.assign (.slot 205 7091) (.use (.copy (.field (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 8 3914) (.adt 91 none) 1 108792)) false),.assign (.slot 143 10847) (.ref .shared (.deref (.slot 205 7091) 0) (.lit (.unit) 603)),.live 144,.assign (.slot 206 17670) (.use (.copy (.field (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 8 3914) (.adt 91 none) 3 18027)) false),.assign (.slot 144 17621) (.ref .shared (.deref (.slot 206 17670) 0) (.lit (.unit) 603)),.live 145,.assign (.slot 207 17671) (.use (.copy (.field (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 8 3914) (.adt 91 none) 4 18028)) false),.assign (.slot 145 17622) (.ref .shared (.deref (.slot 207 17671) 0) (.lit (.unit) 603)),.assign (.slot 141 17619) (.aggregate (.array 108793 4) [(.move (.slot 142 17620)),(.move (.slot 143 10847)),(.move (.slot 144 17621)),(.move (.slot 145 17622))]),.dead 145,.dead 144,.dead 143,.dead 142],.call ⟨(.slot 140 17519),(.direct 295 "core::array::iter::impl::into_iter"),[(.move (.slot 141 17619))]⟩ 129 128⟩,
   ⟨129,[.dead 141,.live 146,.assign (.slot 146 17519) (.use (.move (.slot 140 17519)) true)],.jump 130⟩,
   ⟨130,[.live 147,.live 148,.live 149,.assign (.slot 149 17626) (.ref .exclusive (.slot 146 17519) (.lit (.unit) 603)),.assign (.slot 148 17625) (.ref .twoPhase (.deref (.slot 149 17626) 17519) (.lit (.unit) 603))],.call ⟨(.slot 147 17529),(.direct 296 "core::array::iter::impl::next"),[(.move (.slot 148 17625))]⟩ 132 131⟩,
   ⟨132,[.dead 148,.assign (.slot 150 1295) (.discriminant (.slot 147 17529))],.switchInt (.move (.slot 150 1295)) [(0,134),(1,135)] 9⟩,
   ⟨134,[.dead 149,.dead 147],.drop (.slot 146 17519) 658 136 5⟩,
   ⟨135,[.live 151,.assign (.slot 151 17627) (.use (.copy (.field (.slot 147 17529) (.adt 276 (some 1)) 0 18059)) true),.live 152,.live 153,.live 154,.assign (.slot 154 17628) (.ref .shared (.deref (.slot 151 17627) 0) (.lit (.unit) 603))],.call ⟨(.slot 153 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 154 17628))]⟩ 137 131⟩,
   ⟨136,[.dead 146,.dead 140,.live 174,.live 175,.live 176,.live 177,.live 178,.live 179,.assign (.slot 208 17672) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 2 108794)) false),.assign (.slot 179 17657) (.ref .shared (.deref (.slot 208 17672) 0) (.lit (.unit) 603)),.live 180,.assign (.slot 209 17673) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 5 11230)) false),.assign (.slot 180 17658) (.ref .shared (.deref (.slot 209 17673) 0) (.lit (.unit) 603)),.live 181,.assign (.slot 210 17674) (.use (.copy (.field (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 8 3914) (.adt 91 none) 2 108795)) false),.assign (.slot 181 17659) (.ref .shared (.deref (.slot 210 17674) 0) (.lit (.unit) 603)),.live 182,.assign (.slot 211 17675) (.use (.copy (.field (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 8 3914) (.adt 91 none) 5 18062)) false),.assign (.slot 182 17660) (.ref .shared (.deref (.slot 211 17675) 0) (.lit (.unit) 603)),.assign (.slot 178 17653) (.aggregate (.data 282 none) [(.move (.slot 179 17657)),(.move (.slot 180 17658)),(.move (.slot 181 17659)),(.move (.slot 182 17660))]),.dead 182,.dead 181,.dead 180,.dead 179,.assign (.slot 177 17656) (.ref .shared (.slot 178 17653) (.lit (.unit) 603)),.assign (.slot 176 17655) (.ref .shared (.deref (.slot 177 17656) 17653) (.lit (.unit) 603)),.live 183,.assign (.slot 183 17661) (.ref .shared (.deref (.slot 2 6546) 1368) (.lit (.unit) 603))],.call ⟨(.slot 175 609),(.direct 297 "snarks::packed_pbs::canonical_setup::validate"),[(.move (.slot 176 17655)),(.move (.slot 183 17661))]⟩ 139 138⟩,
   ⟨137,[.dead 154,.live 155,.assign (.slot 155 533) (.use (.copy (.slot 3 533)) true),.assign (.slot 152 1848) (.binary .ne (.move (.slot 153 533)) (.move (.slot 155 533)))],.bool (.move (.slot 152 1848)) 140 141⟩,
   ⟨139,[.dead 183,.dead 176],.call ⟨(.slot 174 1825),(.direct 12 "core::result::impl::branch"),[(.move (.slot 175 609))]⟩ 142 5⟩,
   ⟨140,[.dead 155,.dead 153],.jump 143⟩,
   ⟨141,[.dead 155,.dead 153,.live 156,.live 157,.live 158,.assign (.slot 158 17629) (.ref .shared (.deref (.slot 151 17627) 0) (.lit (.unit) 603))],.call ⟨(.slot 157 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 158 17629))]⟩ 144 131⟩,
   ⟨142,[.dead 175,.assign (.slot 184 1295) (.discriminant (.slot 174 1825))],.switchInt (.move (.slot 184 1295)) [(0,145),(1,146)] 9⟩,
   ⟨143,[.live 162,.live 163,.live 164,.assign (.slot 164 17631) (.use (.lit (.text "incompatible trusted final-stage geometry") 18074) true),.assign (.slot 163 17630) (.ref .shared (.deref (.slot 164 17631) 1340) (.copy (.metadata (.slot 164 17631) 533)))],.call ⟨(.slot 162 608),(.direct 16 "snarks::packed_pbs::error"),[(.move (.slot 163 17630))]⟩ 147 131⟩,
   ⟨144,[.dead 158,.live 159,.live 160,.assign (.slot 160 533) (.use (.lit (.uint .usize 2) 533) true),.assign (.slot 161 1848) (.binary .lt (.copy (.slot 160 533)) (.lit (.uint .usize 4) 533))],.check (.move (.slot 161 1848)) true (.bounds (.lit (.uint .usize 4) 533) (.copy (.slot 184 533))) 148 131⟩,
   ⟨145,[.live 187,.assign (.slot 187 603) (.use (.copy (.field (.slot 174 1825) (.adt 35 (some 0)) 0 603)) true),.dead 187,.assign (.slot 220 1295) (.discriminant (.slot 174 1825))],.switchInt (.move (.slot 220 1295)) [(1,149)] 149⟩,
   ⟨146,[.live 185,.assign (.slot 185 1824) (.use (.move (.field (.slot 174 1825) (.adt 35 (some 1)) 0 1824)) true),.live 186,.assign (.slot 186 1824) (.use (.move (.slot 185 1824)) true)],.call ⟨(.slot 0 609),(.direct 13 "core::result::impl::from_residual"),[(.move (.slot 186 1824))]⟩ 151 150⟩,
   ⟨147,[.dead 163,.assign (.slot 0 609) (.aggregate (.data 9 (some 1)) [(.move (.slot 162 608))]),.dead 162,.dead 164,.dead 156,.dead 152],.jump 152⟩,
   ⟨148,[.assign (.slot 159 533) (.use (.copy (.index (.slot 5 17426) (.copy 160 533) 533)) true),.assign (.slot 156 1848) (.binary .ne (.move (.slot 157 533)) (.move (.slot 159 533)))],.bool (.move (.slot 156 1848)) 153 154⟩,
   ⟨149,[.dead 178,.dead 177,.dead 174,.live 188,.live 189,.live 190,.assign (.slot 190 17662) (.ref .shared (.deref (.slot 1 6544) 2020) (.lit (.unit) 603)),.live 191,.live 192,.assign (.slot 192 17663) (.ref .shared (.field (.deref (.slot 2 6546) 1368) (.adt 21 none) 0 2597) (.lit (.unit) 603)),.assign (.slot 191 13883) (.ref .shared (.deref (.slot 192 17663) 2597) (.lit (.unit) 603))],.call ⟨(.slot 189 609),(.direct 298 "snarks::packed_pbs::canonical::budget::impl::check_opening_limits"),[(.move (.slot 190 17662)),(.move (.slot 191 13883))]⟩ 156 155⟩,
   ⟨151,[.dead 186,.dead 185,.assign (.slot 223 1295) (.discriminant (.slot 174 1825))],.switchInt (.move (.slot 223 1295)) [(1,157)] 157⟩,
   ⟨152,[.dead 151,.dead 149,.dead 147],.drop (.slot 146 17519) 658 158 5⟩,
   ⟨153,[.dead 160,.dead 159,.dead 157],.jump 143⟩,
   ⟨154,[.dead 160,.dead 159,.dead 157,.dead 156,.dead 152,.live 165,.live 166,.live 167,.live 168,.live 169,.assign (.slot 169 17632) (.ref .shared (.deref (.slot 151 17627) 0) (.lit (.unit) 603))],.call ⟨(.slot 168 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 169 17632))]⟩ 159 131⟩,
   ⟨156,[.dead 191,.dead 190],.call ⟨(.slot 188 1825),(.direct 12 "core::result::impl::branch"),[(.move (.slot 189 609))]⟩ 160 5⟩,
   ⟨157,[.dead 178,.dead 177,.dead 174],.jump 94⟩,
   ⟨158,[.dead 146,.dead 140],.jump 94⟩,
   ⟨159,[.dead 169],.call ⟨(.slot 167 17541),(.direct 288 "core::result::impl::map_err"),[(.move (.slot 168 17543)),(.lit (.function 76) 8213)]⟩ 161 131⟩,
   ⟨160,[.dead 189,.assign (.slot 193 1295) (.discriminant (.slot 188 1825))],.switchInt (.move (.slot 193 1295)) [(0,162),(1,163)] 9⟩,
   ⟨161,[.dead 168],.call ⟨(.slot 166 17537),(.direct 289 "core::result::impl::branch"),[(.move (.slot 167 17541))]⟩ 164 131⟩,
   ⟨162,[.live 196,.assign (.slot 196 603) (.use (.copy (.field (.slot 188 1825) (.adt 35 (some 0)) 0 603)) true),.dead 196,.assign (.slot 221 1295) (.discriminant (.slot 188 1825))],.switchInt (.move (.slot 221 1295)) [(1,165)] 165⟩,
   ⟨163,[.live 194,.assign (.slot 194 1824) (.use (.move (.field (.slot 188 1825) (.adt 35 (some 1)) 0 1824)) true),.live 195,.assign (.slot 195 1824) (.use (.move (.slot 194 1824)) true)],.call ⟨(.slot 0 609),(.direct 13 "core::result::impl::from_residual"),[(.move (.slot 195 1824))]⟩ 167 166⟩,
   ⟨164,[.dead 167,.assign (.slot 170 1295) (.discriminant (.slot 166 17537))],.switchInt (.move (.slot 170 1295)) [(0,168),(1,169)] 9⟩,
   ⟨165,[.dead 192,.dead 188,.live 197,.assign (.slot 197 603) (.aggregate (.tuple) []),.assign (.slot 0 609) (.aggregate (.data 9 (some 0)) [(.move (.slot 197 603))]),.dead 197,.dead 101,.dead 5,.dead 3,.dead 237,.dead 236,.dead 235,.dead 234,.dead 233,.dead 232,.dead 231,.dead 230,.dead 229,.dead 228,.dead 227,.dead 226,.dead 225,.dead 224,.dead 223,.dead 222,.dead 221,.dead 220,.dead 219,.dead 218,.dead 217,.dead 216,.dead 215,.dead 214,.dead 213,.dead 212,.dead 211,.dead 210,.dead 209,.dead 208,.dead 207,.dead 206,.dead 205,.dead 204,.dead 203,.dead 202,.dead 201,.dead 200,.dead 199,.dead 198,.dead 193,.dead 184,.dead 170,.dead 161,.dead 150,.dead 114,.dead 110,.dead 97,.dead 75,.dead 70,.dead 65,.dead 55,.dead 46,.dead 35,.dead 10,.dead 2,.dead 1],.ret⟩,
   ⟨167,[.dead 195,.dead 194,.assign (.slot 222 1295) (.discriminant (.slot 188 1825))],.switchInt (.move (.slot 222 1295)) [(1,170)] 170⟩,
   ⟨168,[.live 173,.assign (.slot 173 393) (.use (.copy (.field (.slot 166 17537) (.adt 277 (some 0)) 0 393)) true),.assign (.slot 165 393) (.use (.copy (.slot 173 393)) true),.dead 173,.assign (.slot 219 1295) (.discriminant (.slot 166 17537))],.switchInt (.move (.slot 219 1295)) [(1,171)] 171⟩,
   ⟨169,[.live 171,.assign (.slot 171 1824) (.use (.move (.field (.slot 166 17537) (.adt 277 (some 1)) 0 1824)) true),.live 172,.assign (.slot 172 1824) (.use (.move (.slot 171 1824)) true)],.call ⟨(.slot 0 609),(.direct 13 "core::result::impl::from_residual"),[(.move (.slot 172 1824))]⟩ 173 172⟩,
   ⟨170,[.dead 192,.dead 188],.jump 94⟩,
   ⟨171,[.dead 166,.dead 165,.dead 151,.dead 149,.dead 147],.jump 130⟩,
   ⟨173,[.dead 172,.dead 171,.assign (.slot 224 1295) (.discriminant (.slot 166 17537))],.switchInt (.move (.slot 224 1295)) [(1,174)] 174⟩,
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
  ⟨72,1,[609,6544,393,17537,17541,17543,18102,1295,1824,1824,393,18123,18127,6486,6487,6488,6489,6490,6491,533,1848,6492,533,1848,6493,533,1848,6494,533,1848,18123,17529,18130,18131,1295,6498,1848,18132,393,17537,17541,17543,6503,1295,1824,1824,393,18133,608,1859,18134,603,6508,6509,6510,6511,6512,6513,6514,6515,6516,1848,1295,1295,1295,1295,1295,1295,1295],
  [⟨0,[.live 0,.live 7,.live 20,.live 23,.live 26,.live 29,.live 34,.live 43,.live 52,.live 53,.live 54,.live 55,.live 56,.live 57,.live 58,.live 59,.live 60,.live 61,.live 62,.live 63,.live 64,.live 65,.live 66,.live 67,.live 68,.assign (.slot 61 1848) (.use (.lit (.bool false) 1848) true),.live 2,.live 3,.live 4,.live 5,.live 6,.assign (.slot 52 6508) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 0 6517)) false),.assign (.slot 6 18102) (.ref .shared (.deref (.slot 52 6508) 0) (.lit (.unit) 603))],.call ⟨(.slot 5 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 6 18102))]⟩ 2 1⟩,
   ⟨2,[.dead 6],.call ⟨(.slot 4 17541),(.direct 288 "core::result::impl::map_err"),[(.move (.slot 5 17543)),(.lit (.function 76) 8213)]⟩ 4 3⟩,
   ⟨4,[.dead 5],.call ⟨(.slot 3 17537),(.direct 289 "core::result::impl::branch"),[(.move (.slot 4 17541))]⟩ 5 3⟩,
   ⟨5,[.dead 4,.assign (.slot 7 1295) (.discriminant (.slot 3 17537))],.switchInt (.move (.slot 7 1295)) [(0,6),(1,7)] 8⟩,
   ⟨6,[.live 10,.assign (.slot 10 393) (.use (.copy (.field (.slot 3 17537) (.adt 277 (some 0)) 0 393)) true),.assign (.slot 2 393) (.use (.copy (.slot 10 393)) true),.dead 10,.assign (.slot 62 1295) (.discriminant (.slot 3 17537))],.switchInt (.move (.slot 62 1295)) [(1,9)] 9⟩,
   ⟨7,[.live 8,.assign (.slot 8 1824) (.use (.move (.field (.slot 3 17537) (.adt 277 (some 1)) 0 1824)) true),.live 9,.assign (.slot 9 1824) (.use (.move (.slot 8 1824)) true)],.call ⟨(.slot 0 609),(.direct 13 "core::result::impl::from_residual"),[(.move (.slot 9 1824))]⟩ 11 10⟩,
   ⟨8,[.dead 68,.dead 67,.dead 66,.dead 65,.dead 64,.dead 63,.dead 62,.dead 61,.dead 60,.dead 59,.dead 58,.dead 57,.dead 56,.dead 55,.dead 54,.dead 53,.dead 52,.dead 43,.dead 34,.dead 29,.dead 26,.dead 23,.dead 20,.dead 7,.dead 1],.abort false⟩,
   ⟨9,[.dead 3,.live 11,.live 12,.live 13,.assign (.slot 13 6486) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 1 18135)) true),.live 14,.assign (.slot 53 6509) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 2 18136)) false),.assign (.slot 14 6487) (.ref .shared (.deref (.slot 53 6509) 0) (.lit (.unit) 603)),.live 15,.assign (.slot 54 6510) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 3 17600)) false),.assign (.slot 15 6488) (.ref .shared (.deref (.slot 54 6510) 0) (.lit (.unit) 603)),.live 16,.assign (.slot 55 6511) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 4 17601)) false),.assign (.slot 16 6489) (.ref .shared (.deref (.slot 55 6511) 0) (.lit (.unit) 603)),.live 17,.assign (.slot 56 6512) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 7 17602)) false),.assign (.slot 17 6490) (.ref .shared (.deref (.slot 56 6512) 0) (.lit (.unit) 603)),.live 18,.live 19,.assign (.slot 19 533) (.use (.lit (.uint .usize 0) 533) true),.assign (.slot 20 1848) (.binary .lt (.copy (.slot 19 533)) (.lit (.uint .usize 4) 533))],.check (.move (.slot 20 1848)) true (.bounds (.lit (.uint .usize 4) 533) (.copy (.slot 21 533))) 13 12⟩,
   ⟨11,[.dead 9,.dead 8,.assign (.slot 66 1295) (.discriminant (.slot 3 17537))],.switchInt (.move (.slot 66 1295)) [(1,14)] 14⟩,
   ⟨13,[.assign (.slot 57 6513) (.use (.copy (.index (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 6 108796) (.copy 19 533) 18140)) false),.assign (.slot 18 6491) (.ref .shared (.deref (.slot 57 6513) 0) (.lit (.unit) 603)),.live 21,.live 22,.assign (.slot 22 533) (.use (.lit (.uint .usize 1) 533) true),.assign (.slot 23 1848) (.binary .lt (.copy (.slot 22 533)) (.lit (.uint .usize 4) 533))],.check (.move (.slot 23 1848)) true (.bounds (.lit (.uint .usize 4) 533) (.copy (.slot 24 533))) 16 15⟩,
   ⟨14,[.dead 3],.jump 17⟩,
   ⟨16,[.assign (.slot 58 6514) (.use (.copy (.index (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 6 108797) (.copy 22 533) 18142)) false),.assign (.slot 21 6492) (.ref .shared (.deref (.slot 58 6514) 0) (.lit (.unit) 603)),.live 24,.live 25,.assign (.slot 25 533) (.use (.lit (.uint .usize 2) 533) true),.assign (.slot 26 1848) (.binary .lt (.copy (.slot 25 533)) (.lit (.uint .usize 4) 533))],.check (.move (.slot 26 1848)) true (.bounds (.lit (.uint .usize 4) 533) (.copy (.slot 27 533))) 19 18⟩,
   ⟨17,[.dead 2,.dead 68,.dead 67,.dead 66,.dead 65,.dead 64,.dead 63,.dead 62,.dead 61,.dead 60,.dead 59,.dead 58,.dead 57,.dead 56,.dead 55,.dead 54,.dead 53,.dead 52,.dead 43,.dead 34,.dead 29,.dead 26,.dead 23,.dead 20,.dead 7,.dead 1],.ret⟩,
   ⟨19,[.assign (.slot 59 6515) (.use (.copy (.index (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 6 108798) (.copy 25 533) 18145)) false),.assign (.slot 24 6493) (.ref .shared (.deref (.slot 59 6515) 0) (.lit (.unit) 603)),.live 27,.live 28,.assign (.slot 28 533) (.use (.lit (.uint .usize 3) 533) true),.assign (.slot 29 1848) (.binary .lt (.copy (.slot 28 533)) (.lit (.uint .usize 4) 533))],.check (.move (.slot 29 1848)) true (.bounds (.lit (.uint .usize 4) 533) (.copy (.slot 30 533))) 21 20⟩,
   ⟨21,[.assign (.slot 60 6516) (.use (.copy (.index (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 6 108799) (.copy 28 533) 18148)) false),.assign (.slot 27 6494) (.ref .shared (.deref (.slot 60 6516) 0) (.lit (.unit) 603)),.assign (.slot 12 18127) (.aggregate (.array 18149 9) [(.move (.slot 13 6486)),(.move (.slot 14 6487)),(.move (.slot 15 6488)),(.move (.slot 16 6489)),(.move (.slot 17 6490)),(.move (.slot 18 6491)),(.move (.slot 21 6492)),(.move (.slot 24 6493)),(.move (.slot 27 6494))]),.dead 27,.dead 24,.dead 21,.dead 18,.dead 17,.dead 16,.dead 15,.dead 14,.dead 13],.call ⟨(.slot 11 18123),(.direct 300 "core::array::iter::impl::into_iter"),[(.move (.slot 12 18127))]⟩ 23 22⟩,
   ⟨23,[.dead 12,.live 30,.assign (.slot 30 18123) (.use (.move (.slot 11 18123)) true)],.jump 24⟩,
   ⟨24,[.live 31,.live 32,.live 33,.assign (.slot 33 18131) (.ref .exclusive (.slot 30 18123) (.lit (.unit) 603)),.assign (.slot 32 18130) (.ref .twoPhase (.deref (.slot 33 18131) 18123) (.lit (.unit) 603))],.call ⟨(.slot 31 17529),(.direct 301 "core::array::iter::impl::next"),[(.move (.slot 32 18130))]⟩ 26 25⟩,
   ⟨26,[.dead 32,.assign (.slot 34 1295) (.discriminant (.slot 31 17529))],.switchInt (.move (.slot 34 1295)) [(0,28),(1,29)] 8⟩,
   ⟨28,[.dead 33,.dead 31],.drop (.slot 30 18123) 673 30 3⟩,
   ⟨29,[.live 35,.assign (.slot 35 6498) (.use (.copy (.field (.slot 31 17529) (.adt 276 (some 1)) 0 18188)) true),.live 36,.live 37,.live 38,.live 39,.live 40,.live 41,.live 42,.assign (.slot 42 6503) (.ref .shared (.deref (.slot 35 6498) 0) (.lit (.unit) 603))],.call ⟨(.slot 41 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 42 6503))]⟩ 31 25⟩,
   ⟨30,[.dead 30,.dead 28,.dead 25,.dead 22,.dead 19,.dead 11,.live 51,.assign (.slot 51 603) (.aggregate (.tuple) []),.assign (.slot 0 609) (.aggregate (.data 9 (some 0)) [(.move (.slot 51 603))]),.dead 51,.dead 2,.dead 68,.dead 67,.dead 66,.dead 65,.dead 64,.dead 63,.dead 62,.dead 61,.dead 60,.dead 59,.dead 58,.dead 57,.dead 56,.dead 55,.dead 54,.dead 53,.dead 52,.dead 43,.dead 34,.dead 29,.dead 26,.dead 23,.dead 20,.dead 7,.dead 1],.ret⟩,
   ⟨31,[.dead 42],.call ⟨(.slot 40 17541),(.direct 288 "core::result::impl::map_err"),[(.move (.slot 41 17543)),(.lit (.function 76) 8213)]⟩ 32 25⟩,
   ⟨32,[.dead 41],.call ⟨(.slot 39 17537),(.direct 289 "core::result::impl::branch"),[(.move (.slot 40 17541))]⟩ 33 25⟩,
   ⟨33,[.assign (.slot 61 1848) (.use (.lit (.bool true) 1848) true),.dead 40,.assign (.slot 43 1295) (.discriminant (.slot 39 17537))],.switchInt (.move (.slot 43 1295)) [(0,34),(1,35)] 8⟩,
   ⟨34,[.live 46,.assign (.slot 46 393) (.use (.copy (.field (.slot 39 17537) (.adt 277 (some 0)) 0 393)) true),.assign (.slot 38 393) (.use (.copy (.slot 46 393)) true),.dead 46,.assign (.slot 37 18132) (.ref .shared (.slot 38 393) (.lit (.unit) 603)),.live 47,.assign (.slot 47 18133) (.ref .shared (.slot 2 393) (.lit (.unit) 603))],.call ⟨(.slot 36 1848),(.direct 15 "core::cmp::PartialEq::ne"),[(.move (.slot 37 18132)),(.move (.slot 47 18133))]⟩ 37 36⟩,
   ⟨35,[.live 44,.assign (.slot 44 1824) (.use (.move (.field (.slot 39 17537) (.adt 277 (some 1)) 0 1824)) true),.live 45,.assign (.slot 45 1824) (.use (.move (.slot 44 1824)) true)],.call ⟨(.slot 0 609),(.direct 13 "core::result::impl::from_residual"),[(.move (.slot 45 1824))]⟩ 38 36⟩,
   ⟨37,[],.bool (.move (.slot 36 1848)) 39 40⟩,
   ⟨38,[.dead 45,.dead 44,.assign (.slot 65 1295) (.discriminant (.slot 39 17537))],.switchInt (.move (.slot 65 1295)) [(1,41)] 41⟩,
   ⟨39,[.dead 47,.assign (.slot 63 1295) (.discriminant (.slot 39 17537))],.switchInt (.move (.slot 63 1295)) [(1,42)] 42⟩,
   ⟨40,[.dead 47,.assign (.slot 64 1295) (.discriminant (.slot 39 17537))],.switchInt (.move (.slot 64 1295)) [(1,43)] 43⟩,
   ⟨41,[.assign (.slot 61 1848) (.use (.lit (.bool false) 1848) true),.dead 39,.dead 38,.dead 37],.jump 44⟩,
   ⟨42,[.assign (.slot 61 1848) (.use (.lit (.bool false) 1848) true),.dead 39,.dead 38,.dead 37,.live 48,.live 49,.live 50,.assign (.slot 50 18134) (.use (.lit (.text "deferred Role-0 opening requires uniform Role-0 PCS context") 18189) true),.assign (.slot 49 1859) (.ref .shared (.deref (.slot 50 18134) 1340) (.copy (.metadata (.slot 50 18134) 533)))],.call ⟨(.slot 48 608),(.direct 16 "snarks::packed_pbs::error"),[(.move (.slot 49 1859))]⟩ 45 25⟩,
   ⟨43,[.assign (.slot 61 1848) (.use (.lit (.bool false) 1848) true),.dead 39,.dead 38,.dead 37,.dead 36,.dead 35,.dead 33,.dead 31],.jump 24⟩,
   ⟨44,[.dead 36,.dead 35,.dead 33,.dead 31],.drop (.slot 30 18123) 673 46 3⟩,
   ⟨45,[.dead 49,.assign (.slot 0 609) (.aggregate (.data 9 (some 1)) [(.move (.slot 48 608))]),.dead 48,.dead 50],.jump 44⟩,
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
  ⟨94,1,[7020,6544,18623,18631,18639,18641,18642,6496,6497,6498,6500,6502,6503,6504,533,1848,6505,533,1848,6506,533,1848,6507,533,1848,6508,6509,6510,6511,6512,6513,6514,6515,6516,6517,17591,18643,18135,18136,17600,17601,17602,17603,18138,18140,17605,18142,18143,18145],
  [⟨0,[.live 0,.live 15,.live 18,.live 21,.live 24,.live 32,.live 33,.live 34,.live 35,.live 36,.live 37,.live 38,.live 39,.live 40,.live 41,.live 42,.live 43,.live 44,.live 45,.live 46,.live 47,.live 48,.live 2,.live 3,.live 4,.live 5,.live 6,.live 7,.assign (.slot 32 6515) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 0 18146)) false),.assign (.slot 7 6496) (.ref .shared (.deref (.slot 32 6515) 0) (.lit (.unit) 603)),.live 8,.assign (.slot 33 6516) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 1 18148)) false),.assign (.slot 8 6497) (.ref .shared (.deref (.slot 33 6516) 0) (.lit (.unit) 603)),.live 9,.assign (.slot 34 6517) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 2 18149)) false),.assign (.slot 9 6498) (.ref .shared (.deref (.slot 34 6517) 0) (.lit (.unit) 603)),.live 10,.assign (.slot 35 17591) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 3 18644)) false),.assign (.slot 10 6500) (.ref .shared (.deref (.slot 35 17591) 0) (.lit (.unit) 603)),.live 11,.assign (.slot 36 18643) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 4 10832)) false),.assign (.slot 11 6502) (.ref .shared (.deref (.slot 36 18643) 0) (.lit (.unit) 603)),.live 12,.assign (.slot 37 18135) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 5 18645)) false),.assign (.slot 12 6503) (.ref .shared (.deref (.slot 37 18135) 0) (.lit (.unit) 603)),.live 13,.live 14,.assign (.slot 14 533) (.use (.lit (.uint .usize 0) 533) true),.assign (.slot 15 1848) (.binary .lt (.copy (.slot 14 533)) (.lit (.uint .usize 4) 533))],.check (.move (.slot 15 1848)) true (.bounds (.lit (.uint .usize 4) 533) (.copy (.slot 14 533))) 2 1⟩,
   ⟨2,[.assign (.slot 38 18136) (.use (.copy (.index (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 6 108800) (.copy 14 533) 18649)) false),.assign (.slot 13 6504) (.ref .shared (.deref (.slot 38 18136) 0) (.lit (.unit) 603)),.live 16,.live 17,.assign (.slot 17 533) (.use (.lit (.uint .usize 1) 533) true),.assign (.slot 18 1848) (.binary .lt (.copy (.slot 17 533)) (.lit (.uint .usize 4) 533))],.check (.move (.slot 18 1848)) true (.bounds (.lit (.uint .usize 4) 533) (.copy (.slot 17 533))) 4 3⟩,
   ⟨4,[.assign (.slot 39 17600) (.use (.copy (.index (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 6 108801) (.copy 17 533) 17618)) false),.assign (.slot 16 6505) (.ref .shared (.deref (.slot 39 17600) 0) (.lit (.unit) 603)),.live 19,.live 20,.assign (.slot 20 533) (.use (.lit (.uint .usize 2) 533) true),.assign (.slot 21 1848) (.binary .lt (.copy (.slot 20 533)) (.lit (.uint .usize 4) 533))],.check (.move (.slot 21 1848)) true (.bounds (.lit (.uint .usize 4) 533) (.copy (.slot 20 533))) 6 5⟩,
   ⟨6,[.assign (.slot 40 17601) (.use (.copy (.index (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 6 108802) (.copy 20 533) 10847)) false),.assign (.slot 19 6506) (.ref .shared (.deref (.slot 40 17601) 0) (.lit (.unit) 603)),.live 22,.live 23,.assign (.slot 23 533) (.use (.lit (.uint .usize 3) 533) true),.assign (.slot 24 1848) (.binary .lt (.copy (.slot 23 533)) (.lit (.uint .usize 4) 533))],.check (.move (.slot 24 1848)) true (.bounds (.lit (.uint .usize 4) 533) (.copy (.slot 23 533))) 8 7⟩,
   ⟨8,[.assign (.slot 41 17602) (.use (.copy (.index (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 6 108803) (.copy 23 533) 17622)) false),.assign (.slot 22 6507) (.ref .shared (.deref (.slot 41 17602) 0) (.lit (.unit) 603)),.live 25,.assign (.slot 42 17603) (.use (.copy (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 7 18654)) false),.assign (.slot 25 6508) (.ref .shared (.deref (.slot 42 17603) 0) (.lit (.unit) 603)),.live 26,.assign (.slot 43 18138) (.use (.copy (.field (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 8 3914) (.adt 91 none) 0 18655)) false),.assign (.slot 26 6509) (.ref .shared (.deref (.slot 43 18138) 0) (.lit (.unit) 603)),.live 27,.assign (.slot 44 18140) (.use (.copy (.field (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 8 3914) (.adt 91 none) 1 18656)) false),.assign (.slot 27 6510) (.ref .shared (.deref (.slot 44 18140) 0) (.lit (.unit) 603)),.live 28,.assign (.slot 45 17605) (.use (.copy (.field (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 8 3914) (.adt 91 none) 2 17627)) false),.assign (.slot 28 6511) (.ref .shared (.deref (.slot 45 17605) 0) (.lit (.unit) 603)),.live 29,.assign (.slot 46 18142) (.use (.copy (.field (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 8 3914) (.adt 91 none) 3 17628)) false),.assign (.slot 29 6512) (.ref .shared (.deref (.slot 46 18142) 0) (.lit (.unit) 603)),.live 30,.assign (.slot 47 18143) (.use (.copy (.field (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 8 3914) (.adt 91 none) 4 17629)) false),.assign (.slot 30 6513) (.ref .shared (.deref (.slot 47 18143) 0) (.lit (.unit) 603)),.live 31,.assign (.slot 48 18145) (.use (.copy (.field (.field (.deref (.slot 1 6544) 2020) (.adt 43 none) 8 3914) (.adt 91 none) 5 18657)) false),.assign (.slot 31 6514) (.ref .shared (.deref (.slot 48 18145) 0) (.lit (.unit) 603)),.assign (.slot 6 18642) (.aggregate (.array 18658 17) [(.move (.slot 7 6496)),(.move (.slot 8 6497)),(.move (.slot 9 6498)),(.move (.slot 10 6500)),(.move (.slot 11 6502)),(.move (.slot 12 6503)),(.move (.slot 13 6504)),(.move (.slot 16 6505)),(.move (.slot 19 6506)),(.move (.slot 22 6507)),(.move (.slot 25 6508)),(.move (.slot 26 6509)),(.move (.slot 27 6510)),(.move (.slot 28 6511)),(.move (.slot 29 6512)),(.move (.slot 30 6513)),(.move (.slot 31 6514))]),.dead 31,.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 25,.dead 22,.dead 19,.dead 16,.dead 13,.dead 12,.dead 11,.dead 10,.dead 9,.dead 8,.dead 7,.assign (.slot 5 18641) (.ref .shared (.slot 6 18642) (.lit (.unit) 603)),.assign (.slot 4 18639) (.ref .shared (.deref (.slot 5 18641) 108804) (.lit (.unit) 603)),.assign (.slot 3 18631) (.cast (.unsize 18639 108806 17) (.move (.slot 4 18639))),.dead 4],.call ⟨(.slot 2 18623),(.direct 339 "snarks::packed_oracle::parameter_contexts"),[(.move (.slot 3 18631))]⟩ 10 9⟩,
   ⟨10,[.dead 3],.call ⟨(.slot 0 7020),(.direct 340 "core::result::impl::map_err"),[(.move (.slot 2 18623)),(.lit (.function 76) 8213)]⟩ 12 11⟩,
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
  ⟨99,2,[7090,18214,18831,1848,18833,393,18846,18850,17543,6486,1295,18845,18845,393,18851,7089,1624,4875,3962,7050,6491,18853,18854,18855,18856,1848,1295,1295,1295,1295],
  [⟨0,[.live 0,.live 10,.live 25,.live 26,.live 27,.live 28,.live 29,.assign (.slot 25 1848) (.use (.lit (.bool false) 1848) true),.live 3,.live 4,.live 5,.live 6,.live 7,.live 8,.live 9,.assign (.slot 9 6486) (.ref .shared (.deref (.slot 1 18214) 0) (.lit (.unit) 603))],.call ⟨(.slot 8 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 9 6486))]⟩ 2 1⟩,
   ⟨2,[.dead 9],.call ⟨(.slot 7 18850),(.direct 349 "core::result::impl::map_err"),[(.move (.slot 8 17543)),(.lit (.function 350) 18869)]⟩ 4 3⟩,
   ⟨4,[.dead 8],.call ⟨(.slot 6 18846),(.direct 351 "core::result::impl::branch"),[(.move (.slot 7 18850))]⟩ 5 3⟩,
   ⟨5,[.assign (.slot 25 1848) (.use (.lit (.bool true) 1848) true),.dead 7,.assign (.slot 10 1295) (.discriminant (.slot 6 18846))],.switchInt (.move (.slot 10 1295)) [(0,6),(1,7)] 8⟩,
   ⟨6,[.live 13,.assign (.slot 13 393) (.use (.copy (.field (.slot 6 18846) (.adt 304 (some 0)) 0 393)) true),.assign (.slot 5 393) (.use (.copy (.slot 13 393)) true),.dead 13,.assign (.slot 4 18833) (.ref .shared (.slot 5 393) (.lit (.unit) 603)),.live 14,.assign (.slot 14 18851) (.ref .shared (.field (.deref (.slot 2 18831) 3122) (.adt 67 none) 1 393) (.lit (.unit) 603))],.call ⟨(.slot 3 1848),(.direct 15 "core::cmp::PartialEq::ne"),[(.move (.slot 4 18833)),(.move (.slot 14 18851))]⟩ 10 9⟩,
   ⟨7,[.live 11,.assign (.slot 11 18845) (.use (.move (.field (.slot 6 18846) (.adt 304 (some 1)) 0 18845)) true),.live 12,.assign (.slot 12 18845) (.use (.move (.slot 11 18845)) true)],.call ⟨(.slot 0 7090),(.direct 352 "core::result::impl::from_residual"),[(.move (.slot 12 18845))]⟩ 11 9⟩,
   ⟨8,[.dead 29,.dead 28,.dead 27,.dead 26,.dead 25,.dead 10,.dead 2,.dead 1],.abort false⟩,
   ⟨10,[],.bool (.move (.slot 3 1848)) 12 13⟩,
   ⟨11,[.dead 12,.dead 11,.assign (.slot 28 1295) (.discriminant (.slot 6 18846))],.switchInt (.move (.slot 28 1295)) [(1,14)] 14⟩,
   ⟨12,[.dead 14,.assign (.slot 26 1295) (.discriminant (.slot 6 18846))],.switchInt (.move (.slot 26 1295)) [(1,15)] 15⟩,
   ⟨13,[.dead 14,.assign (.slot 27 1295) (.discriminant (.slot 6 18846))],.switchInt (.move (.slot 27 1295)) [(1,16)] 16⟩,
   ⟨14,[.assign (.slot 25 1848) (.use (.lit (.bool false) 1848) true),.dead 6,.dead 5,.dead 4],.jump 17⟩,
   ⟨15,[.assign (.slot 25 1848) (.use (.lit (.bool false) 1848) true),.dead 6,.dead 5,.dead 4,.live 15,.live 16,.live 17,.live 18,.assign (.slot 18 3962) (.use (.lit (.text "public key context mismatch") 1859) true),.assign (.slot 17 4875) (.ref .shared (.deref (.slot 18 3962) 1340) (.copy (.metadata (.slot 18 3962) 533)))],.call ⟨(.slot 16 1624),(.direct 55 "core::convert::impl::into"),[(.move (.slot 17 4875))]⟩ 19 18⟩,
   ⟨16,[.assign (.slot 25 1848) (.use (.lit (.bool false) 1848) true),.dead 6,.dead 5,.dead 4,.dead 3,.live 19,.live 20,.assign (.slot 20 6491) (.ref .shared (.deref (.slot 1 18214) 0) (.lit (.unit) 603)),.live 21,.live 22,.live 23,.live 24,.assign (.slot 24 18856) (.ref .shared (.field (.deref (.slot 2 18831) 3122) (.adt 67 none) 0 3223) (.lit (.unit) 603)),.assign (.slot 23 18855) (.ref .shared (.deref (.slot 24 18856) 3223) (.lit (.unit) 603))],.call ⟨(.slot 22 18854),(.direct 97 "alloc::vec::impl::deref"),[(.move (.slot 23 18855))]⟩ 21 20⟩,
   ⟨17,[.dead 3,.dead 29,.dead 28,.dead 27,.dead 26,.dead 25,.dead 10,.dead 2,.dead 1],.ret⟩,
   ⟨19,[.dead 17,.assign (.slot 15 7089) (.aggregate (.data 140 none) [(.move (.slot 16 1624))]),.dead 16,.assign (.slot 0 7090) (.aggregate (.data 139 (some 1)) [(.move (.slot 15 7089))]),.dead 15,.dead 18],.jump 17⟩,
   ⟨21,[.assign (.slot 21 18853) (.ref .shared (.deref (.slot 22 18854) 7055) (.copy (.metadata (.slot 22 18854) 533))),.dead 23],.call ⟨(.slot 19 7050),(.direct 353 "snarks::packed_oracle::key_columns"),[(.move (.slot 20 6491)),(.move (.slot 21 18853))]⟩ 23 22⟩,
   ⟨23,[.dead 21,.dead 20,.assign (.slot 0 7090) (.aggregate (.data 139 (some 0)) [(.move (.slot 19 7050))]),.dead 24,.dead 22,.dead 19,.dead 29,.dead 28,.dead 27,.dead 26,.dead 25,.dead 10,.dead 2,.dead 1],.ret⟩]⟩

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
  ⟨162,4,[1459,6378,533,533,1848,1459,1848,533,603,22000,1458,457,533,533,1848,533,1458,1848,22001,16653,22008,22009,533,19379,16662,22011,22012,533,533,1848,533,533,603,22013,1458,457,18447,6833,533,533,1848,22006,97059,16767,97060],
  [⟨0,[.live 0,.live 40,.assign (.slot 40 1848) (.use (.lit (.bool false) 1848) true),.live 5,.assign (.slot 40 1848) (.use (.lit (.bool true) 1848) true)],.call ⟨(.slot 5 1459),(.direct 483 "alloc::vec::impl::new"),[]⟩ 2 1⟩,
   ⟨2,[.live 6,.live 7,.assign (.slot 7 533) (.use (.copy (.slot 2 533)) true),.assign (.slot 6 1848) (.binary .le (.move (.slot 7 533)) (.lit (.uint .usize 1) 533))],.bool (.move (.slot 6 1848)) 3 4⟩,
   ⟨3,[.dead 7,.live 8,.live 9,.assign (.slot 9 22000) (.ref .twoPhase (.slot 5 1459) (.lit (.unit) 603)),.live 10,.live 11],.call ⟨(.slot 11 457),(.direct 321 "algebra::goldilocks::impl::one"),[]⟩ 6 5⟩,
   ⟨4,[.dead 7,.dead 6,.live 13,.live 14,.live 15,.assign (.slot 15 533) (.use (.copy (.slot 3 533)) true),.assign (.slot 14 1848) (.binary .ge (.move (.slot 15 533)) (.lit (.uint .usize 6) 533))],.bool (.move (.slot 14 1848)) 7 8⟩,
   ⟨6,[.live 12,.assign (.slot 12 533) (.use (.copy (.slot 2 533)) true)],.call ⟨(.slot 10 1458),(.direct 484 "snarks::packed_key_switch::canonical::protocol::folded::powers"),[(.move (.slot 11 457)),(.move (.slot 12 533))]⟩ 11 5⟩,
   ⟨7,[.dead 15,.assign (.slot 13 533) (.use (.lit (.uint .usize 6) 533) true)],.jump 12⟩,
   ⟨8,[.dead 15,.assign (.slot 13 533) (.use (.lit (.uint .usize 3) 533) true)],.jump 12⟩,
   ⟨11,[.dead 12,.dead 11],.call ⟨(.slot 8 603),(.direct 485 "alloc::vec::impl::push"),[(.move (.slot 9 22000)),(.move (.slot 10 1458))]⟩ 14 5⟩,
   ⟨12,[.dead 14,.live 16,.live 17,.assign (.slot 17 1848) (.use (.copy (.slot 4 1848)) true)],.bool (.move (.slot 17 1848)) 15 16⟩,
   ⟨14,[.dead 10,.dead 9,.dead 8,.assign (.slot 40 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 0 1459) (.use (.move (.slot 5 1459)) true),.dead 6,.assign (.slot 40 1848) (.use (.lit (.bool false) 1848) true),.dead 5,.dead 40,.dead 4,.dead 3,.dead 2,.dead 1,.dead 44,.dead 43,.dead 42,.dead 41],.ret⟩,
   ⟨15,[.live 18,.assign (.slot 18 22001) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 19,.live 20,.live 21,.live 41,.assign (.slot 41 22006) (.aggregate (.array 1335 42) [(.lit (.uint .u8 72) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 66) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 82) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 45) 1335),(.lit (.uint .u8 48) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 45) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 121) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 102) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 49) 1335),(.lit (.uint .u8 54) 1335)]),.live 42,.assign (.slot 42 97059) (.ref .shared (.slot 41 22006) (.lit (.unit) 603)),.assign (.slot 21 22009) (.use (.move (.slot 42 97059)) true),.assign (.slot 20 22008) (.ref .shared (.deref (.slot 21 22009) 22006) (.lit (.unit) 603)),.assign (.slot 19 16653) (.cast (.unsize 22008 4914 42) (.move (.slot 20 22008))),.dead 20,.live 22,.assign (.slot 22 533) (.use (.copy (.slot 13 533)) true)],.call ⟨(.slot 16 1458),(.direct 486 "helper::transcript::impl::get_vec_challenge"),[(.move (.slot 18 22001)),(.move (.slot 19 16653)),(.move (.slot 22 533))]⟩ 17 5⟩,
   ⟨16,[.live 23,.assign (.slot 23 19379) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 24,.live 25,.live 26,.live 43,.assign (.slot 43 16767) (.aggregate (.array 1335 35) [(.lit (.uint .u8 72) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 66) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 45) 1335),(.lit (.uint .u8 107) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 121) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 102) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 49) 1335),(.lit (.uint .u8 54) 1335)]),.live 44,.assign (.slot 44 97060) (.ref .shared (.slot 43 16767) (.lit (.unit) 603)),.assign (.slot 26 22012) (.use (.move (.slot 44 97060)) true),.assign (.slot 25 22011) (.ref .shared (.deref (.slot 26 22012) 16767) (.lit (.unit) 603)),.assign (.slot 24 16662) (.cast (.unsize 22011 6409 35) (.move (.slot 25 22011))),.dead 25,.live 27,.assign (.slot 27 533) (.use (.copy (.slot 13 533)) true)],.call ⟨(.slot 16 1458),(.direct 486 "helper::transcript::impl::get_vec_challenge"),[(.move (.slot 23 19379)),(.move (.slot 24 16662)),(.move (.slot 27 533))]⟩ 18 5⟩,
   ⟨17,[.dead 22,.dead 21,.dead 19,.dead 18],.jump 19⟩,
   ⟨18,[.dead 27,.dead 26,.dead 24,.dead 23],.jump 19⟩,
   ⟨19,[.dead 17,.live 28,.assign (.slot 28 533) (.use (.lit (.uint .usize 0) 533) true)],.jump 20⟩,
   ⟨20,[.live 29,.live 30,.assign (.slot 30 533) (.use (.copy (.slot 28 533)) true),.live 31,.assign (.slot 31 533) (.use (.copy (.slot 13 533)) true),.assign (.slot 29 1848) (.binary .lt (.move (.slot 30 533)) (.move (.slot 31 533)))],.bool (.move (.slot 29 1848)) 21 22⟩,
   ⟨21,[.dead 31,.dead 30,.live 32,.live 33,.assign (.slot 33 22013) (.ref .twoPhase (.slot 5 1459) (.lit (.unit) 603)),.live 34,.live 35,.live 36,.live 37,.assign (.slot 37 6833) (.ref .shared (.slot 16 1458) (.lit (.unit) 603)),.live 38,.assign (.slot 38 533) (.use (.copy (.slot 28 533)) true)],.call ⟨(.slot 36 18447),(.direct 326 "alloc::vec::impl::index"),[(.move (.slot 37 6833)),(.move (.slot 38 533))]⟩ 24 23⟩,
   ⟨22,[.dead 31,.dead 30,.dead 29,.assign (.slot 40 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 0 1459) (.use (.move (.slot 5 1459)) true),.dead 28],.drop (.slot 16 1458) 338 25 5⟩,
   ⟨24,[.assign (.slot 35 457) (.use (.copy (.deref (.slot 36 18447) 457)) true),.dead 38,.dead 37,.live 39,.assign (.slot 39 533) (.use (.copy (.slot 2 533)) true)],.call ⟨(.slot 34 1458),(.direct 484 "snarks::packed_key_switch::canonical::protocol::folded::powers"),[(.move (.slot 35 457)),(.move (.slot 39 533))]⟩ 27 23⟩,
   ⟨25,[.dead 16,.dead 13,.assign (.slot 40 1848) (.use (.lit (.bool false) 1848) true),.dead 5,.dead 40,.dead 4,.dead 3,.dead 2,.dead 1,.dead 44,.dead 43,.dead 42,.dead 41],.ret⟩,
   ⟨27,[.dead 39,.dead 35],.call ⟨(.slot 32 603),(.direct 485 "alloc::vec::impl::push"),[(.move (.slot 33 22013)),(.move (.slot 34 1458))]⟩ 28 23⟩,
   ⟨28,[.dead 34,.dead 33,.dead 36,.dead 32,.assign (.slot 28 533) (.binary .wrapAdd (.copy (.slot 28 533)) (.lit (.uint .usize 1) 533)),.dead 29],.jump 20⟩]⟩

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
  ⟨187,4,[11395,533,22772,22774,22778,11382,533,533,1848,533,533,603,22781,11381,22785,11511,22787,22800,533,22806,22807,1295,1824,1824,11381,11382,1848,1848,1295,1295,1295],
  [⟨0,[.live 0,.live 21,.live 26,.live 27,.live 28,.live 29,.live 30,.assign (.slot 27 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 26 1848) (.use (.lit (.bool false) 1848) true),.live 5,.live 6,.assign (.slot 6 533) (.use (.copy (.slot 1 533)) true)],.call ⟨(.slot 5 11382),(.direct 523 "alloc::vec::impl::with_capacity"),[(.move (.slot 6 533))]⟩ 2 1⟩,
   ⟨2,[.dead 6,.live 7,.assign (.slot 7 533) (.use (.lit (.uint .usize 0) 533) true)],.jump 3⟩,
   ⟨3,[.live 8,.live 9,.assign (.slot 9 533) (.use (.copy (.slot 7 533)) true),.live 10,.assign (.slot 10 533) (.use (.copy (.slot 1 533)) true),.assign (.slot 8 1848) (.binary .lt (.move (.slot 9 533)) (.move (.slot 10 533)))],.bool (.move (.slot 8 1848)) 4 5⟩,
   ⟨4,[.dead 10,.dead 9,.live 11,.live 12,.assign (.slot 12 22781) (.ref .twoPhase (.slot 5 11382) (.lit (.unit) 603)),.live 13,.live 14,.live 15,.live 16,.assign (.slot 16 22787) (.ref .exclusive (.deref (.slot 4 22778) 108876) (.lit (.unit) 603)),.live 17,.live 18,.assign (.slot 18 533) (.use (.copy (.slot 7 533)) true),.live 19,.assign (.slot 19 22806) (.ref .shared (.deref (.slot 2 22772) 108881) (.lit (.unit) 603)),.live 20,.assign (.slot 20 22807) (.ref .shared (.deref (.slot 3 22774) 2520) (.lit (.unit) 603)),.assign (.slot 17 22800) (.aggregate (.tuple) [(.move (.slot 18 533)),(.move (.slot 19 22806)),(.move (.slot 20 22807))])],.call ⟨(.slot 15 11511),(.trait 9 0 "core::ops::function::FnMut::call_mut"),[(.move (.slot 16 22787)),(.move (.slot 17 22800))]⟩ 7 6⟩,
   ⟨5,[.dead 10,.dead 9,.dead 8,.live 25,.assign (.slot 25 11382) (.use (.move (.slot 5 11382)) true),.assign (.slot 0 11395) (.aggregate (.data 210 (some 0)) [(.move (.slot 25 11382))]),.dead 25,.dead 7,.dead 5,.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 21,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨7,[.dead 20,.dead 19,.dead 18,.dead 17,.dead 16],.call ⟨(.slot 14 22785),(.direct 524 "core::result::impl::branch"),[(.move (.slot 15 11511))]⟩ 10 6⟩,
   ⟨10,[.assign (.slot 26 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 27 1848) (.use (.lit (.bool true) 1848) true),.dead 15,.assign (.slot 21 1295) (.discriminant (.slot 14 22785))],.switchInt (.move (.slot 21 1295)) [(0,11),(1,12)] 13⟩,
   ⟨11,[.live 24,.assign (.slot 24 11381) (.use (.move (.field (.slot 14 22785) (.adt 377 (some 0)) 0 11381)) true),.assign (.slot 13 11381) (.use (.move (.slot 24 11381)) true),.dead 24],.call ⟨(.slot 11 603),(.direct 525 "alloc::vec::impl::push"),[(.move (.slot 12 22781)),(.move (.slot 13 11381))]⟩ 15 14⟩,
   ⟨12,[.live 22,.assign (.slot 22 1824) (.use (.move (.field (.slot 14 22785) (.adt 377 (some 1)) 0 1824)) true),.live 23,.assign (.slot 23 1824) (.use (.move (.slot 22 1824)) true)],.call ⟨(.slot 0 11395),(.direct 526 "core::result::impl::from_residual"),[(.move (.slot 23 1824))]⟩ 16 14⟩,
   ⟨13,[.dead 30,.dead 29,.dead 28,.dead 27,.dead 26,.dead 21,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨15,[.dead 13,.dead 12,.assign (.slot 28 1295) (.discriminant (.slot 14 22785))],.switchInt (.move (.slot 28 1295)) [(0,17)] 17⟩,
   ⟨16,[.dead 23,.dead 22,.dead 13,.dead 12,.assign (.slot 29 1295) (.discriminant (.slot 14 22785))],.switchInt (.move (.slot 29 1295)) [(0,18)] 18⟩,
   ⟨17,[.assign (.slot 26 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 27 1848) (.use (.lit (.bool false) 1848) true),.dead 14,.dead 11,.assign (.slot 7 533) (.binary .wrapAdd (.copy (.slot 7 533)) (.lit (.uint .usize 1) 533)),.dead 8],.jump 3⟩,
   ⟨18,[.assign (.slot 26 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 27 1848) (.use (.lit (.bool false) 1848) true),.dead 14,.dead 11,.dead 8,.dead 7],.drop (.slot 5 11382) 530 19 8⟩,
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

namespace helper8
def ullbc : Body :=
  ⟨297,2,[609,26465,6546,1825,609,26466,17441,13531,1295,1824,1824,603,7050,7072,7076,6489,26468,1295,1824,1824,7050,7050,7072,7076,6491,6550,1295,1824,1824,7050,603,6493,6494,1848,1848,1848,1848,1295,1295,1295,1295,1295,1295,1295,1295,1295],
  [⟨0,[.live 0,.live 8,.live 17,.live 26,.live 31,.live 32,.live 33,.live 34,.live 35,.live 36,.live 37,.live 38,.live 39,.live 40,.live 41,.live 42,.live 43,.live 44,.live 45,.assign (.slot 36 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 35 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 34 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 33 1848) (.use (.lit (.bool false) 1848) true),.live 3,.live 4,.live 5,.assign (.slot 5 26466) (.ref .shared (.deref (.slot 1 26465) 17653) (.lit (.unit) 603)),.live 6,.live 7,.assign (.slot 7 13531) (.ref .shared (.field (.deref (.slot 2 6546) 1368) (.adt 21 none) 0 2597) (.lit (.unit) 603)),.assign (.slot 6 17441) (.ref .shared (.deref (.slot 7 13531) 2597) (.lit (.unit) 603))],.call ⟨(.slot 4 609),(.direct 659 "snarks::packed_pbs::canonical_setup::impl::validate"),[(.move (.slot 5 26466)),(.move (.slot 6 17441))]⟩ 2 1⟩,
   ⟨2,[.dead 6,.dead 5],.call ⟨(.slot 3 1825),(.direct 12 "core::result::impl::branch"),[(.move (.slot 4 609))]⟩ 4 3⟩,
   ⟨4,[.dead 4,.assign (.slot 8 1295) (.discriminant (.slot 3 1825))],.switchInt (.move (.slot 8 1295)) [(0,5),(1,6)] 7⟩,
   ⟨5,[.live 11,.assign (.slot 11 603) (.use (.copy (.field (.slot 3 1825) (.adt 35 (some 0)) 0 603)) true),.dead 11,.assign (.slot 37 1295) (.discriminant (.slot 3 1825))],.switchInt (.move (.slot 37 1295)) [(1,8)] 8⟩,
   ⟨6,[.live 9,.assign (.slot 9 1824) (.use (.move (.field (.slot 3 1825) (.adt 35 (some 1)) 0 1824)) true),.live 10,.assign (.slot 10 1824) (.use (.move (.slot 9 1824)) true)],.call ⟨(.slot 0 609),(.direct 13 "core::result::impl::from_residual"),[(.move (.slot 10 1824))]⟩ 10 9⟩,
   ⟨7,[.dead 45,.dead 44,.dead 43,.dead 42,.dead 41,.dead 40,.dead 39,.dead 38,.dead 37,.dead 36,.dead 35,.dead 34,.dead 33,.dead 32,.dead 31,.dead 26,.dead 17,.dead 8,.dead 2,.dead 1],.abort false⟩,
   ⟨8,[.dead 7,.dead 3,.live 12,.live 13,.live 14,.live 15,.assign (.slot 31 6493) (.use (.copy (.field (.deref (.slot 1 26465) 17653) (.adt 282 none) 0 6500)) false),.assign (.slot 15 6489) (.ref .shared (.deref (.slot 31 6493) 0) (.lit (.unit) 603)),.live 16,.assign (.slot 16 26468) (.ref .shared (.deref (.slot 2 6546) 1368) (.lit (.unit) 603))],.call ⟨(.slot 14 7076),(.direct 660 "snarks::packed_pbs::canonical_setup::br_oracles"),[(.move (.slot 15 6489)),(.move (.slot 16 26468))]⟩ 12 11⟩,
   ⟨10,[.dead 10,.dead 9,.assign (.slot 42 1295) (.discriminant (.slot 3 1825))],.switchInt (.move (.slot 42 1295)) [(1,13)] 13⟩,
   ⟨12,[.dead 16,.dead 15],.call ⟨(.slot 13 7072),(.direct 102 "core::result::impl::branch"),[(.move (.slot 14 7076))]⟩ 14 3⟩,
   ⟨13,[.dead 7,.dead 3,.dead 45,.dead 44,.dead 43,.dead 42,.dead 41,.dead 40,.dead 39,.dead 38,.dead 37,.dead 36,.dead 35,.dead 34,.dead 33,.dead 32,.dead 31,.dead 26,.dead 17,.dead 8,.dead 2,.dead 1],.ret⟩,
   ⟨14,[.assign (.slot 35 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 36 1848) (.use (.lit (.bool true) 1848) true),.dead 14,.assign (.slot 17 1295) (.discriminant (.slot 13 7072))],.switchInt (.move (.slot 17 1295)) [(0,15),(1,16)] 7⟩,
   ⟨15,[.live 20,.assign (.slot 20 7050) (.use (.move (.field (.slot 13 7072) (.adt 137 (some 0)) 0 7050)) true),.assign (.slot 12 7050) (.use (.move (.slot 20 7050)) true),.dead 20],.drop (.slot 12 7050) 348 17 18⟩,
   ⟨16,[.live 18,.assign (.slot 18 1824) (.use (.move (.field (.slot 13 7072) (.adt 137 (some 1)) 0 1824)) true),.live 19,.assign (.slot 19 1824) (.use (.move (.slot 18 1824)) true)],.call ⟨(.slot 0 609),(.direct 13 "core::result::impl::from_residual"),[(.move (.slot 19 1824))]⟩ 19 18⟩,
   ⟨17,[.assign (.slot 38 1295) (.discriminant (.slot 13 7072))],.switchInt (.move (.slot 38 1295)) [(0,20)] 20⟩,
   ⟨19,[.dead 19,.dead 18,.assign (.slot 41 1295) (.discriminant (.slot 13 7072))],.switchInt (.move (.slot 41 1295)) [(0,21)] 21⟩,
   ⟨20,[.assign (.slot 35 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 36 1848) (.use (.lit (.bool false) 1848) true),.dead 13,.dead 12,.live 21,.live 22,.live 23,.live 24,.assign (.slot 32 6494) (.use (.copy (.field (.deref (.slot 1 26465) 17653) (.adt 282 none) 2 6505)) false),.assign (.slot 24 6491) (.ref .shared (.deref (.slot 32 6494) 0) (.lit (.unit) 603)),.live 25,.assign (.slot 25 6550) (.ref .shared (.deref (.slot 2 6546) 1368) (.lit (.unit) 603))],.call ⟨(.slot 23 7076),(.direct 661 "snarks::packed_pbs::canonical_setup::ks_oracles"),[(.move (.slot 24 6491)),(.move (.slot 25 6550))]⟩ 23 22⟩,
   ⟨21,[.assign (.slot 35 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 36 1848) (.use (.lit (.bool false) 1848) true),.dead 13,.dead 12,.dead 45,.dead 44,.dead 43,.dead 42,.dead 41,.dead 40,.dead 39,.dead 38,.dead 37,.dead 36,.dead 35,.dead 34,.dead 33,.dead 32,.dead 31,.dead 26,.dead 17,.dead 8,.dead 2,.dead 1],.ret⟩,
   ⟨23,[.dead 25,.dead 24],.call ⟨(.slot 22 7072),(.direct 102 "core::result::impl::branch"),[(.move (.slot 23 7076))]⟩ 24 3⟩,
   ⟨24,[.assign (.slot 33 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 34 1848) (.use (.lit (.bool true) 1848) true),.dead 23,.assign (.slot 26 1295) (.discriminant (.slot 22 7072))],.switchInt (.move (.slot 26 1295)) [(0,25),(1,26)] 7⟩,
   ⟨25,[.live 29,.assign (.slot 29 7050) (.use (.move (.field (.slot 22 7072) (.adt 137 (some 0)) 0 7050)) true),.assign (.slot 21 7050) (.use (.move (.slot 29 7050)) true),.dead 29],.drop (.slot 21 7050) 348 27 28⟩,
   ⟨26,[.live 27,.assign (.slot 27 1824) (.use (.move (.field (.slot 22 7072) (.adt 137 (some 1)) 0 1824)) true),.live 28,.assign (.slot 28 1824) (.use (.move (.slot 27 1824)) true)],.call ⟨(.slot 0 609),(.direct 13 "core::result::impl::from_residual"),[(.move (.slot 28 1824))]⟩ 29 28⟩,
   ⟨27,[.assign (.slot 39 1295) (.discriminant (.slot 22 7072))],.switchInt (.move (.slot 39 1295)) [(0,30)] 30⟩,
   ⟨29,[.dead 28,.dead 27,.assign (.slot 40 1295) (.discriminant (.slot 22 7072))],.switchInt (.move (.slot 40 1295)) [(0,31)] 31⟩,
   ⟨30,[.assign (.slot 33 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 34 1848) (.use (.lit (.bool false) 1848) true),.dead 22,.dead 21,.live 30,.assign (.slot 30 603) (.aggregate (.tuple) []),.assign (.slot 0 609) (.aggregate (.data 9 (some 0)) [(.move (.slot 30 603))]),.dead 30,.dead 45,.dead 44,.dead 43,.dead 42,.dead 41,.dead 40,.dead 39,.dead 38,.dead 37,.dead 36,.dead 35,.dead 34,.dead 33,.dead 32,.dead 31,.dead 26,.dead 17,.dead 8,.dead 2,.dead 1],.ret⟩,
   ⟨31,[.assign (.slot 33 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 34 1848) (.use (.lit (.bool false) 1848) true),.dead 22,.dead 21,.dead 45,.dead 44,.dead 43,.dead 42,.dead 41,.dead 40,.dead 39,.dead 38,.dead 37,.dead 36,.dead 35,.dead 34,.dead 33,.dead 32,.dead 31,.dead 26,.dead 17,.dead 8,.dead 2,.dead 1],.ret⟩]⟩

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
end helper8

namespace paramContexts
def ullbc : Body :=
  ⟨339,1,[18623,27622,3189,533,18631,27634,27636,27634,27645,27648,27649,1295,27651,603,27654,393,27667,17543,6500,1295,27666,27666,393,3189,6502,1848,1295,1295,1295],
  [⟨0,[.live 0,.live 11,.live 19,.live 24,.live 25,.live 26,.live 27,.live 28,.assign (.slot 25 1848) (.use (.lit (.bool false) 1848) true),.live 2,.live 3,.live 4,.assign (.slot 4 18631) (.ref .shared (.deref (.slot 1 27622) 109023) (.copy (.metadata (.slot 1 27622) 533)))],.call ⟨(.slot 3 533),(.direct 720 "core::slice::impl::len"),[(.move (.slot 4 18631))]⟩ 2 1⟩,
   ⟨2,[.dead 4],.call ⟨(.slot 2 3189),(.direct 721 "alloc::vec::impl::with_capacity"),[(.move (.slot 3 533))]⟩ 4 3⟩,
   ⟨4,[.dead 3,.live 5,.live 6,.assign (.slot 6 27636) (.use (.copy (.slot 1 27622)) true)],.call ⟨(.slot 5 27634),(.direct 722 "core::slice::iter::impl::into_iter"),[(.move (.slot 6 27636))]⟩ 6 5⟩,
   ⟨6,[.dead 6,.live 7,.assign (.slot 7 27634) (.use (.move (.slot 5 27634)) true)],.jump 9⟩,
   ⟨9,[.live 8,.live 9,.live 10,.assign (.slot 10 27649) (.ref .exclusive (.slot 7 27634) (.lit (.unit) 603)),.assign (.slot 9 27648) (.ref .twoPhase (.deref (.slot 10 27649) 27634) (.lit (.unit) 603))],.call ⟨(.slot 8 27645),(.direct 723 "core::slice::iter::impl::next"),[(.move (.slot 9 27648))]⟩ 10 5⟩,
   ⟨10,[.dead 9,.assign (.slot 11 1295) (.discriminant (.slot 8 27645))],.switchInt (.move (.slot 11 1295)) [(0,11),(1,12)] 13⟩,
   ⟨11,[.dead 10,.dead 8,.dead 7,.dead 5,.live 23,.assign (.slot 23 3189) (.use (.move (.slot 2 3189)) true),.assign (.slot 0 18623) (.aggregate (.data 300 (some 0)) [(.move (.slot 23 3189))]),.dead 23,.dead 2,.dead 28,.dead 27,.dead 26,.dead 25,.dead 24,.dead 19,.dead 11,.dead 1],.ret⟩,
   ⟨12,[.live 12,.assign (.slot 12 27651) (.use (.copy (.field (.slot 8 27645) (.adt 484 (some 1)) 0 109024)) true),.live 13,.live 14,.assign (.slot 14 27654) (.ref .twoPhase (.slot 2 3189) (.lit (.unit) 603)),.live 15,.live 16,.live 17,.live 18,.assign (.slot 24 6502) (.use (.copy (.deref (.slot 12 27651) 6511)) false),.assign (.slot 18 6500) (.ref .shared (.deref (.slot 24 6502) 0) (.lit (.unit) 603))],.call ⟨(.slot 17 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 18 6500))]⟩ 14 5⟩,
   ⟨13,[.dead 28,.dead 27,.dead 26,.dead 25,.dead 24,.dead 19,.dead 11,.dead 1],.abort false⟩,
   ⟨14,[.dead 18],.call ⟨(.slot 16 27667),(.direct 724 "core::result::impl::branch"),[(.move (.slot 17 17543))]⟩ 15 5⟩,
   ⟨15,[.assign (.slot 25 1848) (.use (.lit (.bool true) 1848) true),.dead 17,.assign (.slot 19 1295) (.discriminant (.slot 16 27667))],.switchInt (.move (.slot 19 1295)) [(0,16),(1,17)] 13⟩,
   ⟨16,[.live 22,.assign (.slot 22 393) (.use (.copy (.field (.slot 16 27667) (.adt 485 (some 0)) 0 393)) true),.assign (.slot 15 393) (.use (.copy (.slot 22 393)) true),.dead 22],.call ⟨(.slot 13 603),(.direct 725 "alloc::vec::impl::push"),[(.move (.slot 14 27654)),(.move (.slot 15 393))]⟩ 19 18⟩,
   ⟨17,[.live 20,.assign (.slot 20 27666) (.use (.move (.field (.slot 16 27667) (.adt 485 (some 1)) 0 27666)) true),.live 21,.assign (.slot 21 27666) (.use (.move (.slot 20 27666)) true)],.call ⟨(.slot 0 18623),(.direct 726 "core::result::impl::from_residual"),[(.move (.slot 21 27666))]⟩ 20 18⟩,
   ⟨19,[.dead 15,.dead 14,.assign (.slot 26 1295) (.discriminant (.slot 16 27667))],.switchInt (.move (.slot 26 1295)) [(1,21)] 21⟩,
   ⟨20,[.dead 21,.dead 20,.dead 15,.dead 14,.assign (.slot 27 1295) (.discriminant (.slot 16 27667))],.switchInt (.move (.slot 27 1295)) [(1,22)] 22⟩,
   ⟨21,[.assign (.slot 25 1848) (.use (.lit (.bool false) 1848) true),.dead 16,.dead 13,.dead 12,.dead 10,.dead 8],.jump 9⟩,
   ⟨22,[.assign (.slot 25 1848) (.use (.lit (.bool false) 1848) true),.dead 16,.dead 13,.dead 12,.dead 10,.dead 8,.dead 7,.dead 5],.drop (.slot 2 3189) 1235 23 7⟩,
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
  ⟨364,5,[18314,6378,18328,6485,6486,19440,18310,18314,28452,1295,18309,18309,603,1848,20208,1848,533,28453,533,18327,6880,28454,1295,18309,18309,533,6879,15527,6396,6496,533,533,1848,533,6497,533,18327,6880,7779,533,6498,533,3061,28458,28462,28466,533,28475,1295,18309,18309,3061,28484,1295,18309,18309,533,533,18327,6880,7779,3061,28458,28462,28488,533,1295,18309,18309,3061,28497,1295,18309,18309,533,1848,533,6500,1848,533,1848,533,1848,1848,533,19452,533,1848,533,6503,533,1848,533,6504,1848,533,6505,533,1848,533,6506,533,1848,533,6507,533,6508,1848,28500,28044,28501,28516,28518,17591,6879,26628,28519,28534,28543,28547,28551,28552,1295,18309,18309,28534,603,28553,28554,28556,28557,28573,28576,28578,28579,1624,28581,3933,393,28585,28589,17543,18188,1295,18309,18309,393,393,28585,28589,17543,18649,1295,18309,18309,393,28534,603,1848,1848,1848,1848,1848,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,10856,97249],
  [⟨0,[.live 0,.live 9,.live 22,.live 31,.live 32,.live 48,.live 53,.live 66,.live 71,.live 122,.live 143,.live 152,.live 158,.live 159,.live 160,.live 161,.live 162,.live 163,.live 164,.live 165,.live 166,.live 167,.live 168,.live 169,.live 170,.live 171,.live 172,.live 173,.live 174,.live 175,.live 176,.live 177,.live 178,.live 179,.live 180,.live 181,.live 182,.live 183,.live 184,.live 185,.live 186,.live 187,.live 188,.live 189,.live 190,.assign (.slot 162 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 160 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 159 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 158 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 161 1848) (.use (.lit (.bool false) 1848) true),.live 6,.live 7,.live 8,.assign (.slot 8 28452) (.ref .shared (.deref (.slot 2 18328) 6844) (.lit (.unit) 603))],.call ⟨(.slot 7 18314),(.direct 310 "snarks::packed_decomposition::impl::validate"),[(.move (.slot 8 28452))]⟩ 2 1⟩,
   ⟨2,[.dead 8],.call ⟨(.slot 6 18310),(.direct 311 "core::result::impl::branch"),[(.move (.slot 7 18314))]⟩ 4 3⟩,
   ⟨4,[.dead 7,.assign (.slot 9 1295) (.discriminant (.slot 6 18310))],.switchInt (.move (.slot 9 1295)) [(0,5),(1,6)] 7⟩,
   ⟨5,[.live 12,.assign (.slot 12 603) (.use (.copy (.field (.slot 6 18310) (.adt 288 (some 0)) 0 603)) true),.dead 12,.assign (.slot 163 1295) (.discriminant (.slot 6 18310))],.switchInt (.move (.slot 163 1295)) [(1,8)] 8⟩,
   ⟨6,[.live 10,.assign (.slot 10 18309) (.use (.move (.field (.slot 6 18310) (.adt 288 (some 1)) 0 18309)) true),.live 11,.assign (.slot 11 18309) (.use (.move (.slot 10 18309)) true)],.call ⟨(.slot 0 18314),(.direct 681 "core::result::impl::from_residual"),[(.move (.slot 11 18309))]⟩ 10 9⟩,
   ⟨7,[.dead 190,.dead 189,.dead 188,.dead 187,.dead 186,.dead 185,.dead 184,.dead 183,.dead 182,.dead 181,.dead 180,.dead 179,.dead 178,.dead 177,.dead 176,.dead 175,.dead 174,.dead 173,.dead 172,.dead 171,.dead 170,.dead 169,.dead 168,.dead 167,.dead 166,.dead 165,.dead 164,.dead 163,.dead 162,.dead 161,.dead 160,.dead 159,.dead 158,.dead 152,.dead 143,.dead 122,.dead 71,.dead 66,.dead 53,.dead 48,.dead 32,.dead 31,.dead 22,.dead 9,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 192,.dead 191],.abort false⟩,
   ⟨8,[.dead 6,.live 13,.live 14,.assign (.slot 14 20208) (.ref .shared (.deref (.slot 5 19440) 7566) (.copy (.metadata (.slot 5 19440) 533)))],.call ⟨(.slot 13 1848),(.direct 736 "core::slice::impl::is_empty"),[(.move (.slot 14 20208))]⟩ 12 11⟩,
   ⟨10,[.dead 11,.dead 10,.assign (.slot 181 1295) (.discriminant (.slot 6 18310))],.switchInt (.move (.slot 181 1295)) [(1,13)] 13⟩,
   ⟨12,[],.bool (.move (.slot 13 1848)) 14 15⟩,
   ⟨13,[.dead 6,.dead 190,.dead 189,.dead 188,.dead 187,.dead 186,.dead 185,.dead 184,.dead 183,.dead 182,.dead 181,.dead 180,.dead 179,.dead 178,.dead 177,.dead 176,.dead 175,.dead 174,.dead 173,.dead 172,.dead 171,.dead 170,.dead 169,.dead 168,.dead 167,.dead 166,.dead 165,.dead 164,.dead 163,.dead 162,.dead 161,.dead 160,.dead 159,.dead 158,.dead 152,.dead 143,.dead 122,.dead 71,.dead 66,.dead 53,.dead 48,.dead 32,.dead 31,.dead 22,.dead 9,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 192,.dead 191],.ret⟩,
   ⟨14,[.dead 14],.jump 16⟩,
   ⟨15,[.dead 14,.live 15,.live 16,.live 17,.assign (.slot 17 28453) (.ref .shared (.deref (.slot 5 19440) 7566) (.copy (.metadata (.slot 5 19440) 533)))],.call ⟨(.slot 16 533),(.direct 399 "core::slice::impl::len"),[(.move (.slot 17 28453))]⟩ 18 17⟩,
   ⟨16,[.live 26,.live 27,.live 28,.assign (.slot 28 6396) (.use (.lit (.text "virtual canonical digit count") 21986) true),.assign (.slot 27 15527) (.ref .shared (.deref (.slot 28 6396) 1340) (.copy (.metadata (.slot 28 6396) 533)))],.call ⟨(.slot 26 6879),(.direct 318 "snarks::packed_decomposition::error"),[(.move (.slot 27 15527))]⟩ 20 19⟩,
   ⟨18,[.dead 17,.live 18,.live 19,.live 20,.live 21,.assign (.slot 21 28454) (.ref .shared (.deref (.slot 2 18328) 6844) (.lit (.unit) 603))],.call ⟨(.slot 20 6880),(.direct 80 "snarks::packed_decomposition::impl::num_digits"),[(.move (.slot 21 28454))]⟩ 22 21⟩,
   ⟨20,[.dead 27,.assign (.slot 0 18314) (.aggregate (.data 290 (some 1)) [(.move (.slot 26 6879))]),.dead 26,.dead 28],.jump 23⟩,
   ⟨22,[.dead 21],.call ⟨(.slot 19 18327),(.direct 315 "core::result::impl::branch"),[(.move (.slot 20 6880))]⟩ 24 3⟩,
   ⟨23,[.dead 15,.dead 13,.dead 190,.dead 189,.dead 188,.dead 187,.dead 186,.dead 185,.dead 184,.dead 183,.dead 182,.dead 181,.dead 180,.dead 179,.dead 178,.dead 177,.dead 176,.dead 175,.dead 174,.dead 173,.dead 172,.dead 171,.dead 170,.dead 169,.dead 168,.dead 167,.dead 166,.dead 165,.dead 164,.dead 163,.dead 162,.dead 161,.dead 160,.dead 159,.dead 158,.dead 152,.dead 143,.dead 122,.dead 71,.dead 66,.dead 53,.dead 48,.dead 32,.dead 31,.dead 22,.dead 9,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 192,.dead 191],.ret⟩,
   ⟨24,[.dead 20,.assign (.slot 22 1295) (.discriminant (.slot 19 18327))],.switchInt (.move (.slot 22 1295)) [(0,25),(1,26)] 7⟩,
   ⟨25,[.live 25,.assign (.slot 25 533) (.use (.copy (.field (.slot 19 18327) (.adt 293 (some 0)) 0 533)) true),.assign (.slot 18 533) (.use (.copy (.slot 25 533)) true),.dead 25,.assign (.slot 15 1848) (.binary .ne (.move (.slot 16 533)) (.move (.slot 18 533)))],.bool (.move (.slot 15 1848)) 27 28⟩,
   ⟨26,[.live 23,.assign (.slot 23 18309) (.use (.move (.field (.slot 19 18327) (.adt 293 (some 1)) 0 18309)) true),.live 24,.assign (.slot 24 18309) (.use (.move (.slot 23 18309)) true)],.call ⟨(.slot 0 18314),(.direct 681 "core::result::impl::from_residual"),[(.move (.slot 24 18309))]⟩ 30 29⟩,
   ⟨27,[.assign (.slot 164 1295) (.discriminant (.slot 19 18327))],.switchInt (.move (.slot 164 1295)) [(1,31)] 31⟩,
   ⟨28,[.assign (.slot 165 1295) (.discriminant (.slot 19 18327))],.switchInt (.move (.slot 165 1295)) [(1,32)] 32⟩,
   ⟨30,[.dead 24,.dead 23,.assign (.slot 180 1295) (.discriminant (.slot 19 18327))],.switchInt (.move (.slot 180 1295)) [(1,33)] 33⟩,
   ⟨31,[.dead 19,.dead 18,.dead 16],.jump 16⟩,
   ⟨32,[.dead 19,.dead 18,.dead 16,.dead 15,.dead 13,.live 29,.live 30,.assign (.slot 30 533) (.use (.lit (.uint .usize 0) 533) true),.assign (.slot 31 533) (.use (.copy (.metadata (.slot 5 19440) 533)) false),.assign (.slot 32 1848) (.binary .lt (.copy (.slot 30 533)) (.copy (.slot 31 533)))],.check (.move (.slot 32 1848)) true (.bounds (.move (.slot 36 533)) (.copy (.slot 35 533))) 35 34⟩,
   ⟨33,[.dead 19,.dead 18,.dead 16],.jump 23⟩,
   ⟨35,[.assign (.slot 29 6496) (.use (.copy (.field (.index (.deref (.slot 5 19440) 7566) (.copy 30 533) 7049) (.adt 136 none) 0 17629)) true),.dead 30,.live 33,.live 34,.assign (.slot 34 6497) (.ref .shared (.deref (.slot 29 6496) 0) (.lit (.unit) 603))],.call ⟨(.slot 33 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 34 6497))]⟩ 37 36⟩,
   ⟨37,[.dead 34,.live 35,.live 36,.live 37,.live 38,.live 39,.live 40,.assign (.slot 40 6498) (.ref .shared (.deref (.slot 29 6496) 0) (.lit (.unit) 603))],.call ⟨(.slot 39 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 40 6498))]⟩ 39 38⟩,
   ⟨39,[.dead 40,.live 41,.live 42,.live 43,.live 44,.live 45,.live 46,.assign (.slot 46 533) (.use (.copy (.slot 33 533)) true)],.call ⟨(.slot 45 28466),(.direct 759 "core::num::impl::checked_ilog2"),[(.move (.slot 46 533))]⟩ 41 40⟩,
   ⟨41,[.dead 46,.live 47,.assign (.slot 47 28475) (.aggregate (.data 505 none) [])],.call ⟨(.slot 44 28462),(.direct 760 "core::option::impl::ok_or_else"),[(.move (.slot 45 28466)),(.move (.slot 47 28475))]⟩ 43 42⟩,
   ⟨43,[.dead 47,.dead 45],.call ⟨(.slot 43 28458),(.direct 761 "core::result::impl::branch"),[(.move (.slot 44 28462))]⟩ 44 3⟩,
   ⟨44,[.assign (.slot 160 1848) (.use (.lit (.bool true) 1848) true),.dead 44,.assign (.slot 48 1295) (.discriminant (.slot 43 28458))],.switchInt (.move (.slot 48 1295)) [(0,45),(1,46)] 7⟩,
   ⟨45,[.live 51,.assign (.slot 51 3061) (.use (.copy (.field (.slot 43 28458) (.adt 502 (some 0)) 0 3061)) true),.assign (.slot 42 3061) (.use (.copy (.slot 51 3061)) true),.dead 51,.assign (.slot 41 533) (.cast (.scalar .u32 .usize) (.move (.slot 42 3061))),.dead 42],.call ⟨(.slot 38 7779),(.direct 762 "core::num::impl::checked_add"),[(.move (.slot 39 533)),(.move (.slot 41 533))]⟩ 48 47⟩,
   ⟨46,[.live 49,.assign (.slot 49 18309) (.use (.move (.field (.slot 43 28458) (.adt 502 (some 1)) 0 18309)) true),.live 50,.assign (.slot 50 18309) (.use (.move (.slot 49 18309)) true)],.call ⟨(.slot 0 18314),(.direct 681 "core::result::impl::from_residual"),[(.move (.slot 50 18309))]⟩ 49 47⟩,
   ⟨48,[.dead 41,.dead 39,.live 52,.assign (.slot 52 28484) (.aggregate (.data 506 none) [])],.call ⟨(.slot 37 6880),(.direct 763 "core::option::impl::ok_or_else"),[(.move (.slot 38 7779)),(.move (.slot 52 28484))]⟩ 50 47⟩,
   ⟨49,[.dead 50,.dead 49,.dead 42,.dead 41,.dead 39,.dead 38,.dead 37],.jump 51⟩,
   ⟨50,[.dead 52,.dead 38],.call ⟨(.slot 36 18327),(.direct 315 "core::result::impl::branch"),[(.move (.slot 37 6880))]⟩ 52 47⟩,
   ⟨51,[.assign (.slot 179 1295) (.discriminant (.slot 43 28458))],.switchInt (.move (.slot 179 1295)) [(1,53)] 53⟩,
   ⟨52,[.dead 37,.assign (.slot 53 1295) (.discriminant (.slot 36 18327))],.switchInt (.move (.slot 53 1295)) [(0,54),(1,55)] 7⟩,
   ⟨53,[.assign (.slot 160 1848) (.use (.lit (.bool false) 1848) true),.dead 43,.dead 36],.jump 56⟩,
   ⟨54,[.live 56,.assign (.slot 56 533) (.use (.copy (.field (.slot 36 18327) (.adt 293 (some 0)) 0 533)) true),.assign (.slot 35 533) (.use (.copy (.slot 56 533)) true),.dead 56,.assign (.slot 166 1295) (.discriminant (.slot 36 18327))],.switchInt (.move (.slot 166 1295)) [(1,57)] 57⟩,
   ⟨55,[.live 54,.assign (.slot 54 18309) (.use (.move (.field (.slot 36 18327) (.adt 293 (some 1)) 0 18309)) true),.live 55,.assign (.slot 55 18309) (.use (.move (.slot 54 18309)) true)],.call ⟨(.slot 0 18314),(.direct 681 "core::result::impl::from_residual"),[(.move (.slot 55 18309))]⟩ 59 58⟩,
   ⟨56,[.dead 35,.dead 33,.dead 29,.dead 190,.dead 189,.dead 188,.dead 187,.dead 186,.dead 185,.dead 184,.dead 183,.dead 182,.dead 181,.dead 180,.dead 179,.dead 178,.dead 177,.dead 176,.dead 175,.dead 174,.dead 173,.dead 172,.dead 171,.dead 170,.dead 169,.dead 168,.dead 167,.dead 166,.dead 165,.dead 164,.dead 163,.dead 162,.dead 161,.dead 160,.dead 159,.dead 158,.dead 152,.dead 143,.dead 122,.dead 71,.dead 66,.dead 53,.dead 48,.dead 32,.dead 31,.dead 22,.dead 9,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 192,.dead 191],.ret⟩,
   ⟨57,[.assign (.slot 167 1295) (.discriminant (.slot 43 28458))],.switchInt (.move (.slot 167 1295)) [(1,60)] 60⟩,
   ⟨59,[.dead 55,.dead 54,.assign (.slot 178 1295) (.discriminant (.slot 36 18327))],.switchInt (.move (.slot 178 1295)) [(1,51)] 51⟩,
   ⟨60,[.assign (.slot 160 1848) (.use (.lit (.bool false) 1848) true),.dead 43,.dead 36,.live 57,.live 58,.live 59,.live 60,.live 61,.live 62,.live 63,.live 64,.live 65,.assign (.slot 65 533) (.use (.copy (.slot 35 533)) true)],.call ⟨(.slot 64 28488),(.direct 764 "core::convert::num::ptr_try_from_impls::impl::try_from"),[(.move (.slot 65 533))]⟩ 62 61⟩,
   ⟨62,[.dead 65],.call ⟨(.slot 63 28462),(.direct 765 "core::result::impl::map_err"),[(.move (.slot 64 28488)),(.lit (.function 766) 28641)]⟩ 64 63⟩,
   ⟨64,[.dead 64],.call ⟨(.slot 62 28458),(.direct 761 "core::result::impl::branch"),[(.move (.slot 63 28462))]⟩ 65 3⟩,
   ⟨65,[.assign (.slot 159 1848) (.use (.lit (.bool true) 1848) true),.dead 63,.assign (.slot 66 1295) (.discriminant (.slot 62 28458))],.switchInt (.move (.slot 66 1295)) [(0,66),(1,67)] 7⟩,
   ⟨66,[.live 69,.assign (.slot 69 3061) (.use (.copy (.field (.slot 62 28458) (.adt 502 (some 0)) 0 3061)) true),.assign (.slot 61 3061) (.use (.copy (.slot 69 3061)) true),.dead 69],.call ⟨(.slot 60 7779),(.direct 319 "core::num::impl::checked_shl"),[(.lit (.uint .usize 1) 533),(.move (.slot 61 3061))]⟩ 69 68⟩,
   ⟨67,[.live 67,.assign (.slot 67 18309) (.use (.move (.field (.slot 62 28458) (.adt 502 (some 1)) 0 18309)) true),.live 68,.assign (.slot 68 18309) (.use (.move (.slot 67 18309)) true)],.call ⟨(.slot 0 18314),(.direct 681 "core::result::impl::from_residual"),[(.move (.slot 68 18309))]⟩ 70 68⟩,
   ⟨69,[.dead 61,.live 70,.assign (.slot 70 28497) (.aggregate (.data 508 none) [])],.call ⟨(.slot 59 6880),(.direct 767 "core::option::impl::ok_or_else"),[(.move (.slot 60 7779)),(.move (.slot 70 28497))]⟩ 71 68⟩,
   ⟨70,[.dead 68,.dead 67,.dead 61,.dead 60,.dead 59],.jump 72⟩,
   ⟨71,[.dead 70,.dead 60],.call ⟨(.slot 58 18327),(.direct 315 "core::result::impl::branch"),[(.move (.slot 59 6880))]⟩ 73 68⟩,
   ⟨72,[.assign (.slot 177 1295) (.discriminant (.slot 62 28458))],.switchInt (.move (.slot 177 1295)) [(1,74)] 74⟩,
   ⟨73,[.dead 59,.assign (.slot 71 1295) (.discriminant (.slot 58 18327))],.switchInt (.move (.slot 71 1295)) [(0,75),(1,76)] 7⟩,
   ⟨74,[.assign (.slot 159 1848) (.use (.lit (.bool false) 1848) true),.dead 62,.dead 58],.jump 77⟩,
   ⟨75,[.live 74,.assign (.slot 74 533) (.use (.copy (.field (.slot 58 18327) (.adt 293 (some 0)) 0 533)) true),.assign (.slot 57 533) (.use (.copy (.slot 74 533)) true),.dead 74,.assign (.slot 168 1295) (.discriminant (.slot 58 18327))],.switchInt (.move (.slot 168 1295)) [(1,78)] 78⟩,
   ⟨76,[.live 72,.assign (.slot 72 18309) (.use (.move (.field (.slot 58 18327) (.adt 293 (some 1)) 0 18309)) true),.live 73,.assign (.slot 73 18309) (.use (.move (.slot 72 18309)) true)],.call ⟨(.slot 0 18314),(.direct 681 "core::result::impl::from_residual"),[(.move (.slot 73 18309))]⟩ 80 79⟩,
   ⟨77,[.dead 57],.jump 56⟩,
   ⟨78,[.assign (.slot 169 1295) (.discriminant (.slot 62 28458))],.switchInt (.move (.slot 169 1295)) [(1,81)] 81⟩,
   ⟨80,[.dead 73,.dead 72,.assign (.slot 176 1295) (.discriminant (.slot 58 18327))],.switchInt (.move (.slot 176 1295)) [(1,72)] 72⟩,
   ⟨81,[.assign (.slot 159 1848) (.use (.lit (.bool false) 1848) true),.dead 62,.dead 58,.live 75,.live 76,.live 77,.assign (.slot 77 6500) (.ref .shared (.deref (.slot 29 6496) 0) (.lit (.unit) 603))],.call ⟨(.slot 76 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 77 6500))]⟩ 83 82⟩,
   ⟨83,[.dead 77,.assign (.slot 75 1848) (.binary .eq (.move (.slot 76 533)) (.lit (.uint .usize 0) 533))],.bool (.move (.slot 75 1848)) 84 85⟩,
   ⟨84,[.dead 76],.jump 86⟩,
   ⟨85,[.dead 76,.live 78,.live 79,.assign (.slot 79 533) (.use (.copy (.slot 33 533)) true)],.call ⟨(.slot 78 1848),(.direct 378 "core::num::impl::is_power_of_two"),[(.move (.slot 79 533))]⟩ 88 87⟩,
   ⟨86,[.live 114,.live 115,.live 116,.assign (.slot 116 28519) (.use (.lit (.text "virtual digit/borrow/helper dimensions") 26646) true),.assign (.slot 115 26628) (.ref .shared (.deref (.slot 116 28519) 1340) (.copy (.metadata (.slot 116 28519) 533)))],.call ⟨(.slot 114 6879),(.direct 318 "snarks::packed_decomposition::error"),[(.move (.slot 115 26628))]⟩ 90 89⟩,
   ⟨88,[],.bool (.move (.slot 78 1848)) 91 92⟩,
   ⟨90,[.dead 115,.assign (.slot 0 18314) (.aggregate (.data 290 (some 1)) [(.move (.slot 114 6879))]),.dead 114,.dead 116,.dead 107,.dead 102,.dead 98,.dead 94,.dead 91,.dead 87,.dead 83,.dead 82,.dead 80,.dead 78,.dead 75],.jump 77⟩,
   ⟨91,[.dead 79,.live 80,.live 81,.assign (.slot 81 533) (.use (.copy (.slot 33 533)) true),.assign (.slot 80 1848) (.binary .lt (.move (.slot 81 533)) (.copy (.global 5 533)))],.bool (.move (.slot 80 1848)) 93 94⟩,
   ⟨92,[.dead 79],.jump 86⟩,
   ⟨93,[.dead 81],.jump 86⟩,
   ⟨94,[.dead 81,.live 82,.assign (.slot 82 1848) (.binary .eq (.copy (.global 5 533)) (.lit (.uint .usize 0) 533))],.bool (.move (.slot 82 1848)) 86 95⟩,
   ⟨95,[.live 83,.live 84,.live 85,.assign (.slot 85 19452) (.ref .shared (.deref (.slot 2 18328) 6844) (.lit (.unit) 603))],.call ⟨(.slot 84 533),(.direct 768 "snarks::packed_decomposition::impl::logical_len"),[(.move (.slot 85 19452))]⟩ 97 96⟩,
   ⟨97,[.dead 85,.live 86,.assign (.slot 86 533) (.use (.copy (.slot 57 533)) true),.assign (.slot 83 1848) (.binary .gt (.move (.slot 84 533)) (.move (.slot 86 533)))],.bool (.move (.slot 83 1848)) 98 99⟩,
   ⟨98,[.dead 86,.dead 84],.jump 86⟩,
   ⟨99,[.dead 86,.dead 84,.live 87,.live 88,.live 89,.assign (.slot 89 6503) (.ref .shared (.deref (.slot 4 6486) 0) (.lit (.unit) 603))],.call ⟨(.slot 88 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 89 6503))]⟩ 101 100⟩,
   ⟨101,[.dead 89,.live 90,.assign (.slot 90 533) (.use (.copy (.slot 33 533)) true),.assign (.slot 87 1848) (.binary .ne (.move (.slot 88 533)) (.move (.slot 90 533)))],.bool (.move (.slot 87 1848)) 102 103⟩,
   ⟨102,[.dead 90,.dead 88,.live 91,.live 92,.live 93,.assign (.slot 93 6504) (.ref .shared (.deref (.slot 4 6486) 0) (.lit (.unit) 603))],.call ⟨(.slot 92 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 93 6504))]⟩ 105 104⟩,
   ⟨103,[.dead 90,.dead 88],.jump 106⟩,
   ⟨105,[.dead 93,.assign (.slot 91 1848) (.binary .ne (.move (.slot 92 533)) (.copy (.global 5 533)))],.bool (.move (.slot 91 1848)) 107 108⟩,
   ⟨106,[.live 94,.live 95,.live 96,.assign (.slot 96 6505) (.ref .shared (.deref (.slot 4 6486) 0) (.lit (.unit) 603))],.call ⟨(.slot 95 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 96 6505))]⟩ 110 109⟩,
   ⟨107,[.dead 92],.jump 86⟩,
   ⟨108,[.dead 92],.jump 106⟩,
   ⟨110,[.dead 96,.live 97,.assign (.slot 97 533) (.use (.copy (.slot 35 533)) true),.assign (.slot 94 1848) (.binary .ne (.move (.slot 95 533)) (.move (.slot 97 533)))],.bool (.move (.slot 94 1848)) 111 112⟩,
   ⟨111,[.dead 97,.dead 95],.jump 86⟩,
   ⟨112,[.dead 97,.dead 95,.live 98,.live 99,.live 100,.assign (.slot 100 6506) (.ref .shared (.deref (.slot 3 6485) 0) (.lit (.unit) 603))],.call ⟨(.slot 99 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 100 6506))]⟩ 114 113⟩,
   ⟨114,[.dead 100,.live 101,.assign (.slot 101 533) (.use (.copy (.slot 33 533)) true),.assign (.slot 98 1848) (.binary .ne (.move (.slot 99 533)) (.move (.slot 101 533)))],.bool (.move (.slot 98 1848)) 115 116⟩,
   ⟨115,[.dead 101,.dead 99],.jump 86⟩,
   ⟨116,[.dead 101,.dead 99,.live 102,.live 103,.live 104,.assign (.slot 104 6507) (.ref .shared (.deref (.slot 3 6485) 0) (.lit (.unit) 603))],.call ⟨(.slot 103 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 104 6507))]⟩ 118 117⟩,
   ⟨118,[.dead 104,.live 105,.live 106,.assign (.slot 106 6508) (.ref .shared (.deref (.slot 29 6496) 0) (.lit (.unit) 603))],.call ⟨(.slot 105 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 106 6508))]⟩ 120 119⟩,
   ⟨120,[.dead 106,.assign (.slot 102 1848) (.binary .ne (.move (.slot 103 533)) (.move (.slot 105 533)))],.bool (.move (.slot 102 1848)) 121 122⟩,
   ⟨121,[.dead 105,.dead 103],.jump 86⟩,
   ⟨122,[.dead 105,.dead 103,.live 107,.live 108,.live 109,.live 110,.assign (.slot 110 28501) (.ref .shared (.deref (.slot 5 19440) 7566) (.copy (.metadata (.slot 5 19440) 533)))],.call ⟨(.slot 109 28044),(.direct 746 "core::slice::impl::iter"),[(.move (.slot 110 28501))]⟩ 124 123⟩,
   ⟨124,[.assign (.slot 108 28500) (.ref .twoPhase (.slot 109 28044) (.lit (.unit) 603)),.dead 110,.live 111,.live 112,.assign (.slot 112 28518) (.ref .shared (.slot 33 533) (.lit (.unit) 603)),.live 113,.assign (.slot 113 17591) (.ref .shared (.deref (.slot 29 6496) 0) (.lit (.unit) 603)),.assign (.slot 111 28516) (.aggregate (.data 509 none) [(.move (.slot 112 28518)),(.move (.slot 113 17591))]),.dead 113,.dead 112],.call ⟨(.slot 107 1848),(.direct 769 "core::slice::iter::impl::any"),[(.move (.slot 108 28500)),(.move (.slot 111 28516))]⟩ 126 125⟩,
   ⟨126,[],.bool (.move (.slot 107 1848)) 127 128⟩,
   ⟨127,[.dead 111,.dead 109,.dead 108],.jump 86⟩,
   ⟨128,[.dead 111,.dead 109,.dead 108,.dead 107,.dead 102,.dead 98,.dead 94,.dead 91,.dead 87,.dead 83,.dead 82,.dead 80,.dead 78,.dead 75,.live 117,.live 118,.live 119,.live 120,.live 121,.assign (.slot 121 28552) (.ref .shared (.deref (.slot 5 19440) 7566) (.copy (.metadata (.slot 5 19440) 533)))],.call ⟨(.slot 120 28551),(.direct 770 "snarks::packed_oracle::oracle_contexts"),[(.move (.slot 121 28552))]⟩ 130 129⟩,
   ⟨130,[.dead 121],.call ⟨(.slot 119 28547),(.direct 771 "core::result::impl::map_err"),[(.move (.slot 120 28551)),(.lit (.function 511) 22638)]⟩ 131 3⟩,
   ⟨131,[.dead 120],.call ⟨(.slot 118 28543),(.direct 772 "core::result::impl::branch"),[(.move (.slot 119 28547))]⟩ 132 3⟩,
   ⟨132,[.dead 119,.assign (.slot 122 1295) (.discriminant (.slot 118 28543))],.switchInt (.move (.slot 122 1295)) [(0,133),(1,134)] 7⟩,
   ⟨133,[.live 125,.assign (.slot 125 28534) (.use (.move (.field (.slot 118 28543) (.adt 511 (some 0)) 0 28534)) true),.assign (.slot 162 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 117 28534) (.use (.move (.slot 125 28534)) true),.dead 125,.assign (.slot 170 1295) (.discriminant (.slot 118 28543))],.switchInt (.move (.slot 170 1295)) [(0,135)] 135⟩,
   ⟨134,[.live 123,.assign (.slot 123 18309) (.use (.move (.field (.slot 118 28543) (.adt 511 (some 1)) 0 18309)) true),.live 124,.assign (.slot 124 18309) (.use (.move (.slot 123 18309)) true)],.call ⟨(.slot 0 18314),(.direct 681 "core::result::impl::from_residual"),[(.move (.slot 124 18309))]⟩ 137 136⟩,
   ⟨135,[.dead 118,.live 126,.live 127,.assign (.slot 127 28553) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 128,.live 129,.live 130,.live 191,.assign (.slot 191 10856) (.aggregate (.array 1335 48) [(.lit (.uint .u8 72) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 66) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 45) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 120) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 109) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 49) 1335),(.lit (.uint .u8 54) 1335)]),.live 192,.assign (.slot 192 97249) (.ref .shared (.slot 191 10856) (.lit (.unit) 603)),.assign (.slot 130 28557) (.use (.move (.slot 192 97249)) true),.assign (.slot 129 28556) (.ref .shared (.deref (.slot 130 28557) 10856) (.lit (.unit) 603)),.assign (.slot 128 28554) (.cast (.unsize 28556 109045 48) (.move (.slot 129 28556))),.dead 129,.live 131,.live 132,.live 133,.live 134,.assign (.slot 134 28579) (.use (.copy (.slot 2 18328)) true),.live 135,.live 136,.live 137,.assign (.slot 137 3933) (.use (.copy (.global 4 3933)) true),.assign (.slot 136 28581) (.ref .shared (.slot 137 3933) (.lit (.unit) 603))],.call ⟨(.slot 135 1624),(.direct 35 "alloc::string::impl::to_string"),[(.move (.slot 136 28581))]⟩ 139 138⟩,
   ⟨137,[.dead 124,.dead 123,.assign (.slot 175 1295) (.discriminant (.slot 118 28543))],.switchInt (.move (.slot 175 1295)) [(0,140)] 140⟩,
   ⟨139,[.dead 136,.live 138,.live 139,.live 140,.live 141,.live 142,.assign (.slot 142 18188) (.ref .shared (.deref (.slot 3 6485) 0) (.lit (.unit) 603))],.call ⟨(.slot 141 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 142 18188))]⟩ 143 142⟩,
   ⟨140,[.dead 118],.jump 144⟩,
   ⟨143,[.dead 142],.call ⟨(.slot 140 28589),(.direct 773 "core::result::impl::map_err"),[(.move (.slot 141 17543)),(.lit (.function 511) 22638)]⟩ 147 142⟩,
   ⟨144,[.assign (.slot 162 1848) (.use (.lit (.bool false) 1848) true),.dead 117],.jump 77⟩,
   ⟨147,[.dead 141],.call ⟨(.slot 139 28585),(.direct 774 "core::result::impl::branch"),[(.move (.slot 140 28589))]⟩ 148 142⟩,
   ⟨148,[.assign (.slot 158 1848) (.use (.lit (.bool true) 1848) true),.dead 140,.assign (.slot 143 1295) (.discriminant (.slot 139 28585))],.switchInt (.move (.slot 143 1295)) [(0,149),(1,150)] 7⟩,
   ⟨149,[.live 146,.assign (.slot 146 393) (.use (.copy (.field (.slot 139 28585) (.adt 514 (some 0)) 0 393)) true),.assign (.slot 138 393) (.use (.copy (.slot 146 393)) true),.dead 146,.live 147,.live 148,.live 149,.live 150,.live 151,.assign (.slot 151 18649) (.ref .shared (.deref (.slot 4 6486) 0) (.lit (.unit) 603))],.call ⟨(.slot 150 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 151 18649))]⟩ 152 151⟩,
   ⟨150,[.live 144,.assign (.slot 144 18309) (.use (.move (.field (.slot 139 28585) (.adt 514 (some 1)) 0 18309)) true),.live 145,.assign (.slot 145 18309) (.use (.move (.slot 144 18309)) true)],.call ⟨(.slot 0 18314),(.direct 681 "core::result::impl::from_residual"),[(.move (.slot 145 18309))]⟩ 153 151⟩,
   ⟨152,[.dead 151],.call ⟨(.slot 149 28589),(.direct 773 "core::result::impl::map_err"),[(.move (.slot 150 17543)),(.lit (.function 511) 22638)]⟩ 156 151⟩,
   ⟨153,[.dead 145,.dead 144,.dead 138],.drop (.slot 135 1624) 225 157 154⟩,
   ⟨156,[.dead 150],.call ⟨(.slot 148 28585),(.direct 774 "core::result::impl::branch"),[(.move (.slot 149 28589))]⟩ 158 151⟩,
   ⟨157,[.dead 135,.dead 134,.dead 131,.dead 128,.dead 127],.jump 159⟩,
   ⟨158,[.assign (.slot 161 1848) (.use (.lit (.bool true) 1848) true),.dead 149,.assign (.slot 152 1295) (.discriminant (.slot 148 28585))],.switchInt (.move (.slot 152 1295)) [(0,160),(1,161)] 7⟩,
   ⟨159,[.assign (.slot 174 1295) (.discriminant (.slot 139 28585))],.switchInt (.move (.slot 174 1295)) [(1,162)] 162⟩,
   ⟨160,[.live 155,.assign (.slot 155 393) (.use (.copy (.field (.slot 148 28585) (.adt 514 (some 0)) 0 393)) true),.assign (.slot 147 393) (.use (.copy (.slot 155 393)) true),.dead 155,.live 156,.assign (.slot 162 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 156 28534) (.use (.move (.slot 117 28534)) true),.assign (.slot 133 28578) (.aggregate (.tuple) [(.move (.slot 134 28579)),(.move (.slot 135 1624)),(.copy (.global 5 533)),(.move (.slot 138 393)),(.move (.slot 147 393)),(.move (.slot 156 28534))]),.dead 156,.dead 147,.dead 138,.dead 135,.dead 134,.assign (.slot 132 28576) (.ref .shared (.slot 133 28578) (.lit (.unit) 603)),.assign (.slot 131 28573) (.ref .shared (.deref (.slot 132 28576) 109047) (.lit (.unit) 603))],.call ⟨(.slot 126 603),(.direct 775 "helper::transcript::impl::append_message"),[(.move (.slot 127 28553)),(.move (.slot 128 28554)),(.move (.slot 131 28573))]⟩ 164 163⟩,
   ⟨161,[.live 153,.assign (.slot 153 18309) (.use (.move (.field (.slot 148 28585) (.adt 514 (some 1)) 0 18309)) true),.live 154,.assign (.slot 154 18309) (.use (.move (.slot 153 18309)) true)],.call ⟨(.slot 0 18314),(.direct 681 "core::result::impl::from_residual"),[(.move (.slot 154 18309))]⟩ 166 165⟩,
   ⟨162,[.assign (.slot 158 1848) (.use (.lit (.bool false) 1848) true),.dead 139,.dead 137,.dead 133,.dead 132,.dead 130,.dead 126],.drop (.slot 117 28534) 1278 144 3⟩,
   ⟨164,[.dead 131,.dead 128,.dead 127],.drop (.slot 133 28578) 1281 169 167⟩,
   ⟨166,[.dead 154,.dead 153,.dead 147,.dead 138],.drop (.slot 135 1624) 225 171 167⟩,
   ⟨169,[.assign (.slot 171 1295) (.discriminant (.slot 148 28585))],.switchInt (.move (.slot 171 1295)) [(1,172)] 172⟩,
   ⟨171,[.dead 135,.dead 134,.dead 131,.dead 128,.dead 127,.assign (.slot 173 1295) (.discriminant (.slot 148 28585))],.switchInt (.move (.slot 173 1295)) [(1,173)] 173⟩,
   ⟨172,[.assign (.slot 161 1848) (.use (.lit (.bool false) 1848) true),.dead 148,.assign (.slot 172 1295) (.discriminant (.slot 139 28585))],.switchInt (.move (.slot 172 1295)) [(1,174)] 174⟩,
   ⟨173,[.assign (.slot 161 1848) (.use (.lit (.bool false) 1848) true),.dead 148],.jump 159⟩,
   ⟨174,[.assign (.slot 158 1848) (.use (.lit (.bool false) 1848) true),.dead 139,.dead 137,.dead 133,.dead 132,.dead 130,.dead 126,.live 157,.assign (.slot 157 603) (.aggregate (.tuple) []),.assign (.slot 0 18314) (.aggregate (.data 290 (some 0)) [(.move (.slot 157 603))]),.dead 157,.assign (.slot 162 1848) (.use (.lit (.bool false) 1848) true),.dead 117,.dead 57,.dead 35,.dead 33,.dead 29,.dead 190,.dead 189,.dead 188,.dead 187,.dead 186,.dead 185,.dead 184,.dead 183,.dead 182,.dead 181,.dead 180,.dead 179,.dead 178,.dead 177,.dead 176,.dead 175,.dead 174,.dead 173,.dead 172,.dead 171,.dead 170,.dead 169,.dead 168,.dead 167,.dead 166,.dead 165,.dead 164,.dead 163,.dead 162,.dead 161,.dead 160,.dead 159,.dead 158,.dead 152,.dead 143,.dead 122,.dead 71,.dead 66,.dead 53,.dead 48,.dead 32,.dead 31,.dead 22,.dead 9,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 192,.dead 191],.ret⟩]⟩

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
  ⟨389,5,[19989,6378,19972,18435,18436,29290,1848,533,15521,533,533,1848,533,15522,533,18509,7669,15526,15527,6496,533,1848,29294,29298,29299,533,6498,533,6500,1295,19871,19871,603,1848,533,6502,533,1848,533,6503,1848,533,6504,533,1848,533,6505,7669,1859,18134,3089,29303,29307,27026,1861,1863,29309,1624,29311,3933,1295,19871,19871,3089,1848,3089,3089,533,6514,3089,7669,6889,26627,29321,29323,393,29327,29331,17543,17600,533,1848,1295,19871,19871,393,29332,533,1848,29334,393,29327,29331,17543,17603,533,1848,1295,19871,19871,393,29335,533,1848,603,29336,18726,29342,29343,29369,29376,29383,29384,29385,29386,29389,23933,23716,533,28119,533,17664,29390,29391,29392,7061,17668,17669,7091,29393,1848,1848,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,29340,97268,29340,97275],
  [⟨0,[.live 0,.live 21,.live 29,.live 37,.live 44,.live 60,.live 81,.live 82,.live 88,.live 96,.live 97,.live 103,.live 125,.live 126,.live 127,.live 128,.live 129,.live 130,.live 131,.live 132,.live 133,.live 134,.live 135,.live 136,.live 137,.live 138,.live 139,.live 140,.live 141,.live 142,.live 143,.assign (.slot 130 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 131 1848) (.use (.lit (.bool false) 1848) true),.live 6,.live 7,.live 8,.assign (.slot 8 15521) (.ref .shared (.deref (.slot 3 18435) 1371) (.copy (.metadata (.slot 3 18435) 533)))],.call ⟨(.slot 7 533),(.direct 236 "core::slice::impl::len"),[(.move (.slot 8 15521))]⟩ 2 1⟩,
   ⟨2,[.dead 8,.live 9,.live 10,.assign (.slot 10 533) (.use (.copy (.field (.deref (.slot 2 19972) 7680) (.adt 161 none) 0 533)) true),.assign (.slot 9 533) (.binary .wrapMul (.lit (.uint .usize 2) 533) (.move (.slot 10 533))),.dead 10,.assign (.slot 6 1848) (.binary .ne (.move (.slot 7 533)) (.move (.slot 9 533)))],.bool (.move (.slot 6 1848)) 3 4⟩,
   ⟨3,[.dead 9,.dead 7],.jump 5⟩,
   ⟨4,[.dead 9,.dead 7,.live 11,.live 12,.live 13,.assign (.slot 13 15522) (.ref .shared (.deref (.slot 4 18436) 1371) (.copy (.metadata (.slot 4 18436) 533)))],.call ⟨(.slot 12 533),(.direct 236 "core::slice::impl::len"),[(.move (.slot 13 15522))]⟩ 7 6⟩,
   ⟨5,[.live 16,.live 17,.live 18,.assign (.slot 18 15527) (.use (.lit (.text "virtual-cmux public endpoint lengths") 109053) true),.assign (.slot 17 15526) (.ref .shared (.deref (.slot 18 15527) 1340) (.copy (.metadata (.slot 18 15527) 533)))],.call ⟨(.slot 16 7669),(.direct 380 "snarks::packed_accumulator::error"),[(.move (.slot 17 15526))]⟩ 9 8⟩,
   ⟨7,[.dead 13,.live 14,.live 15,.assign (.slot 15 18509) (.ref .shared (.deref (.slot 3 18435) 1371) (.copy (.metadata (.slot 3 18435) 533)))],.call ⟨(.slot 14 533),(.direct 236 "core::slice::impl::len"),[(.move (.slot 15 18509))]⟩ 11 10⟩,
   ⟨9,[.dead 17,.assign (.slot 0 19989) (.aggregate (.data 326 (some 1)) [(.move (.slot 16 7669))]),.dead 16,.dead 18,.dead 11,.dead 6,.dead 143,.dead 142,.dead 141,.dead 140,.dead 139,.dead 138,.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 103,.dead 97,.dead 96,.dead 88,.dead 82,.dead 81,.dead 60,.dead 44,.dead 37,.dead 29,.dead 21,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 147,.dead 146,.dead 145,.dead 144],.ret⟩,
   ⟨11,[.dead 15,.assign (.slot 11 1848) (.binary .ne (.move (.slot 12 533)) (.move (.slot 14 533)))],.bool (.move (.slot 11 1848)) 12 13⟩,
   ⟨12,[.dead 14,.dead 12],.jump 5⟩,
   ⟨13,[.dead 14,.dead 12,.dead 11,.dead 6,.live 19,.live 20,.assign (.slot 20 533) (.use (.lit (.uint .usize 0) 533) true),.assign (.slot 21 1848) (.binary .lt (.copy (.slot 20 533)) (.lit (.uint .usize 2) 533))],.check (.move (.slot 21 1848)) true (.bounds (.lit (.uint .usize 2) 533) (.copy (.slot 22 533))) 15 14⟩,
   ⟨15,[.assign (.slot 19 6496) (.use (.copy (.field (.index (.deref (.slot 5 29290) 7711) (.copy 20 533) 7049) (.adt 136 none) 0 29395)) true),.dead 20,.live 22,.live 23,.live 24,.assign (.slot 24 29299) (.ref .shared (.deref (.slot 2 19972) 7680) (.lit (.unit) 603)),.live 25,.live 26,.assign (.slot 26 6498) (.ref .shared (.deref (.slot 19 6496) 0) (.lit (.unit) 603))],.call ⟨(.slot 25 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 26 6498))]⟩ 17 16⟩,
   ⟨17,[.dead 26,.live 27,.live 28,.assign (.slot 28 6500) (.ref .shared (.deref (.slot 19 6496) 0) (.lit (.unit) 603))],.call ⟨(.slot 27 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 28 6500))]⟩ 19 18⟩,
   ⟨19,[.dead 28],.call ⟨(.slot 23 29298),(.direct 803 "snarks::packed_accumulator::impl::validate_dimensions"),[(.move (.slot 24 29299)),(.move (.slot 25 533)),(.move (.slot 27 533))]⟩ 21 20⟩,
   ⟨21,[.dead 27,.dead 25,.dead 24],.call ⟨(.slot 22 29294),(.direct 804 "core::result::impl::branch"),[(.move (.slot 23 29298))]⟩ 23 22⟩,
   ⟨23,[.dead 23,.assign (.slot 29 1295) (.discriminant (.slot 22 29294))],.switchInt (.move (.slot 29 1295)) [(0,24),(1,25)] 26⟩,
   ⟨24,[.live 32,.assign (.slot 32 603) (.use (.copy (.field (.slot 22 29294) (.adt 523 (some 0)) 0 603)) true),.dead 32,.assign (.slot 132 1295) (.discriminant (.slot 22 29294))],.switchInt (.move (.slot 132 1295)) [(1,27)] 27⟩,
   ⟨25,[.live 30,.assign (.slot 30 19871) (.use (.move (.field (.slot 22 29294) (.adt 523 (some 1)) 0 19871)) true),.live 31,.assign (.slot 31 19871) (.use (.move (.slot 30 19871)) true)],.call ⟨(.slot 0 19989),(.direct 805 "core::result::impl::from_residual"),[(.move (.slot 31 19871))]⟩ 29 28⟩,
   ⟨26,[.dead 143,.dead 142,.dead 141,.dead 140,.dead 139,.dead 138,.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 103,.dead 97,.dead 96,.dead 88,.dead 82,.dead 81,.dead 60,.dead 44,.dead 37,.dead 29,.dead 21,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 147,.dead 146,.dead 145,.dead 144],.abort false⟩,
   ⟨27,[.dead 22,.live 33,.live 34,.live 35,.live 36,.assign (.slot 36 533) (.use (.lit (.uint .usize 1) 533) true),.assign (.slot 37 1848) (.binary .lt (.copy (.slot 36 533)) (.lit (.uint .usize 2) 533))],.check (.move (.slot 37 1848)) true (.bounds (.lit (.uint .usize 2) 533) (.copy (.slot 41 533))) 31 30⟩,
   ⟨29,[.dead 31,.dead 30,.assign (.slot 139 1295) (.discriminant (.slot 22 29294))],.switchInt (.move (.slot 139 1295)) [(1,32)] 32⟩,
   ⟨31,[.assign (.slot 125 7061) (.use (.copy (.field (.index (.deref (.slot 5 29290) 7711) (.copy 36 533) 7049) (.adt 136 none) 0 17701)) false),.assign (.slot 35 6502) (.ref .shared (.deref (.slot 125 7061) 0) (.lit (.unit) 603))],.call ⟨(.slot 34 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 35 6502))]⟩ 34 33⟩,
   ⟨32,[.dead 22],.jump 35⟩,
   ⟨34,[.dead 35,.live 38,.live 39,.assign (.slot 39 6503) (.ref .shared (.deref (.slot 19 6496) 0) (.lit (.unit) 603))],.call ⟨(.slot 38 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 39 6503))]⟩ 37 36⟩,
   ⟨35,[.dead 19,.dead 143,.dead 142,.dead 141,.dead 140,.dead 139,.dead 138,.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 103,.dead 97,.dead 96,.dead 88,.dead 82,.dead 81,.dead 60,.dead 44,.dead 37,.dead 29,.dead 21,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 147,.dead 146,.dead 145,.dead 144],.ret⟩,
   ⟨37,[.dead 39,.assign (.slot 33 1848) (.binary .ne (.move (.slot 34 533)) (.move (.slot 38 533)))],.bool (.move (.slot 33 1848)) 38 39⟩,
   ⟨38,[.dead 38,.dead 36,.dead 34],.jump 40⟩,
   ⟨39,[.dead 38,.dead 36,.dead 34,.live 40,.live 41,.live 42,.live 43,.assign (.slot 43 533) (.use (.lit (.uint .usize 1) 533) true),.assign (.slot 44 1848) (.binary .lt (.copy (.slot 43 533)) (.lit (.uint .usize 2) 533))],.check (.move (.slot 44 1848)) true (.bounds (.lit (.uint .usize 2) 533) (.copy (.slot 48 533))) 42 41⟩,
   ⟨40,[.live 47,.live 48,.live 49,.assign (.slot 49 18134) (.use (.lit (.text "incompatible virtual-cmux source dimensions") 26705) true),.assign (.slot 48 1859) (.ref .shared (.deref (.slot 49 18134) 1340) (.copy (.metadata (.slot 49 18134) 533)))],.call ⟨(.slot 47 7669),(.direct 380 "snarks::packed_accumulator::error"),[(.move (.slot 48 1859))]⟩ 44 43⟩,
   ⟨42,[.assign (.slot 126 17668) (.use (.copy (.field (.index (.deref (.slot 5 29290) 7711) (.copy 43 533) 7049) (.adt 136 none) 0 7572)) false),.assign (.slot 42 6504) (.ref .shared (.deref (.slot 126 17668) 0) (.lit (.unit) 603))],.call ⟨(.slot 41 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 42 6504))]⟩ 46 45⟩,
   ⟨44,[.dead 48,.assign (.slot 0 19989) (.aggregate (.data 326 (some 1)) [(.move (.slot 47 7669))]),.dead 47,.dead 49,.dead 40,.dead 33],.jump 35⟩,
   ⟨46,[.dead 42,.live 45,.live 46,.assign (.slot 46 6505) (.ref .shared (.deref (.slot 19 6496) 0) (.lit (.unit) 603))],.call ⟨(.slot 45 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 46 6505))]⟩ 48 47⟩,
   ⟨48,[.dead 46,.assign (.slot 40 1848) (.binary .ne (.move (.slot 41 533)) (.move (.slot 45 533)))],.bool (.move (.slot 40 1848)) 49 50⟩,
   ⟨49,[.dead 45,.dead 43,.dead 41],.jump 40⟩,
   ⟨50,[.dead 45,.dead 43,.dead 41,.dead 40,.dead 33,.live 50,.live 51,.live 52,.live 53,.live 54,.live 55,.live 56,.live 57,.live 58,.live 59,.assign (.slot 59 3933) (.use (.copy (.global 4 3933)) true),.assign (.slot 58 29311) (.ref .shared (.slot 59 3933) (.lit (.unit) 603))],.call ⟨(.slot 57 1624),(.direct 35 "alloc::string::impl::to_string"),[(.move (.slot 58 29311))]⟩ 52 51⟩,
   ⟨52,[.assign (.slot 56 29309) (.ref .shared (.slot 57 1624) (.lit (.unit) 603))],.call ⟨(.slot 55 1863),(.direct 683 "alloc::string::impl::deref"),[(.move (.slot 56 29309))]⟩ 54 53⟩,
   ⟨54,[.assign (.slot 54 1861) (.ref .shared (.deref (.slot 55 1863) 1340) (.copy (.metadata (.slot 55 1863) 533))),.dead 58,.dead 56],.call ⟨(.slot 53 27026),(.direct 684 "core::str::impl::parse"),[(.move (.slot 54 1861))]⟩ 56 53⟩,
   ⟨56,[.dead 54],.call ⟨(.slot 52 29307),(.direct 806 "core::result::impl::map_err"),[(.move (.slot 53 27026)),(.lit (.function 807) 29430)]⟩ 57 53⟩,
   ⟨57,[.dead 53],.call ⟨(.slot 51 29303),(.direct 808 "core::result::impl::branch"),[(.move (.slot 52 29307))]⟩ 58 53⟩,
   ⟨58,[.dead 52,.assign (.slot 60 1295) (.discriminant (.slot 51 29303))],.switchInt (.move (.slot 60 1295)) [(0,59),(1,60)] 26⟩,
   ⟨59,[.live 63,.assign (.slot 63 3089) (.use (.copy (.field (.slot 51 29303) (.adt 525 (some 0)) 0 3089)) true),.assign (.slot 50 3089) (.use (.copy (.slot 63 3089)) true),.dead 63,.assign (.slot 133 1295) (.discriminant (.slot 51 29303))],.switchInt (.move (.slot 133 1295)) [(1,61)] 61⟩,
   ⟨60,[.live 61,.assign (.slot 61 19871) (.use (.move (.field (.slot 51 29303) (.adt 525 (some 1)) 0 19871)) true),.live 62,.assign (.slot 62 19871) (.use (.move (.slot 61 19871)) true)],.call ⟨(.slot 0 19989),(.direct 805 "core::result::impl::from_residual"),[(.move (.slot 62 19871))]⟩ 63 62⟩,
   ⟨61,[],.drop (.slot 57 1624) 225 64 22⟩,
   ⟨63,[.dead 62,.dead 61,.assign (.slot 138 1295) (.discriminant (.slot 51 29303))],.switchInt (.move (.slot 138 1295)) [(1,65)] 65⟩,
   ⟨64,[.dead 59,.dead 57,.dead 55,.dead 51,.live 64,.live 65,.live 66,.live 67,.live 68,.assign (.slot 68 6514) (.ref .shared (.deref (.slot 19 6496) 0) (.lit (.unit) 603))],.call ⟨(.slot 67 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 68 6514))]⟩ 67 66⟩,
   ⟨65,[],.drop (.slot 57 1624) 225 68 22⟩,
   ⟨67,[.dead 68,.assign (.slot 66 3089) (.cast (.scalar .usize .u128) (.move (.slot 67 533))),.dead 67,.assign (.slot 65 3089) (.binary .wrapMul (.lit (.uint .u128 2) 3089) (.move (.slot 66 3089))),.dead 66,.live 69,.assign (.slot 69 3089) (.use (.copy (.slot 50 3089)) true),.assign (.slot 64 1848) (.binary .ge (.move (.slot 65 3089)) (.move (.slot 69 3089)))],.bool (.move (.slot 64 1848)) 69 70⟩,
   ⟨68,[.dead 59,.dead 57,.dead 55,.dead 51],.jump 71⟩,
   ⟨69,[.dead 69,.dead 65,.live 70,.live 71,.live 72,.assign (.slot 72 26627) (.use (.lit (.text "field too small for lane interpolation") 109054) true),.assign (.slot 71 6889) (.ref .shared (.deref (.slot 72 26627) 1340) (.copy (.metadata (.slot 72 26627) 533)))],.call ⟨(.slot 70 7669),(.direct 380 "snarks::packed_accumulator::error"),[(.move (.slot 71 6889))]⟩ 73 72⟩,
   ⟨70,[.dead 69,.dead 65,.dead 64,.live 73,.live 74,.live 75,.live 76,.live 77,.live 78,.live 79,.live 80,.assign (.slot 80 533) (.use (.lit (.uint .usize 0) 533) true),.assign (.slot 81 1848) (.binary .lt (.copy (.slot 80 533)) (.lit (.uint .usize 2) 533))],.check (.move (.slot 81 1848)) true (.bounds (.lit (.uint .usize 2) 533) (.copy (.slot 89 533))) 75 74⟩,
   ⟨71,[.dead 50],.jump 35⟩,
   ⟨73,[.dead 71,.assign (.slot 0 19989) (.aggregate (.data 326 (some 1)) [(.move (.slot 70 7669))]),.dead 70,.dead 72,.dead 64],.jump 71⟩,
   ⟨75,[.assign (.slot 127 17669) (.use (.copy (.field (.index (.deref (.slot 5 29290) 7711) (.copy 80 533) 7049) (.adt 136 none) 0 17977)) false),.assign (.slot 79 17600) (.ref .shared (.deref (.slot 127 17669) 0) (.lit (.unit) 603))],.call ⟨(.slot 78 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 79 17600))]⟩ 77 76⟩,
   ⟨77,[.dead 79],.call ⟨(.slot 77 29331),(.direct 809 "core::result::impl::map_err"),[(.move (.slot 78 17543)),(.lit (.function 810) 29460)]⟩ 78 22⟩,
   ⟨78,[.dead 78],.call ⟨(.slot 76 29327),(.direct 811 "core::result::impl::branch"),[(.move (.slot 77 29331))]⟩ 79 22⟩,
   ⟨79,[.assign (.slot 130 1848) (.use (.lit (.bool true) 1848) true),.dead 77,.assign (.slot 82 1295) (.discriminant (.slot 76 29327))],.switchInt (.move (.slot 82 1295)) [(0,80),(1,81)] 26⟩,
   ⟨80,[.live 85,.assign (.slot 85 393) (.use (.copy (.field (.slot 76 29327) (.adt 527 (some 0)) 0 393)) true),.assign (.slot 75 393) (.use (.copy (.slot 85 393)) true),.dead 85,.live 86,.live 87,.assign (.slot 87 533) (.use (.lit (.uint .usize 0) 533) true),.assign (.slot 88 1848) (.binary .lt (.copy (.slot 87 533)) (.lit (.uint .usize 2) 533))],.check (.move (.slot 88 1848)) true (.bounds (.lit (.uint .usize 2) 533) (.copy (.slot 97 533))) 83 82⟩,
   ⟨81,[.live 83,.assign (.slot 83 19871) (.use (.move (.field (.slot 76 29327) (.adt 527 (some 1)) 0 19871)) true),.live 84,.assign (.slot 84 19871) (.use (.move (.slot 83 19871)) true)],.call ⟨(.slot 0 19989),(.direct 805 "core::result::impl::from_residual"),[(.move (.slot 84 19871))]⟩ 84 82⟩,
   ⟨83,[.assign (.slot 86 29332) (.use (.copy (.field (.index (.deref (.slot 5 29290) 7711) (.copy 87 533) 7049) (.adt 136 none) 1 109055)) true),.assign (.slot 74 29323) (.aggregate (.tuple) [(.move (.slot 75 393)),(.move (.slot 86 29332))]),.dead 86,.dead 75,.live 89,.live 90,.live 91,.live 92,.live 93,.live 94,.live 95,.assign (.slot 95 533) (.use (.lit (.uint .usize 1) 533) true),.assign (.slot 96 1848) (.binary .lt (.copy (.slot 95 533)) (.lit (.uint .usize 2) 533))],.check (.move (.slot 96 1848)) true (.bounds (.lit (.uint .usize 2) 533) (.copy (.slot 105 533))) 85 82⟩,
   ⟨84,[.dead 84,.dead 83,.dead 75,.dead 74],.jump 86⟩,
   ⟨85,[.assign (.slot 128 7091) (.use (.copy (.field (.index (.deref (.slot 5 29290) 7711) (.copy 95 533) 7049) (.adt 136 none) 0 26741)) false),.assign (.slot 94 17603) (.ref .shared (.deref (.slot 128 7091) 0) (.lit (.unit) 603))],.call ⟨(.slot 93 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 94 17603))]⟩ 87 82⟩,
   ⟨86,[.assign (.slot 137 1295) (.discriminant (.slot 76 29327))],.switchInt (.move (.slot 137 1295)) [(1,88)] 88⟩,
   ⟨87,[.dead 94],.call ⟨(.slot 92 29331),(.direct 809 "core::result::impl::map_err"),[(.move (.slot 93 17543)),(.lit (.function 810) 29460)]⟩ 89 82⟩,
   ⟨88,[.dead 80,.assign (.slot 130 1848) (.use (.lit (.bool false) 1848) true),.dead 76,.dead 73],.jump 71⟩,
   ⟨89,[.dead 93],.call ⟨(.slot 91 29327),(.direct 811 "core::result::impl::branch"),[(.move (.slot 92 29331))]⟩ 90 82⟩,
   ⟨90,[.assign (.slot 131 1848) (.use (.lit (.bool true) 1848) true),.dead 92,.assign (.slot 97 1295) (.discriminant (.slot 91 29327))],.switchInt (.move (.slot 97 1295)) [(0,91),(1,92)] 26⟩,
   ⟨91,[.live 100,.assign (.slot 100 393) (.use (.copy (.field (.slot 91 29327) (.adt 527 (some 0)) 0 393)) true),.assign (.slot 90 393) (.use (.copy (.slot 100 393)) true),.dead 100,.live 101,.live 102,.assign (.slot 102 533) (.use (.lit (.uint .usize 1) 533) true),.assign (.slot 103 1848) (.binary .lt (.copy (.slot 102 533)) (.lit (.uint .usize 2) 533))],.check (.move (.slot 103 1848)) true (.bounds (.lit (.uint .usize 2) 533) (.copy (.slot 113 533))) 94 93⟩,
   ⟨92,[.live 98,.assign (.slot 98 19871) (.use (.move (.field (.slot 91 29327) (.adt 527 (some 1)) 0 19871)) true),.live 99,.assign (.slot 99 19871) (.use (.move (.slot 98 19871)) true)],.call ⟨(.slot 0 19989),(.direct 805 "core::result::impl::from_residual"),[(.move (.slot 99 19871))]⟩ 95 93⟩,
   ⟨94,[.assign (.slot 129 29393) (.use (.copy (.field (.index (.deref (.slot 5 29290) 7711) (.copy 102 533) 7049) (.adt 136 none) 1 109056)) false),.assign (.slot 101 29335) (.ref .shared (.deref (.slot 129 29393) 3182) (.lit (.unit) 603)),.assign (.slot 89 29334) (.aggregate (.tuple) [(.move (.slot 90 393)),(.move (.slot 101 29335))]),.dead 101,.dead 90,.assign (.slot 73 29321) (.aggregate (.array 109058 2) [(.move (.slot 74 29323)),(.move (.slot 89 29334))]),.dead 89,.dead 74,.dead 102,.assign (.slot 134 1295) (.discriminant (.slot 91 29327))],.switchInt (.move (.slot 134 1295)) [(1,96)] 96⟩,
   ⟨95,[.dead 99,.dead 98,.dead 90,.dead 89,.dead 74,.assign (.slot 136 1295) (.discriminant (.slot 91 29327))],.switchInt (.move (.slot 136 1295)) [(1,97)] 97⟩,
   ⟨96,[.dead 95,.assign (.slot 131 1848) (.use (.lit (.bool false) 1848) true),.dead 91,.dead 87,.assign (.slot 135 1295) (.discriminant (.slot 76 29327))],.switchInt (.move (.slot 135 1295)) [(1,98)] 98⟩,
   ⟨97,[.dead 95,.assign (.slot 131 1848) (.use (.lit (.bool false) 1848) true),.dead 91,.dead 87],.jump 86⟩,
   ⟨98,[.dead 80,.assign (.slot 130 1848) (.use (.lit (.bool false) 1848) true),.dead 76,.live 104,.live 105,.assign (.slot 105 29336) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 106,.live 107,.live 108,.live 144,.assign (.slot 144 29340) (.aggregate (.array 1335 39) [(.lit (.uint .u8 72) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 66) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 45) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 109) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 120) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 109) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 49) 1335),(.lit (.uint .u8 54) 1335)]),.live 145,.assign (.slot 145 97268) (.ref .shared (.slot 144 29340) (.lit (.unit) 603)),.assign (.slot 108 29343) (.use (.move (.slot 145 97268)) true),.assign (.slot 107 29342) (.ref .shared (.deref (.slot 108 29343) 29340) (.lit (.unit) 603)),.assign (.slot 106 18726) (.cast (.unsize 29342 109059 39) (.move (.slot 107 29342))),.dead 107,.live 109,.live 110,.live 111,.live 112,.assign (.slot 112 29384) (.use (.copy (.slot 2 19972)) true),.live 113,.assign (.slot 113 29385) (.use (.copy (.slot 3 18435)) true),.live 114,.assign (.slot 114 29386) (.use (.copy (.slot 4 18436)) true),.live 115,.assign (.slot 115 29389) (.use (.copy (.slot 73 29321)) true),.assign (.slot 111 29383) (.aggregate (.tuple) [(.copy (.global 96 6376)),(.move (.slot 112 29384)),(.move (.slot 113 29385)),(.move (.slot 114 29386)),(.move (.slot 115 29389))]),.dead 115,.dead 114,.dead 113,.dead 112,.assign (.slot 110 29376) (.ref .shared (.slot 111 29383) (.lit (.unit) 603)),.assign (.slot 109 29369) (.ref .shared (.deref (.slot 110 29376) 109064) (.lit (.unit) 603))],.call ⟨(.slot 104 603),(.direct 812 "helper::transcript::impl::append_message"),[(.move (.slot 105 29336)),(.move (.slot 106 18726)),(.move (.slot 109 29369))]⟩ 100 99⟩,
   ⟨100,[.dead 109,.dead 106,.dead 105,.dead 111,.dead 110,.dead 108,.dead 104,.live 116,.live 117,.assign (.slot 117 23716) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 118,.live 119,.assign (.slot 119 28119) (.ref .shared (.deref (.slot 19 6496) 0) (.lit (.unit) 603))],.call ⟨(.slot 118 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 119 28119))]⟩ 102 101⟩,
   ⟨102,[.dead 119,.live 120,.live 121,.assign (.slot 121 17664) (.ref .shared (.deref (.slot 19 6496) 0) (.lit (.unit) 603))],.call ⟨(.slot 120 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 121 17664))]⟩ 104 103⟩,
   ⟨104,[.dead 121,.live 122,.live 123,.live 124,.live 146,.assign (.slot 146 29340) (.aggregate (.array 1335 39) [(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 109) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 103) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 115) 1335)]),.live 147,.assign (.slot 147 97275) (.ref .shared (.slot 146 29340) (.lit (.unit) 603)),.assign (.slot 124 29392) (.use (.move (.slot 147 97275)) true),.assign (.slot 123 29391) (.ref .shared (.deref (.slot 124 29392) 29340) (.lit (.unit) 603)),.assign (.slot 122 29390) (.cast (.unsize 29391 109065 39) (.move (.slot 123 29391))),.dead 123],.call ⟨(.slot 116 23933),(.direct 584 "snarks::virtual_queries::point"),[(.move (.slot 117 23716)),(.move (.slot 118 533)),(.move (.slot 120 533)),(.move (.slot 122 29390))]⟩ 106 105⟩,
   ⟨106,[.dead 122,.dead 120,.dead 118,.dead 117],.call ⟨(.slot 0 19989),(.direct 813 "core::result::impl::map_err"),[(.move (.slot 116 23933)),(.lit (.function 814) 29545)]⟩ 107 22⟩,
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

namespace helper12
def ullbc : Body :=
  ⟨396,7,[20227,6378,20205,6485,20207,19442,20208,457,1848,28453,1848,533,19381,533,28964,7753,6396,6398,533,6497,533,27217,27221,29832,533,1295,20222,20222,533,1848,533,6500,533,1848,533,6502,533,1848,533,6503,533,1848,29841,29839,28044,29842,28044,29843,29862,29863,29864,7753,6889,26627,457,29885,29886,29898,29896,29902,29906,533,1295,20222,20222,29896,29334,393,29912,29916,17543,17603,1295,20222,20222,393,29335,28534,29920,29924,28551,29925,1295,20222,20222,28534,28534,29920,29924,28551,19634,1295,20222,20222,28534,603,29926,21968,29928,29929,29953,29958,29962,29963,457,457,393,29912,29916,17543,18656,1295,20222,20222,393,29965,28534,28534,603,17628,17629,18657,1848,1848,1848,1848,1848,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,1295,20012,97287],
  [⟨0,[.live 0,.live 25,.live 62,.live 72,.live 82,.live 91,.live 111,.live 119,.live 120,.live 121,.live 122,.live 123,.live 124,.live 125,.live 126,.live 127,.live 128,.live 129,.live 130,.live 131,.live 132,.live 133,.live 134,.live 135,.live 136,.live 137,.live 138,.live 139,.live 140,.live 141,.live 142,.live 143,.live 144,.assign (.slot 124 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 123 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 126 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 125 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 122 1848) (.use (.lit (.bool false) 1848) true),.live 8,.live 9,.assign (.slot 9 28453) (.ref .shared (.deref (.slot 5 19442) 7566) (.copy (.metadata (.slot 5 19442) 533)))],.call ⟨(.slot 8 1848),(.direct 736 "core::slice::impl::is_empty"),[(.move (.slot 9 28453))]⟩ 2 1⟩,
   ⟨2,[],.bool (.move (.slot 8 1848)) 3 4⟩,
   ⟨3,[.dead 9],.jump 5⟩,
   ⟨4,[.dead 9,.live 10,.live 11,.live 12,.assign (.slot 12 19381) (.ref .shared (.deref (.slot 5 19442) 7566) (.copy (.metadata (.slot 5 19442) 533)))],.call ⟨(.slot 11 533),(.direct 399 "core::slice::impl::len"),[(.move (.slot 12 19381))]⟩ 7 6⟩,
   ⟨5,[.live 15,.live 16,.live 17,.assign (.slot 17 6398) (.use (.lit (.text "expected matching non-empty digit slices for virtual-cmux monomial") 2295) true),.assign (.slot 16 6396) (.ref .shared (.deref (.slot 17 6398) 1340) (.copy (.metadata (.slot 17 6398) 533)))],.call ⟨(.slot 15 7753),(.direct 400 "snarks::packed_monomial::error"),[(.move (.slot 16 6396))]⟩ 9 8⟩,
   ⟨7,[.dead 12,.live 13,.live 14,.assign (.slot 14 28964) (.ref .shared (.deref (.slot 6 20208) 7566) (.copy (.metadata (.slot 6 20208) 533)))],.call ⟨(.slot 13 533),(.direct 399 "core::slice::impl::len"),[(.move (.slot 14 28964))]⟩ 11 10⟩,
   ⟨9,[.dead 16,.assign (.slot 0 20227) (.aggregate (.data 330 (some 1)) [(.move (.slot 15 7753))]),.dead 15,.dead 17,.dead 10,.dead 8,.dead 144,.dead 143,.dead 142,.dead 141,.dead 140,.dead 139,.dead 138,.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 111,.dead 91,.dead 82,.dead 72,.dead 62,.dead 25,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 146,.dead 145],.ret⟩,
   ⟨11,[.dead 14,.assign (.slot 10 1848) (.binary .ne (.move (.slot 11 533)) (.move (.slot 13 533)))],.bool (.move (.slot 10 1848)) 12 13⟩,
   ⟨12,[.dead 13,.dead 11],.jump 5⟩,
   ⟨13,[.dead 13,.dead 11,.dead 10,.dead 8,.live 18,.live 19,.assign (.slot 19 6497) (.ref .shared (.deref (.slot 3 6485) 0) (.lit (.unit) 603))],.call ⟨(.slot 18 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 19 6497))]⟩ 15 14⟩,
   ⟨15,[.dead 19,.live 20,.live 21,.live 22,.live 23,.assign (.slot 23 29832) (.ref .shared (.deref (.slot 2 20205) 6911) (.lit (.unit) 603)),.live 24,.assign (.slot 24 533) (.use (.copy (.slot 18 533)) true)],.call ⟨(.slot 22 27221),(.direct 831 "snarks::packed_monomial::impl::variables"),[(.move (.slot 23 29832)),(.move (.slot 24 533))]⟩ 17 16⟩,
   ⟨17,[.dead 24,.dead 23],.call ⟨(.slot 21 27217),(.direct 691 "core::result::impl::branch"),[(.move (.slot 22 27221))]⟩ 19 18⟩,
   ⟨19,[.dead 22,.assign (.slot 25 1295) (.discriminant (.slot 21 27217))],.switchInt (.move (.slot 25 1295)) [(0,20),(1,21)] 22⟩,
   ⟨20,[.live 28,.assign (.slot 28 533) (.use (.copy (.field (.slot 21 27217) (.adt 470 (some 0)) 0 533)) true),.assign (.slot 20 533) (.use (.copy (.slot 28 533)) true),.dead 28,.assign (.slot 127 1295) (.discriminant (.slot 21 27217))],.switchInt (.move (.slot 127 1295)) [(1,23)] 23⟩,
   ⟨21,[.live 26,.assign (.slot 26 20222) (.use (.move (.field (.slot 21 27217) (.adt 470 (some 1)) 0 20222)) true),.live 27,.assign (.slot 27 20222) (.use (.move (.slot 26 20222)) true)],.call ⟨(.slot 0 20227),(.direct 832 "core::result::impl::from_residual"),[(.move (.slot 27 20222))]⟩ 25 24⟩,
   ⟨22,[.dead 144,.dead 143,.dead 142,.dead 141,.dead 140,.dead 139,.dead 138,.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 111,.dead 91,.dead 82,.dead 72,.dead 62,.dead 25,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 146,.dead 145],.abort false⟩,
   ⟨23,[.dead 21,.live 29,.live 30,.live 31,.assign (.slot 31 6500) (.ref .shared (.deref (.slot 3 6485) 0) (.lit (.unit) 603))],.call ⟨(.slot 30 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 31 6500))]⟩ 27 26⟩,
   ⟨25,[.dead 27,.dead 26,.assign (.slot 138 1295) (.discriminant (.slot 21 27217))],.switchInt (.move (.slot 138 1295)) [(1,28)] 28⟩,
   ⟨27,[.dead 31,.live 32,.assign (.slot 32 533) (.use (.copy (.slot 20 533)) true),.assign (.slot 29 1848) (.binary .ne (.move (.slot 30 533)) (.move (.slot 32 533)))],.bool (.move (.slot 29 1848)) 29 30⟩,
   ⟨28,[.dead 21],.jump 31⟩,
   ⟨29,[.dead 32,.dead 30],.jump 32⟩,
   ⟨30,[.dead 32,.dead 30,.live 33,.live 34,.live 35,.assign (.slot 119 17628) (.use (.copy (.field (.deref (.slot 4 20207) 7049) (.adt 136 none) 0 17666)) false),.assign (.slot 35 6502) (.ref .shared (.deref (.slot 119 17628) 0) (.lit (.unit) 603))],.call ⟨(.slot 34 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 35 6502))]⟩ 34 33⟩,
   ⟨31,[.dead 20,.dead 18,.dead 144,.dead 143,.dead 142,.dead 141,.dead 140,.dead 139,.dead 138,.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 111,.dead 91,.dead 82,.dead 72,.dead 62,.dead 25,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 146,.dead 145],.ret⟩,
   ⟨32,[.live 51,.live 52,.live 53,.assign (.slot 53 26627) (.use (.lit (.text "virtual-cmux canonical rotation table shape") 26656) true),.assign (.slot 52 6889) (.ref .shared (.deref (.slot 53 26627) 1340) (.copy (.metadata (.slot 53 26627) 533)))],.call ⟨(.slot 51 7753),(.direct 400 "snarks::packed_monomial::error"),[(.move (.slot 52 6889))]⟩ 36 35⟩,
   ⟨34,[.dead 35,.live 36,.assign (.slot 36 533) (.use (.copy (.slot 18 533)) true),.assign (.slot 33 1848) (.binary .ne (.move (.slot 34 533)) (.move (.slot 36 533)))],.bool (.move (.slot 33 1848)) 37 38⟩,
   ⟨36,[.dead 52,.assign (.slot 0 20227) (.aggregate (.data 330 (some 1)) [(.move (.slot 51 7753))]),.dead 51,.dead 53,.dead 41,.dead 37,.dead 33,.dead 29],.jump 31⟩,
   ⟨37,[.dead 36,.dead 34],.jump 32⟩,
   ⟨38,[.dead 36,.dead 34,.live 37,.live 38,.live 39,.assign (.slot 120 17629) (.use (.copy (.field (.deref (.slot 4 20207) 7049) (.adt 136 none) 0 17670)) false),.assign (.slot 39 6503) (.ref .shared (.deref (.slot 120 17629) 0) (.lit (.unit) 603))],.call ⟨(.slot 38 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 39 6503))]⟩ 40 39⟩,
   ⟨40,[.dead 39,.live 40,.assign (.slot 40 533) (.use (.copy (.slot 20 533)) true),.assign (.slot 37 1848) (.binary .ne (.move (.slot 38 533)) (.move (.slot 40 533)))],.bool (.move (.slot 37 1848)) 41 42⟩,
   ⟨41,[.dead 40,.dead 38],.jump 32⟩,
   ⟨42,[.dead 40,.dead 38,.live 41,.live 42,.live 43,.live 44,.live 45,.assign (.slot 45 29842) (.ref .shared (.deref (.slot 5 19442) 7566) (.copy (.metadata (.slot 5 19442) 533)))],.call ⟨(.slot 44 28044),(.direct 746 "core::slice::impl::iter"),[(.move (.slot 45 29842))]⟩ 44 43⟩,
   ⟨44,[.dead 45,.live 46,.live 47,.assign (.slot 47 29843) (.ref .shared (.deref (.slot 6 20208) 7566) (.copy (.metadata (.slot 6 20208) 533)))],.call ⟨(.slot 46 28044),(.direct 746 "core::slice::impl::iter"),[(.move (.slot 47 29843))]⟩ 46 45⟩,
   ⟨46,[.dead 47],.call ⟨(.slot 43 29839),(.direct 833 "core::iter::traits::iterator::Iterator::chain"),[(.move (.slot 44 28044)),(.move (.slot 46 28044))]⟩ 48 47⟩,
   ⟨48,[.assign (.slot 42 29841) (.ref .twoPhase (.slot 43 29839) (.lit (.unit) 603)),.dead 46,.dead 44,.live 48,.live 49,.assign (.slot 49 29863) (.ref .shared (.slot 18 533) (.lit (.unit) 603)),.live 50,.assign (.slot 50 29864) (.ref .shared (.slot 20 533) (.lit (.unit) 603)),.assign (.slot 48 29862) (.aggregate (.data 532 none) [(.move (.slot 49 29863)),(.move (.slot 50 29864))]),.dead 50,.dead 49],.call ⟨(.slot 41 1848),(.direct 834 "core::iter::traits::iterator::Iterator::any"),[(.move (.slot 42 29841)),(.move (.slot 48 29862))]⟩ 50 49⟩,
   ⟨50,[],.bool (.move (.slot 41 1848)) 51 52⟩,
   ⟨51,[.dead 48,.dead 43,.dead 42],.jump 32⟩,
   ⟨52,[.dead 48,.dead 43,.dead 42,.dead 41,.dead 37,.dead 33,.dead 29,.live 54,.live 55,.live 56,.live 57,.live 58,.live 59,.live 60,.live 61,.assign (.slot 61 533) (.use (.copy (.field (.deref (.slot 2 20205) 6911) (.adt 130 none) 0 533)) true)],.call ⟨(.slot 60 29906),(.direct 835 "snarks::packed_monomial::ntt_table"),[(.move (.slot 61 533))]⟩ 54 53⟩,
   ⟨54,[.dead 61],.call ⟨(.slot 59 29902),(.direct 836 "core::result::impl::branch"),[(.move (.slot 60 29906))]⟩ 55 18⟩,
   ⟨55,[.assign (.slot 125 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 126 1848) (.use (.lit (.bool true) 1848) true),.dead 60,.assign (.slot 62 1295) (.discriminant (.slot 59 29902))],.switchInt (.move (.slot 62 1295)) [(0,56),(1,57)] 22⟩,
   ⟨56,[.live 65,.assign (.slot 65 29896) (.use (.move (.field (.slot 59 29902) (.adt 535 (some 0)) 0 29896)) true),.assign (.slot 58 29896) (.use (.move (.slot 65 29896)) true),.dead 65,.assign (.slot 57 29898) (.ref .shared (.slot 58 29896) (.lit (.unit) 603))],.call ⟨(.slot 56 29886),(.direct 837 "alloc::sync::impl::deref"),[(.move (.slot 57 29898))]⟩ 59 58⟩,
   ⟨57,[.live 63,.assign (.slot 63 20222) (.use (.move (.field (.slot 59 29902) (.adt 535 (some 1)) 0 20222)) true),.live 64,.assign (.slot 64 20222) (.use (.move (.slot 63 20222)) true)],.call ⟨(.slot 0 20227),(.direct 832 "core::result::impl::from_residual"),[(.move (.slot 64 20222))]⟩ 61 60⟩,
   ⟨59,[.assign (.slot 55 29885) (.ref .shared (.deref (.slot 56 29886) 29883) (.lit (.unit) 603)),.dead 57],.call ⟨(.slot 54 457),(.direct 838 "algebra::transformation::concrete::prime64::impl::root"),[(.move (.slot 55 29885))]⟩ 63 58⟩,
   ⟨61,[.dead 64,.dead 63,.dead 57,.dead 55,.assign (.slot 137 1295) (.discriminant (.slot 59 29902))],.switchInt (.move (.slot 137 1295)) [(0,64)] 64⟩,
   ⟨63,[.dead 55],.drop (.slot 58 29896) 1428 65 60⟩,
   ⟨64,[.assign (.slot 125 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 126 1848) (.use (.lit (.bool false) 1848) true),.dead 59,.dead 58,.dead 56],.jump 66⟩,
   ⟨65,[.assign (.slot 128 1295) (.discriminant (.slot 59 29902))],.switchInt (.move (.slot 128 1295)) [(0,67)] 67⟩,
   ⟨66,[.dead 54],.jump 31⟩,
   ⟨67,[.assign (.slot 125 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 126 1848) (.use (.lit (.bool false) 1848) true),.dead 59,.dead 58,.dead 56,.live 66,.live 67,.live 68,.live 69,.live 70,.live 71,.assign (.slot 121 18657) (.use (.copy (.field (.deref (.slot 4 20207) 7049) (.adt 136 none) 0 17701)) false),.assign (.slot 71 17603) (.ref .shared (.deref (.slot 121 18657) 0) (.lit (.unit) 603))],.call ⟨(.slot 70 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 71 17603))]⟩ 69 68⟩,
   ⟨69,[.dead 71],.call ⟨(.slot 69 29916),(.direct 839 "core::result::impl::map_err"),[(.move (.slot 70 17543)),(.lit (.function 405) 20518)]⟩ 70 18⟩,
   ⟨70,[.dead 70],.call ⟨(.slot 68 29912),(.direct 840 "core::result::impl::branch"),[(.move (.slot 69 29916))]⟩ 71 18⟩,
   ⟨71,[.dead 69,.assign (.slot 72 1295) (.discriminant (.slot 68 29912))],.switchInt (.move (.slot 72 1295)) [(0,72),(1,73)] 22⟩,
   ⟨72,[.live 75,.assign (.slot 75 393) (.use (.copy (.field (.slot 68 29912) (.adt 537 (some 0)) 0 393)) true),.assign (.slot 67 393) (.use (.copy (.slot 75 393)) true),.dead 75,.live 76,.assign (.slot 76 29335) (.use (.copy (.field (.deref (.slot 4 20207) 7049) (.adt 136 none) 1 109075)) true),.assign (.slot 66 29334) (.aggregate (.tuple) [(.move (.slot 67 393)),(.move (.slot 76 29335))]),.dead 76,.dead 67,.assign (.slot 129 1295) (.discriminant (.slot 68 29912))],.switchInt (.move (.slot 129 1295)) [(1,74)] 74⟩,
   ⟨73,[.live 73,.assign (.slot 73 20222) (.use (.move (.field (.slot 68 29912) (.adt 537 (some 1)) 0 20222)) true),.live 74,.assign (.slot 74 20222) (.use (.move (.slot 73 20222)) true)],.call ⟨(.slot 0 20227),(.direct 832 "core::result::impl::from_residual"),[(.move (.slot 74 20222))]⟩ 76 75⟩,
   ⟨74,[.dead 68,.live 77,.live 78,.live 79,.live 80,.live 81,.assign (.slot 81 29925) (.ref .shared (.deref (.slot 5 19442) 7566) (.copy (.metadata (.slot 5 19442) 533)))],.call ⟨(.slot 80 28551),(.direct 770 "snarks::packed_oracle::oracle_contexts"),[(.move (.slot 81 29925))]⟩ 78 77⟩,
   ⟨76,[.dead 74,.dead 73,.dead 67,.assign (.slot 136 1295) (.discriminant (.slot 68 29912))],.switchInt (.move (.slot 136 1295)) [(1,79)] 79⟩,
   ⟨78,[.dead 81],.call ⟨(.slot 79 29924),(.direct 841 "core::result::impl::map_err"),[(.move (.slot 80 28551)),(.lit (.function 405) 20518)]⟩ 80 18⟩,
   ⟨79,[.dead 68],.jump 81⟩,
   ⟨80,[.dead 80],.call ⟨(.slot 78 29920),(.direct 842 "core::result::impl::branch"),[(.move (.slot 79 29924))]⟩ 82 18⟩,
   ⟨81,[.dead 66],.jump 66⟩,
   ⟨82,[.dead 79,.assign (.slot 82 1295) (.discriminant (.slot 78 29920))],.switchInt (.move (.slot 82 1295)) [(0,83),(1,84)] 22⟩,
   ⟨83,[.live 85,.assign (.slot 85 28534) (.use (.move (.field (.slot 78 29920) (.adt 539 (some 0)) 0 28534)) true),.assign (.slot 124 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 77 28534) (.use (.move (.slot 85 28534)) true),.dead 85,.assign (.slot 130 1295) (.discriminant (.slot 78 29920))],.switchInt (.move (.slot 130 1295)) [(0,85)] 85⟩,
   ⟨84,[.live 83,.assign (.slot 83 20222) (.use (.move (.field (.slot 78 29920) (.adt 539 (some 1)) 0 20222)) true),.live 84,.assign (.slot 84 20222) (.use (.move (.slot 83 20222)) true)],.call ⟨(.slot 0 20227),(.direct 832 "core::result::impl::from_residual"),[(.move (.slot 84 20222))]⟩ 87 86⟩,
   ⟨85,[.dead 78,.live 86,.live 87,.live 88,.live 89,.live 90,.assign (.slot 90 19634) (.ref .shared (.deref (.slot 6 20208) 7566) (.copy (.metadata (.slot 6 20208) 533)))],.call ⟨(.slot 89 28551),(.direct 770 "snarks::packed_oracle::oracle_contexts"),[(.move (.slot 90 19634))]⟩ 89 88⟩,
   ⟨87,[.dead 84,.dead 83,.assign (.slot 135 1295) (.discriminant (.slot 78 29920))],.switchInt (.move (.slot 135 1295)) [(0,90)] 90⟩,
   ⟨89,[.dead 90],.call ⟨(.slot 88 29924),(.direct 841 "core::result::impl::map_err"),[(.move (.slot 89 28551)),(.lit (.function 405) 20518)]⟩ 92 88⟩,
   ⟨90,[.dead 78],.jump 93⟩,
   ⟨92,[.dead 89],.call ⟨(.slot 87 29920),(.direct 842 "core::result::impl::branch"),[(.move (.slot 88 29924))]⟩ 95 88⟩,
   ⟨93,[.assign (.slot 124 1848) (.use (.lit (.bool false) 1848) true),.dead 77],.jump 81⟩,
   ⟨95,[.dead 88,.assign (.slot 91 1295) (.discriminant (.slot 87 29920))],.switchInt (.move (.slot 91 1295)) [(0,96),(1,97)] 22⟩,
   ⟨96,[.live 94,.assign (.slot 94 28534) (.use (.move (.field (.slot 87 29920) (.adt 539 (some 0)) 0 28534)) true),.assign (.slot 123 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 86 28534) (.use (.move (.slot 94 28534)) true),.dead 94,.assign (.slot 131 1295) (.discriminant (.slot 87 29920))],.switchInt (.move (.slot 131 1295)) [(0,98)] 98⟩,
   ⟨97,[.live 92,.assign (.slot 92 20222) (.use (.move (.field (.slot 87 29920) (.adt 539 (some 1)) 0 20222)) true),.live 93,.assign (.slot 93 20222) (.use (.move (.slot 92 20222)) true)],.call ⟨(.slot 0 20227),(.direct 832 "core::result::impl::from_residual"),[(.move (.slot 93 20222))]⟩ 100 99⟩,
   ⟨98,[.dead 87,.live 95,.live 96,.assign (.slot 96 29926) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 97,.live 98,.live 99,.live 145,.assign (.slot 145 20012) (.aggregate (.array 1335 44) [(.lit (.uint .u8 72) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 66) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 45) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 109) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 120) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 109) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 109) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 100) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 32) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 49) 1335),(.lit (.uint .u8 54) 1335)]),.live 146,.assign (.slot 146 97287) (.ref .shared (.slot 145 20012) (.lit (.unit) 603)),.assign (.slot 99 29929) (.use (.move (.slot 146 97287)) true),.assign (.slot 98 29928) (.ref .shared (.deref (.slot 99 29929) 20012) (.lit (.unit) 603)),.assign (.slot 97 21968) (.cast (.unsize 29928 109076 44) (.move (.slot 98 29928))),.dead 98,.live 100,.live 101,.live 102,.live 103,.assign (.slot 103 29963) (.use (.copy (.slot 2 20205)) true),.live 104,.assign (.slot 104 457) (.use (.copy (.slot 54 457)) true),.live 105,.assign (.slot 105 457) (.use (.copy (.slot 7 457)) true),.live 106,.live 107,.live 108,.live 109,.live 110,.assign (.slot 110 18656) (.ref .shared (.deref (.slot 3 6485) 0) (.lit (.unit) 603))],.call ⟨(.slot 109 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 110 18656))]⟩ 102 101⟩,
   ⟨100,[.dead 93,.dead 92,.assign (.slot 134 1295) (.discriminant (.slot 87 29920))],.switchInt (.move (.slot 134 1295)) [(0,103)] 103⟩,
   ⟨102,[.dead 110],.call ⟨(.slot 108 29916),(.direct 839 "core::result::impl::map_err"),[(.move (.slot 109 17543)),(.lit (.function 405) 20518)]⟩ 105 101⟩,
   ⟨103,[.dead 87],.jump 106⟩,
   ⟨105,[.dead 109],.call ⟨(.slot 107 29912),(.direct 840 "core::result::impl::branch"),[(.move (.slot 108 29916))]⟩ 108 101⟩,
   ⟨106,[.assign (.slot 123 1848) (.use (.lit (.bool false) 1848) true),.dead 86],.drop (.slot 77 28534) 1278 93 18⟩,
   ⟨108,[.assign (.slot 122 1848) (.use (.lit (.bool true) 1848) true),.dead 108,.assign (.slot 111 1295) (.discriminant (.slot 107 29912))],.switchInt (.move (.slot 111 1295)) [(0,109),(1,110)] 22⟩,
   ⟨109,[.live 114,.assign (.slot 114 393) (.use (.copy (.field (.slot 107 29912) (.adt 537 (some 0)) 0 393)) true),.assign (.slot 106 393) (.use (.copy (.slot 114 393)) true),.dead 114,.live 115,.assign (.slot 115 29965) (.use (.copy (.slot 66 29334)) true),.live 116,.assign (.slot 124 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 116 28534) (.use (.move (.slot 77 28534)) true),.live 117,.assign (.slot 123 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 117 28534) (.use (.move (.slot 86 28534)) true),.assign (.slot 102 29962) (.aggregate (.tuple) [(.move (.slot 103 29963)),(.move (.slot 104 457)),(.move (.slot 105 457)),(.move (.slot 106 393)),(.move (.slot 115 29965)),(.move (.slot 116 28534)),(.move (.slot 117 28534))]),.dead 117,.dead 116,.dead 115,.dead 106,.dead 105,.dead 104,.dead 103,.assign (.slot 101 29958) (.ref .shared (.slot 102 29962) (.lit (.unit) 603)),.assign (.slot 100 29953) (.ref .shared (.deref (.slot 101 29958) 109080) (.lit (.unit) 603))],.call ⟨(.slot 95 603),(.direct 843 "helper::transcript::impl::append_message"),[(.move (.slot 96 29926)),(.move (.slot 97 21968)),(.move (.slot 100 29953))]⟩ 112 111⟩,
   ⟨110,[.live 112,.assign (.slot 112 20222) (.use (.move (.field (.slot 107 29912) (.adt 537 (some 1)) 0 20222)) true),.live 113,.assign (.slot 113 20222) (.use (.move (.slot 112 20222)) true)],.call ⟨(.slot 0 20227),(.direct 832 "core::result::impl::from_residual"),[(.move (.slot 113 20222))]⟩ 114 113⟩,
   ⟨112,[.dead 100,.dead 97,.dead 96],.drop (.slot 102 29962) 1431 116 113⟩,
   ⟨114,[.dead 113,.dead 112,.dead 106,.dead 105,.dead 104,.dead 103,.dead 100,.dead 97,.dead 96,.assign (.slot 133 1295) (.discriminant (.slot 107 29912))],.switchInt (.move (.slot 133 1295)) [(1,117)] 117⟩,
   ⟨116,[.assign (.slot 132 1295) (.discriminant (.slot 107 29912))],.switchInt (.move (.slot 132 1295)) [(1,118)] 118⟩,
   ⟨117,[.assign (.slot 122 1848) (.use (.lit (.bool false) 1848) true),.dead 107,.dead 102,.dead 101,.dead 99,.dead 95],.drop (.slot 86 28534) 1278 106 88⟩,
   ⟨118,[.assign (.slot 122 1848) (.use (.lit (.bool false) 1848) true),.dead 107,.dead 102,.dead 101,.dead 99,.dead 95,.live 118,.assign (.slot 118 603) (.aggregate (.tuple) []),.assign (.slot 0 20227) (.aggregate (.data 330 (some 0)) [(.move (.slot 118 603))]),.dead 118,.assign (.slot 123 1848) (.use (.lit (.bool false) 1848) true),.dead 86,.assign (.slot 124 1848) (.use (.lit (.bool false) 1848) true),.dead 77,.dead 66,.dead 54,.dead 20,.dead 18,.dead 144,.dead 143,.dead 142,.dead 141,.dead 140,.dead 139,.dead 138,.dead 137,.dead 136,.dead 135,.dead 134,.dead 133,.dead 132,.dead 131,.dead 130,.dead 129,.dead 128,.dead 127,.dead 126,.dead 125,.dead 124,.dead 123,.dead 122,.dead 121,.dead 120,.dead 119,.dead 111,.dead 91,.dead 82,.dead 72,.dead 62,.dead 25,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1,.dead 146,.dead 145],.ret⟩]⟩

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
end helper12

namespace rotationStep
def ullbc : Body :=
  ⟨467,2,[11511,33228,33173,533,33233,10787,33234,2599,33235,33236,457,458,33237,27857,33180,533,6911,1458,6919,6929,6933,33238,33239,33240,1295,1824,1824,6919,7050,6503,33242,33243,22307,33244,21950,33245,533,7049,6513,533,1848,32059,33246,29314,10813,533,7642,7652,7656,7670,33247,33248,22804,29600,33249,18720,10823,33251,23533,33252,33253,33254,33255,533,7711,7049,18644,33256,7049,18645,33258,33260,533,533,29950,33261,33262,533,533,33264,33265,33266,33268,533,1295,1824,1824,7642,7050,33286,28044,33288,33289,33290,33296,533,33285,7050,33314,28044,19668,33315,33316,7338,533,533,533,33313,7726,7736,7740,7754,33317,33318,33320,33321,26649,33322,33323,33324,33325,33326,33327,33328,33329,33330,33331,457,33333,33334,33335,33337,533,1295,1824,1824,7726,11381,7642,7726,17675,17676,33338,21791,33339,33340,21897,33341,33342,26696,26697,26698,33343,17702,1848,1295,1295,1295,1295,1295,1295,1295,1295,1295],
  [⟨0,[.live 0,.live 3,.live 4,.live 5,.live 24,.live 40,.live 84,.live 133,.live 140,.live 141,.live 142,.live 143,.live 144,.live 145,.live 146,.live 147,.live 148,.live 149,.live 150,.live 151,.live 152,.live 153,.live 154,.live 155,.live 156,.live 157,.live 158,.live 159,.live 160,.live 161,.live 162,.live 163,.assign (.slot 3 533) (.use (.move (.field (.slot 2 33173) (.tuple 3) 0 533)) false),.assign (.slot 4 33233) (.use (.move (.field (.slot 2 33173) (.tuple 3) 1 33163)) false),.assign (.slot 5 10787) (.use (.move (.field (.slot 2 33173) (.tuple 3) 2 33164)) false),.assign (.slot 154 1848) (.use (.lit (.bool false) 1848) true),.mention (.deref (.slot 4 33233) 109158),.live 6,.assign (.slot 6 33234) (.use (.copy (.field (.deref (.slot 4 33233) 109163) (.tuple 5) 0 109164)) true),.live 7,.assign (.slot 7 2599) (.use (.copy (.field (.deref (.slot 4 33233) 109169) (.tuple 5) 1 109170)) true),.live 8,.assign (.slot 8 33235) (.use (.copy (.field (.deref (.slot 4 33233) 109175) (.tuple 5) 2 109176)) true),.live 9,.assign (.slot 9 33236) (.use (.copy (.field (.deref (.slot 4 33233) 109181) (.tuple 5) 3 109182)) true),.live 10,.assign (.slot 10 457) (.use (.copy (.field (.deref (.slot 4 33233) 109187) (.tuple 5) 4 457)) true),.live 11,.live 12,.live 13,.live 14,.assign (.slot 14 33180) (.ref .shared (.deref (.slot 8 33235) 10846) (.lit (.unit) 603)),.live 15,.assign (.slot 15 533) (.use (.copy (.slot 3 533)) true)],.call ⟨(.slot 13 27857),(.direct 995 "alloc::vec::impl::index"),[(.move (.slot 14 33180)),(.move (.slot 15 533))]⟩ 2 1⟩,
   ⟨2,[.assign (.slot 12 33237) (.ref .shared (.deref (.slot 13 27857) 6900) (.lit (.unit) 603)),.dead 15,.dead 14],.call ⟨(.slot 11 458),(.direct 89 "snarks::packed_pbs::canonical::impl::borrowed"),[(.move (.slot 12 33237))]⟩ 4 3⟩,
   ⟨4,[.dead 12,.dead 13,.live 18,.live 19,.live 20,.live 21,.assign (.slot 21 33238) (.ref .shared (.deref (.slot 7 2599) 2597) (.lit (.unit) 603)),.live 22,.live 23,.assign (.slot 23 33240) (.ref .shared (.slot 11 458) (.lit (.unit) 603)),.assign (.slot 22 33239) (.ref .shared (.deref (.slot 23 33240) 458) (.lit (.unit) 603))],.call ⟨(.slot 20 6933),(.direct 90 "snarks::packed_pbs::public_inputs"),[(.move (.slot 21 33238)),(.move (.slot 22 33239))]⟩ 6 5⟩,
   ⟨6,[.dead 22,.dead 21],.call ⟨(.slot 19 6929),(.direct 91 "core::result::impl::branch"),[(.move (.slot 20 6933))]⟩ 8 7⟩,
   ⟨8,[.dead 20,.assign (.slot 24 1295) (.discriminant (.slot 19 6929))],.switchInt (.move (.slot 24 1295)) [(0,9),(1,10)] 11⟩,
   ⟨9,[.live 27,.assign (.slot 27 6919) (.use (.move (.field (.slot 19 6929) (.adt 131 (some 0)) 0 6919)) true),.assign (.slot 18 6919) (.use (.move (.slot 27 6919)) true),.dead 27,.live 16,.assign (.slot 16 6911) (.use (.move (.field (.slot 18 6919) (.tuple 2) 0 6911)) true),.live 17,.assign (.slot 17 1458) (.use (.move (.field (.slot 18 6919) (.tuple 2) 1 1458)) true),.assign (.slot 155 1295) (.discriminant (.slot 19 6929))],.switchInt (.move (.slot 155 1295)) [(0,12)] 12⟩,
   ⟨10,[.live 25,.assign (.slot 25 1824) (.use (.move (.field (.slot 19 6929) (.adt 131 (some 1)) 0 1824)) true),.live 26,.assign (.slot 26 1824) (.use (.move (.slot 25 1824)) true)],.call ⟨(.slot 0 11511),(.direct 996 "core::result::impl::from_residual"),[(.move (.slot 26 1824))]⟩ 14 13⟩,
   ⟨11,[.dead 163,.dead 162,.dead 161,.dead 160,.dead 159,.dead 158,.dead 157,.dead 156,.dead 155,.dead 154,.dead 153,.dead 152,.dead 151,.dead 150,.dead 149,.dead 148,.dead 147,.dead 146,.dead 145,.dead 144,.dead 143,.dead 142,.dead 141,.dead 140,.dead 133,.dead 84,.dead 40,.dead 24,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨12,[.dead 23,.dead 19,.dead 18,.live 28,.live 29,.assign (.slot 140 17675) (.use (.copy (.field (.deref (.slot 6 33234) 2020) (.adt 43 none) 0 33538)) false),.assign (.slot 29 6503) (.ref .shared (.deref (.slot 140 17675) 0) (.lit (.unit) 603)),.live 30,.live 31,.live 32,.live 33,.live 34,.live 35,.assign (.slot 35 33245) (.ref .shared (.field (.deref (.slot 5 10787) 2520) (.adt 45 none) 1 10708) (.lit (.unit) 603)),.live 36,.assign (.slot 36 533) (.use (.copy (.slot 3 533)) true)],.call ⟨(.slot 34 21950),(.direct 156 "alloc::vec::impl::index"),[(.move (.slot 35 33245)),(.move (.slot 36 533))]⟩ 16 15⟩,
   ⟨14,[.dead 26,.dead 25,.assign (.slot 160 1295) (.discriminant (.slot 19 6929))],.switchInt (.move (.slot 160 1295)) [(0,17)] 17⟩,
   ⟨16,[.dead 36,.dead 35,.assign (.slot 33 33244) (.ref .shared (.deref (.slot 34 21950) 3223) (.lit (.unit) 603)),.assign (.slot 32 22307) (.ref .shared (.deref (.slot 33 33244) 3223) (.lit (.unit) 603))],.call ⟨(.slot 31 33243),(.direct 97 "alloc::vec::impl::deref"),[(.move (.slot 32 22307))]⟩ 20 15⟩,
   ⟨17,[.dead 23,.dead 19,.dead 18],.jump 21⟩,
   ⟨20,[.assign (.slot 30 33242) (.ref .shared (.deref (.slot 31 33243) 7055) (.copy (.metadata (.slot 31 33243) 533))),.dead 32],.call ⟨(.slot 28 7050),(.direct 98 "snarks::packed_pbs::canonical::public"),[(.move (.slot 29 6503)),(.move (.slot 30 33242))]⟩ 23 15⟩,
   ⟨21,[.dead 11,.dead 10,.dead 9,.dead 8,.dead 7,.dead 6,.dead 163,.dead 162,.dead 161,.dead 160,.dead 159,.dead 158,.dead 157,.dead 156,.dead 155,.dead 154,.dead 153,.dead 152,.dead 151,.dead 150,.dead 149,.dead 148,.dead 147,.dead 146,.dead 145,.dead 144,.dead 143,.dead 142,.dead 141,.dead 140,.dead 133,.dead 84,.dead 40,.dead 24,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨23,[.dead 30,.dead 29,.dead 34,.dead 33,.dead 31,.live 37,.live 38,.live 39,.assign (.slot 39 533) (.use (.lit (.uint .usize 0) 533) true),.assign (.slot 40 1848) (.binary .lt (.copy (.slot 39 533)) (.lit (.uint .usize 4) 533))],.check (.move (.slot 40 1848)) true (.bounds (.lit (.uint .usize 4) 533) (.copy (.slot 40 533))) 25 24⟩,
   ⟨25,[.assign (.slot 141 17676) (.use (.copy (.index (.field (.deref (.slot 6 33234) 2020) (.adt 43 none) 6 109188) (.copy 39 533) 109189)) false),.assign (.slot 38 6513) (.ref .shared (.deref (.slot 141 17676) 0) (.lit (.unit) 603)),.live 41,.live 42,.live 43,.live 44,.assign (.slot 44 10813) (.ref .shared (.field (.deref (.slot 5 10787) 2520) (.adt 45 none) 2 3223) (.lit (.unit) 603)),.live 45,.assign (.slot 45 533) (.use (.copy (.slot 3 533)) true)],.call ⟨(.slot 43 29314),(.direct 997 "alloc::vec::impl::index"),[(.move (.slot 44 10813)),(.move (.slot 45 533))]⟩ 27 24⟩,
   ⟨27,[.dead 45,.dead 44,.assign (.slot 42 33246) (.ref .shared (.deref (.slot 43 29314) 3182) (.lit (.unit) 603)),.assign (.slot 41 32059) (.ref .shared (.deref (.slot 42 33246) 3182) (.lit (.unit) 603)),.assign (.slot 37 7049) (.aggregate (.data 136 none) [(.move (.slot 38 6513)),(.move (.slot 41 32059))]),.dead 41,.dead 38,.dead 42,.dead 39,.live 46,.live 47,.live 48,.live 49,.live 50,.live 51,.assign (.slot 142 33338) (.use (.copy (.field (.deref (.slot 1 33228) 21637) (.adt 211 none) 0 109190)) false),.assign (.slot 51 33248) (.ref .exclusive (.deref (.slot 142 33338) 1954) (.lit (.unit) 603)),.assign (.slot 50 33247) (.ref .twoPhase (.deref (.slot 51 33248) 1954) (.lit (.unit) 603)),.live 52,.assign (.slot 52 22804) (.ref .shared (.deref (.slot 9 33236) 7680) (.lit (.unit) 603)),.live 53,.live 54,.live 55,.live 56,.assign (.slot 56 10823) (.ref .shared (.slot 17 1458) (.lit (.unit) 603)),.assign (.slot 55 18720) (.ref .shared (.deref (.slot 56 10823) 1458) (.lit (.unit) 603))],.call ⟨(.slot 54 33249),(.direct 73 "alloc::vec::impl::deref"),[(.move (.slot 55 18720))]⟩ 28 24⟩,
   ⟨28,[.assign (.slot 53 29600) (.ref .shared (.deref (.slot 54 33249) 1371) (.copy (.metadata (.slot 54 33249) 533))),.dead 55,.live 57,.live 58,.live 59,.live 60,.live 61,.live 62,.assign (.slot 62 33255) (.ref .shared (.field (.deref (.slot 5 10787) 2520) (.adt 45 none) 3 1459) (.lit (.unit) 603)),.live 63,.assign (.slot 63 533) (.use (.copy (.slot 3 533)) true)],.call ⟨(.slot 61 33254),(.direct 160 "alloc::vec::impl::index"),[(.move (.slot 62 33255)),(.move (.slot 63 533))]⟩ 29 24⟩,
   ⟨29,[.dead 63,.dead 62,.assign (.slot 60 33253) (.ref .shared (.deref (.slot 61 33254) 1458) (.lit (.unit) 603)),.assign (.slot 59 33252) (.ref .shared (.deref (.slot 60 33253) 1458) (.lit (.unit) 603))],.call ⟨(.slot 58 23533),(.direct 73 "alloc::vec::impl::deref"),[(.move (.slot 59 33252))]⟩ 30 24⟩,
   ⟨30,[.assign (.slot 57 33251) (.ref .shared (.deref (.slot 58 23533) 1371) (.copy (.metadata (.slot 58 23533) 533))),.dead 59,.live 64,.live 65,.live 66,.assign (.slot 143 21791) (.use (.copy (.field (.slot 37 7049) (.adt 136 none) 0 18028)) false),.assign (.slot 66 18644) (.ref .shared (.deref (.slot 143 21791) 0) (.lit (.unit) 603)),.live 67,.assign (.slot 144 33339) (.use (.copy (.field (.slot 37 7049) (.adt 136 none) 1 109191)) false),.assign (.slot 67 33256) (.ref .shared (.deref (.slot 144 33339) 3182) (.lit (.unit) 603)),.assign (.slot 65 7049) (.aggregate (.data 136 none) [(.move (.slot 66 18644)),(.move (.slot 67 33256))]),.dead 67,.dead 66,.live 68,.live 69,.live 70,.live 71,.assign (.slot 71 33260) (.ref .shared (.slot 28 7050) (.lit (.unit) 603)),.live 72,.live 73,.assign (.slot 145 33340) (.use (.copy (.field (.deref (.slot 1 33228) 21637) (.adt 211 none) 1 109192)) false),.assign (.slot 73 533) (.use (.copy (.deref (.slot 145 33340) 533)) true),.assign (.slot 72 533) (.binary .wrapMul (.lit (.uint .usize 2) 533) (.move (.slot 73 533))),.dead 73],.call ⟨(.slot 70 33258),(.direct 104 "alloc::vec::impl::index"),[(.move (.slot 71 33260)),(.move (.slot 72 533))]⟩ 31 24⟩,
   ⟨31,[.dead 72,.dead 71,.assign (.slot 146 21897) (.use (.copy (.field (.deref (.slot 70 33258) 7049) (.adt 136 none) 0 26786)) false),.assign (.slot 69 18645) (.ref .shared (.deref (.slot 146 21897) 0) (.lit (.unit) 603)),.live 74,.live 75,.live 76,.assign (.slot 76 33262) (.ref .shared (.slot 28 7050) (.lit (.unit) 603)),.live 77,.live 78,.assign (.slot 147 33341) (.use (.copy (.field (.deref (.slot 1 33228) 21637) (.adt 211 none) 1 109193)) false),.assign (.slot 78 533) (.use (.copy (.deref (.slot 147 33341) 533)) true),.assign (.slot 77 533) (.binary .wrapMul (.lit (.uint .usize 2) 533) (.move (.slot 78 533))),.dead 78],.call ⟨(.slot 75 33261),(.direct 104 "alloc::vec::impl::index"),[(.move (.slot 76 33262)),(.move (.slot 77 533))]⟩ 32 24⟩,
   ⟨32,[.dead 77,.dead 76,.assign (.slot 148 33342) (.use (.copy (.field (.deref (.slot 75 33261) 7049) (.adt 136 none) 1 109194)) false),.assign (.slot 74 29950) (.ref .shared (.deref (.slot 148 33342) 3182) (.lit (.unit) 603)),.assign (.slot 68 7049) (.aggregate (.data 136 none) [(.move (.slot 69 18645)),(.move (.slot 74 29950))]),.dead 74,.dead 69,.assign (.slot 64 7711) (.aggregate (.array 7049 2) [(.move (.slot 65 7049)),(.move (.slot 68 7049))]),.dead 68,.dead 65,.live 79,.live 80,.live 81,.live 82,.assign (.slot 82 33268) (.ref .shared (.field (.deref (.slot 5 10787) 2520) (.adt 45 none) 6 10744) (.lit (.unit) 603)),.live 83,.assign (.slot 83 533) (.use (.copy (.slot 3 533)) true)],.call ⟨(.slot 81 33266),(.direct 998 "alloc::vec::impl::index"),[(.move (.slot 82 33268)),(.move (.slot 83 533))]⟩ 33 24⟩,
   ⟨33,[.dead 83,.dead 82,.assign (.slot 80 33265) (.ref .shared (.deref (.slot 81 33266) 3538) (.lit (.unit) 603)),.assign (.slot 79 33264) (.ref .shared (.deref (.slot 80 33265) 3538) (.lit (.unit) 603))],.call ⟨(.slot 49 7670),(.direct 122 "snarks::packed_accumulator::verify_virtual_cmux_deferred"),[(.move (.slot 50 33247)),(.move (.slot 52 22804)),(.move (.slot 53 29600)),(.move (.slot 57 33251)),(.move (.slot 64 7711)),(.move (.slot 79 33264))]⟩ 34 24⟩,
   ⟨34,[.dead 79,.dead 64,.dead 57,.dead 53,.dead 52,.dead 50],.call ⟨(.slot 48 7656),(.direct 123 "core::result::impl::map_err"),[(.move (.slot 49 7670)),(.lit (.function 120) 10188)]⟩ 35 24⟩,
   ⟨35,[.dead 49],.call ⟨(.slot 47 7652),(.direct 124 "core::result::impl::branch"),[(.move (.slot 48 7656))]⟩ 36 24⟩,
   ⟨36,[.dead 48,.assign (.slot 84 1295) (.discriminant (.slot 47 7652))],.switchInt (.move (.slot 84 1295)) [(0,37),(1,38)] 11⟩,
   ⟨37,[.live 87,.assign (.slot 87 7642) (.use (.move (.field (.slot 47 7652) (.adt 157 (some 0)) 0 7642)) true),.assign (.slot 154 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 46 7642) (.use (.move (.slot 87 7642)) true),.dead 87,.assign (.slot 156 1295) (.discriminant (.slot 47 7652))],.switchInt (.move (.slot 156 1295)) [(0,39)] 39⟩,
   ⟨38,[.live 85,.assign (.slot 85 1824) (.use (.move (.field (.slot 47 7652) (.adt 157 (some 1)) 0 1824)) true),.live 86,.assign (.slot 86 1824) (.use (.move (.slot 85 1824)) true)],.call ⟨(.slot 0 11511),(.direct 996 "core::result::impl::from_residual"),[(.move (.slot 86 1824))]⟩ 41 40⟩,
   ⟨39,[.dead 81,.dead 80,.dead 75,.dead 70,.dead 61,.dead 60,.dead 58,.dead 56,.dead 54,.dead 51,.dead 47,.live 88,.live 89,.live 90,.live 91,.live 92,.live 93,.assign (.slot 93 33290) (.ref .shared (.slot 28 7050) (.lit (.unit) 603)),.live 94,.live 95,.assign (.slot 149 26696) (.use (.copy (.field (.deref (.slot 1 33228) 21637) (.adt 211 none) 1 109195)) false),.assign (.slot 95 533) (.use (.copy (.deref (.slot 149 26696) 533)) true),.assign (.slot 94 33296) (.aggregate (.data 617 none) [(.move (.slot 95 533))]),.dead 95],.call ⟨(.slot 92 33289),(.direct 999 "alloc::vec::impl::index"),[(.move (.slot 93 33290)),(.move (.slot 94 33296))]⟩ 43 42⟩,
   ⟨41,[.dead 86,.dead 85,.assign (.slot 159 1295) (.discriminant (.slot 47 7652))],.switchInt (.move (.slot 159 1295)) [(0,44)] 44⟩,
   ⟨43,[.assign (.slot 91 33288) (.ref .shared (.deref (.slot 92 33289) 7566) (.copy (.metadata (.slot 92 33289) 533))),.dead 94,.dead 93],.call ⟨(.slot 90 28044),(.direct 746 "core::slice::impl::iter"),[(.move (.slot 91 33288))]⟩ 46 42⟩,
   ⟨44,[.dead 81,.dead 80,.dead 75,.dead 70,.dead 61,.dead 60,.dead 58,.dead 56,.dead 54,.dead 51,.dead 47],.jump 47⟩,
   ⟨46,[.dead 91,.live 96,.assign (.slot 96 33285) (.aggregate (.data 616 none) [])],.call ⟨(.slot 89 33286),(.direct 1000 "core::iter::traits::iterator::Iterator::map"),[(.move (.slot 90 28044)),(.move (.slot 96 33285))]⟩ 49 42⟩,
   ⟨47,[.assign (.slot 154 1848) (.use (.lit (.bool false) 1848) true),.dead 46,.dead 43,.dead 37],.drop (.slot 28 7050) 348 50 15⟩,
   ⟨49,[.dead 96,.dead 90],.call ⟨(.slot 88 7050),(.direct 1001 "core::iter::traits::iterator::Iterator::collect"),[(.move (.slot 89 33286))]⟩ 51 42⟩,
   ⟨50,[.dead 28],.drop (.slot 17 1458) 338 52 18⟩,
   ⟨51,[.dead 89,.dead 92,.live 97,.live 98,.live 99,.live 100,.live 101,.live 102,.assign (.slot 102 33316) (.ref .shared (.slot 28 7050) (.lit (.unit) 603)),.live 103,.live 104,.assign (.slot 150 26697) (.use (.copy (.field (.deref (.slot 1 33228) 21637) (.adt 211 none) 1 109196)) false),.assign (.slot 104 533) (.use (.copy (.deref (.slot 150 26697) 533)) true),.live 105,.live 106,.assign (.slot 151 26698) (.use (.copy (.field (.deref (.slot 1 33228) 21637) (.adt 211 none) 1 109197)) false),.assign (.slot 106 533) (.use (.copy (.deref (.slot 151 26698) 533)) true),.assign (.slot 105 533) (.binary .wrapMul (.lit (.uint .usize 2) 533) (.move (.slot 106 533))),.dead 106,.assign (.slot 103 7338) (.aggregate (.data 144 none) [(.move (.slot 104 533)),(.move (.slot 105 533))]),.dead 105,.dead 104],.call ⟨(.slot 101 33315),(.direct 1002 "alloc::vec::impl::index"),[(.move (.slot 102 33316)),(.move (.slot 103 7338))]⟩ 54 53⟩,
   ⟨52,[.dead 17],.drop (.slot 16 6911) 341 55 7⟩,
   ⟨54,[.assign (.slot 100 19668) (.ref .shared (.deref (.slot 101 33315) 7566) (.copy (.metadata (.slot 101 33315) 533))),.dead 103,.dead 102],.call ⟨(.slot 99 28044),(.direct 746 "core::slice::impl::iter"),[(.move (.slot 100 19668))]⟩ 57 53⟩,
   ⟨55,[.dead 16],.jump 21⟩,
   ⟨57,[.dead 100,.live 107,.assign (.slot 107 33313) (.aggregate (.data 619 none) [])],.call ⟨(.slot 98 33314),(.direct 1003 "core::iter::traits::iterator::Iterator::map"),[(.move (.slot 99 28044)),(.move (.slot 107 33313))]⟩ 58 53⟩,
   ⟨58,[.dead 107,.dead 99],.call ⟨(.slot 97 7050),(.direct 1004 "core::iter::traits::iterator::Iterator::collect"),[(.move (.slot 98 33314))]⟩ 59 53⟩,
   ⟨59,[.dead 98,.dead 101,.live 108,.live 109,.live 110,.live 111,.live 112,.live 113,.assign (.slot 152 33343) (.use (.copy (.field (.deref (.slot 1 33228) 21637) (.adt 211 none) 0 109198)) false),.assign (.slot 113 33318) (.ref .exclusive (.deref (.slot 152 33343) 1954) (.lit (.unit) 603)),.assign (.slot 112 33317) (.ref .twoPhase (.deref (.slot 113 33318) 1954) (.lit (.unit) 603)),.live 114,.live 115,.assign (.slot 115 33321) (.ref .shared (.slot 16 6911) (.lit (.unit) 603)),.assign (.slot 114 33320) (.ref .shared (.deref (.slot 115 33321) 6911) (.lit (.unit) 603)),.live 116,.assign (.slot 153 17702) (.use (.copy (.field (.deref (.slot 6 33234) 2020) (.adt 43 none) 7 109199)) false),.assign (.slot 116 26649) (.ref .shared (.deref (.slot 153 17702) 0) (.lit (.unit) 603)),.live 117,.live 118,.assign (.slot 118 33323) (.ref .shared (.slot 37 7049) (.lit (.unit) 603)),.assign (.slot 117 33322) (.ref .shared (.deref (.slot 118 33323) 7049) (.lit (.unit) 603)),.live 119,.live 120,.live 121,.live 122,.assign (.slot 122 33327) (.ref .shared (.slot 88 7050) (.lit (.unit) 603)),.assign (.slot 121 33326) (.ref .shared (.deref (.slot 122 33327) 7050) (.lit (.unit) 603))],.call ⟨(.slot 120 33325),(.direct 111 "alloc::vec::impl::deref"),[(.move (.slot 121 33326))]⟩ 61 60⟩,
   ⟨61,[.assign (.slot 119 33324) (.ref .shared (.deref (.slot 120 33325) 7566) (.copy (.metadata (.slot 120 33325) 533))),.dead 121,.live 123,.live 124,.live 125,.live 126,.assign (.slot 126 33331) (.ref .shared (.slot 97 7050) (.lit (.unit) 603)),.assign (.slot 125 33330) (.ref .shared (.deref (.slot 126 33331) 7050) (.lit (.unit) 603))],.call ⟨(.slot 124 33329),(.direct 111 "alloc::vec::impl::deref"),[(.move (.slot 125 33330))]⟩ 63 60⟩,
   ⟨63,[.assign (.slot 123 33328) (.ref .shared (.deref (.slot 124 33329) 7566) (.copy (.metadata (.slot 124 33329) 533))),.dead 125,.live 127,.assign (.slot 127 457) (.use (.copy (.slot 10 457)) true),.live 128,.live 129,.live 130,.live 131,.assign (.slot 131 33337) (.ref .shared (.field (.deref (.slot 5 10787) 2520) (.adt 45 none) 7 10750) (.lit (.unit) 603)),.live 132,.assign (.slot 132 533) (.use (.copy (.slot 3 533)) true)],.call ⟨(.slot 130 33335),(.direct 1005 "alloc::vec::impl::index"),[(.move (.slot 131 33337)),(.move (.slot 132 533))]⟩ 64 60⟩,
   ⟨64,[.dead 132,.dead 131,.assign (.slot 129 33334) (.ref .shared (.deref (.slot 130 33335) 3642) (.lit (.unit) 603)),.assign (.slot 128 33333) (.ref .shared (.deref (.slot 129 33334) 3642) (.lit (.unit) 603))],.call ⟨(.slot 111 7754),(.direct 125 "snarks::packed_monomial::canonical::verify_virtual_cmux_deferred"),[(.move (.slot 112 33317)),(.move (.slot 114 33320)),(.move (.slot 116 26649)),(.move (.slot 117 33322)),(.move (.slot 119 33324)),(.move (.slot 123 33328)),(.move (.slot 127 457)),(.move (.slot 128 33333))]⟩ 65 60⟩,
   ⟨65,[.dead 128,.dead 127,.dead 123,.dead 119,.dead 117,.dead 116,.dead 114,.dead 112],.call ⟨(.slot 110 7740),(.direct 126 "core::result::impl::map_err"),[(.move (.slot 111 7754)),(.lit (.function 127) 10326)]⟩ 66 60⟩,
   ⟨66,[.dead 111],.call ⟨(.slot 109 7736),(.direct 128 "core::result::impl::branch"),[(.move (.slot 110 7740))]⟩ 67 60⟩,
   ⟨67,[.dead 110,.assign (.slot 133 1295) (.discriminant (.slot 109 7736))],.switchInt (.move (.slot 133 1295)) [(0,68),(1,69)] 11⟩,
   ⟨68,[.live 136,.assign (.slot 136 7726) (.use (.move (.field (.slot 109 7736) (.adt 165 (some 0)) 0 7726)) true),.assign (.slot 108 7726) (.use (.move (.slot 136 7726)) true),.dead 136,.assign (.slot 157 1295) (.discriminant (.slot 109 7736))],.switchInt (.move (.slot 157 1295)) [(0,70)] 70⟩,
   ⟨69,[.live 134,.assign (.slot 134 1824) (.use (.move (.field (.slot 109 7736) (.adt 165 (some 1)) 0 1824)) true),.live 135,.assign (.slot 135 1824) (.use (.move (.slot 134 1824)) true)],.call ⟨(.slot 0 11511),(.direct 996 "core::result::impl::from_residual"),[(.move (.slot 135 1824))]⟩ 72 71⟩,
   ⟨70,[.dead 130,.dead 129,.dead 126,.dead 124,.dead 122,.dead 120,.dead 118,.dead 115,.dead 113,.dead 109,.live 137,.live 138,.assign (.slot 154 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 138 7642) (.use (.move (.slot 46 7642)) true),.live 139,.assign (.slot 139 7726) (.use (.move (.slot 108 7726)) true),.assign (.slot 137 11381) (.aggregate (.tuple) [(.move (.slot 138 7642)),(.move (.slot 139 7726))]),.dead 139,.dead 138,.assign (.slot 0 11511) (.aggregate (.data 212 (some 0)) [(.move (.slot 137 11381))]),.dead 137,.dead 108],.drop (.slot 97 7050) 348 73 53⟩,
   ⟨72,[.dead 135,.dead 134,.assign (.slot 158 1295) (.discriminant (.slot 109 7736))],.switchInt (.move (.slot 158 1295)) [(0,74)] 74⟩,
   ⟨73,[.dead 97],.drop (.slot 88 7050) 348 75 42⟩,
   ⟨74,[.dead 130,.dead 129,.dead 126,.dead 124,.dead 122,.dead 120,.dead 118,.dead 115,.dead 113,.dead 109,.dead 108],.drop (.slot 97 7050) 348 76 53⟩,
   ⟨75,[.dead 88,.assign (.slot 154 1848) (.use (.lit (.bool false) 1848) true),.dead 46,.dead 43,.dead 37],.drop (.slot 28 7050) 348 77 15⟩,
   ⟨76,[.dead 97],.drop (.slot 88 7050) 348 78 42⟩,
   ⟨77,[.dead 28],.drop (.slot 17 1458) 338 79 18⟩,
   ⟨78,[.dead 88],.drop (.slot 46 7642) 395 47 24⟩,
   ⟨79,[.dead 17],.drop (.slot 16 6911) 341 80 7⟩,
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
  ⟨584,4,[23933,6378,533,533,6380,7479,533,533,1848,533,533,1458,22001,22002,533,603,43409,7478,43413,23951,15521,15522,30395,18445,1295,41069,41069,7478,7479,1848,1848,1295,1295,1295],
  [⟨0,[.live 0,.live 24,.live 29,.live 30,.live 31,.live 32,.live 33,.assign (.slot 30 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 29 1848) (.use (.lit (.bool false) 1848) true),.live 5,.live 6,.assign (.slot 6 533) (.use (.copy (.slot 2 533)) true)],.call ⟨(.slot 5 7479),(.direct 602 "alloc::vec::impl::with_capacity"),[(.move (.slot 6 533))]⟩ 2 1⟩,
   ⟨2,[.dead 6,.live 7,.assign (.slot 7 533) (.use (.lit (.uint .usize 0) 533) true)],.jump 3⟩,
   ⟨3,[.live 8,.live 9,.assign (.slot 9 533) (.use (.copy (.slot 7 533)) true),.live 10,.assign (.slot 10 533) (.use (.copy (.slot 2 533)) true),.assign (.slot 8 1848) (.binary .lt (.move (.slot 9 533)) (.move (.slot 10 533)))],.bool (.move (.slot 8 1848)) 4 5⟩,
   ⟨4,[.dead 10,.dead 9,.live 11,.live 12,.assign (.slot 12 22001) (.ref .twoPhase (.deref (.slot 1 6378) 1954) (.lit (.unit) 603)),.live 13,.assign (.slot 13 22002) (.use (.copy (.slot 4 6380)) true),.live 14,.assign (.slot 14 533) (.use (.copy (.slot 3 533)) true)],.call ⟨(.slot 11 1458),(.direct 486 "helper::transcript::impl::get_vec_challenge"),[(.move (.slot 12 22001)),(.move (.slot 13 22002)),(.move (.slot 14 533))]⟩ 7 6⟩,
   ⟨5,[.dead 10,.dead 9,.dead 8,.live 28,.assign (.slot 28 7479) (.use (.move (.slot 5 7479)) true),.assign (.slot 0 23933) (.aggregate (.data 399 (some 0)) [(.move (.slot 28 7479))]),.dead 28,.dead 7,.dead 5,.dead 33,.dead 32,.dead 31,.dead 30,.dead 29,.dead 24,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨7,[.dead 14,.dead 13,.dead 12,.live 15,.live 16,.assign (.slot 16 43409) (.ref .twoPhase (.slot 5 7479) (.lit (.unit) 603)),.live 17,.live 18,.live 19,.live 20,.live 21,.live 22,.live 23,.assign (.slot 23 18445) (.ref .shared (.slot 11 1458) (.lit (.unit) 603)),.assign (.slot 22 30395) (.ref .shared (.deref (.slot 23 18445) 1458) (.lit (.unit) 603))],.call ⟨(.slot 21 15522),(.direct 73 "alloc::vec::impl::deref"),[(.move (.slot 22 30395))]⟩ 11 10⟩,
   ⟨11,[.assign (.slot 20 15521) (.ref .shared (.deref (.slot 21 15522) 1371) (.copy (.metadata (.slot 21 15522) 533))),.dead 22],.call ⟨(.slot 19 23951),(.direct 587 "sumcheck::packed::challenge_pair"),[(.move (.slot 20 15521))]⟩ 13 10⟩,
   ⟨13,[.dead 20],.call ⟨(.slot 18 43413),(.direct 1154 "core::result::impl::branch"),[(.move (.slot 19 23951))]⟩ 14 10⟩,
   ⟨14,[.assign (.slot 29 1848) (.use (.lit (.bool true) 1848) true),.assign (.slot 30 1848) (.use (.lit (.bool true) 1848) true),.dead 19,.assign (.slot 24 1295) (.discriminant (.slot 18 43413))],.switchInt (.move (.slot 24 1295)) [(0,15),(1,16)] 17⟩,
   ⟨15,[.live 27,.assign (.slot 27 7478) (.use (.move (.field (.slot 18 43413) (.adt 661 (some 0)) 0 7478)) true),.assign (.slot 17 7478) (.use (.move (.slot 27 7478)) true),.dead 27],.call ⟨(.slot 15 603),(.direct 604 "alloc::vec::impl::push"),[(.move (.slot 16 43409)),(.move (.slot 17 7478))]⟩ 19 18⟩,
   ⟨16,[.live 25,.assign (.slot 25 41069) (.use (.move (.field (.slot 18 43413) (.adt 661 (some 1)) 0 41069)) true),.live 26,.assign (.slot 26 41069) (.use (.move (.slot 25 41069)) true)],.call ⟨(.slot 0 23933),(.direct 1155 "core::result::impl::from_residual"),[(.move (.slot 26 41069))]⟩ 20 18⟩,
   ⟨17,[.dead 33,.dead 32,.dead 31,.dead 30,.dead 29,.dead 24,.dead 4,.dead 3,.dead 2,.dead 1],.abort false⟩,
   ⟨19,[.dead 17,.dead 16,.assign (.slot 32 1295) (.discriminant (.slot 18 43413))],.switchInt (.move (.slot 32 1295)) [(0,21)] 21⟩,
   ⟨20,[.dead 26,.dead 25,.dead 17,.dead 16,.assign (.slot 31 1295) (.discriminant (.slot 18 43413))],.switchInt (.move (.slot 31 1295)) [(0,22)] 22⟩,
   ⟨21,[.dead 23,.dead 21,.assign (.slot 29 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 30 1848) (.use (.lit (.bool false) 1848) true),.dead 18,.dead 15,.assign (.slot 7 533) (.binary .wrapAdd (.copy (.slot 7 533)) (.lit (.uint .usize 1) 533))],.drop (.slot 11 1458) 338 23 6⟩,
   ⟨22,[.dead 23,.dead 21,.assign (.slot 29 1848) (.use (.lit (.bool false) 1848) true),.assign (.slot 30 1848) (.use (.lit (.bool false) 1848) true),.dead 18,.dead 15],.drop (.slot 11 1458) 338 24 6⟩,
   ⟨23,[.dead 11,.dead 8],.jump 3⟩,
   ⟨24,[.dead 11,.dead 8,.dead 7],.drop (.slot 5 7479) 522 25 8⟩,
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

namespace helper15
def ullbc : Body :=
  ⟨659,2,[609,26465,26544,533,6485,17426,17436,17440,17441,533,1295,1824,1824,17426,44137,44137,44136,17519,44139,6489,6490,6491,6492,17426,44137,44152,44155,44156,1295,533,6496,533,1848,1848,533,533,1848,533,6497,533,1848,533,6498,533,6500,533,1848,1848,533,6502,533,608,1857,10803,393,17537,17541,17543,6506,1295,1824,1824,393,603,6507,6508,6509,6510,1295,1295,1295,1295,1295,1295],
  [⟨0,[.live 0,.live 10,.live 28,.live 36,.live 59,.live 64,.live 65,.live 66,.live 67,.live 68,.live 69,.live 70,.live 71,.live 72,.live 73,.live 3,.live 4,.assign (.slot 64 6507) (.use (.copy (.field (.deref (.slot 1 26465) 17653) (.adt 282 none) 0 6511)) false),.assign (.slot 4 6485) (.ref .shared (.deref (.slot 64 6507) 0) (.lit (.unit) 603))],.call ⟨(.slot 3 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 4 6485))]⟩ 2 1⟩,
   ⟨2,[.dead 4,.live 5,.live 6,.live 7,.live 8,.assign (.slot 8 17441) (.ref .shared (.deref (.slot 2 26544) 2597) (.lit (.unit) 603)),.live 9,.assign (.slot 9 533) (.use (.copy (.slot 3 533)) true)],.call ⟨(.slot 7 17440),(.direct 279 "snarks::packed_pbs::impl::variables"),[(.move (.slot 8 17441)),(.move (.slot 9 533))]⟩ 4 3⟩,
   ⟨4,[.dead 9,.dead 8],.call ⟨(.slot 6 17436),(.direct 280 "core::result::impl::branch"),[(.move (.slot 7 17440))]⟩ 6 5⟩,
   ⟨6,[.dead 7,.assign (.slot 10 1295) (.discriminant (.slot 6 17436))],.switchInt (.move (.slot 10 1295)) [(0,7),(1,8)] 9⟩,
   ⟨7,[.live 13,.assign (.slot 13 17426) (.use (.copy (.field (.slot 6 17436) (.adt 271 (some 0)) 0 17426)) true),.assign (.slot 5 17426) (.use (.copy (.slot 13 17426)) true),.dead 13,.assign (.slot 68 1295) (.discriminant (.slot 6 17436))],.switchInt (.move (.slot 68 1295)) [(1,10)] 10⟩,
   ⟨8,[.live 11,.assign (.slot 11 1824) (.use (.move (.field (.slot 6 17436) (.adt 271 (some 1)) 0 1824)) true),.live 12,.assign (.slot 12 1824) (.use (.move (.slot 11 1824)) true)],.call ⟨(.slot 0 609),(.direct 13 "core::result::impl::from_residual"),[(.move (.slot 12 1824))]⟩ 12 11⟩,
   ⟨9,[.dead 73,.dead 72,.dead 71,.dead 70,.dead 69,.dead 68,.dead 67,.dead 66,.dead 65,.dead 64,.dead 59,.dead 36,.dead 28,.dead 10,.dead 2,.dead 1],.abort false⟩,
   ⟨10,[.dead 6,.live 14,.live 15,.live 16,.live 17,.live 18,.live 19,.assign (.slot 19 6489) (.use (.copy (.field (.deref (.slot 1 26465) 17653) (.adt 282 none) 0 6516)) true),.live 20,.assign (.slot 65 6508) (.use (.copy (.field (.deref (.slot 1 26465) 17653) (.adt 282 none) 1 6517)) false),.assign (.slot 20 6490) (.ref .shared (.deref (.slot 65 6508) 0) (.lit (.unit) 603)),.live 21,.assign (.slot 66 6509) (.use (.copy (.field (.deref (.slot 1 26465) 17653) (.adt 282 none) 2 17591)) false),.assign (.slot 21 6491) (.ref .shared (.deref (.slot 66 6509) 0) (.lit (.unit) 603)),.live 22,.assign (.slot 67 6510) (.use (.copy (.field (.deref (.slot 1 26465) 17653) (.adt 282 none) 3 18643)) false),.assign (.slot 22 6492) (.ref .shared (.deref (.slot 67 6510) 0) (.lit (.unit) 603)),.assign (.slot 18 44139) (.aggregate (.array 18135 4) [(.move (.slot 19 6489)),(.move (.slot 20 6490)),(.move (.slot 21 6491)),(.move (.slot 22 6492))]),.dead 22,.dead 21,.dead 20,.dead 19],.call ⟨(.slot 17 17519),(.direct 295 "core::array::iter::impl::into_iter"),[(.move (.slot 18 44139))]⟩ 14 13⟩,
   ⟨12,[.dead 12,.dead 11,.assign (.slot 71 1295) (.discriminant (.slot 6 17436))],.switchInt (.move (.slot 71 1295)) [(1,15)] 15⟩,
   ⟨14,[.dead 18,.live 23,.assign (.slot 23 17426) (.use (.copy (.slot 5 17426)) true)],.call ⟨(.slot 16 44136),(.direct 1200 "core::iter::traits::iterator::Iterator::zip"),[(.move (.slot 17 17519)),(.move (.slot 23 17426))]⟩ 16 5⟩,
   ⟨15,[.dead 6],.jump 17⟩,
   ⟨16,[.dead 23,.dead 17],.call ⟨(.slot 15 44137),(.direct 1201 "core::iter::traits::iterator::Iterator::enumerate"),[(.move (.slot 16 44136))]⟩ 18 5⟩,
   ⟨17,[.dead 5,.dead 3,.dead 73,.dead 72,.dead 71,.dead 70,.dead 69,.dead 68,.dead 67,.dead 66,.dead 65,.dead 64,.dead 59,.dead 36,.dead 28,.dead 10,.dead 2,.dead 1],.ret⟩,
   ⟨18,[.dead 16],.call ⟨(.slot 14 44137),(.direct 1202 "core::iter::traits::collect::impl::into_iter"),[(.move (.slot 15 44137))]⟩ 19 5⟩,
   ⟨19,[.dead 15,.live 24,.assign (.slot 24 44137) (.use (.move (.slot 14 44137)) true)],.jump 20⟩,
   ⟨20,[.live 25,.live 26,.live 27,.assign (.slot 27 44156) (.ref .exclusive (.slot 24 44137) (.lit (.unit) 603)),.assign (.slot 26 44155) (.ref .twoPhase (.deref (.slot 27 44156) 44137) (.lit (.unit) 603))],.call ⟨(.slot 25 44152),(.direct 1203 "core::iter::adapters::enumerate::impl::next"),[(.move (.slot 26 44155))]⟩ 22 21⟩,
   ⟨22,[.dead 26,.assign (.slot 28 1295) (.discriminant (.slot 25 44152))],.switchInt (.move (.slot 28 1295)) [(0,24),(1,25)] 9⟩,
   ⟨24,[.dead 27,.dead 25],.drop (.slot 24 44137) 1836 26 5⟩,
   ⟨25,[.live 29,.assign (.slot 29 533) (.use (.copy (.field (.field (.slot 25 44152) (.adt 675 (some 1)) 0 109361) (.tuple 2) 0 533)) true),.live 30,.assign (.slot 30 6496) (.use (.copy (.field (.field (.field (.slot 25 44152) (.adt 675 (some 1)) 0 109363) (.tuple 2) 1 109364) (.tuple 2) 0 18143)) true),.live 31,.assign (.slot 31 533) (.use (.copy (.field (.field (.field (.slot 25 44152) (.adt 675 (some 1)) 0 109366) (.tuple 2) 1 109367) (.tuple 2) 1 533)) true),.live 32,.live 33,.live 34,.live 35,.assign (.slot 35 533) (.use (.copy (.slot 29 533)) true),.assign (.slot 36 1848) (.binary .eq (.lit (.uint .usize 2) 533) (.lit (.uint .usize 0) 533))],.check (.move (.slot 36 1848)) false (.remainder (.copy (.slot 40 533))) 27 21⟩,
   ⟨26,[.dead 24,.dead 14,.live 63,.assign (.slot 63 603) (.aggregate (.tuple) []),.assign (.slot 0 609) (.aggregate (.data 9 (some 0)) [(.move (.slot 63 603))]),.dead 63,.dead 5,.dead 3,.dead 73,.dead 72,.dead 71,.dead 70,.dead 69,.dead 68,.dead 67,.dead 66,.dead 65,.dead 64,.dead 59,.dead 36,.dead 28,.dead 10,.dead 2,.dead 1],.ret⟩,
   ⟨27,[.assign (.slot 34 533) (.binary .rem (.move (.slot 35 533)) (.lit (.uint .usize 2) 533)),.dead 35,.assign (.slot 33 1848) (.binary .eq (.move (.slot 34 533)) (.lit (.uint .usize 0) 533))],.bool (.move (.slot 33 1848)) 28 29⟩,
   ⟨28,[.dead 34,.live 37,.live 38,.assign (.slot 38 6497) (.ref .shared (.deref (.slot 30 6496) 0) (.lit (.unit) 603))],.call ⟨(.slot 37 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 38 6497))]⟩ 30 21⟩,
   ⟨29,[.dead 34,.live 40,.live 41,.live 42,.assign (.slot 42 6498) (.ref .shared (.deref (.slot 30 6496) 0) (.lit (.unit) 603))],.call ⟨(.slot 41 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 42 6498))]⟩ 31 21⟩,
   ⟨30,[.dead 38,.live 39,.assign (.slot 39 533) (.use (.copy (.slot 3 533)) true),.assign (.slot 32 1848) (.binary .eq (.move (.slot 37 533)) (.move (.slot 39 533))),.dead 39,.dead 37],.jump 32⟩,
   ⟨31,[.dead 42,.assign (.slot 40 1848) (.binary .gt (.move (.slot 41 533)) (.lit (.uint .usize 0) 533))],.bool (.move (.slot 40 1848)) 33 34⟩,
   ⟨32,[.dead 33,.live 46,.assign (.slot 46 1848) (.use (.copy (.slot 32 1848)) true)],.bool (.move (.slot 46 1848)) 35 36⟩,
   ⟨33,[.dead 41,.live 43,.live 44,.assign (.slot 44 6500) (.ref .shared (.deref (.slot 30 6496) 0) (.lit (.unit) 603))],.call ⟨(.slot 43 533),(.direct 77 "pcs::matrix_weighted::whir::batchfold::projected::impl::width"),[(.move (.slot 44 6500))]⟩ 37 21⟩,
   ⟨34,[.dead 41,.assign (.slot 32 1848) (.use (.lit (.bool false) 1848) true)],.jump 38⟩,
   ⟨35,[.live 47,.live 48,.live 49,.assign (.slot 49 6502) (.ref .shared (.deref (.slot 30 6496) 0) (.lit (.unit) 603))],.call ⟨(.slot 48 533),(.direct 109 "pcs::matrix_weighted::whir::batchfold::projected::impl::num_vars"),[(.move (.slot 49 6502))]⟩ 39 21⟩,
   ⟨36,[.live 51,.live 52,.live 53,.assign (.slot 53 10803) (.use (.lit (.text "incompatible trusted PCS geometry") 2056) true),.assign (.slot 52 1857) (.ref .shared (.deref (.slot 53 10803) 1340) (.copy (.metadata (.slot 53 10803) 533)))],.call ⟨(.slot 51 608),(.direct 16 "snarks::packed_pbs::error"),[(.move (.slot 52 1857))]⟩ 40 21⟩,
   ⟨37,[.dead 44,.live 45,.assign (.slot 45 533) (.use (.copy (.slot 3 533)) true),.assign (.slot 32 1848) (.binary .le (.move (.slot 43 533)) (.move (.slot 45 533))),.dead 45,.dead 43],.jump 38⟩,
   ⟨38,[.dead 40],.jump 32⟩,
   ⟨39,[.dead 49,.live 50,.assign (.slot 50 533) (.use (.copy (.slot 31 533)) true),.assign (.slot 47 1848) (.binary .ne (.move (.slot 48 533)) (.move (.slot 50 533)))],.bool (.move (.slot 47 1848)) 41 42⟩,
   ⟨40,[.dead 52,.assign (.slot 0 609) (.aggregate (.data 9 (some 1)) [(.move (.slot 51 608))]),.dead 51,.dead 53,.dead 47,.dead 46],.jump 43⟩,
   ⟨41,[.dead 50,.dead 48],.jump 36⟩,
   ⟨42,[.dead 50,.dead 48,.dead 47,.dead 46,.live 54,.live 55,.live 56,.live 57,.live 58,.assign (.slot 58 6506) (.ref .shared (.deref (.slot 30 6496) 0) (.lit (.unit) 603))],.call ⟨(.slot 57 17543),(.direct 287 "pcs::matrix_weighted::whir::batchfold::projected::impl::context"),[(.move (.slot 58 6506))]⟩ 44 21⟩,
   ⟨43,[.dead 32,.dead 31,.dead 30,.dead 29,.dead 27,.dead 25],.drop (.slot 24 44137) 1836 45 5⟩,
   ⟨44,[.dead 58],.call ⟨(.slot 56 17541),(.direct 288 "core::result::impl::map_err"),[(.move (.slot 57 17543)),(.lit (.function 76) 8213)]⟩ 46 21⟩,
   ⟨45,[.dead 24,.dead 14],.jump 17⟩,
   ⟨46,[.dead 57],.call ⟨(.slot 55 17537),(.direct 289 "core::result::impl::branch"),[(.move (.slot 56 17541))]⟩ 47 21⟩,
   ⟨47,[.dead 56,.assign (.slot 59 1295) (.discriminant (.slot 55 17537))],.switchInt (.move (.slot 59 1295)) [(0,48),(1,49)] 9⟩,
   ⟨48,[.live 62,.assign (.slot 62 393) (.use (.copy (.field (.slot 55 17537) (.adt 277 (some 0)) 0 393)) true),.assign (.slot 54 393) (.use (.copy (.slot 62 393)) true),.dead 62,.assign (.slot 69 1295) (.discriminant (.slot 55 17537))],.switchInt (.move (.slot 69 1295)) [(1,50)] 50⟩,
   ⟨49,[.live 60,.assign (.slot 60 1824) (.use (.move (.field (.slot 55 17537) (.adt 277 (some 1)) 0 1824)) true),.live 61,.assign (.slot 61 1824) (.use (.move (.slot 60 1824)) true)],.call ⟨(.slot 0 609),(.direct 13 "core::result::impl::from_residual"),[(.move (.slot 61 1824))]⟩ 52 51⟩,
   ⟨50,[.dead 55,.dead 54,.dead 32,.dead 31,.dead 30,.dead 29,.dead 27,.dead 25],.jump 20⟩,
   ⟨52,[.dead 61,.dead 60,.assign (.slot 70 1295) (.discriminant (.slot 55 17537))],.switchInt (.move (.slot 70 1295)) [(1,53)] 53⟩,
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
end helper15


end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
