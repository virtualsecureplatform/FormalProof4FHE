module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation
public import FormalProof4FHE.HasteBoots.HayateRustSource.UllbcLayout
public import FormalProof4FHE.HasteBoots.HayateRustSource.BlocksReady

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

namespace callReadyDirect
def ullbc : Body :=
  ⟨1,3,[1357,1716,1718,1720,1721,1722,1723],
  [⟨0,[.live 0,.live 4,.assign (.slot 4 1721) (.ref .shared (.deref (.slot 1 1716) 1710) (.lit (.unit) 1353)),.live 5,.assign (.slot 5 1722) (.ref .shared (.deref (.slot 2 1718) 1238) (.lit (.unit) 1353)),.live 6,.assign (.slot 6 1723) (.ref .shared (.deref (.slot 3 1720) 1334) (.lit (.unit) 1353))],.call ⟨(.slot 0 1357),(.direct 9 "snarks::packed_pbs::canonical::classical::public_key::impl::verify_pq128_direct"),[(.move (.slot 4 1721)),(.move (.slot 5 1722)),(.move (.slot 6 1723))]⟩ 2 1⟩,
   ⟨2,[.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end callReadyDirect

namespace callReadyBatch
def ullbc : Body :=
  ⟨3,3,[1357,1716,1800,1802,1721,1803,1804],
  [⟨0,[.live 0,.live 4,.assign (.slot 4 1721) (.ref .shared (.deref (.slot 1 1716) 1710) (.lit (.unit) 1353)),.live 5,.assign (.slot 5 1803) (.ref .shared (.deref (.slot 2 1800) 1745) (.copy (.metadata (.slot 2 1800) 827))),.live 6,.assign (.slot 6 1804) (.ref .shared (.deref (.slot 3 1802) 1759) (.lit (.unit) 1353))],.call ⟨(.slot 0 1357),(.direct 11 "snarks::packed_pbs::canonical::classical::public_key::impl::verify_pq128_batch"),[(.move (.slot 4 1721)),(.move (.slot 5 1803)),(.move (.slot 6 1804))]⟩ 2 1⟩,
   ⟨2,[.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end callReadyBatch

namespace callReadyPrefix
def ullbc : Body :=
  ⟨5,3,[1357,1716,1800,1868,1721,1803,1869],
  [⟨0,[.live 0,.live 4,.assign (.slot 4 1721) (.ref .shared (.deref (.slot 1 1716) 1710) (.lit (.unit) 1353)),.live 5,.assign (.slot 5 1803) (.ref .shared (.deref (.slot 2 1800) 1745) (.copy (.metadata (.slot 2 1800) 827))),.live 6,.assign (.slot 6 1869) (.ref .shared (.deref (.slot 3 1868) 1835) (.lit (.unit) 1353))],.call ⟨(.slot 0 1357),(.direct 13 "snarks::packed_pbs::canonical::classical::public_key::impl::verify_pq128_prefix"),[(.move (.slot 4 1721)),(.move (.slot 5 1803)),(.move (.slot 6 1869))]⟩ 2 1⟩,
   ⟨2,[.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end callReadyPrefix

namespace callReadyWired
def ullbc : Body :=
  ⟨7,3,[1357,1716,1961,1963,1721,1964,1965],
  [⟨0,[.live 0,.live 4,.assign (.slot 4 1721) (.ref .shared (.deref (.slot 1 1716) 1710) (.lit (.unit) 1353)),.live 5,.assign (.slot 5 1964) (.ref .shared (.deref (.slot 2 1961) 1924) (.lit (.unit) 1353)),.live 6,.assign (.slot 6 1965) (.ref .shared (.deref (.slot 3 1963) 1935) (.lit (.unit) 1353))],.call ⟨(.slot 0 1357),(.direct 15 "snarks::packed_pbs::canonical::classical::public_key::impl::verify_pq128_wired"),[(.move (.slot 4 1721)),(.move (.slot 5 1964)),(.move (.slot 6 1965))]⟩ 2 1⟩,
   ⟨2,[.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end callReadyWired

namespace serveDirect
def ullbc : Body :=
  ⟨9,3,[1357,1716,1718,1720,3660,1371,3662,3663,3664,3665],
  [⟨0,[.live 0,.live 9,.live 4,.assign (.slot 9 3665) (.use (.copy (.field (.deref (.slot 1 1716) 1710) (.adt 13 none) 0 3077)) false),.assign (.slot 4 3660) (.ref .shared (.deref (.slot 9 3665) 830) (.lit (.unit) 1353)),.live 5,.live 6,.assign (.slot 6 3662) (.ref .shared (.field (.field (.deref (.slot 1 1716) 1710) (.adt 13 none) 1 3653) (.adt 50 none) 0 1222) (.lit (.unit) 1353)),.assign (.slot 5 1371) (.ref .shared (.deref (.slot 6 3662) 1222) (.lit (.unit) 1353)),.live 7,.assign (.slot 7 3663) (.ref .shared (.deref (.slot 2 1718) 1238) (.lit (.unit) 1353)),.live 8,.assign (.slot 8 3664) (.ref .shared (.deref (.slot 3 1720) 1334) (.lit (.unit) 1353))],.call ⟨(.slot 0 1357),(.direct 8 "snarks::packed_pbs::canonical::classical::verify_v16_with_hash"),[(.move (.slot 4 3660)),(.move (.slot 5 1371)),(.move (.slot 7 3663)),(.move (.slot 8 3664))]⟩ 2 1⟩,
   ⟨2,[.dead 8,.dead 7,.dead 6,.dead 5,.dead 4,.dead 9,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end serveDirect

namespace serveBatch
def ullbc : Body :=
  ⟨11,3,[1357,1716,1800,1802,2098,827,3755,1356,3757,3758,3072,3761,3762,3763,3764,3765],
  [⟨0,[.live 0,.live 15,.live 4,.live 5,.live 6,.assign (.slot 6 3755) (.ref .shared (.deref (.slot 2 1800) 1745) (.copy (.metadata (.slot 2 1800) 827)))],.call ⟨(.slot 5 827),(.direct 33 "core::slice::impl::len"),[(.move (.slot 6 3755))]⟩ 2 1⟩,
   ⟨2,[.dead 6],.call ⟨(.slot 4 2098),(.direct 34 "snarks::packed_pbs::canonical::classical::public_key::pq128_gate_count"),[(.move (.slot 5 827)),(.lit (.bool true) 2098)]⟩ 4 3⟩,
   ⟨4,[],.bool (.move (.slot 4 2098)) 5 6⟩,
   ⟨5,[.dead 5,.dead 4,.live 10,.assign (.slot 15 3765) (.use (.copy (.field (.deref (.slot 1 1716) 1710) (.adt 13 none) 0 3952)) false),.assign (.slot 10 3072) (.ref .shared (.deref (.slot 15 3765) 830) (.lit (.unit) 1353)),.live 11,.live 12,.assign (.slot 12 3762) (.ref .shared (.field (.field (.deref (.slot 1 1716) 1710) (.adt 13 none) 1 3653) (.adt 50 none) 0 1222) (.lit (.unit) 1353)),.assign (.slot 11 3761) (.ref .shared (.deref (.slot 12 3762) 1222) (.lit (.unit) 1353)),.live 13,.assign (.slot 13 3763) (.ref .shared (.deref (.slot 2 1800) 1745) (.copy (.metadata (.slot 2 1800) 827))),.live 14,.assign (.slot 14 3764) (.ref .shared (.deref (.slot 3 1802) 1759) (.lit (.unit) 1353))],.call ⟨(.slot 0 1357),(.direct 10 "snarks::packed_pbs::canonical::classical::verify_batch_v16_with_hash"),[(.move (.slot 10 3072)),(.move (.slot 11 3761)),(.move (.slot 13 3763)),(.move (.slot 14 3764))]⟩ 8 7⟩,
   ⟨6,[.dead 5,.live 7,.live 8,.live 9,.assign (.slot 9 3758) (.use (.lit (.text "expected 2 to 1024 V16 gates") 3953) true),.assign (.slot 8 3757) (.ref .shared (.deref (.slot 9 3758) 2172) (.copy (.metadata (.slot 9 3758) 827)))],.call ⟨(.slot 7 1356),(.direct 24 "snarks::packed_pbs::error"),[(.move (.slot 8 3757))]⟩ 10 9⟩,
   ⟨8,[.dead 14,.dead 13,.dead 12,.dead 11,.dead 10,.dead 15,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨10,[.dead 8,.assign (.slot 0 1357) (.aggregate (.data 10 (some 1)) [(.move (.slot 7 1356))]),.dead 7,.dead 9,.dead 4,.dead 15,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 2 => .predicate ⟨1,0,4⟩
  | 5 => .call ⟨2,0,10⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end serveBatch

namespace servePrefix
def ullbc : Body :=
  ⟨13,3,[1357,1716,1800,1868,2098,827,3755,1356,3757,3758,3072,3761,3762,3763,4173,3765],
  [⟨0,[.live 0,.live 15,.live 4,.live 5,.live 6,.assign (.slot 6 3755) (.ref .shared (.deref (.slot 2 1800) 1745) (.copy (.metadata (.slot 2 1800) 827)))],.call ⟨(.slot 5 827),(.direct 33 "core::slice::impl::len"),[(.move (.slot 6 3755))]⟩ 2 1⟩,
   ⟨2,[.dead 6],.call ⟨(.slot 4 2098),(.direct 34 "snarks::packed_pbs::canonical::classical::public_key::pq128_gate_count"),[(.move (.slot 5 827)),(.lit (.bool false) 2098)]⟩ 4 3⟩,
   ⟨4,[],.bool (.move (.slot 4 2098)) 5 6⟩,
   ⟨5,[.dead 5,.dead 4,.live 10,.assign (.slot 15 3765) (.use (.copy (.field (.deref (.slot 1 1716) 1710) (.adt 13 none) 0 3952)) false),.assign (.slot 10 3072) (.ref .shared (.deref (.slot 15 3765) 830) (.lit (.unit) 1353)),.live 11,.live 12,.assign (.slot 12 3762) (.ref .shared (.field (.field (.deref (.slot 1 1716) 1710) (.adt 13 none) 1 3653) (.adt 50 none) 0 1222) (.lit (.unit) 1353)),.assign (.slot 11 3761) (.ref .shared (.deref (.slot 12 3762) 1222) (.lit (.unit) 1353)),.live 13,.assign (.slot 13 3763) (.ref .shared (.deref (.slot 2 1800) 1745) (.copy (.metadata (.slot 2 1800) 827))),.live 14,.assign (.slot 14 4173) (.ref .shared (.deref (.slot 3 1868) 1835) (.lit (.unit) 1353))],.call ⟨(.slot 0 1357),(.direct 12 "snarks::packed_pbs::canonical::classical::verify_v17_with_hash"),[(.move (.slot 10 3072)),(.move (.slot 11 3761)),(.move (.slot 13 3763)),(.move (.slot 14 4173))]⟩ 8 7⟩,
   ⟨6,[.dead 5,.live 7,.live 8,.live 9,.assign (.slot 9 3758) (.use (.lit (.text "expected 1 to 1024 V17 gates") 3953) true),.assign (.slot 8 3757) (.ref .shared (.deref (.slot 9 3758) 2172) (.copy (.metadata (.slot 9 3758) 827)))],.call ⟨(.slot 7 1356),(.direct 24 "snarks::packed_pbs::error"),[(.move (.slot 8 3757))]⟩ 10 9⟩,
   ⟨8,[.dead 14,.dead 13,.dead 12,.dead 11,.dead 10,.dead 15,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨10,[.dead 8,.assign (.slot 0 1357) (.aggregate (.data 10 (some 1)) [(.move (.slot 7 1356))]),.dead 7,.dead 9,.dead 4,.dead 15,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 2 => .predicate ⟨1,0,4⟩
  | 5 => .call ⟨2,0,10⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end servePrefix

namespace serveWired
def ullbc : Body :=
  ⟨15,3,[1357,1716,1961,1963,2098,827,4373,1356,3758,4374,4025,3762,4375,4376,4377,4378],
  [⟨0,[.live 0,.live 15,.live 4,.live 5,.live 6,.assign (.slot 6 4373) (.ref .shared (.field (.deref (.slot 2 1961) 1924) (.adt 16 none) 1 4193) (.lit (.unit) 1353))],.call ⟨(.slot 5 827),(.direct 45 "alloc::vec::impl::len"),[(.move (.slot 6 4373))]⟩ 2 1⟩,
   ⟨2,[.dead 6],.call ⟨(.slot 4 2098),(.direct 34 "snarks::packed_pbs::canonical::classical::public_key::pq128_gate_count"),[(.move (.slot 5 827)),(.lit (.bool false) 2098)]⟩ 4 3⟩,
   ⟨4,[],.bool (.move (.slot 4 2098)) 5 6⟩,
   ⟨5,[.dead 5,.dead 4,.live 10,.assign (.slot 15 4378) (.use (.copy (.field (.deref (.slot 1 1716) 1710) (.adt 13 none) 0 109248)) false),.assign (.slot 10 4025) (.ref .shared (.deref (.slot 15 4378) 830) (.lit (.unit) 1353)),.live 11,.live 12,.assign (.slot 12 4375) (.ref .shared (.field (.field (.deref (.slot 1 1716) 1710) (.adt 13 none) 1 3653) (.adt 50 none) 0 1222) (.lit (.unit) 1353)),.assign (.slot 11 3762) (.ref .shared (.deref (.slot 12 4375) 1222) (.lit (.unit) 1353)),.live 13,.assign (.slot 13 4376) (.ref .shared (.deref (.slot 2 1961) 1924) (.lit (.unit) 1353)),.live 14,.assign (.slot 14 4377) (.ref .shared (.deref (.slot 3 1963) 1935) (.lit (.unit) 1353))],.call ⟨(.slot 0 1357),(.direct 14 "snarks::packed_pbs::canonical::classical::verify_wired_v17_with_hash"),[(.move (.slot 10 4025)),(.move (.slot 11 3762)),(.move (.slot 13 4376)),(.move (.slot 14 4377))]⟩ 8 7⟩,
   ⟨6,[.dead 5,.live 7,.live 8,.live 9,.assign (.slot 9 4374) (.use (.lit (.text "expected 1 to 1024 wired V17 gates") 4439) true),.assign (.slot 8 3758) (.ref .shared (.deref (.slot 9 4374) 2172) (.copy (.metadata (.slot 9 4374) 827)))],.call ⟨(.slot 7 1356),(.direct 24 "snarks::packed_pbs::error"),[(.move (.slot 8 3758))]⟩ 10 9⟩,
   ⟨8,[.dead 14,.dead 13,.dead 12,.dead 11,.dead 10,.dead 15,.dead 3,.dead 2,.dead 1],.ret⟩,
   ⟨10,[.dead 8,.assign (.slot 0 1357) (.aggregate (.data 10 (some 1)) [(.move (.slot 7 1356))]),.dead 7,.dead 9,.dead 4,.dead 15,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 2 => .predicate ⟨1,0,4⟩
  | 5 => .call ⟨2,0,10⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end serveWired


end FormalProof4FHE.HasteBoots.HayateRustSource
