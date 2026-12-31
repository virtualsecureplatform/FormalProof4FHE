module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-joint-surface.py.
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

def initializerSteps : Nat → Option (List Step)
  | 7 => some [
      .live 0,
      .assign (.slot 0 3061) (.use (.lit (.uint .u32 16) 3061) false)]
  | 17 => some [
      .live 0,
      .assign (.slot 0 1341) (.use (.lit (.text "shake256-512-v1") 1341) false)]
  | 41 => some [
      .live 0,
      .assign (.slot 0 3061) (.use (.lit (.uint .u32 17) 3061) false)]
  | 96 => some [
      .live 0,
      .live 1,
      .live 2,
      .live 3,
      .assign (.slot 3 6224) (.aggregate (.array 1335 25) [(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 121) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 47) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 47) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 99) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 109) 1335),(.lit (.uint .u8 117) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 47) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 49) 1335)]),
      .live 4,
      .assign (.slot 4 98055) (.ref .shared (.slot 3 6224) (.lit (.unit) 603)),
      .assign (.slot 2 58205) (.use (.move (.slot 4 98055)) true),
      .assign (.slot 1 58204) (.ref .shared (.deref (.slot 2 58205) 6224) (.lit (.unit) 603)),
      .assign (.slot 0 26192) (.cast (.unsize 58204 16653 25) (.move (.slot 1 58204))),
      .dead 2,
      .dead 1]
  | 160 => some [
      .live 0,
      .live 1,
      .live 2,
      .live 3,
      .assign (.slot 3 57689) (.aggregate (.array 1335 22) [(.lit (.uint .u8 104) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 121) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 47) 1335),(.lit (.uint .u8 112) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 115) 1335),(.lit (.uint .u8 47) 1335),(.lit (.uint .u8 114) 1335),(.lit (.uint .u8 101) 1335),(.lit (.uint .u8 108) 1335),(.lit (.uint .u8 97) 1335),(.lit (.uint .u8 116) 1335),(.lit (.uint .u8 105) 1335),(.lit (.uint .u8 111) 1335),(.lit (.uint .u8 110) 1335),(.lit (.uint .u8 47) 1335),(.lit (.uint .u8 118) 1335),(.lit (.uint .u8 49) 1335)]),
      .live 4,
      .assign (.slot 4 98494) (.ref .shared (.slot 3 57689) (.lit (.unit) 603)),
      .assign (.slot 2 66114) (.use (.move (.slot 4 98494)) true),
      .assign (.slot 1 66113) (.ref .shared (.deref (.slot 2 66114) 57689) (.lit (.unit) 603)),
      .assign (.slot 0 26192) (.cast (.unsize 66113 16653 22) (.move (.slot 1 66113))),
      .dead 2,
      .dead 1]
  | _ => none

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
