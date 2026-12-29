module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

def initializerSteps : Nat → Option (List Step)
  | 7 => some [
      .live 0,
      .assign (.slot 0 4475) (.use (.lit (.uint .u32 16) 4475) false)]
  | 17 => some [
      .live 0,
      .assign (.slot 0 2173) (.use (.lit (.text "shake256-512-v1") 2173) false)]
  | 41 => some [
      .live 0,
      .assign (.slot 0 4475) (.use (.lit (.uint .u32 17) 4475) false)]
  | 96 => some [
      .live 0,
      .live 1,
      .live 2,
      .live 3,
      .assign (.slot 3 20594) (.aggregate (.array 2167 44) [(.lit (.uint .u8 119) 2167),(.lit (.uint .u8 104) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 112) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 107) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 100) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 109) 2167),(.lit (.uint .u8 117) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 107) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 103) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 49) 2167)]),
      .live 4,
      .assign (.slot 4 54903) (.ref .shared (.slot 3 20594) (.lit (.unit) 1353)),
      .assign (.slot 2 54902) (.use (.move (.slot 4 54903)) true),
      .assign (.slot 1 54901) (.ref .shared (.deref (.slot 2 54902) 20594) (.lit (.unit) 1353)),
      .assign (.slot 0 26572) (.cast (.unsize 54901 17367 44) (.move (.slot 1 54901))),
      .dead 2,
      .dead 1]
  | 156 => some [
      .live 0,
      .live 1,
      .live 2,
      .live 3,
      .assign (.slot 3 20594) (.aggregate (.array 2167 44) [(.lit (.uint .u8 72) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 66) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 115) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 119) 2167),(.lit (.uint .u8 104) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 112) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 99) 2167),(.lit (.uint .u8 107) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 100) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 114) 2167),(.lit (.uint .u8 101) 2167),(.lit (.uint .u8 108) 2167),(.lit (.uint .u8 97) 2167),(.lit (.uint .u8 116) 2167),(.lit (.uint .u8 105) 2167),(.lit (.uint .u8 111) 2167),(.lit (.uint .u8 110) 2167),(.lit (.uint .u8 32) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 49) 2167)]),
      .live 4,
      .assign (.slot 4 54903) (.ref .shared (.slot 3 20594) (.lit (.unit) 1353)),
      .assign (.slot 2 54902) (.use (.move (.slot 4 54903)) true),
      .assign (.slot 1 54901) (.ref .shared (.deref (.slot 2 54902) 20594) (.lit (.unit) 1353)),
      .assign (.slot 0 26572) (.cast (.unsize 54901 17367 44) (.move (.slot 1 54901))),
      .dead 2,
      .dead 1]
  | 324 => some [
      .live 0,
      .live 1,
      .assign (.slot 1 26601) (.aggregate (.array 2167 11) [(.lit (.uint .u8 87) 2167),(.lit (.uint .u8 72) 2167),(.lit (.uint .u8 73) 2167),(.lit (.uint .u8 82) 2167),(.lit (.uint .u8 45) 2167),(.lit (.uint .u8 80) 2167),(.lit (.uint .u8 79) 2167),(.lit (.uint .u8 87) 2167),(.lit (.uint .u8 45) 2167),(.lit (.uint .u8 118) 2167),(.lit (.uint .u8 50) 2167)]),
      .live 2,
      .assign (.slot 2 73650) (.ref .shared (.slot 1 26601) (.lit (.unit) 1353)),
      .assign (.slot 0 73650) (.use (.move (.slot 2 73650)) false)]
  | _ => none

end FormalProof4FHE.HasteBoots.HayateRustSource
