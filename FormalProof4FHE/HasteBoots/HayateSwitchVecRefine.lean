module
public import FormalProof4FHE.HasteBoots.HayateSwitchVecLoop

@[expose] public section
/-! For every well-shaped prefix state, running the Rust array loop
and the typed packet loop gives the identical outcome and cursor. This
includes early rejection and unavailable challenge bytes. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

namespace Rust
open HayateGoldSix (K)
open NativeFields (Goldilocks)
variable {a : Setup} {p q : Plan K}
variable (api : Backend) (f : Feed) (coin : Sampler Response K) (last : List Sextic)


theorem loop_eq (style : Metadata) (r : Route p) (enc : r.Format Goldilocks)
    (c : Channels Response r) (fmt : Format p) (i : ℕ) (root : Digest)
    (rs : List Digest) (x : Round) (xs : List Round) (v : View p) (s : Cursor)
    (start : Bool) (ok : aligned style i root rs) (len : rs.length = xs.length)
    (shape : (x::xs).map Round.sizes = schedule r start) (endLen : last.length = terminal r) :
    loop api f coin last r enc c fmt root rs x xs v s =
      verifyBody api f style coin r enc c (body last r x xs) fmt i v s := by
  induction r generalizing i root rs x xs s start with
  | last p =>
    simp only [List.map_cons,schedule,List.cons.injEq,List.map_eq_nil_iff] at shape
    obtain rfl := shape.2
    obtain rfl := List.length_eq_zero_iff.mp len
    change last.length = p.k at endLen
    simp only [loop,verifyBody,body,ok.1,inspect_eq,elems_order endLen]
    rfl
  | @step p q l t ih =>
    simp only [List.map_cons,schedule,List.cons.injEq] at shape
    cases xs with
    | nil => exact False.elim (present t false shape.2.symm)
    | cons u xs =>
      cases rs with
      | nil => simp at len
      | cons next rs =>
        have prev := shift ok
        have size := first_sizes shape.2
        have polys : u.polys.val.length = q.d := size.2
        have calls := ih enc.2 c.2 (sexticFmt q) (i+1) next rs u xs
          (start := false) (ok := prev) (len := Nat.succ.inj len)
          (shape := shape.2) (endLen := endLen)
        have tail (v : View q) := funext (calls v)
        rw [prev.1] at tail
        simp only [loop,verifyBody,body,List.headD_cons,List.tail_cons,inspect_eq,
          step_eq api f coin (polynomial_order u polys),tail,
          View.advanceView,Round.response,reply_order size.1,ok.1,prev.1]

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
