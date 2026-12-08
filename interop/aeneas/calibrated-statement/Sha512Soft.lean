
namespace HasteBootsExtractedStatement
open Aeneas Aeneas.Std Result

/-- The portable Rust round returns the updated first and fifth words
from its four interleaved working-state pairs. -/
theorem sha512_soft_round_pair (a b c d e f g h kWord : Std.U64) :
    let pair := fun x y : Std.U64 => Array.make 2#usize [x, y]
    let rotate := core.num.U64.rotate_right
    let add := core.num.U64.wrapping_add
    let upper := rotate e 14#u32 ^^^ rotate e 18#u32 ^^^ rotate e 41#u32
    let lower := rotate a 28#u32 ^^^ rotate a 34#u32 ^^^ rotate a 39#u32
    let choose := g ^^^ (e &&& (f ^^^ g))
    let majority := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t1 := add (add (add upper choose) kWord) h
    let t2 := add lower majority
    claim_compare.sha512_soft.sha512_digest_round (pair a e) (pair b f) (pair c g) (pair d h) kWord =
      ok (pair (add t1 t2) (add t1 d)) := by
  rfl

/-- For any input state and message word, the extracted round updates
the same two words as the scalar reference. -/
theorem sha512_soft_round_refines (state : Sha512State) (constant word : BitVec 64) :
    let pair := fun (x y : BitVec 64) => Array.make 2#usize [(⟨x⟩ : Std.U64), ⟨y⟩]
    let output := sha512Round state constant word
    claim_compare.sha512_soft.sha512_digest_round
      (pair state.a state.e) (pair state.b state.f) (pair state.c state.g) (pair state.d state.h)
      ⟨constant + word⟩ = ok (pair output.a output.e) := by
  dsimp only
  rw [sha512_soft_round_pair]
  rfl

/-- The paired schedule returns the new words in reverse order, as
required by the portable compressor's interleaved schedule. -/
theorem sha512_soft_schedule_pair (w0 w1 w2 w3 w9 w10 w14 w15 : Std.U64) :
    let pair := fun x y : Std.U64 => Array.make 2#usize [x, y]
    let add := core.num.U64.wrapping_add
    let low := claim_compare.sha512_soft.sha512_schedule_x2.sigma0
    let high := claim_compare.sha512_soft.sha512_schedule_x2.sigma1
    claim_compare.sha512_soft.sha512_schedule_x2 (pair w1 w0) (pair w3 w2) (pair w10 w9) (pair w15 w14) =
      (do
        let high14 ← high w14
        let low1 ← low w1
        let high15 ← high w15
        let low2 ← low w2
        let w16 := add (add (add high14 w9) low1) w0
        let w17 := add (add (add high15 w10) low2) w1
        ok (pair w17 w16)) := by
  rfl

/-- Each output of the extracted schedule is the corresponding scalar
message-schedule recurrence, for arbitrary input words. -/
theorem sha512_soft_schedule_refines (w0 w1 w2 w3 w9 w10 w14 w15 : BitVec 64) :
    let pair := fun (x y : BitVec 64) => Array.make 2#usize [(⟨x⟩ : Std.U64), ⟨y⟩]
    claim_compare.sha512_soft.sha512_schedule_x2 (pair w1 w0) (pair w3 w2) (pair w10 w9) (pair w15 w14) =
      ok (pair (sha512ScheduleWord w1 w2 w10 w15) (sha512ScheduleWord w0 w1 w9 w14)) := by
  rfl

/-- The locked four-round macro restores the original pair layout
after applying the scalar rounds in message order. -/
theorem sha512_soft_rounds4_refines (state : Sha512State) (t u v w : BitVec 64) :
    let pair := fun (x y : BitVec 64) => Array.make 2#usize [(⟨x⟩ : Std.U64), ⟨y⟩]
    let after := sha512RoundWithWord
      (sha512RoundWithWord (sha512RoundWithWord (sha512RoundWithWord state t) u) v) w
    claim_compare.sha512_soft.sha512_rounds4
      (pair state.a state.e) (pair state.b state.f) (pair state.c state.g) (pair state.d state.h)
      (pair u t) (pair w v) =
      ok (pair after.a after.e, pair after.b after.f, pair after.c after.g, pair after.d after.h) := by
  rfl

private abbrev Sha512Pair := Array Std.U64 2#usize

private def sha512Pair (x y : BitVec 64) : Sha512Pair :=
  Array.make 2#usize [⟨x⟩, ⟨y⟩]

private abbrev Sha512Pairs := Sha512Pair × Sha512Pair × Sha512Pair × Sha512Pair

private def sha512Pairs (state : Sha512State) : Sha512Pairs :=
  (sha512Pair state.a state.e, sha512Pair state.b state.f,
   sha512Pair state.c state.g, sha512Pair state.d state.h)

private def sha512GroupIndices (group : Nat) : List Nat :=
  [4 * group, 4 * group + 1, 4 * group + 2, 4 * group + 3]

private def sha512SoftGroups (words : Nat → BitVec 64) :
    List Nat → Sha512Pairs → Result Sha512Pairs
  | [], state => ok state
  | group :: rest, (ae, bf, cg, dh) => do
    let first := 4 * group
    let next ← claim_compare.sha512_soft.sha512_rounds4 ae bf cg dh
      (sha512Pair (words (first + 1)) (words first))
      (sha512Pair (words (first + 3)) (words (first + 2)))
    sha512SoftGroups words rest next

private theorem sha512_soft_groups_refine (words : Nat → BitVec 64) (groups : List Nat)
    (state : Sha512State) :
    sha512SoftGroups words groups (sha512Pairs state) =
      ok (sha512Pairs ((groups.flatMap sha512GroupIndices).foldl
        (fun current index => sha512RoundWithWord current (words index)) state)) := by
  induction groups generalizing state with
  | nil => rfl
  | cons group rest ih =>
    simp only [sha512SoftGroups, sha512Pairs, sha512Pair]
    rw [sha512_soft_rounds4_refines]
    simp only [bind_tc_ok, List.flatMap_cons, List.foldl_append, sha512GroupIndices, List.foldl_cons, List.foldl_nil]
    exact ih _

/-- The portable four-round groups cover all 80 scalar rounds in order.
Each supplied word already includes its corresponding round constant. -/
theorem sha512_soft_eighty_rounds_refine (state : Sha512State) (words : Nat → BitVec 64) :
    sha512SoftGroups words (List.range 20) (sha512Pairs state) =
      ok (sha512Pairs (sha512ReferenceWorking state words)) := by
  have ordered : (List.range 20).flatMap sha512GroupIndices = List.range 80 := by decide
  simpa only [ordered, sha512ReferenceWorking] using sha512_soft_groups_refine words (List.range 20) state

private def sha512StateArray (state : Sha512State) : Array Std.U64 8#usize :=
  Array.make 8#usize [⟨state.a⟩, ⟨state.b⟩, ⟨state.c⟩, ⟨state.d⟩,
    ⟨state.e⟩, ⟨state.f⟩, ⟨state.g⟩, ⟨state.h⟩]

/-- The extracted final assignments add each working word to the
corresponding input word in digest order. -/
theorem sha512_soft_feed_forward_refines (state working : Sha512State) :
    let (ae, bf, cg, dh) := sha512Pairs working
    claim_compare.sha512_soft.sha512_feed_forward (sha512StateArray state) ae bf cg dh =
      ok (sha512StateArray (sha512FeedForward state working)) := by
  rfl

end HasteBootsExtractedStatement
