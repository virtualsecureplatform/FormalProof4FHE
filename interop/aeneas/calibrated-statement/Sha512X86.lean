
namespace HasteBootsExtractedStatement
open FormalProof4FHE.HasteBoots

private def sha512AvxMask (index : Fin 16) : Nat :=
  let words : List Nat := [0x04050607, 0x00010203, 0x0c0d0e0f, 0x08090a0b]
  words.getD (index.val / 4) 0 / 256 ^ (index.val % 4) % 256

private def sha512Avx2Mask (index : Fin 32) : Nat :=
  let word := if index.val / 8 % 2 = 0 then 0x0001020304050607 else 0x08090a0b0c0d0e0f
  word / 256 ^ (index.val % 8) % 256

/-- Each AVX selector reverses bytes within its own 64-bit word.
No selector has its zeroing bit set. -/
theorem sha512_avx_mask_indices : ∀ index : Fin 16,
    sha512AvxMask index < 128 ∧
      sha512AvxMask index % 16 = 8 * (index.val / 8) + 7 - index.val % 8 := by
  decide

/-- AVX2 applies the same reversal independently in the two input blocks. -/
theorem sha512_avx2_mask_indices : ∀ index : Fin 32,
    sha512Avx2Mask index < 128 ∧
      16 * (index.val / 16) + sha512Avx2Mask index % 16 =
        8 * (index.val / 8) + 7 - index.val % 8 := by
  decide

/-- Byte semantics of the locked AVX2 shuffle on arbitrary input. The
selector is local to each 128-bit lane, as in vpshufb. -/
theorem sha512_avx2_shuffle_bytes (bytes : Nat → InputIndexedOracle.Byte) (index : Fin 32) :
    (if sha512Avx2Mask index < 128 then
      bytes (16 * (index.val / 16) + sha512Avx2Mask index % 16) else 0) =
      bytes (8 * (index.val / 8) + 7 - index.val % 8) := by
  exact (ite_eq_left (sha512_avx2_mask_indices index).1).trans
    (congrArg bytes (sha512_avx2_mask_indices index).2)

private def sha512AvxScheduleLow (x : BitVec 64) : BitVec 64 :=
  let right1 := x >>> (1 : Nat)
  let left56 := x <<< (64 - 8 : Nat)
  (x >>> (7 : Nat)) ^^^ right1 ^^^ left56 ^^^
    (right1 >>> (8 - 1 : Nat)) ^^^ (left56 <<< (8 - 1 : Nat))

private def sha512AvxScheduleHigh (x : BitVec 64) : BitVec 64 :=
  let right19 := x >>> (19 : Nat)
  let left3 := x <<< (64 - 61 : Nat)
  (x >>> (6 : Nat)) ^^^ left3 ^^^ right19 ^^^
    (left3 <<< (61 - 19 : Nat)) ^^^ (right19 >>> (61 - 19 : Nat))

/-- The lane-local shifts and XORs implement the low SHA-512 schedule sigma. -/
theorem sha512_avx_schedule_low_refines (word : BitVec 64) :
    sha512AvxScheduleLow word = sha512ScheduleLow word := by
  apply BitVec.eq_of_getLsbD_eq
  intro index inside
  let _ : Std.Commutative (fun x y : Bool => x != y) := ⟨Bool.xor_comm⟩
  interval_cases index <;> simp [sha512AvxScheduleLow, sha512ScheduleLow] <;> ac_rfl

/-- The lane-local shifts and XORs implement the high SHA-512 schedule sigma. -/
theorem sha512_avx_schedule_high_refines (word : BitVec 64) :
    sha512AvxScheduleHigh word = sha512ScheduleHigh word := by
  apply BitVec.eq_of_getLsbD_eq
  intro index inside
  let _ : Std.Commutative (fun x y : Bool => x != y) := ⟨Bool.xor_comm⟩
  interval_cases index <;> simp [sha512AvxScheduleHigh, sha512ScheduleHigh] <;> ac_rfl

/-- Within either 128-bit lane, the vector additions produce the scalar
recurrence before the round constant is added. -/
theorem sha512_avx_schedule_word_refines (old low middle high : BitVec 64) :
    old + middle + sha512AvxScheduleLow low + sha512AvxScheduleHigh high =
      sha512ScheduleWord old low middle high := by
  rw [sha512_avx_schedule_low_refines, sha512_avx_schedule_high_refines]
  unfold sha512ScheduleWord
  ac_rfl

/-- The flag selects the upper input of VPALIGNR. Its byte index is
computed independently in each 128-bit lane. -/
private def sha512Alignr8Route (index : Nat) : Bool × Nat :=
  let lane := 16 * (index / 16)
  let offset := index % 16 + 8
  if offset < 16 then (false, lane + offset) else (true, lane + (offset - 16))

/-- An eight-byte alignment takes the second word of the lower input
and first word of the upper input, without crossing the 128-bit lane. -/
theorem sha512_avx2_alignr8_route : ∀ (word : Fin 4) (byte : Fin 8),
    sha512Alignr8Route (8 * word.val + byte.val) =
      if word.val % 2 = 0 then (false, 8 * (word.val + 1) + byte.val)
      else (true, 8 * (word.val - 1) + byte.val) := by
  decide

private def sha512Alignr8Words (upper lower : Nat → BitVec 64) (word : Nat) : BitVec 64 :=
  if word % 2 = 0 then lower (word + 1) else upper (word - 1)

private def sha512Avx2Pair (input : Nat → Nat → BitVec 64) (start word : Nat) : BitVec 64 :=
  input (word / 2) (start + word % 2)

/-- In both AVX2 lanes, the two locked alignment operations furnish
the low and middle operands of the scalar schedule recurrence. -/
theorem sha512_avx2_schedule_pair_refines (input : Nat → Nat → BitVec 64) (word : Fin 4) :
    let pair := sha512Avx2Pair input
    let low := sha512Alignr8Words (pair 2) (pair 0) word.val
    let middle := sha512Alignr8Words (pair 10) (pair 8) word.val
    pair 0 word.val + middle + sha512AvxScheduleLow low +
        sha512AvxScheduleHigh (pair 14 word.val) =
      sha512ScheduleWord (input (word.val / 2) (word.val % 2))
        (input (word.val / 2) (word.val % 2 + 1))
        (input (word.val / 2) (word.val % 2 + 9))
        (input (word.val / 2) (word.val % 2 + 14)) := by
  fin_cases word <;>
    simp [sha512Alignr8Words, sha512Avx2Pair, sha512_avx_schedule_word_refines]

private abbrev Sha512Avx2Window := Nat → Fin 4 → BitVec 64

private def sha512Avx2WindowAt (input : Nat → Nat → BitVec 64) (offset : Nat) : Sha512Avx2Window :=
  fun register word => input (word.val / 2) (offset + (2 * register + word.val % 2))

private def sha512Avx2Word (window : Sha512Avx2Window) (word : Fin 4) : BitVec 64 :=
  let read := fun register index => window register ⟨index % 4, Nat.mod_lt _ (by decide)⟩
  let low := sha512Alignr8Words (read 1) (read 0) word.val
  let middle := sha512Alignr8Words (read 5) (read 4) word.val
  window 0 word + middle + sha512AvxScheduleLow low + sha512AvxScheduleHigh (window 7 word)

private def sha512Avx2Advance (window : Sha512Avx2Window) : Sha512Avx2Window :=
  fun register word =>
    if register = 7 then sha512Avx2Word window word else window (register + 1) word

private theorem sha512_avx2_window_advance (input : Nat → Nat → BitVec 64) (offset : Nat)
    (schedule : ∀ block index, input block (index + 16) =
      sha512ScheduleWord (input block index) (input block (index + 1))
        (input block (index + 9)) (input block (index + 14))) :
    sha512Avx2Advance (sha512Avx2WindowAt input offset) = sha512Avx2WindowAt input (offset + 2) := by
  funext register word
  by_cases last : register = 7
  · subst register
    simp only [sha512Avx2Advance]
    have added := sha512_avx2_schedule_pair_refines (fun block index => input block (offset + index)) word
    fin_cases word <;>
      simpa [sha512Avx2Word, sha512Avx2WindowAt, sha512Avx2Pair, sha512Alignr8Words,
        Nat.add_assoc, schedule] using added
  · simp only [sha512Avx2Advance, ite_eq_right last, sha512Avx2WindowAt]
    congr 1
    omega

private def sha512Avx2AdvanceMany (window : Sha512Avx2Window) : Nat → Sha512Avx2Window
  | 0 => window
  | count + 1 => sha512Avx2Advance (sha512Avx2AdvanceMany window count)

/-- Each register rotation advances both scalar schedules by two words.
In particular, the 32 updates in the block loop extend the window from
words 0–15 to words 64–79. -/
theorem sha512_avx2_rolling_schedule_refines (input : Nat → Nat → BitVec 64)
    (schedule : ∀ block index, input block (index + 16) =
      sha512ScheduleWord (input block index) (input block (index + 1))
        (input block (index + 9)) (input block (index + 14))) (count : Nat) :
    sha512Avx2AdvanceMany (sha512Avx2WindowAt input 0) count = sha512Avx2WindowAt input (2 * count) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [sha512Avx2AdvanceMany, ih, sha512_avx2_window_advance input _ schedule]
    rfl

private def sha512X86Round (state : Sha512State) (word : BitVec 64) : Sha512State :=
  let upper := sha512Rotate state.e 14 ^^^ sha512Rotate state.e 18 ^^^ sha512Rotate state.e 41
  let choose := state.g ^^^ (state.e &&& (state.f ^^^ state.g))
  let t := word + state.h + upper + choose
  let lower := sha512Rotate state.a 28 ^^^ sha512Rotate state.a 34 ^^^ sha512Rotate state.a 39
  let majority := (state.a &&& state.b) ^^^ (state.a &&& state.c) ^^^ (state.b &&& state.c)
  ⟨t + lower + majority, state.a, state.b, state.c, state.d + t, state.e, state.f, state.g⟩

private theorem sha512_x86_round_state (state : Sha512State) (word : BitVec 64) :
    sha512X86Round state word = sha512RoundWithWord state word := by
  unfold sha512X86Round sha512RoundWithWord
  ac_rfl

open Aeneas Aeneas.Std Result in
/-- The pinned x86 round's in-place writes produce the same eight
working words as the scalar round, including the state rotation. -/
theorem sha512_x86_round_refines (state : Sha512State) (word : BitVec 64) :
    claim_compare.sha512_x86.sha_round (sha512StateArray state) ⟨word⟩ =
      ok (sha512StateArray (sha512RoundWithWord state word)) := by
  calc
    _ = ok (sha512StateArray (sha512X86Round state word)) := rfl
    _ = _ := congrArg (fun next => ok (sha512StateArray next)) (sha512_x86_round_state state word)

open Aeneas Aeneas.Std Result in
private def sha512X86Rounds : List (BitVec 64) → Array Std.U64 8#usize → Result (Array Std.U64 8#usize)
  | [], state => ok state
  | word :: rest, state => do
    let next ← claim_compare.sha512_x86.sha_round state ⟨word⟩
    sha512X86Rounds rest next

open Aeneas Aeneas.Std Result in
/-- Repeated calls to the extracted x86 round consume the supplied words
in order and preserve the scalar working state at every step. -/
theorem sha512_x86_rounds_refine (words : List (BitVec 64)) (state : Sha512State) :
    sha512X86Rounds words (sha512StateArray state) =
      ok (sha512StateArray (words.foldl sha512RoundWithWord state)) := by
  induction words generalizing state with
  | nil => rfl
  | cons word rest ih =>
    simp only [sha512X86Rounds, sha512_x86_round_refines, bind_tc_ok, List.foldl_cons]
    exact ih _

/-- The generated pair is the last pair in the updated window. Each
lane adds the same two constants to its own schedule words. -/
theorem sha512_avx2_emitted_word_refines (input : Nat → Nat → BitVec 64) (constant : Nat → BitVec 64)
    (schedule : ∀ block index, input block (index + 16) =
      sha512ScheduleWord (input block index) (input block (index + 1))
        (input block (index + 9)) (input block (index + 14))) (step : Nat) (word : Fin 4) :
    sha512Avx2AdvanceMany (sha512Avx2WindowAt input 0) (step + 1) 7 word +
        constant (16 + 2 * step + word.val % 2) =
      input (word.val / 2) (2 * step + 16 + word.val % 2) +
        constant (2 * step + 16 + word.val % 2) := by
  rw [sha512_avx2_rolling_schedule_refines input schedule]
  have sameWord : 2 * (step + 1) + (2 * 7 + word.val % 2) =
      2 * step + 16 + word.val % 2 := by omega
  have sameConstant : 16 + 2 * step + word.val % 2 = 2 * step + 16 + word.val % 2 := by omega
  unfold sha512Avx2WindowAt
  rw [sameWord, sameConstant]

private def sha512RoundPairIndices (pair : Nat) : List Nat := [2 * pair, 2 * pair + 1]

private def sha512Avx2RoundIndices : List Nat × List Nat :=
  let (first, second, consumed) := (List.range 32).foldl (fun (first, second, consumed) step =>
    let slot := step % 8
    let nextPair := 8 + step
    (first.set! slot nextPair, second.set! (8 * (1 + step / 8) + slot) nextPair,
      consumed ++ sha512RoundPairIndices first[slot]!))
    ((List.range 8).toArray, (List.range 8 ++ List.replicate 32 80).toArray, [])
  let tail := (List.range 16).map fun index => 2 * first[((64 + index) % 16) / 2]! + index % 2
  (consumed ++ tail, second.toList.flatMap sha512RoundPairIndices)

/-- The reused first-block buffer and saved second-block buffer both
deliver exactly rounds 0 through 79 in order. -/
theorem sha512_avx2_round_indices : sha512Avx2RoundIndices = (List.range 80, List.range 80) := by
  decide

open Aeneas Aeneas.Std Result in
/-- The eight iterations of the pinned x86 accumulator implement
the scalar feed-forward, using wrapping additions in digest order. -/
theorem sha512_x86_accumulate_refines (state working : Sha512State) :
    claim_compare.sha512_x86.accumulate_state (sha512StateArray state) (sha512StateArray working) =
      ok (sha512StateArray (sha512FeedForward state working)) := by
  rfl

open Aeneas Aeneas.Std Result in
private def sha512X86CompressWords (words : List (BitVec 64)) (state : Array Std.U64 8#usize) :
    Result (Array Std.U64 8#usize) := do
  let working ← sha512X86Rounds words state
  claim_compare.sha512_x86.accumulate_state state working

open Aeneas Aeneas.Std Result in
private theorem sha512_x86_compress_words_refines (words : List (BitVec 64)) (state : Sha512State) :
    sha512X86CompressWords words (sha512StateArray state) =
      ok (sha512StateArray (sha512FeedForward state (words.foldl sha512RoundWithWord state))) := by
  simp only [sha512X86CompressWords, sha512_x86_rounds_refine, bind_tc_ok, sha512_x86_accumulate_refines]

open Aeneas Aeneas.Std Result in
/-- The second x86 block uses the first block's accumulated state.
The supplied word lists already include their corresponding constants. -/
theorem sha512_x86_block_pair_refines (first second : List (BitVec 64)) (state : Sha512State) :
    let between := sha512FeedForward state (first.foldl sha512RoundWithWord state)
    (do
      let updated ← sha512X86CompressWords first (sha512StateArray state)
      sha512X86CompressWords second updated) =
      ok (sha512StateArray (sha512FeedForward between (second.foldl sha512RoundWithWord between))) := by
  simp only [sha512_x86_compress_words_refines, bind_tc_ok]

open Aeneas Aeneas.Std Result in
private def sha512X86CompressPair (state : Sha512State) (first second : List (BitVec 64)) :
    Result (Array Std.U64 8#usize) := do
  let updated ← sha512X86CompressWords first (sha512StateArray state)
  sha512X86CompressWords second updated

open Aeneas Aeneas.Std Result in
private def sha512Avx2CompressPair (state : Sha512State) (first second : Nat → BitVec 64) :
    Result (Array Std.U64 8#usize) :=
  sha512X86CompressPair state (sha512Avx2RoundIndices.1.map first) (sha512Avx2RoundIndices.2.map second)

open Aeneas Aeneas.Std Result in
private theorem sha512_x86_pair_indexed (state : Sha512State) (indices : List Nat)
    (first second : Nat → BitVec 64) :
    let working := fun initial words =>
      indices.foldl (fun current index => sha512RoundWithWord current (words index)) initial
    let between := sha512FeedForward state (working state first)
    sha512X86CompressPair state (indices.map first) (indices.map second) =
      ok (sha512StateArray (sha512FeedForward between (working between second))) := by
  simpa only [sha512X86CompressPair, List.foldl_map] using
    sha512_x86_block_pair_refines (indices.map first) (indices.map second) state

open Aeneas Aeneas.Std Result in
/-- The two modeled round buffers, extracted x86 rounds, and state
handoff produce the two scalar compression states in block order. -/
theorem sha512_avx2_buffer_pair_refines (state : Sha512State) (first second : Nat → BitVec 64) :
    let between := sha512FeedForward state (sha512ReferenceWorking state first)
    sha512Avx2CompressPair state first second =
      ok (sha512StateArray (sha512FeedForward between (sha512ReferenceWorking between second))) := by
  simpa only [sha512Avx2CompressPair, sha512_avx2_round_indices, sha512ReferenceWorking] using
    sha512_x86_pair_indexed state (List.range 80) first second

open Aeneas Aeneas.Std Result in
/-- With schedules from the two input blocks, the AVX2 buffer and round
model agrees with two consecutive scalar block compressions. -/
theorem sha512_avx2_reference_blocks (state : Sha512State)
    (first second : InputIndexedOracle.Input) :
    let firstSchedule := sha512Schedule first
    let secondSchedule := sha512Schedule second
    sha512Avx2CompressPair state
      (fun index => sha512RoundConstants[index]! + firstSchedule[index]!)
      (fun index => sha512RoundConstants[index]! + secondSchedule[index]!) =
      ok (sha512StateArray (sha512ReferenceCompress (sha512ReferenceCompress state first) second)) := by
  intro firstSchedule secondSchedule
  exact sha512_avx2_buffer_pair_refines state
    (fun index => sha512RoundConstants[index]! + firstSchedule[index]!)
    (fun index => sha512RoundConstants[index]! + secondSchedule[index]!)

open Aeneas Aeneas.Std Result in
private def sha512StateFromArray (state : Array Std.U64 8#usize) : Result Sha512State := do
  let a ← Array.index_usize state 0#usize
  let b ← Array.index_usize state 1#usize
  let c ← Array.index_usize state 2#usize
  let d ← Array.index_usize state 3#usize
  let e ← Array.index_usize state 4#usize
  let f ← Array.index_usize state 5#usize
  let g ← Array.index_usize state 6#usize
  let h ← Array.index_usize state 7#usize
  ok ⟨a.bv, b.bv, c.bv, d.bv, e.bv, f.bv, g.bv, h.bv⟩

open Aeneas Aeneas.Std Result in
private theorem sha512_state_from_array (state : Sha512State) :
    sha512StateFromArray (sha512StateArray state) = ok state := by
  cases state
  rfl

open Aeneas Aeneas.Std Result in
private def sha512Avx2BlockPair (state : Sha512State) (first second : InputIndexedOracle.Input) :
    Result Sha512State := do
  let firstSchedule := sha512Schedule first
  let secondSchedule := sha512Schedule second
  let output ← sha512Avx2CompressPair state
    (fun index => sha512RoundConstants[index]! + firstSchedule[index]!)
    (fun index => sha512RoundConstants[index]! + secondSchedule[index]!)
  sha512StateFromArray output

open Aeneas Aeneas.Std Result in
private theorem sha512_avx2_block_pair_state (state : Sha512State) (first second : InputIndexedOracle.Input) :
    sha512Avx2BlockPair state first second =
      ok (sha512ReferenceCompress (sha512ReferenceCompress state first) second) := by
  simp only [sha512Avx2BlockPair, sha512_avx2_reference_blocks, bind_tc_ok, sha512_state_from_array]

open Aeneas Aeneas.Std Result in
private def sha512Avx2Pairs : List InputIndexedOracle.Input → Sha512State → Result Sha512State
  | [], state => ok state
  | [_], _ => fail .arrayOutOfBounds
  | first :: second :: rest, state => do
    let next ← sha512Avx2BlockPair state first second
    sha512Avx2Pairs rest next

open Aeneas Aeneas.Std Result in
private theorem sha512_avx2_pairs_refine (blocks : List InputIndexedOracle.Input) (state : Sha512State)
    (even : blocks.length % 2 = 0) :
    sha512Avx2Pairs blocks state = ok (blocks.foldl sha512ReferenceCompress state) := by
  induction blocks using List.twoStepInduction generalizing state with
  | nil => rfl
  | singleton first => simp at even
  | cons_cons first second rest ih _ =>
    have restEven : rest.length % 2 = 0 := by
      simp only [List.length_cons] at even
      omega
    simp only [sha512Avx2Pairs, sha512_avx2_block_pair_state, bind_tc_ok, List.foldl_cons]
    exact ih _ restEven

open Aeneas Aeneas.Std Result in
private def sha512Avx2Blocks
    (single : Sha512State → InputIndexedOracle.Input → Result Sha512State)
    (blocks : List InputIndexedOracle.Input) (state : Sha512State) : Result Sha512State :=
  if blocks.length % 2 = 0 then sha512Avx2Pairs blocks state else
    match blocks with
    | [] => ok state
    | first :: rest => do
      let next ← single state first
      sha512Avx2Pairs rest next

open Aeneas Aeneas.Std Result in
/-- The modeled AVX2 dispatch consumes all blocks in order, with an odd
leading block handled by the single-block AVX path. -/
theorem sha512_avx2_blocks_refine
    (single : Sha512State → InputIndexedOracle.Input → Result Sha512State)
    (singleRefines : ∀ state block, single state block = ok (sha512ReferenceCompress state block))
    (blocks : List InputIndexedOracle.Input) (state : Sha512State) :
    sha512Avx2Blocks single blocks state = ok (blocks.foldl sha512ReferenceCompress state) := by
  unfold sha512Avx2Blocks
  split
  next even => exact sha512_avx2_pairs_refine blocks state even
  next odd =>
    cases blocks with
    | nil => rfl
    | cons first rest =>
      have restEven : rest.length % 2 = 0 := by
        simp only [List.length_cons] at odd
        omega
      simp only [singleRefines, bind_tc_ok, List.foldl_cons]
      exact sha512_avx2_pairs_refine rest _ restEven

open Aeneas Aeneas.Std Result in
private theorem sha512_x86_indexed_block (state : Sha512State) (indices : List Nat) (words : Nat → BitVec 64) :
    sha512X86CompressWords (indices.map words) (sha512StateArray state) =
      ok (sha512StateArray (sha512FeedForward state
        (indices.foldl (fun current index => sha512RoundWithWord current (words index)) state))) := by
  simpa only [List.foldl_map] using sha512_x86_compress_words_refines (indices.map words) state

open Aeneas Aeneas.Std Result in
private def sha512AvxBlock (state : Sha512State) (block : InputIndexedOracle.Input) :
    Result Sha512State := do
  let schedule := sha512Schedule block
  let words := sha512Avx2RoundIndices.1.map (fun index => sha512RoundConstants[index]! + schedule[index]!)
  let output ← sha512X86CompressWords words (sha512StateArray state)
  sha512StateFromArray output

open Aeneas Aeneas.Std Result in
/-- The modeled single-block AVX path uses the same round order as
the first lane of the paired path. -/
theorem sha512_avx_block_refines (state : Sha512State) (block : InputIndexedOracle.Input) :
    sha512AvxBlock state block = ok (sha512ReferenceCompress state block) := by
  simp only [sha512AvxBlock, sha512_avx2_round_indices, sha512_x86_indexed_block,
    bind_tc_ok, sha512_state_from_array, sha512ReferenceCompress, sha512ReferenceWorking]

open Aeneas Aeneas.Std Result in
/-- The odd leading block and all subsequent AVX2 pairs refine the
same scalar block fold for any input block list. -/
theorem sha512_avx2_avx_blocks_refine (blocks : List InputIndexedOracle.Input) (state : Sha512State) :
    sha512Avx2Blocks sha512AvxBlock blocks state = ok (blocks.foldl sha512ReferenceCompress state) :=
  sha512_avx2_blocks_refine sha512AvxBlock sha512_avx_block_refines blocks state

open Aeneas Aeneas.Std Result in
private def sha512SoftBlock (state : Sha512State) (block : InputIndexedOracle.Input) :
    Result Sha512State := do
  let schedule := sha512Schedule block
  let words := fun index => sha512RoundConstants[index]! + schedule[index]!
  let (ae, bf, cg, dh) ← sha512SoftGroups words (List.range 20) (sha512Pairs state)
  let output ← claim_compare.sha512_soft.sha512_feed_forward (sha512StateArray state) ae bf cg dh
  sha512StateFromArray output

open Aeneas Aeneas.Std Result in
theorem sha512_soft_block_refines (state : Sha512State) (block : InputIndexedOracle.Input) :
    sha512SoftBlock state block = ok (sha512ReferenceCompress state block) := by
  simp only [sha512SoftBlock, sha512_soft_eighty_rounds_refine, bind_tc_ok, sha512ReferenceCompress]
  let working := sha512ReferenceWorking state
    (fun index => sha512RoundConstants[index]! + (sha512Schedule block)[index]!)
  have feed := sha512_soft_feed_forward_refines state working
  dsimp only at feed
  rw [feed, bind_tc_ok, sha512_state_from_array]

open Aeneas Aeneas.Std Result in
theorem sha512_soft_blocks_refine (blocks : List InputIndexedOracle.Input) (state : Sha512State) :
    blocks.foldlM sha512SoftBlock state = ok (blocks.foldl sha512ReferenceCompress state) := by
  induction blocks generalizing state with
  | nil => rfl
  | cons block rest ih =>
    simp only [List.foldlM_cons, sha512_soft_block_refines, bind_tc_ok, List.foldl_cons, ih]

open Aeneas Aeneas.Std Result in
/-- The locked x86 dispatch calls the selected fallback when AVX2 is
unavailable. The Unix PCS build selects the assembly fallback. -/
def sha512DispatchBlocks (hasAvx2 : Bool)
    (fallback : List InputIndexedOracle.Input → Sha512State → Result Sha512State)
    (blocks : List InputIndexedOracle.Input) (state : Sha512State) : Result Sha512State :=
  if hasAvx2 then sha512Avx2Blocks sha512AvxBlock blocks state else fallback blocks state

open Aeneas Aeneas.Std Result in
theorem sha512_dispatch_blocks_refines (hasAvx2 : Bool)
    (fallback : List InputIndexedOracle.Input → Sha512State → Result Sha512State)
    (blocks : List InputIndexedOracle.Input) (state : Sha512State)
    (fallbackRefines : hasAvx2 = false →
      fallback blocks state = ok (blocks.foldl sha512ReferenceCompress state)) :
    sha512DispatchBlocks hasAvx2 fallback blocks state = ok (blocks.foldl sha512ReferenceCompress state) := by
  cases hasAvx2
  · exact fallbackRefines rfl
  · exact sha512_avx2_avx_blocks_refine blocks state

open Aeneas Aeneas.Std Result in
/-- The modeled SHA-512 x86 backend starts from the standard initial
state, processes the padded blocks, and serializes the final state. -/
def sha512X86Digest (input : InputIndexedOracle.Input) : Result InputIndexedOracle.Input := do
  let state ← sha512Avx2Blocks sha512AvxBlock (sha512PaddedBlocks input) sha512IV
  ok (sha512DigestBytes state)

open Aeneas Aeneas.Std Result in
theorem sha512_x86_digest_refines (input : InputIndexedOracle.Input) :
    sha512X86Digest input = ok (sha512ReferenceDigest input) := by
  simp only [sha512X86Digest, sha512_avx2_avx_blocks_refine, bind_tc_ok, sha512ReferenceDigest]

open Aeneas Aeneas.Std Result in
abbrev Sha512BlockCompression :=
  List InputIndexedOracle.Input → Sha512State → Result Sha512State

open Aeneas Aeneas.Std Result in
def Sha512BlockCompressionRefines (compress : Sha512BlockCompression) : Prop :=
  ∀ blocks state, (∀ block ∈ blocks, block.length = 128) →
    compress blocks state = ok (blocks.foldl sha512ReferenceCompress state)

open Aeneas Aeneas.Std Result in
def sha512X86StreamUpdate (compress : Sha512BlockCompression) (stream : Sha512Stream) (bytes : InputIndexedOracle.Input) :
    Result Sha512Stream := do
  let joined := stream.pending ++ bytes
  let blocks := sha512FullBlocks joined
  let compressed := if blocks.isEmpty then ok stream.state else compress blocks stream.state
  let state ← compressed
  let count := joined.length / 128
  ok ⟨state, stream.fullBlocks + count, joined.drop (count * 128)⟩

open Aeneas Aeneas.Std Result in
theorem sha512_x86_stream_update_refines {compress : Sha512BlockCompression}
    (refines : Sha512BlockCompressionRefines compress) (stream : Sha512Stream) (bytes : InputIndexedOracle.Input)
    (fits : stream.pending.length < 128) :
    sha512X86StreamUpdate compress stream bytes = ok (sha512StreamUpdate stream bytes) := by
  have guarded (blocks : List InputIndexedOracle.Input)
      (sizes : ∀ block ∈ blocks, block.length = 128) :
      (if blocks.isEmpty then ok stream.state else compress blocks stream.state) =
        ok (blocks.foldl sha512ReferenceCompress stream.state) := by
    cases blocks with
    | nil => rfl
    | cons block rest => exact refines (block :: rest) stream.state sizes
  simp only [sha512X86StreamUpdate,
    guarded _ (sha512_full_block_size (stream.pending ++ bytes)), bind_tc_ok]
  rw [sha512_stream_update_eager stream bytes fits]

open Aeneas Aeneas.Std Result in
/-- A pending block is completed in its own compression call, as in
the pinned eager buffer. The rest is processed in a separate batch. -/
def sha512X86BufferUpdate (compress : Sha512BlockCompression) (stream : Sha512Stream) (bytes : InputIndexedOracle.Input) :
    Result Sha512Stream := do
  let remaining := 128 - stream.pending.length
  if bytes.length < remaining ∨ stream.pending.isEmpty then
    sha512X86StreamUpdate compress stream bytes
  else
    let next ← sha512X86StreamUpdate compress stream (bytes.take remaining)
    sha512X86StreamUpdate compress next (bytes.drop remaining)

open Aeneas Aeneas.Std Result in
theorem sha512_x86_buffer_update_refines {compress : Sha512BlockCompression}
    (refines : Sha512BlockCompressionRefines compress) (stream : Sha512Stream) (bytes : InputIndexedOracle.Input)
    (fits : stream.pending.length < 128) :
    sha512X86BufferUpdate compress stream bytes = ok (sha512StreamUpdate stream bytes) := by
  dsimp only [sha512X86BufferUpdate]
  split
  · exact sha512_x86_stream_update_refines refines stream bytes fits
  · let remaining := 128 - stream.pending.length
    have nextFits := (sha512_stream_update_length stream (bytes.take remaining) fits).1
    rw [sha512_x86_stream_update_refines refines stream _ fits, bind_tc_ok,
      sha512_x86_stream_update_refines refines _ _ nextFits]
    conv_rhs => rw [← List.take_append_drop remaining bytes]
    simp only [sha512StreamUpdate, List.foldl_append]
    rfl

open Aeneas Aeneas.Std Result in
private theorem sha512_singleton_calls_refine {compress : Sha512BlockCompression}
    (refines : Sha512BlockCompressionRefines compress)
    (blocks : List InputIndexedOracle.Input) (state : Sha512State)
    (sizes : ∀ block ∈ blocks, block.length = 128) :
    blocks.foldlM (fun current block => compress [block] current) state =
      ok (blocks.foldl sha512ReferenceCompress state) := by
  induction blocks generalizing state with
  | nil => rfl
  | cons block rest ih =>
    have firstSize : block.length = 128 := sizes block (List.mem_cons_self ..)
    have restSizes : ∀ next ∈ rest, next.length = 128 :=
      fun next member => sizes next (List.mem_cons_of_mem _ member)
    have first := refines [block] state (by simpa using firstSize)
    simp only [List.foldlM_cons, first, bind_tc_ok, List.foldl_cons, List.foldl_nil, ih _ restSizes]

open Aeneas Aeneas.Std Result in
/-- The pinned finalization callback passes each padded block as a
singleton to the selected compression backend. -/
def sha512X86StreamFinish (compress : Sha512BlockCompression) (stream : Sha512Stream) : Result InputIndexedOracle.Input := do
  let final := sha512FinalBlocks stream.pending stream.fullBlocks
  let state ← (sha512FullBlocks final).foldlM (fun current block => compress [block] current) stream.state
  ok (sha512DigestBytes state)

open Aeneas Aeneas.Std Result in
theorem sha512_x86_stream_finish_refines {compress : Sha512BlockCompression}
    (refines : Sha512BlockCompressionRefines compress) (stream : Sha512Stream) :
    sha512X86StreamFinish compress stream = ok (sha512StreamFinish stream) := by
  simp only [sha512X86StreamFinish, sha512StreamFinish, bind_tc_ok,
    sha512_singleton_calls_refine refines _ stream.state
      (sha512_full_block_size (sha512FinalBlocks stream.pending stream.fullBlocks))]

open Aeneas Aeneas.Std Result in
def sha512X86StreamDigest (compress : Sha512BlockCompression) (chunks : List InputIndexedOracle.Input) : Result InputIndexedOracle.Input := do
  let stream ← chunks.foldlM (sha512X86BufferUpdate compress) sha512StreamStart
  sha512X86StreamFinish compress stream

open Aeneas Aeneas.Std Result in
private theorem sha512_x86_stream_fold_refines {compress : Sha512BlockCompression}
    (refines : Sha512BlockCompressionRefines compress) (chunks : List InputIndexedOracle.Input)
    (stream : Sha512Stream) (fits : stream.pending.length < 128) :
    chunks.foldlM (sha512X86BufferUpdate compress) stream = ok (chunks.foldl sha512StreamUpdate stream) := by
  induction chunks generalizing stream with
  | nil => rfl
  | cons bytes rest ih =>
    simp only [List.foldlM_cons, sha512_x86_buffer_update_refines refines stream bytes fits, bind_tc_ok,
      List.foldl_cons]
    exact ih _ (sha512_stream_update_length stream bytes fits).1

open Aeneas Aeneas.Std Result in
/-- The modeled x86 update and finalization return the reference digest for
any partition of the input into writes. -/
theorem sha512_x86_stream_digest_refines {compress : Sha512BlockCompression}
    (refines : Sha512BlockCompressionRefines compress) (chunks : List InputIndexedOracle.Input) :
    sha512X86StreamDigest compress chunks = ok (sha512ReferenceDigest chunks.flatten) := by
  rw [sha512X86StreamDigest, sha512_x86_stream_fold_refines refines chunks sha512StreamStart (by decide)]
  simp only [bind_tc_ok, sha512_x86_stream_finish_refines refines]
  exact congrArg ok (sha512_stream_digest_refines chunks)

open Aeneas Aeneas.Std Result in
/-- Runtime dispatch preserves the digest for every chunk partition.
The fallback proof is required exactly when AVX2 is unavailable. -/
theorem sha512_dispatch_stream_digest_refines (hasAvx2 : Bool)
    (fallback : Sha512BlockCompression) (chunks : List InputIndexedOracle.Input)
    (fallbackRefines : hasAvx2 = false → Sha512BlockCompressionRefines fallback) :
    sha512X86StreamDigest (sha512DispatchBlocks hasAvx2 fallback) chunks =
      ok (sha512ReferenceDigest chunks.flatten) := by
  apply sha512_x86_stream_digest_refines
  intro blocks state sizes
  exact sha512_dispatch_blocks_refines hasAvx2 fallback blocks state
    (fun disabled => fallbackRefines disabled blocks state sizes)

inductive Sha512AsmRegion where
  | state
  | block
  | scratch

def Sha512AsmRegion.size : Sha512AsmRegion → Nat
  | .state => 64
  | .block | .scratch => 128

theorem sha512_asm_decoded_access_in_bounds (accesses : List (Sha512AsmRegion × Nat))
    (bounded : accesses.all (fun access => decide (access.2 + 8 ≤ access.1.size)) = true)
    (access : Sha512AsmRegion × Nat) (member : access ∈ accesses) :
    access.2 + 8 ≤ access.1.size :=
  of_decide_eq_true (List.all_eq_true.mp bounded access member)

structure Sha512AsmCallLayout where
  state : Nat
  block : Nat
  entryStack : Nat

def Sha512AsmCallLayout.base (layout : Sha512AsmCallLayout) : Sha512AsmRegion → Nat
  | .state => layout.state
  | .block => layout.block
  | .scratch => layout.entryStack - 128

/-- The caller supplies separate state, input, and scratch regions
with representable addresses. The saved return address occupies the
eight bytes beginning at the entry stack pointer. -/
structure Sha512AsmCallLayout.Valid (layout : Sha512AsmCallLayout) : Prop where
  stackAllocated : 128 ≤ layout.entryStack
  returnFits : layout.entryStack + 8 ≤ 2 ^ 64
  fits : ∀ region, layout.base region + region.size ≤ 2 ^ 64
  separate : ∀ region other : Sha512AsmRegion, region ≠ other →
    layout.base region + region.size ≤ layout.base other ∨
      layout.base other + other.size ≤ layout.base region
  returnSeparate : ∀ region : Sha512AsmRegion, region ≠ .scratch →
    layout.base region + region.size ≤ layout.entryStack ∨
      layout.entryStack + 8 ≤ layout.base region

/-- An audited offset gives an eight-byte address range inside its
own region, disjoint from the other regions and the return slot. -/
theorem sha512_asm_decoded_access_address (layout : Sha512AsmCallLayout)
    (valid : layout.Valid) (access : Sha512AsmRegion × Nat) (bounded : access.2 + 8 ≤ access.1.size) :
    let address := layout.base access.1 + access.2
    layout.base access.1 ≤ address ∧
      address + 8 ≤ layout.base access.1 + access.1.size ∧ address + 8 ≤ 2 ^ 64 ∧
      (∀ other : Sha512AsmRegion, other ≠ access.1 →
        address + 8 ≤ layout.base other ∨ layout.base other + other.size ≤ address) ∧
      (address + 8 ≤ layout.entryStack ∨ layout.entryStack + 8 ≤ address) := by
  intro address
  have lower : layout.base access.1 ≤ address := Nat.le_add_right _ _
  have upper : address + 8 ≤ layout.base access.1 + access.1.size := by
    dsimp [address]
    omega
  refine ⟨lower, upper, Nat.le_trans upper (valid.fits access.1), ?_, ?_⟩
  · intro other distinct
    exact (valid.separate access.1 other distinct.symm).imp (Nat.le_trans upper) (fun bound => Nat.le_trans bound lower)
  · by_cases scratch : access.1 = .scratch
    · left
      apply Nat.le_trans upper
      rw [scratch]
      change layout.entryStack - 128 + 128 ≤ layout.entryStack
      have allocated := valid.stackAllocated
      omega
    · exact (valid.returnSeparate access.1 scratch).imp (Nat.le_trans upper) (fun bound => Nat.le_trans bound lower)

private def sha512AsmStoreWord (layout : Sha512AsmCallLayout)
    (access : Sha512AsmRegion × Nat) (word : Nat → InputIndexedOracle.Byte)
    (memory : Nat → InputIndexedOracle.Byte) (address : Nat) : InputIndexedOracle.Byte :=
  let start := layout.base access.1 + access.2
  if start ≤ address ∧ address < start + 8 then word (address - start) else memory address

private def sha512AsmWordByte (word : BitVec 64) (offset : Nat) : InputIndexedOracle.Byte :=
  (word.extractLsb' (8 * offset) 8).toFin

private def sha512AsmReadWord (memory : Nat → InputIndexedOracle.Byte) (address : Nat) : BitVec 64 :=
  let byte (offset : Nat) : BitVec 8 := BitVec.ofFin (memory (address + offset))
  byte 7 ++ byte 6 ++ byte 5 ++ byte 4 ++ byte 3 ++ byte 2 ++ byte 1 ++ byte 0

private theorem sha512_asm_join_word_bytes (word : BitVec 64) :
    sha512AsmReadWord (sha512AsmWordByte word) 0 = word := by
  apply BitVec.eq_of_getLsbD_eq
  intro index inside
  simp only [sha512AsmReadWord, Nat.zero_add, sha512AsmWordByte, BitVec.ofFin_toFin,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases index <;> rfl

private theorem sha512_asm_read_word_congr
    (first second : Nat → InputIndexedOracle.Byte) (address : Nat)
    (same : ∀ offset < 8, first (address + offset) = second (address + offset)) :
    sha512AsmReadWord first address = sha512AsmReadWord second address := by
  simp only [sha512AsmReadWord, same 0 (by decide), same 1 (by decide), same 2 (by decide),
    same 3 (by decide), same 4 (by decide), same 5 (by decide), same 6 (by decide), same 7 (by decide)]

private theorem sha512_asm_aligned_store_read (layout : Sha512AsmCallLayout) (region : Sha512AsmRegion)
    (memory : Nat → InputIndexedOracle.Byte) (written readSlot : Nat) (word : BitVec 64) :
    sha512AsmReadWord
      (sha512AsmStoreWord layout (region, written * 8) (sha512AsmWordByte word) memory)
      (layout.base region + readSlot * 8) =
      if readSlot = written then word
      else sha512AsmReadWord memory (layout.base region + readSlot * 8) := by
  by_cases same : readSlot = written
  · subst readSlot
    rw [ite_eq_left rfl]
    conv_rhs => rw [← sha512_asm_join_word_bytes word]
    let address := layout.base region + written * 8
    change sha512AsmReadWord
      (sha512AsmStoreWord layout (region, written * 8) (sha512AsmWordByte word) memory) address = _
    have byte (offset : Nat) (bound : offset < 8) :
        sha512AsmStoreWord layout (region, written * 8) (sha512AsmWordByte word)
          memory (address + offset) = sha512AsmWordByte word offset := by
      have inside : address ≤ address + offset ∧ address + offset < address + 8 := by omega
      change (if address ≤ address + offset ∧ address + offset < address + 8
        then sha512AsmWordByte word (address + offset - address) else memory (address + offset)) = _
      rw [ite_eq_left inside, show address + offset - address = offset by omega]
    simp only [sha512AsmReadWord, Nat.zero_add, byte 0 (by decide), byte 1 (by decide),
      byte 2 (by decide), byte 3 (by decide), byte 4 (by decide), byte 5 (by decide),
      byte 6 (by decide), byte 7 (by decide)]
  · rw [ite_eq_right same]
    apply sha512_asm_read_word_congr
    intro offset bound
    have outside : ¬ (layout.base region + written * 8 ≤ layout.base region + readSlot * 8 + offset ∧
        layout.base region + readSlot * 8 + offset < layout.base region + written * 8 + 8) := by
      omega
    simp only [sha512AsmStoreWord, ite_eq_right outside]

/-- An eight-byte little-endian schedule store makes the written word
available in its slot and preserves the words in every other slot. -/
theorem sha512_asm_stack_store_read (layout : Sha512AsmCallLayout)
    (memory : Nat → InputIndexedOracle.Byte) (written readSlot : Fin 16) (word : BitVec 64) :
    sha512AsmReadWord
      (sha512AsmStoreWord layout (.scratch, written.val * 8) (sha512AsmWordByte word) memory)
      (layout.base .scratch + readSlot.val * 8) =
      if readSlot = written then word
      else sha512AsmReadWord memory (layout.base .scratch + readSlot.val * 8) := by
  simpa only [Fin.ext_iff] using sha512_asm_aligned_store_read layout .scratch memory written.val readSlot.val word

/-- The effects of a decoded write trace preserve an address outside all
its destinations. The bytes written may depend on the prior memory. -/
theorem sha512_asm_write_trace_frame (layout : Sha512AsmCallLayout)
    (writes : List (Sha512AsmRegion × Nat))
    (payload : (Nat → InputIndexedOracle.Byte) → (Sha512AsmRegion × Nat) → Nat → InputIndexedOracle.Byte)
    (memory : Nat → InputIndexedOracle.Byte) (address : Nat)
    (outside : ∀ access ∈ writes,
      address < layout.base access.1 + access.2 ∨ layout.base access.1 + access.2 + 8 ≤ address) :
    (writes.foldl (fun current access => sha512AsmStoreWord layout access (payload current access) current)
      memory) address = memory address := by
  induction writes generalizing memory with
  | nil => rfl
  | cons access rest ih =>
    have skipped := outside access (List.mem_cons_self ..)
    have excludes : ¬ (layout.base access.1 + access.2 ≤ address ∧
        address < layout.base access.1 + access.2 + 8) := by omega
    rw [List.foldl_cons, ih _ (fun candidate member => outside candidate (List.mem_cons_of_mem _ member))]
    simp only [sha512AsmStoreWord, ite_eq_right excludes]

theorem sha512_asm_writes_preserve_block_and_return (layout : Sha512AsmCallLayout) (valid : layout.Valid)
    (writes : List (Sha512AsmRegion × Nat))
    (bounded : ∀ access ∈ writes, access.2 + 8 ≤ access.1.size)
    (writable : ∀ access ∈ writes, access.1 ≠ .block)
    (payload : (Nat → InputIndexedOracle.Byte) → (Sha512AsmRegion × Nat) → Nat → InputIndexedOracle.Byte)
    (memory : Nat → InputIndexedOracle.Byte) (address : Nat)
    (protectedAddress : (layout.block ≤ address ∧ address < layout.block + 128) ∨
      (layout.entryStack ≤ address ∧ address < layout.entryStack + 8)) :
    (writes.foldl (fun current access => sha512AsmStoreWord layout access (payload current access) current)
      memory) address = memory address := by
  apply sha512_asm_write_trace_frame
  intro access member
  obtain ⟨_, _, _, separated, returnSlot⟩ :=
    sha512_asm_decoded_access_address layout valid access (bounded access member)
  rcases protectedAddress with block | savedReturn
  · have disjoint := separated .block (writable access member).symm
    change (_ ≤ layout.block ∨ layout.block + 128 ≤ _) at disjoint
    omega
  · omega

/-- A call whose state and block are placed in that order above the
caller stack pointer has a valid callee layout when the stack and
object endpoints are representable. CALL pushes one eight-byte word. -/
theorem sha512_asm_stack_arguments_valid (callerStack stateOffset blockOffset : Nat)
    (scratchFits : 136 ≤ callerStack) (separate : stateOffset + 64 ≤ blockOffset)
    (addressFits : callerStack + blockOffset + 128 ≤ 2 ^ 64) :
    (Sha512AsmCallLayout.mk (callerStack + stateOffset) (callerStack + blockOffset)
      (callerStack - 8)).Valid := by
  constructor
  · change 128 ≤ callerStack - 8
    omega
  · change callerStack - 8 + 8 ≤ 2 ^ 64
    omega
  · intro region
    cases region <;> dsimp [Sha512AsmCallLayout.base, Sha512AsmRegion.size] <;> omega
  · intro region other distinct
    cases region <;> cases other <;> try exact (distinct rfl).elim
    all_goals dsimp [Sha512AsmCallLayout.base, Sha512AsmRegion.size]
    all_goals omega
  · intro region distinct
    cases region <;> try exact (distinct rfl).elim
    all_goals dsimp [Sha512AsmCallLayout.base, Sha512AsmRegion.size]
    all_goals omega

/-- The optimized Rust wrapper advances by one 128-byte block and
stops exactly at the end of the slice. The returned bounds are for the
block passed to the foreign compression call. -/
theorem sha512_asm_wrapper_slice_step (base blocks index : Nat)
    (lengthFits : blocks < 2 ^ 56) (sliceFits : base + 128 * blocks ≤ 2 ^ 64) (inside : index < blocks) :
    let current := base + 128 * index
    let next := current + 128
    let finish := base + 128 * blocks
    base ≤ current ∧ next ≤ finish ∧ next ≤ 2 ^ 64 ∧ 128 * blocks < 2 ^ 63 ∧
      (next = finish ↔ index + 1 = blocks) := by
  norm_num at lengthFits sliceFits ⊢
  omega

/-- Every eight-byte state access lies within the eight-word state. -/
theorem sha512_asm_state_access_bounds (word : Fin 8) :
    word.val * 8 + 8 ≤ 64 := by
  have bound := word.isLt
  omega

/-- SCHED addresses one of sixteen eight-byte words below the entry
stack pointer. It cannot reach the return address at that pointer. -/
theorem sha512_asm_stack_access_bounds (entryStack index : Nat) (allocated : 128 ≤ entryStack) :
    let address := entryStack - 128 + (index % 16) * 8
    entryStack - 128 ≤ address ∧ address + 8 ≤ entryStack := by
  have slot : index % 16 < 16 := Nat.mod_lt _ (by decide)
  omega

/-- Represent register bytes from most to least significant. An x86
load reverses address order and BSWAP reverses the register order. -/
private def sha512AsmLoadWord (block : InputIndexedOracle.Input) (index : Fin 16) : BitVec 64 :=
  let memoryBytes := (block.drop (index.val * 8)).take 8
  let movqRegisterBytes := memoryBytes.reverse
  let bswapRegisterBytes := movqRegisterBytes.reverse
  bswapRegisterBytes.foldl (fun word byte => (word <<< 8) ||| BitVec.ofNat 64 byte.val) 0

/-- A ROUNDa load reads exactly eight in-bounds bytes, places the
big-endian word in the schedule, and addresses the matching ring slot. -/
theorem sha512_asm_load_word_refines (block : InputIndexedOracle.Input) (index : Fin 16)
    (size : block.length = 128) :
    index.val * 8 + 8 ≤ block.length ∧
      ((block.drop (index.val * 8)).take 8).length = 8 ∧
      index.val % 16 = index.val ∧
      sha512AsmLoadWord block index = sha512Word block index.val := by
  have bound : index.val * 8 + 8 ≤ block.length := by
    have inside := index.isLt
    omega
  refine ⟨bound, ?_, Nat.mod_eq_of_lt index.isLt, ?_⟩
  · simp only [List.length_take, List.length_drop]
    omega
  · simp only [sha512AsmLoadWord, List.reverse_reverse, sha512Word]

private def sha512AsmScheduleLow (word : BitVec 64) : BitVec 64 :=
  word.rotateRight 1 ^^^ (word.rotateRight 8 ^^^ (word >>> 7))

private def sha512AsmScheduleHigh (word : BitVec 64) : BitVec 64 :=
  word.rotateRight 19 ^^^ (word.rotateRight 61 ^^^ (word >>> 6))

private theorem sha512_asm_schedule_low_refines (word : BitVec 64) :
    sha512AsmScheduleLow word = sha512ScheduleLow word := by
  change ((word >>> 1) ||| (word <<< 63)) ^^^
      (((word >>> 8) ||| (word <<< 56)) ^^^ (word >>> 7)) =
    ((word <<< 63) ||| (word >>> 1)) ^^^ ((word <<< 56) ||| (word >>> 8)) ^^^ (word >>> 7)
  rw [BitVec.or_comm (word >>> (1 : Nat)) (word <<< (63 : Nat)),
    BitVec.or_comm (word >>> (8 : Nat)) (word <<< (56 : Nat))]
  exact (BitVec.xor_assoc _ _ _).symm

private theorem sha512_asm_schedule_high_refines (word : BitVec 64) :
    sha512AsmScheduleHigh word = sha512ScheduleHigh word := by
  change ((word >>> 19) ||| (word <<< 45)) ^^^
      (((word >>> 61) ||| (word <<< 3)) ^^^ (word >>> 6)) =
    ((word <<< 45) ||| (word >>> 19)) ^^^ ((word <<< 3) ||| (word >>> 61)) ^^^ (word >>> 6)
  rw [BitVec.or_comm (word >>> (19 : Nat)) (word <<< (45 : Nat)),
    BitVec.or_comm (word >>> (61 : Nat)) (word <<< (3 : Nat))]
  exact (BitVec.xor_assoc _ _ _).symm

/-- The locked x86-64 ROUNDb instructions compute the next schedule
word from the four words read from the stack ring. -/
theorem sha512_asm_schedule_word_refines (old low middle high : BitVec 64) :
    old + middle + sha512AsmScheduleLow low + sha512AsmScheduleHigh high =
      sha512ScheduleWord old low middle high := by
  rw [sha512_asm_schedule_low_refines, sha512_asm_schedule_high_refines]
  unfold sha512ScheduleWord
  ac_rfl

private def sha512AsmNextWord (round : Nat) (ring : Nat → BitVec 64) : BitVec 64 :=
  ring ((round - 16) % 16) + ring ((round - 7) % 16) +
    sha512AsmScheduleLow (ring ((round - 15) % 16)) +
    sha512AsmScheduleHigh (ring ((round - 2) % 16))

/-- Updating the slot indexed by the current round preserves the last
sixteen schedule words. The four reads occur before the overwritten
slot is written. -/
theorem sha512_asm_schedule_ring_step (round : Nat) (expanded : 16 ≤ round)
    (ring schedule : Nat → BitVec 64)
    (prior : ∀ index, round - 16 ≤ index → index < round →
      ring (index % 16) = schedule index) :
    let next := sha512AsmNextWord round ring
    ∀ index, round + 1 - 16 ≤ index → index < round + 1 →
      (if index % 16 = round % 16 then next else ring (index % 16)) =
      (if index = round then
        sha512ScheduleWord (schedule (round - 16)) (schedule (round - 15))
          (schedule (round - 7)) (schedule (round - 2))
       else schedule index) := by
  intro next index lower upper
  by_cases latest : index = round
  · subst index
    simp only [next, sha512AsmNextWord]
    rw [prior (round - 16) (by omega) (by omega),
      prior (round - 7) (by omega) (by omega),
      prior (round - 15) (by omega) (by omega),
      prior (round - 2) (by omega) (by omega)]
    exact sha512_asm_schedule_word_refines _ _ _ _
  · have differentSlot : index % 16 ≠ round % 16 := by omega
    rw [ite_eq_right differentSlot, ite_eq_right latest]
    exact prior index (by omega) (by omega)

private def sha512AsmSigma (word : BitVec 64) (first second third : Nat) : BitVec 64 :=
  (((word.rotateRight first ^^^ word).rotateRight second) ^^^ word).rotateRight third

private theorem sha512_asm_sigma_upper (word : BitVec 64) :
    sha512AsmSigma word 23 4 14 =
      sha512Rotate word 14 ^^^ sha512Rotate word 18 ^^^ sha512Rotate word 41 := by
  apply BitVec.eq_of_getLsbD_eq
  intro index inside
  let _ : Std.Commutative (fun x y : Bool => x != y) := ⟨Bool.xor_comm⟩
  interval_cases index <;> simp [sha512AsmSigma, sha512Rotate] <;> ac_rfl

private theorem sha512_asm_sigma_lower (word : BitVec 64) :
    sha512AsmSigma word 5 6 28 =
      sha512Rotate word 28 ^^^ sha512Rotate word 34 ^^^ sha512Rotate word 39 := by
  apply BitVec.eq_of_getLsbD_eq
  intro index inside
  let _ : Std.Commutative (fun x y : Bool => x != y) := ⟨Bool.xor_comm⟩
  interval_cases index <;> simp [sha512AsmSigma, sha512Rotate] <;> ac_rfl

private theorem sha512_asm_majority (a b c : BitVec 64) :
    ((c ||| b) &&& a) ||| (c &&& b) = (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq
  intro index _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD index <;> cases b.getLsbD index <;> cases c.getLsbD index <;> decide

/-- ROUNDTAIL overwrites the registers for D and H. The next round's
register order interprets those values as E and A respectively. -/
private def sha512AsmRound (state : Sha512State) (constant word : BitVec 64) : Sha512State :=
  let upper := sha512AsmSigma state.e 23 4 14
  let choose := ((state.g ^^^ state.f) &&& state.e) ^^^ state.g
  let h := state.h + word + upper + choose + constant
  let d := state.d + h
  let lower := sha512AsmSigma state.a 5 6 28
  let majority := ((state.c ||| state.b) &&& state.a) ||| (state.c &&& state.b)
  ⟨h + lower + majority, state.a, state.b, state.c, d, state.e, state.f, state.g⟩

theorem sha512_asm_round_refines (state : Sha512State) (constant word : BitVec 64) :
    sha512AsmRound state constant word = sha512Round state constant word := by
  unfold sha512AsmRound sha512Round sha512RoundWithWord
  rw [sha512_asm_sigma_upper, sha512_asm_sigma_lower, sha512_asm_majority]
  have choose : ((state.g ^^^ state.f) &&& state.e) ^^^ state.g =
      state.g ^^^ (state.e &&& (state.f ^^^ state.g)) := by
    rw [BitVec.xor_comm state.g state.f, BitVec.and_comm, BitVec.xor_comm]
  rw [choose]
  ac_rfl

private inductive Sha512AsmRoundRegister where
  | a | b | c | d | e | f | g | h | ax | bx | cx | dx
  | old | low | middle | high
  deriving DecidableEq

private inductive Sha512AsmRoundInstruction where
  | mov (source destination : Sha512AsmRoundRegister)
  | add (source destination : Sha512AsmRoundRegister)
  | xor (source destination : Sha512AsmRoundRegister)
  | and (source destination : Sha512AsmRoundRegister)
  | or (source destination : Sha512AsmRoundRegister)
  | ror (amount : Nat) (destination : Sha512AsmRoundRegister)
  | shr (amount : Nat) (destination : Sha512AsmRoundRegister)
  | movConstant (destination : Sha512AsmRoundRegister)

private def sha512AsmRoundTail : List Sha512AsmRoundInstruction :=
  [ .mov .e .ax, .ror 23 .ax, .xor .e .ax, .ror 4 .ax, .xor .e .ax, .ror 14 .ax,
    .add .bx .h, .mov .g .cx, .xor .f .cx, .and .e .cx, .xor .g .cx,
    .add .ax .h, .movConstant .ax, .add .cx .h, .add .ax .h, .add .h .d,
    .mov .a .ax, .ror 5 .ax, .xor .a .ax, .ror 6 .ax, .xor .a .ax, .ror 28 .ax,
    .mov .c .cx, .add .ax .h, .mov .c .ax, .or .b .ax, .and .b .cx,
    .and .a .ax, .or .cx .ax, .add .ax .h ]

private abbrev Sha512AsmRoundRegisters := Sha512AsmRoundRegister → BitVec 64

private def sha512AsmRoundStep (constant : BitVec 64) (registers : Sha512AsmRoundRegisters)
    (instruction : Sha512AsmRoundInstruction) : Sha512AsmRoundRegisters :=
  let write := fun destination value register => if register = destination then value else registers register
  match instruction with
  | .mov source destination => write destination (registers source)
  | .add source destination => write destination (registers destination + registers source)
  | .xor source destination => write destination (registers destination ^^^ registers source)
  | .and source destination => write destination (registers destination &&& registers source)
  | .or source destination => write destination (registers destination ||| registers source)
  | .ror amount destination => write destination ((registers destination).rotateRight amount)
  | .shr amount destination => write destination (registers destination >>> amount)
  | .movConstant destination => write destination constant

private def sha512AsmRunRoundTail (state : Sha512State) (constant word ax cx : BitVec 64) : Sha512State :=
  let initial : Sha512AsmRoundRegisters := fun
    | .a => state.a | .b => state.b | .c => state.c | .d => state.d
    | .e => state.e | .f => state.f | .g => state.g | .h => state.h
    | .ax => ax | .bx => word | .cx => cx
    | _ => 0
  let registers := sha512AsmRoundTail.foldl (sha512AsmRoundStep constant) initial
  ⟨registers .h, registers .a, registers .b, registers .c,
    registers .d, registers .e, registers .f, registers .g⟩

/-- Executing the checked register instructions and reading the registers
in the next round's order produces the modeled state transition. -/
theorem sha512_asm_roundtail_exec_refines (state : Sha512State) (constant word ax cx : BitVec 64) :
    sha512AsmRunRoundTail state constant word ax cx = sha512Round state constant word := by
  rw [← sha512_asm_round_refines]
  rfl

/-- With the emitted schedule words, executing the 80 checked round
instruction lists produces the reference working state before feed-forward. -/
theorem sha512_asm_rounds_refine (state : Sha512State) (words ax cx : Nat → BitVec 64) :
    (List.range 80).foldl (fun current index =>
      sha512AsmRunRoundTail current sha512RoundConstants[index]! (words index) (ax index) (cx index))
      state =
      sha512ReferenceWorking state (fun index => sha512RoundConstants[index]! + words index) := by
  simp only [sha512_asm_roundtail_exec_refines, sha512Round, sha512ReferenceWorking]

/-- The four named source operands denote the corresponding stack-ring
reads. The final store is performed by the ring update after this computation. -/
private def sha512AsmScheduleInstructions : List Sha512AsmRoundInstruction :=
  [ .mov .low .ax, .mov .old .bx, .add .middle .bx,
    .mov .ax .cx, .mov .ax .dx, .ror 8 .cx, .shr 7 .dx, .ror 1 .ax,
    .xor .dx .cx, .xor .cx .ax, .add .ax .bx, .mov .high .ax,
    .mov .ax .cx, .mov .ax .dx, .ror 61 .cx, .shr 6 .dx, .ror 19 .ax,
    .xor .dx .cx, .xor .cx .ax, .add .ax .bx ]

private def sha512AsmRunSchedule (round : Nat) (ring : Nat → BitVec 64) : BitVec 64 :=
  let initial : Sha512AsmRoundRegisters := fun
    | .old => ring ((round - 16) % 16)
    | .low => ring ((round - 15) % 16)
    | .middle => ring ((round - 7) % 16)
    | .high => ring ((round - 2) % 16)
    | _ => 0
  (sha512AsmScheduleInstructions.foldl (sha512AsmRoundStep 0) initial) .bx

theorem sha512_asm_schedule_exec_refines (round : Nat) (ring : Nat → BitVec 64) :
    sha512AsmRunSchedule round ring = sha512AsmNextWord round ring := rfl

private def sha512AsmExpandedRounds (round : Nat) (ring : Nat → BitVec 64) (state : Sha512State) :
    Nat → Sha512State
  | 0 => state
  | count + 1 =>
    let word := sha512AsmRunSchedule round ring
    let nextRing := fun slot => if slot % 16 = round % 16 then word else ring slot
    sha512AsmExpandedRounds (round + 1) nextRing
      (sha512AsmRunRoundTail state sha512RoundConstants[round]! word 0 0) count

/-- The ROUNDb loop consumes the canonical schedule in order while
maintaining the correspondence between the ring and the last 16 words. -/
theorem sha512_asm_expanded_rounds_refine (schedule : Nat → BitVec 64)
    (round count : Nat) (ring : Nat → BitVec 64) (state : Sha512State)
    (expanded : 16 ≤ round)
    (prior : ∀ index, round - 16 ≤ index → index < round → ring (index % 16) = schedule index)
    (recurrence : ∀ index, round ≤ index → index < round + count →
      schedule index = sha512ScheduleWord (schedule (index - 16)) (schedule (index - 15))
        (schedule (index - 7)) (schedule (index - 2))) :
    sha512AsmExpandedRounds round ring state count =
      (List.range' round count).foldl
        (fun current index => sha512Round current sha512RoundConstants[index]! (schedule index)) state := by
  induction count generalizing round ring state with
  | zero => rfl
  | succ count ih =>
    have current := recurrence round (Nat.le_refl _) (by omega)
    have step := sha512_asm_schedule_ring_step round expanded ring schedule prior
    have word : sha512AsmNextWord round ring = schedule round := by
      have last := step round (by omega) (by omega)
      simpa [← current] using last
    have nextPrior (index : Nat) (lower : round + 1 - 16 ≤ index) (upper : index < round + 1) :
        (if index % 16 = round % 16 then sha512AsmNextWord round ring else ring (index % 16)) =
          schedule index := by
      have slot := step index lower upper
      by_cases latest : index = round
      · subst index
        simpa [← current] using slot
      · simpa only [ite_eq_right latest] using slot
    have nextPriorNormalized (index : Nat) (lower : round + 1 - 16 ≤ index) (upper : index < round + 1) :
        (if index % 16 % 16 = round % 16 then sha512AsmNextWord round ring else ring (index % 16)) =
          schedule index := by
      simpa only [Nat.mod_mod] using nextPrior index lower upper
    simp only [sha512AsmExpandedRounds, sha512_asm_schedule_exec_refines, List.range'_succ, List.foldl_cons]
    rw [ih _ _ _ (by omega) nextPriorNormalized (fun index lower upper =>
      recurrence index (by omega) (by omega))]
    rw [word, sha512_asm_roundtail_exec_refines]

private def sha512AsmReadRing (layout : Sha512AsmCallLayout)
    (memory : Nat → InputIndexedOracle.Byte) (slot : Nat) : BitVec 64 :=
  sha512AsmReadWord memory (layout.base .scratch + (slot % 16) * 8)

private def sha512AsmExpandedRoundsInMemory (layout : Sha512AsmCallLayout) (round : Nat)
    (memory : Nat → InputIndexedOracle.Byte) (state : Sha512State) : Nat → Sha512State × (Nat → InputIndexedOracle.Byte)
  | 0 => (state, memory)
  | count + 1 =>
    let word := sha512AsmRunSchedule round (sha512AsmReadRing layout memory)
    let next := sha512AsmStoreWord layout (.scratch, (round % 16) * 8) (sha512AsmWordByte word) memory
    sha512AsmExpandedRoundsInMemory layout (round + 1) next
      (sha512AsmRunRoundTail state sha512RoundConstants[round]! word 0 0) count

/-- Executing expanded rounds through the byte-addressed stack yields
the same working state as the abstract schedule ring. -/
theorem sha512_asm_expanded_memory_refines (layout : Sha512AsmCallLayout) (round count : Nat)
    (memory : Nat → InputIndexedOracle.Byte) (state : Sha512State) :
    (sha512AsmExpandedRoundsInMemory layout round memory state count).1 =
      sha512AsmExpandedRounds round (sha512AsmReadRing layout memory) state count := by
  induction count generalizing round memory state with
  | zero => rfl
  | succ count ih =>
    let word := sha512AsmRunSchedule round (sha512AsmReadRing layout memory)
    let next := sha512AsmStoreWord layout (.scratch, (round % 16) * 8) (sha512AsmWordByte word) memory
    have ring : sha512AsmReadRing layout next =
        fun slot => if slot % 16 = round % 16 then word else sha512AsmReadRing layout memory slot := by
      funext slot
      have update := sha512_asm_stack_store_read layout memory
        ⟨round % 16, Nat.mod_lt _ (by decide)⟩ ⟨slot % 16, Nat.mod_lt _ (by decide)⟩ word
      simpa only [next, sha512AsmReadRing, Fin.ext_iff] using update
    change (sha512AsmExpandedRoundsInMemory layout (round + 1) next _ count).1 = _
    rw [ih, ring]
    rfl

/-- The final ADDQ instructions accumulate the corresponding register
words into the original state at offsets zero through 56. -/
private def sha512AsmFeedForward (state working : Sha512State) : Sha512State :=
  ⟨state.a + working.a, state.b + working.b, state.c + working.c, state.d + working.d,
    state.e + working.e, state.f + working.f, state.g + working.g, state.h + working.h⟩

theorem sha512_asm_feed_forward_refines (state working : Sha512State) :
    sha512AsmFeedForward state working = sha512FeedForward state working := rfl

private def sha512AsmInitialRing (block : InputIndexedOracle.Input) (slot : Nat) : BitVec 64 :=
  sha512AsmLoadWord block ⟨slot % 16, Nat.mod_lt _ (by decide)⟩

private def sha512AsmInitialRoundsInMemory (layout : Sha512AsmCallLayout)
    (block : InputIndexedOracle.Input) (state : Sha512State) (memory : Nat → InputIndexedOracle.Byte) :
    Nat → Sha512State × (Nat → InputIndexedOracle.Byte)
  | 0 => (state, memory)
  | count + 1 =>
    let previous := sha512AsmInitialRoundsInMemory layout block state memory count
    let word := sha512AsmInitialRing block count
    let next := sha512AsmStoreWord layout (.scratch, (count % 16) * 8) (sha512AsmWordByte word) previous.2
    (sha512AsmRunRoundTail previous.1 sha512RoundConstants[count]! word 0 0, next)

/-- The first sixteen rounds build the same working state as the pure
fold and initialize every corresponding slot in byte-addressed memory. -/
theorem sha512_asm_initial_memory_refines (layout : Sha512AsmCallLayout)
    (block : InputIndexedOracle.Input) (state : Sha512State) (memory : Nat → InputIndexedOracle.Byte)
    (count : Nat) (bounded : count ≤ 16) :
    let result := sha512AsmInitialRoundsInMemory layout block state memory count
    result.1 = (List.range count).foldl (fun current index =>
      sha512AsmRunRoundTail current sha512RoundConstants[index]! (sha512AsmInitialRing block index) 0 0) state ∧
    ∀ slot, slot < count → sha512AsmReadRing layout result.2 slot = sha512AsmInitialRing block slot := by
  induction count with
  | zero => exact ⟨rfl, fun _ impossible => (Nat.not_lt_zero _ impossible).elim⟩
  | succ count ih =>
    have countFits : count < 16 := by omega
    obtain ⟨working, initialized⟩ := ih (Nat.le_of_lt countFits)
    simp only [sha512AsmInitialRoundsInMemory]
    constructor
    · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, working]
    · intro slot before
      have slotFits : slot < 16 := by omega
      have read := sha512_asm_stack_store_read layout
        (sha512AsmInitialRoundsInMemory layout block state memory count).2
        ⟨count % 16, Nat.mod_lt _ (by decide)⟩ ⟨slot % 16, Nat.mod_lt _ (by decide)⟩
        (sha512AsmInitialRing block count)
      have update :
          sha512AsmReadRing layout
            (sha512AsmStoreWord layout (.scratch, (count % 16) * 8)
              (sha512AsmWordByte (sha512AsmInitialRing block count))
              (sha512AsmInitialRoundsInMemory layout block state memory count).2) slot =
            if slot = count then sha512AsmInitialRing block count
            else sha512AsmReadRing layout
              (sha512AsmInitialRoundsInMemory layout block state memory count).2 slot := by
        simpa only [sha512AsmReadRing, Fin.ext_iff, Nat.mod_eq_of_lt countFits,
          Nat.mod_eq_of_lt slotFits] using read
      rw [update]
      by_cases latest : slot = count
      · subst slot
        simp
      · rw [ite_eq_right latest]
        exact initialized slot (by omega)

private theorem sha512_asm_initial_rounds_refine (loaded schedule : Nat → BitVec 64)
    (indices : List Nat) (state : Sha512State) (agree : ∀ index ∈ indices, loaded index = schedule index) :
    indices.foldl (fun acc index => sha512AsmRunRoundTail acc sha512RoundConstants[index]! (loaded index) 0 0) state =
      indices.foldl (fun acc index => sha512Round acc sha512RoundConstants[index]! (schedule index)) state := by
  induction indices generalizing state with
  | nil => simp only [List.foldl_nil]
  | cons index tail ih =>
    simp only [List.foldl_cons, agree index (List.mem_cons_self ..), sha512_asm_roundtail_exec_refines]
    simpa only [sha512_asm_roundtail_exec_refines] using
      ih (sha512Round state sha512RoundConstants[index]! (schedule index))
        (fun next member => agree next (List.mem_cons_of_mem _ member))

/-- Model the locked assembly's per-block schedule, rounds, and feed-forward.
The first 16 loaded words seed the ring used by the remaining 64 rounds. -/
def sha512AsmCompress (state : Sha512State) (block : InputIndexedOracle.Input) : Sha512State :=
  let ring := sha512AsmInitialRing block
  let initial := (List.range 16).foldl
    (fun current index => sha512AsmRunRoundTail current sha512RoundConstants[index]! (ring index) 0 0) state
  sha512AsmFeedForward state (sha512AsmExpandedRounds 16 ring initial 64)

theorem sha512_asm_compress_refines (state : Sha512State) (block : InputIndexedOracle.Input)
    (blockSize : block.length = 128) :
    sha512AsmCompress state block = sha512ReferenceCompress state block := by
  let schedule := sha512Schedule block
  obtain ⟨size, initial, recurrence⟩ := sha512_schedule_prefix block 64
  change schedule.size = 80 at size
  have seed (index : Nat) (bound : index < 16) :
      sha512AsmInitialRing block index = schedule[index]! := by
    calc
      _ = sha512Word block (index % 16) :=
        (sha512_asm_load_word_refines block ⟨index % 16, Nat.mod_lt _ (by decide)⟩ blockSize).2.2.2
      _ = _ := by
        rw [Nat.mod_eq_of_lt bound]
        exact (initial index bound).symm
  have prior (index : Nat) (_ : 16 - 16 ≤ index) (bound : index < 16) :
      sha512AsmInitialRing block (index % 16) = schedule[index]! := by
    rw [Nat.mod_eq_of_lt bound]
    exact seed index bound
  have next (index : Nat) (lower : 16 ≤ index) (upper : index < 16 + 64) :
      schedule[index]! = sha512ScheduleWord schedule[index - 16]! schedule[index - 15]!
        schedule[index - 7]! schedule[index - 2]! :=
    recurrence index lower (by change index < schedule.size; omega)
  have indices : List.range 80 = List.range 16 ++ List.range' 16 64 := by decide
  unfold sha512AsmCompress sha512ReferenceCompress
  rw [sha512_asm_feed_forward_refines,
    sha512_asm_expanded_rounds_refine (fun index => schedule[index]!) 16 64 _ _ (by decide) prior next,
    sha512_asm_initial_rounds_refine (sha512AsmInitialRing block) (fun index => schedule[index]!)
      (List.range 16) state (fun index member => seed index (List.mem_range.mp member))]
  simp only [sha512ReferenceWorking, indices, List.foldl_append, sha512Round, schedule]

private def sha512AsmWorkInMemory (layout : Sha512AsmCallLayout) (memory : Nat → InputIndexedOracle.Byte)
    (state : Sha512State) (block : InputIndexedOracle.Input) : Sha512State × (Nat → InputIndexedOracle.Byte) :=
  let initial := sha512AsmInitialRoundsInMemory layout block state memory 16
  sha512AsmExpandedRoundsInMemory layout 16 initial.2 initial.1 64

/-- Compress a block using byte-addressed scratch for all eighty rounds. -/
def sha512AsmCompressInMemory (layout : Sha512AsmCallLayout) (memory : Nat → InputIndexedOracle.Byte)
    (state : Sha512State) (block : InputIndexedOracle.Input) : Sha512State :=
  sha512AsmFeedForward state (sha512AsmWorkInMemory layout memory state block).1

theorem sha512_asm_compress_in_memory_refines (layout : Sha512AsmCallLayout)
    (memory : Nat → InputIndexedOracle.Byte) (state : Sha512State) (block : InputIndexedOracle.Input)
    (blockSize : block.length = 128) :
    sha512AsmCompressInMemory layout memory state block = sha512ReferenceCompress state block := by
  obtain ⟨working, initialized⟩ := sha512_asm_initial_memory_refines layout block state memory 16 (by decide)
  have ring : sha512AsmReadRing layout (sha512AsmInitialRoundsInMemory layout block state memory 16).2 =
      sha512AsmInitialRing block := by
    funext slot
    have get := initialized (slot % 16) (Nat.mod_lt _ (by decide))
    simpa only [sha512AsmReadRing, sha512AsmInitialRing, Nat.mod_mod] using get
  dsimp only [sha512AsmCompressInMemory, sha512AsmWorkInMemory]
  rw [sha512_asm_expanded_memory_refines, ring, working]
  exact sha512_asm_compress_refines state block blockSize

private def sha512AsmReadStateWord (layout : Sha512AsmCallLayout)
    (memory : Nat → InputIndexedOracle.Byte) (index : Nat) : BitVec 64 :=
  sha512AsmReadWord memory (layout.state + index * 8)

def sha512AsmReadState (layout : Sha512AsmCallLayout) (memory : Nat → InputIndexedOracle.Byte) : Sha512State :=
  let get := sha512AsmReadStateWord layout memory
  ⟨get 0, get 1, get 2, get 3, get 4, get 5, get 6, get 7⟩

private def sha512AsmStateWord (state : Sha512State) : Nat → BitVec 64
  | 0 => state.a
  | 1 => state.b
  | 2 => state.c
  | 3 => state.d
  | 4 => state.e
  | 5 => state.f
  | 6 => state.g
  | 7 => state.h
  | _ => 0

private def sha512AsmWriteState (layout : Sha512AsmCallLayout) (memory : Nat → InputIndexedOracle.Byte)
    (state : Sha512State) : Nat → Nat → InputIndexedOracle.Byte
  | 0 => memory
  | count + 1 =>
    sha512AsmStoreWord layout (.state, count * 8) (sha512AsmWordByte (sha512AsmStateWord state count))
      (sha512AsmWriteState layout memory state count)

private theorem sha512_asm_read_written_state_word (layout : Sha512AsmCallLayout)
    (memory : Nat → InputIndexedOracle.Byte) (state : Sha512State) (count index : Nat) (inside : index < count) :
    sha512AsmReadStateWord layout (sha512AsmWriteState layout memory state count) index =
      sha512AsmStateWord state index := by
  induction count with
  | zero => omega
  | succ count ih =>
    have step := sha512_asm_aligned_store_read layout .state
      (sha512AsmWriteState layout memory state count) count index (sha512AsmStateWord state count)
    change sha512AsmReadWord (sha512AsmStoreWord layout (.state, count * 8)
      (sha512AsmWordByte (sha512AsmStateWord state count)) (sha512AsmWriteState layout memory state count))
      (layout.base .state + index * 8) = _
    rw [step]
    by_cases latest : index = count
    · subst index
      simp
    · rw [ite_eq_right latest]
      exact ih (by omega)

theorem sha512_asm_state_write_read (layout : Sha512AsmCallLayout)
    (memory : Nat → InputIndexedOracle.Byte) (state : Sha512State) :
    sha512AsmReadState layout (sha512AsmWriteState layout memory state 8) = state := by
  have read (index : Nat) (inside : index < 8) :=
    sha512_asm_read_written_state_word layout memory state 8 index inside
  cases state
  simp only [sha512AsmReadState, read 0 (by decide), read 1 (by decide), read 2 (by decide),
    read 3 (by decide), read 4 (by decide), read 5 (by decide), read 6 (by decide), read 7 (by decide),
    sha512AsmStateWord]

def sha512AsmReadBlock (layout : Sha512AsmCallLayout)
    (memory : Nat → InputIndexedOracle.Byte) : InputIndexedOracle.Input :=
  List.ofFn fun index : Fin 128 => memory (layout.block + index.val)

/-- Write the accumulated state over the original state words while
retaining the scratch bytes produced by the round sequence. -/
def sha512AsmCallMemory (layout : Sha512AsmCallLayout)
    (memory : Nat → InputIndexedOracle.Byte) : Nat → InputIndexedOracle.Byte :=
  let state := sha512AsmReadState layout memory
  let block := sha512AsmReadBlock layout memory
  let done := sha512AsmWorkInMemory layout memory state block
  sha512AsmWriteState layout done.2 (sha512AsmFeedForward state done.1) 8

theorem sha512_asm_call_memory_refines (layout : Sha512AsmCallLayout) (memory : Nat → InputIndexedOracle.Byte) :
    sha512AsmReadState layout (sha512AsmCallMemory layout memory) =
      sha512ReferenceCompress (sha512AsmReadState layout memory) (sha512AsmReadBlock layout memory) := by
  dsimp only [sha512AsmCallMemory]
  rw [sha512_asm_state_write_read]
  exact sha512_asm_compress_in_memory_refines layout memory _ _ (by simp [sha512AsmReadBlock])

private theorem sha512_asm_write_state_frame (layout : Sha512AsmCallLayout)
    (memory : Nat → InputIndexedOracle.Byte) (state : Sha512State) (count address : Nat)
    (bounded : count ≤ 8) (outside : address < layout.state ∨ layout.state + 64 ≤ address) :
    sha512AsmWriteState layout memory state count address = memory address := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have excludes : ¬ (layout.state + count * 8 ≤ address ∧ address < layout.state + count * 8 + 8) := by
      omega
    change (if layout.state + count * 8 ≤ address ∧ address < layout.state + count * 8 + 8 then
      sha512AsmWordByte (sha512AsmStateWord state count) (address - (layout.state + count * 8))
      else sha512AsmWriteState layout memory state count address) = memory address
    rw [ite_eq_right excludes]
    exact ih (by omega)

private theorem sha512_asm_scratch_store_frame (layout : Sha512AsmCallLayout)
    (memory : Nat → InputIndexedOracle.Byte) (slot address : Nat) (word : BitVec 64)
    (outside : address < layout.base .scratch ∨ layout.base .scratch + 128 ≤ address) :
    sha512AsmStoreWord layout (.scratch, (slot % 16) * 8) (sha512AsmWordByte word) memory address =
      memory address := by
  have slotFits : slot % 16 < 16 := Nat.mod_lt _ (by decide)
  have skips : ¬ (layout.base .scratch + (slot % 16) * 8 ≤ address ∧
      address < layout.base .scratch + (slot % 16) * 8 + 8) := by omega
  simp only [sha512AsmStoreWord, ite_eq_right skips]

private theorem sha512_asm_initial_memory_frame (layout : Sha512AsmCallLayout)
    (block : InputIndexedOracle.Input) (memory : Nat → InputIndexedOracle.Byte)
    (state : Sha512State) (count address : Nat)
    (outside : address < layout.base .scratch ∨ layout.base .scratch + 128 ≤ address) :
    (sha512AsmInitialRoundsInMemory layout block state memory count).2 address = memory address := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp only [sha512AsmInitialRoundsInMemory, sha512_asm_scratch_store_frame _ _ _ _ _ outside, ih]

private theorem sha512_asm_expanded_memory_frame (layout : Sha512AsmCallLayout)
    (memory : Nat → InputIndexedOracle.Byte) (state : Sha512State) (round count address : Nat)
    (outside : address < layout.base .scratch ∨ layout.base .scratch + 128 ≤ address) :
    (sha512AsmExpandedRoundsInMemory layout round memory state count).2 address = memory address := by
  induction count generalizing round memory state with
  | zero => rfl
  | succ count ih =>
    simp only [sha512AsmExpandedRoundsInMemory, ih, sha512_asm_scratch_store_frame _ _ _ _ _ outside]

private theorem sha512_asm_call_memory_frame (layout : Sha512AsmCallLayout)
    (memory : Nat → InputIndexedOracle.Byte) (address : Nat)
    (outsideState : address < layout.state ∨ layout.state + 64 ≤ address)
    (outsideScratch : address < layout.base .scratch ∨ layout.base .scratch + 128 ≤ address) :
    sha512AsmCallMemory layout memory address = memory address := by
  dsimp only [sha512AsmCallMemory]
  rw [sha512_asm_write_state_frame _ _ _ 8 address (by decide) outsideState]
  dsimp only [sha512AsmWorkInMemory]
  rw [sha512_asm_expanded_memory_frame _ _ _ _ _ _ outsideScratch,
    sha512_asm_initial_memory_frame _ _ _ _ _ _ outsideScratch]

theorem sha512_asm_call_memory_preserves_block_and_return (layout : Sha512AsmCallLayout)
    (valid : layout.Valid) (memory : Nat → InputIndexedOracle.Byte) (address : Nat)
    (protectedAddress : (layout.block ≤ address ∧ address < layout.block + 128) ∨
      (layout.entryStack ≤ address ∧ address < layout.entryStack + 8)) :
    sha512AsmCallMemory layout memory address = memory address := by
  have outsideState : address < layout.state ∨ layout.state + 64 ≤ address := by
    rcases protectedAddress with input | savedReturn
    · have separate := valid.separate .state .block (by intro equal; cases equal)
      change (layout.state + 64 ≤ layout.block ∨ layout.block + 128 ≤ layout.state) at separate
      omega
    · have separate := valid.returnSeparate .state (by intro equal; cases equal)
      change (layout.state + 64 ≤ layout.entryStack ∨ layout.entryStack + 8 ≤ layout.state) at separate
      omega
  have outsideScratch : address < layout.base .scratch ∨ layout.base .scratch + 128 ≤ address := by
    rcases protectedAddress with input | savedReturn
    · have separate := valid.separate .scratch .block (by intro equal; cases equal)
      change (layout.base .scratch + 128 ≤ layout.block ∨ layout.block + 128 ≤ layout.base .scratch) at separate
      omega
    · have allocated := valid.stackAllocated
      change address < layout.entryStack - 128 ∨ layout.entryStack - 128 + 128 ≤ address
      omega
  exact sha512_asm_call_memory_frame layout memory address outsideState outsideScratch

private def sha512AsmMessageLoad (layout : Sha512AsmCallLayout)
    (memory : Nat → InputIndexedOracle.Byte) (slot : Fin 16) : BitVec 64 :=
  (List.ofFn fun byte : Fin 8 => memory (layout.block + slot.val * 8 + byte.val)).foldl
    (fun word byte => (word <<< 8) ||| BitVec.ofNat 64 byte.val) 0

private theorem sha512_asm_message_load_snapshot (layout : Sha512AsmCallLayout)
    (memory : Nat → InputIndexedOracle.Byte) (slot : Fin 16) :
    sha512AsmMessageLoad layout memory slot = sha512AsmLoadWord (sha512AsmReadBlock layout memory) slot := by
  have bytes : (List.ofFn fun byte : Fin 8 => memory (layout.block + slot.val * 8 + byte.val)) =
      ((sha512AsmReadBlock layout memory).drop (slot.val * 8)).take 8 := by
    apply List.ext_getElem
    · have bound := slot.isLt
      simp only [sha512AsmReadBlock, List.length_ofFn, List.length_take, List.length_drop]
      omega
    · intro index _ _
      simp only [sha512AsmReadBlock, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
      congr 1
      omega
  simp only [sha512AsmMessageLoad, sha512AsmLoadWord, List.reverse_reverse, bytes]

private def sha512AsmInitialLiveRounds (layout : Sha512AsmCallLayout)
    (state : Sha512State) (memory : Nat → InputIndexedOracle.Byte) :
    Nat → Sha512State × (Nat → InputIndexedOracle.Byte)
  | 0 => (state, memory)
  | count + 1 =>
    let previous := sha512AsmInitialLiveRounds layout state memory count
    let word := sha512AsmMessageLoad layout previous.2 ⟨count % 16, Nat.mod_lt _ (by decide)⟩
    let next := sha512AsmStoreWord layout (.scratch, (count % 16) * 8) (sha512AsmWordByte word) previous.2
    (sha512AsmRunRoundTail previous.1 sha512RoundConstants[count]! word 0 0, next)

/-- The earlier scratch writes do not change the eight bytes read in
the next initial round, so live reads have the snapshot semantics. -/
theorem sha512_asm_live_initial_rounds_refine (layout : Sha512AsmCallLayout) (valid : layout.Valid)
    (state : Sha512State) (memory : Nat → InputIndexedOracle.Byte) (count : Nat) :
    sha512AsmInitialLiveRounds layout state memory count =
      sha512AsmInitialRoundsInMemory layout (sha512AsmReadBlock layout memory) state memory count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    let previous := sha512AsmInitialRoundsInMemory layout (sha512AsmReadBlock layout memory) state memory count
    let slot : Fin 16 := ⟨count % 16, Nat.mod_lt _ (by decide)⟩
    have sameByte (byte : Fin 8) :
        previous.2 (layout.block + slot.val * 8 + byte.val) =
          memory (layout.block + slot.val * 8 + byte.val) := by
      apply sha512_asm_initial_memory_frame
      have separate := valid.separate .scratch .block (by intro equal; cases equal)
      change (layout.base .scratch + 128 ≤ layout.block ∨
        layout.block + 128 ≤ layout.base .scratch) at separate
      have slotBound := slot.isLt
      have byteBound := byte.isLt
      omega
    have live : sha512AsmMessageLoad layout previous.2 slot =
        sha512AsmInitialRing (sha512AsmReadBlock layout memory) count := by
      have bytes := congrArg List.ofFn (funext sameByte)
      unfold sha512AsmMessageLoad sha512AsmInitialRing
      rw [bytes]
      exact sha512_asm_message_load_snapshot layout memory slot
    dsimp only [sha512AsmInitialLiveRounds, sha512AsmInitialRoundsInMemory]
    rw [ih, live]

/-- The call model that loads each message word from the current memory. -/
def sha512AsmCallLiveMemory (layout : Sha512AsmCallLayout)
    (memory : Nat → InputIndexedOracle.Byte) : Nat → InputIndexedOracle.Byte :=
  let state := sha512AsmReadState layout memory
  let initial := sha512AsmInitialLiveRounds layout state memory 16
  let done := sha512AsmExpandedRoundsInMemory layout 16 initial.2 initial.1 64
  sha512AsmWriteState layout done.2 (sha512AsmFeedForward state done.1) 8

theorem sha512_asm_call_live_memory_refines (layout : Sha512AsmCallLayout) (valid : layout.Valid)
    (memory : Nat → InputIndexedOracle.Byte) :
    sha512AsmCallLiveMemory layout memory = sha512AsmCallMemory layout memory := by
  dsimp only [sha512AsmCallLiveMemory, sha512AsmCallMemory, sha512AsmWorkInMemory]
  rw [sha512_asm_live_initial_rounds_refine layout valid]

def sha512AsmSliceBlock (layout : Sha512AsmCallLayout) (index : Nat) : Sha512AsmCallLayout :=
  { layout with block := layout.block + 128 * index }

def Sha512AsmRegion.sliceSize (count : Nat) : Sha512AsmRegion → Nat
  | .block => 128 * count
  | region => region.size

/-- Call preconditions for one contiguous input slice. The state,
scratch, and saved return slot are shared by every block call. -/
structure Sha512AsmCallLayout.ValidSlice (layout : Sha512AsmCallLayout) (count : Nat) : Prop where
  stackAllocated : 128 ≤ layout.entryStack
  returnFits : layout.entryStack + 8 ≤ 2 ^ 64
  fits : ∀ region, layout.base region + region.sliceSize count ≤ 2 ^ 64
  separate : ∀ region other : Sha512AsmRegion, region ≠ other →
    layout.base region + region.sliceSize count ≤ layout.base other ∨
      layout.base other + other.sliceSize count ≤ layout.base region
  returnSeparate : ∀ region : Sha512AsmRegion, region ≠ .scratch →
    layout.base region + region.sliceSize count ≤ layout.entryStack ∨
      layout.entryStack + 8 ≤ layout.base region

/-- Every block call shrinks the input region to its own 128 bytes and
preserves the remaining regions and the saved return slot. -/
theorem sha512_asm_slice_block_valid (layout : Sha512AsmCallLayout) (count index : Nat)
    (valid : layout.ValidSlice count) (inside : index < count) :
    (sha512AsmSliceBlock layout index).Valid := by
  let call := sha512AsmSliceBlock layout index
  have subset (region : Sha512AsmRegion) :
      layout.base region ≤ call.base region ∧
        call.base region + region.size ≤ layout.base region + region.sliceSize count := by
    cases region <;>
      dsimp [call, sha512AsmSliceBlock, Sha512AsmCallLayout.base, Sha512AsmRegion.size, Sha512AsmRegion.sliceSize] <;>
      omega
  change call.Valid
  refine ⟨valid.stackAllocated, valid.returnFits, ?_, ?_, ?_⟩
  · intro region
    exact Nat.le_trans (subset region).2 (valid.fits region)
  · intro region other distinct
    refine (valid.separate region other distinct).imp ?_ ?_
    · intro before
      exact Nat.le_trans (subset region).2 (Nat.le_trans before (subset other).1)
    · intro before
      exact Nat.le_trans (subset other).2 (Nat.le_trans before (subset region).1)
  · intro region distinct
    refine (valid.returnSeparate region distinct).imp ?_ ?_
    · intro before
      exact Nat.le_trans (subset region).2 before
    · intro before
      exact Nat.le_trans before (subset region).1

private theorem sha512_asm_live_slice_block_frame (layout : Sha512AsmCallLayout)
    (memory : Nat → InputIndexedOracle.Byte) (first other : Nat)
    (firstValid : (sha512AsmSliceBlock layout first).Valid)
    (otherValid : (sha512AsmSliceBlock layout other).Valid) :
    sha512AsmReadBlock (sha512AsmSliceBlock layout other)
      (sha512AsmCallLiveMemory (sha512AsmSliceBlock layout first) memory) =
      sha512AsmReadBlock (sha512AsmSliceBlock layout other) memory := by
  rw [sha512_asm_call_live_memory_refines _ firstValid]
  unfold sha512AsmReadBlock
  apply congrArg List.ofFn
  funext byte
  apply sha512_asm_call_memory_frame
  · have separate := otherValid.separate .state .block (by intro equal; cases equal)
    change (layout.state + 64 ≤ (sha512AsmSliceBlock layout other).block ∨
      (sha512AsmSliceBlock layout other).block + 128 ≤ layout.state) at separate
    have byteFits := byte.isLt
    change (sha512AsmSliceBlock layout other).block + byte.val < layout.state ∨
      layout.state + 64 ≤ (sha512AsmSliceBlock layout other).block + byte.val
    omega
  · have separate := otherValid.separate .scratch .block (by intro equal; cases equal)
    change (layout.base .scratch + 128 ≤ (sha512AsmSliceBlock layout other).block ∨
      (sha512AsmSliceBlock layout other).block + 128 ≤ layout.base .scratch) at separate
    have byteFits := byte.isLt
    change (sha512AsmSliceBlock layout other).block + byte.val < layout.base .scratch ∨
      layout.base .scratch + 128 ≤ (sha512AsmSliceBlock layout other).block + byte.val
    omega

private theorem sha512_asm_slice_fold_congr (layout : Sha512AsmCallLayout) (indices : List Nat)
    (left right : Nat → InputIndexedOracle.Byte) (state : Sha512State)
    (agree : ∀ index ∈ indices,
      sha512AsmReadBlock (sha512AsmSliceBlock layout index) left =
        sha512AsmReadBlock (sha512AsmSliceBlock layout index) right) :
    indices.foldl (fun current index =>
      sha512ReferenceCompress current (sha512AsmReadBlock (sha512AsmSliceBlock layout index) left)) state =
    indices.foldl (fun current index =>
      sha512ReferenceCompress current (sha512AsmReadBlock (sha512AsmSliceBlock layout index) right)) state := by
  have blocks :
      indices.map (fun index => sha512AsmReadBlock (sha512AsmSliceBlock layout index) left) =
      indices.map (fun index => sha512AsmReadBlock (sha512AsmSliceBlock layout index) right) :=
    List.map_congr_left agree
  simpa only [List.foldl_map] using congrArg (List.foldl sha512ReferenceCompress state) blocks

private theorem sha512_asm_live_slice_fold_refines (layout : Sha512AsmCallLayout)
    (indices : List Nat) (memory : Nat → InputIndexedOracle.Byte)
    (valid : ∀ index ∈ indices, (sha512AsmSliceBlock layout index).Valid) :
    sha512AsmReadState layout (indices.foldl (fun current index =>
      sha512AsmCallLiveMemory (sha512AsmSliceBlock layout index) current) memory) =
    indices.foldl (fun current index =>
      sha512ReferenceCompress current (sha512AsmReadBlock (sha512AsmSliceBlock layout index) memory))
      (sha512AsmReadState layout memory) := by
  induction indices generalizing memory with
  | nil => simp only [List.foldl_nil]
  | cons first rest ih =>
    let current := sha512AsmCallLiveMemory (sha512AsmSliceBlock layout first) memory
    have firstValid := valid first (List.mem_cons_self ..)
    have restValid : ∀ index ∈ rest, (sha512AsmSliceBlock layout index).Valid :=
      fun index member => valid index (List.mem_cons_of_mem _ member)
    simp only [List.foldl_cons]
    rw [ih current restValid]
    have compressed : sha512AsmReadState layout current =
        sha512ReferenceCompress (sha512AsmReadState layout memory)
          (sha512AsmReadBlock (sha512AsmSliceBlock layout first) memory) := by
      change sha512AsmReadState (sha512AsmSliceBlock layout first) current =
        sha512ReferenceCompress (sha512AsmReadState (sha512AsmSliceBlock layout first) memory) _
      dsimp only [current]
      rw [sha512_asm_call_live_memory_refines _ firstValid, sha512_asm_call_memory_refines]
    rw [compressed]
    exact sha512_asm_slice_fold_congr layout rest current memory _
      (fun index member => sha512_asm_live_slice_block_frame layout memory first index firstValid
        (restValid index member))

/-- Model the Rust fallback wrapper walking consecutive 128-byte
blocks and carrying the same mutable SHA-512 state through each call. -/
def sha512AsmCallSlice (layout : Sha512AsmCallLayout) (memory : Nat → InputIndexedOracle.Byte)
    (count : Nat) : Nat → InputIndexedOracle.Byte :=
  (List.range count).foldl (fun current index =>
    sha512AsmCallLiveMemory (sha512AsmSliceBlock layout index) current) memory

theorem sha512_asm_call_slice_refines (layout : Sha512AsmCallLayout)
    (memory : Nat → InputIndexedOracle.Byte) (count : Nat)
    (valid : ∀ index, index < count → (sha512AsmSliceBlock layout index).Valid) :
    sha512AsmReadState layout (sha512AsmCallSlice layout memory count) =
      (List.range count).foldl (fun current index =>
        sha512ReferenceCompress current (sha512AsmReadBlock (sha512AsmSliceBlock layout index) memory))
        (sha512AsmReadState layout memory) :=
  sha512_asm_live_slice_fold_refines layout (List.range count) memory
    (fun index member => valid index (List.mem_range.mp member))

theorem sha512_asm_call_slice_refines_of_valid_slice (layout : Sha512AsmCallLayout)
    (memory : Nat → InputIndexedOracle.Byte) (count : Nat) (valid : layout.ValidSlice count) :
    sha512AsmReadState layout (sha512AsmCallSlice layout memory count) =
      (List.range count).foldl (fun current index =>
        sha512ReferenceCompress current (sha512AsmReadBlock (sha512AsmSliceBlock layout index) memory))
        (sha512AsmReadState layout memory) :=
  sha512_asm_call_slice_refines layout memory count
    (fun index inside => sha512_asm_slice_block_valid layout count index valid inside)

open Aeneas Aeneas.Std Result in
/-- The locked sha2-asm wrapper passes the same mutable state to
the foreign compression function once per block, in slice order. -/
def sha512AsmBlocks (compressBlock : Sha512State → InputIndexedOracle.Input → Result Sha512State) :
    Sha512BlockCompression :=
  fun blocks state => blocks.foldlM compressBlock state

open Aeneas Aeneas.Std Result in
theorem sha512_asm_blocks_refine
    (compressBlock : Sha512State → InputIndexedOracle.Input → Result Sha512State)
    (blockRefines : ∀ state block, block.length = 128 →
      compressBlock state block = ok (sha512ReferenceCompress state block)) :
    Sha512BlockCompressionRefines (sha512AsmBlocks compressBlock) := by
  intro blocks state sizes
  induction blocks generalizing state with
  | nil => rfl
  | cons block rest ih =>
    simp only [sha512AsmBlocks, List.foldlM_cons,
      blockRefines state block (sizes block (List.mem_cons_self ..)), bind_tc_ok, List.foldl_cons]
    exact ih _ (fun next member => sizes next (List.mem_cons_of_mem _ member))

open Aeneas Aeneas.Std Result in
theorem sha512_asm_dispatch_stream_digest_refines (hasAvx2 : Bool)
    (compressBlock : Sha512State → InputIndexedOracle.Input → Result Sha512State)
    (chunks : List InputIndexedOracle.Input)
    (blockRefines : hasAvx2 = false →
      ∀ state block, block.length = 128 →
      compressBlock state block = ok (sha512ReferenceCompress state block)) :
    sha512X86StreamDigest (sha512DispatchBlocks hasAvx2 (sha512AsmBlocks compressBlock)) chunks =
      ok (sha512ReferenceDigest chunks.flatten) :=
  sha512_dispatch_stream_digest_refines hasAvx2 (sha512AsmBlocks compressBlock) chunks
    (fun disabled => sha512_asm_blocks_refine compressBlock (blockRefines disabled))

open Aeneas Aeneas.Std Result in
/-- Both branches of the source-level Unix x86 dispatch model compute
the reference digest for arbitrary partitions of the input. -/
theorem sha512_unix_x86_stream_digest_refines (hasAvx2 : Bool) (chunks : List InputIndexedOracle.Input) :
    sha512X86StreamDigest (sha512DispatchBlocks hasAvx2
      (sha512AsmBlocks (fun state block => ok (sha512AsmCompress state block)))) chunks =
      ok (sha512ReferenceDigest chunks.flatten) :=
  sha512_asm_dispatch_stream_digest_refines hasAvx2
    (fun state block => ok (sha512AsmCompress state block)) chunks
    (fun _ state block size => congrArg ok (sha512_asm_compress_refines state block size))

open Aeneas Aeneas.Std Result in
/-- Project the modeled Unix x86 stream result to the byte-valued
interface used by the input-indexed SHA-512 oracle. -/
def sha512UnixX86Oracle (hasAvx2 : Bool) (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (input : InputIndexedOracle.Input) (index : Fin 64) : InputIndexedOracle.Byte :=
  match sha512X86StreamDigest (sha512DispatchBlocks hasAvx2
    (sha512AsmBlocks (fun state block => ok (sha512AsmCompress state block)))) (partition input) with
  | ok digest => if inside : index.val < digest.length then digest[index.val] else 0
  | _ => 0

theorem sha512_unix_x86_oracle_refines (hasAvx2 : Bool)
    (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input) :
    sha512UnixX86Oracle hasAvx2 partition = sha512ReferenceByte := by
  funext input index
  unfold sha512UnixX86Oracle
  rw [sha512_unix_x86_stream_digest_refines, complete]
  simp [sha512ReferenceByte, sha512_reference_digest_length, index.isLt]

open Aeneas Aeneas.Std
  ConstructedGoldClassicalStandardEntry ConstructedGoldPbsExternalSetup
  ConstructedGoldPbsExternalVerifier InputIndexedOracle PrivateCoinReplay MeasureTheory in
/-- Use the modeled x86 streaming digest in the deployment risk
statement. The hash-substitution advantages remain explicit premises. -/
theorem calibrated_guarded_verifier_x86_stream_risk {M E : Type}
    (ctx : Context M) (key : Key) (a : Machine) (coins : Measure Tape)
    (publicFile : World → Slice Std.U8)
    (verify : World → Slice Std.U8 → Slice Std.U8 → core.result.Result Unit E)
    (hasAvx2 : Bool) (partition : Input → List Input)
    (complete : ∀ input, (partition input).flatten = input)
    (squeeze : Input → Nat → InputIndexedOracle.Byte)
    (sha512Advantage shakeAdvantage budget : ENNReal) :
    let digest := sha512UnixX86Oracle hasAvx2 partition
    let verdict := fun (world : World) (bytes : Input) =>
      if fits : bytes.length ≤ Std.Usize.max then
        match observeJoinedRequest (verify world) (requestSlice bytes fits) (oracleProfileWire ctx world) with
        | ok (some _) => true
        | _ => false
      else false
    let publicBytes := fun world => (publicFile world).val.map wireByte
    let ideal := coins.prod law
    let hybrid := coins.prod (law.map (replaceSha512 digest))
    let deployment := coins.prod (Measure.dirac (concreteHashWorld digest squeeze))
    let bad : Set (Tape × World) := {e | ∃ n,
      let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true ∧ verdict e.2 (s.machine.tapes 0) = true ∧
        calibratedJoinedByteIncorrect key (s.machine.tapes 0)}
    let expectedWork := ∫⁻ e, ⨆ n : Nat,
      ((entrypointCallerState a publicBytes verdict e n).work : ENNReal) ∂ideal
    (2 : ENNReal)^128 * ideal bad ≤ expectedWork →
    hybrid bad ≤ ideal bad + sha512Advantage →
    deployment bad ≤ hybrid bad + shakeAdvantage →
    expectedWork ≤ budget →
    deployment bad ≤ budget / (2 : ENNReal)^128 + (sha512Advantage + shakeAdvantage) := by
  dsimp only
  rw [sha512_unix_x86_oracle_refines hasAvx2 partition complete]
  exact calibrated_guarded_verifier_concrete_hash_risk ctx key a coins publicFile verify
    sha512ReferenceByte squeeze sha512Advantage shakeAdvantage budget

end HasteBootsExtractedStatement
