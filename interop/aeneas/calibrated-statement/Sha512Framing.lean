
namespace HasteBootsExtractedStatement
open FormalProof4FHE.HasteBoots
open InputIndexedOracle (Input)

/-- The last sixteen bytes of the SHA-512 padded input encode its bit
length from most significant byte to least significant byte. -/
def sha512LengthSuffix (bitLength : Nat) : Input :=
  List.ofFn fun byte : Fin 16 =>
    ⟨bitLength / 256 ^ (15 - byte.val) % 256, Nat.mod_lt _ (by decide)⟩

/-- The locked buffer emits one final block when the delimiter and length
fit after the buffered bytes, and two otherwise. -/
def sha512FinalBlocks (tail : Input) (fullBlocks : Nat) : Input :=
  let finalLength := if tail.length + 17 ≤ 128 then 128 else 256
  tail ++ [⟨128, by decide⟩] ++ List.replicate (finalLength - (tail.length + 17)) 0 ++
    sha512LengthSuffix (8 * (tail.length + 128 * fullBlocks))

theorem sha512_final_blocks_length (tail : Input) (fullBlocks : Nat) (partialBlock : tail.length < 128) :
    (sha512FinalBlocks tail fullBlocks).length = if tail.length ≤ 111 then 128 else 256 := by
  unfold sha512FinalBlocks sha512LengthSuffix
  simp only [List.length_append, List.length_singleton, List.length_replicate, List.length_ofFn]
  by_cases fits : tail.length ≤ 111
  · have one : tail.length + 17 ≤ 128 := by omega
    simp only [ite_eq_left fits, ite_eq_left one]
    omega
  · have two : ¬ tail.length + 17 ≤ 128 := by omega
    simp only [ite_eq_right fits, ite_eq_right two]
    omega

/-- The locked buffer's remaining-space check selects exactly the
two-block case of the SHA-512 padding model. -/
theorem sha512_final_blocks_split (buffered : Nat) :
    128 - buffered - 1 < 16 ↔ 111 < buffered := by
  omega

/-- Complete blocks and the buffered remainder count exactly the bits of
the original message in the length field. -/
theorem sha512_buffered_bit_length (byteLength : Nat) :
    8 * (byteLength % 128 + 128 * (byteLength / 128)) = 8 * byteLength := by
  rw [Nat.mod_add_div]


/-- Scalar SHA-512 reference state, in digest word order. -/
structure Sha512State where
  a : BitVec 64
  b : BitVec 64
  c : BitVec 64
  d : BitVec 64
  e : BitVec 64
  f : BitVec 64
  g : BitVec 64
  h : BitVec 64

private def sha512IV : Sha512State :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

private def sha512RoundConstants : _root_.Array (BitVec 64) :=
  #[0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

private def sha512Rotate (word : BitVec 64) (amount : Nat) : BitVec 64 :=
  word.rotateRight amount

private def sha512Word (block : Input) (index : Nat) : BitVec 64 :=
  ((block.drop (index * 8)).take 8).foldl (fun word byte =>
    (word <<< 8) ||| BitVec.ofNat 64 byte.val) 0

private def sha512ScheduleLow (x : BitVec 64) : BitVec 64 :=
  ((x <<< 63) ||| (x >>> 1)) ^^^ ((x <<< 56) ||| (x >>> 8)) ^^^ (x >>> 7)

private def sha512ScheduleHigh (x : BitVec 64) : BitVec 64 :=
  ((x <<< 45) ||| (x >>> 19)) ^^^ ((x <<< 3) ||| (x >>> 61)) ^^^ (x >>> 6)

private def sha512ScheduleWord (old low middle high : BitVec 64) : BitVec 64 :=
  sha512ScheduleHigh high + middle + sha512ScheduleLow low + old

private def sha512ScheduleExtend (words : _root_.Array (BitVec 64)) (index : Nat) : BitVec 64 :=
  sha512ScheduleWord words[index - 16]! words[index - 15]! words[index - 7]! words[index - 2]!

private def sha512SchedulePrefix (block : Input) (count : Nat) : _root_.Array (BitVec 64) :=
  let initial := ((List.range 16).map (sha512Word block)).toArray
  (List.range count).foldl (fun words offset => words.push (sha512ScheduleExtend words (offset + 16))) initial

private def sha512Schedule (block : Input) : _root_.Array (BitVec 64) :=
  sha512SchedulePrefix block 64

private theorem sha512_schedule_prefix (block : Input) (count : Nat) :
    let words := sha512SchedulePrefix block count
    words.size = count + 16 ∧
    (∀ index, index < 16 → words[index]! = sha512Word block index) ∧
    (∀ index, 16 ≤ index → index < words.size → words[index]! = sha512ScheduleExtend words index) := by
  induction count with
  | zero =>
    let words := sha512SchedulePrefix block 0
    have size : words.size = 16 := by
      simp [words, sha512SchedulePrefix]
    refine ⟨size, ?_, ?_⟩
    · intro index bound
      let initial := ((List.range 16).map (sha512Word block)).toArray
      change initial[index]! = _
      have valid : index < initial.size := by simpa [initial] using bound
      rw [getElem!_pos initial index valid]
      simp [initial]
    · intro index lower upper
      change index < words.size at upper
      omega
  | succ count ih =>
    let old := sha512SchedulePrefix block count
    obtain ⟨size, initial, recurrence⟩ := ih
    change old.size = count + 16 at size
    let word := sha512ScheduleExtend old (count + 16)
    have split : sha512SchedulePrefix block (count + 1) = old.push word := by
      simp only [sha512SchedulePrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, old, word]
    have keep (index : Nat) (bound : index < old.size) : (old.push word)[index]! = old[index]! := by
      rw [getElem!_pos _ _ (by rw [Array.size_push]; omega), getElem!_pos old index bound,
        Array.getElem_push_lt bound]
    have new (index : Nat) (atEnd : index = old.size) : (old.push word)[index]! = word := by
      subst index
      rw [getElem!_pos _ _ (by rw [Array.size_push]; omega), Array.getElem_push_eq]
    change (sha512SchedulePrefix block (count + 1)).size = _ ∧ _ ∧ _
    rw [split]
    refine ⟨by rw [Array.size_push, size], ?_, ?_⟩
    · intro index bound
      rw [keep index (by omega)]
      exact initial index bound
    · intro index lower upper
      have extension : sha512ScheduleExtend (old.push word) index = sha512ScheduleExtend old index := by
        have limit : index ≤ old.size := by
          simp only [Array.size_push] at upper
          omega
        unfold sha512ScheduleExtend
        rw [keep (index - 16) (by omega), keep (index - 15) (by omega),
          keep (index - 7) (by omega), keep (index - 2) (by omega)]
      rw [extension]
      by_cases earlier : index < old.size
      · rw [keep index earlier]
        exact recurrence index lower earlier
      · have atEnd : index = old.size := by
          simp only [Array.size_push] at upper
          omega
        rw [new index atEnd]
        simp only [word, atEnd, size]

private def sha512RoundWithWord (state : Sha512State) (combined : BitVec 64) : Sha512State :=
  let upper := sha512Rotate state.e 14 ^^^ sha512Rotate state.e 18 ^^^ sha512Rotate state.e 41
  let choose := state.g ^^^ (state.e &&& (state.f ^^^ state.g))
  let t1 := upper + choose + combined + state.h
  let lower := sha512Rotate state.a 28 ^^^ sha512Rotate state.a 34 ^^^ sha512Rotate state.a 39
  let majority := (state.a &&& state.b) ^^^ (state.a &&& state.c) ^^^ (state.b &&& state.c)
  let t2 := lower + majority
  ⟨t1 + t2, state.a, state.b, state.c, t1 + state.d, state.e, state.f, state.g⟩

private def sha512Round (state : Sha512State) (constant word : BitVec 64) : Sha512State :=
  sha512RoundWithWord state (constant + word)

private def sha512ReferenceWorking (state : Sha512State) (words : Nat → BitVec 64) : Sha512State :=
  (List.range 80).foldl (fun current index => sha512RoundWithWord current (words index)) state

private def sha512FeedForward (state done : Sha512State) : Sha512State :=
  ⟨state.a + done.a, state.b + done.b, state.c + done.c, state.d + done.d,
   state.e + done.e, state.f + done.f, state.g + done.g, state.h + done.h⟩

/-- Expand the message schedule, apply the 80 rounds, and feed the output
back into the incoming state using wrapping 64-bit arithmetic. -/
def sha512ReferenceCompress (state : Sha512State) (block : Input) : Sha512State :=
  let words := sha512Schedule block
  let done := sha512ReferenceWorking state (fun index => sha512RoundConstants[index]! + words[index]!)
  sha512FeedForward state done

private def sha512FullBlocks (bytes : Input) : List Input :=
  (List.range (bytes.length / 128)).map fun index => (bytes.drop (index * 128)).take 128

private def sha512PaddedBlocks (input : Input) : List Input :=
  let count := input.length / 128
  let final := sha512FinalBlocks (input.drop (count * 128)) count
  sha512FullBlocks input ++ sha512FullBlocks final

private theorem sha512_full_block_size (bytes block : Input) (member : block ∈ sha512FullBlocks bytes) :
    block.length = 128 := by
  obtain ⟨index, valid, rfl⟩ := List.mem_map.mp member
  have before := List.mem_range.mp valid
  have fits := Nat.mul_div_le bytes.length 128
  rw [List.length_take, List.length_drop, Nat.min_eq_left]
  omega

/-- Every block sent to compression, including the padding blocks, has
the locked Rust block size. -/
theorem sha512_padded_block_size (input block : Input) (member : block ∈ sha512PaddedBlocks input) :
    block.length = 128 := by
  exact (List.mem_append.mp member).elim
    (sha512_full_block_size input block) (sha512_full_block_size _ block)

private def sha512DigestBytes (state : Sha512State) : Input :=
  [state.a, state.b, state.c, state.d, state.e, state.f, state.g, state.h].flatMap fun word =>
    List.ofFn fun byte : Fin 8 =>
      ⟨word.toNat / 256 ^ (7 - byte.val) % 256, Nat.mod_lt _ (by decide)⟩

/-- Reference digest of the complete absorbed input. -/
def sha512ReferenceDigest (input : Input) : Input :=
  sha512DigestBytes ((sha512PaddedBlocks input).foldl sha512ReferenceCompress sha512IV)

theorem sha512_reference_digest_length (input : Input) :
    (sha512ReferenceDigest input).length = 64 := by
  simp [sha512ReferenceDigest, sha512DigestBytes]

/-- Byte projection used by the fixed SHA-512 oracle world. -/
def sha512ReferenceByte (input : Input) (index : Fin 64) : InputIndexedOracle.Byte :=
  (sha512ReferenceDigest input).get ⟨index.val, by
    rw [sha512_reference_digest_length]
    exact index.isLt⟩

/-- State retained between updates, including the bytes of the one
incomplete block and the number of complete compressed blocks. -/
structure Sha512Stream where
  state : Sha512State
  fullBlocks : Nat
  pending : Input

def sha512StreamStart : Sha512Stream := ⟨sha512IV, 0, []⟩

private def sha512StreamByte (stream : Sha512Stream) (byte : InputIndexedOracle.Byte) : Sha512Stream :=
  let next := stream.pending ++ [byte]
  if next.length = 128 then
    ⟨sha512ReferenceCompress stream.state next, stream.fullBlocks + 1, []⟩
  else { stream with pending := next }

def sha512StreamUpdate (stream : Sha512Stream) (bytes : Input) : Sha512Stream :=
  bytes.foldl sha512StreamByte stream

def sha512StreamFinish (stream : Sha512Stream) : Input :=
  let final := sha512FinalBlocks stream.pending stream.fullBlocks
  sha512DigestBytes ((sha512FullBlocks final).foldl sha512ReferenceCompress stream.state)

private theorem sha512_stream_byte_length (stream : Sha512Stream) (byte : InputIndexedOracle.Byte)
    (fits : stream.pending.length < 128) :
    let next := sha512StreamByte stream byte
    next.pending.length < 128 ∧
      128 * next.fullBlocks + next.pending.length = 128 * stream.fullBlocks + stream.pending.length + 1 := by
  dsimp only [sha512StreamByte]
  split <;> simp_all only [List.length_append, List.length_singleton, List.length_nil] <;> omega

/-- Buffering preserves the total absorbed length and leaves fewer than
128 bytes pending across every update boundary. -/
theorem sha512_stream_update_length (stream : Sha512Stream) (bytes : Input)
    (fits : stream.pending.length < 128) :
    let next := sha512StreamUpdate stream bytes
    next.pending.length < 128 ∧
      128 * next.fullBlocks + next.pending.length = 128 * stream.fullBlocks + stream.pending.length + bytes.length := by
  induction bytes generalizing stream with
  | nil => exact ⟨fits, by simp [sha512StreamUpdate]⟩
  | cons byte rest ih =>
    obtain ⟨nextFits, length⟩ := sha512_stream_byte_length stream byte fits
    obtain ⟨restFits, restLength⟩ := ih (sha512StreamByte stream byte) nextFits
    refine ⟨restFits, ?_⟩
    change 128 * (sha512StreamUpdate (sha512StreamByte stream byte) rest).fullBlocks +
      (sha512StreamUpdate (sha512StreamByte stream byte) rest).pending.length = _
    rw [restLength, length, List.length_cons]
    omega

/-- Any partition of the same bytes produces the same buffered state,
complete-block count, and final digest in the streaming model. -/
theorem sha512_stream_update_partition (stream : Sha512Stream) (chunks : List Input) :
    chunks.foldl sha512StreamUpdate stream = sha512StreamUpdate stream chunks.flatten := by
  induction chunks generalizing stream with
  | nil => rfl
  | cons chunk rest ih =>
    simp only [List.foldl_cons, ih, List.flatten_cons, sha512StreamUpdate, List.foldl_append]

private theorem sha512_stream_update_at_most_block (stream : Sha512Stream) (bytes : Input)
    (pendingFits : stream.pending.length < 128) (fits : stream.pending.length + bytes.length ≤ 128) :
    sha512StreamUpdate stream bytes =
      if (stream.pending ++ bytes).length = 128 then
        ⟨sha512ReferenceCompress stream.state (stream.pending ++ bytes), stream.fullBlocks + 1, []⟩
      else { stream with pending := stream.pending ++ bytes } := by
  induction bytes generalizing stream with
  | nil => simp [sha512StreamUpdate, Nat.ne_of_lt pendingFits]
  | cons byte rest ih =>
    cases rest with
    | nil => simp [sha512StreamUpdate, sha512StreamByte]
    | cons next rest =>
      have firstFits : (stream.pending ++ [byte]).length < 128 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at fits ⊢
        omega
      have tailFits : (stream.pending ++ [byte]).length + (next :: rest).length ≤ 128 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at fits ⊢
        omega
      change sha512StreamUpdate (sha512StreamByte stream byte) (next :: rest) = _
      have firstStep : sha512StreamByte stream byte = { stream with pending := stream.pending ++ [byte] } := by
        simp only [sha512StreamByte, ite_eq_right (Nat.ne_of_lt firstFits)]
      rw [firstStep, ih _ firstFits tailFits]
      simp only [List.append_assoc, List.singleton_append]

private theorem sha512_full_blocks_cons (bytes : Input) (enough : 128 ≤ bytes.length) :
    sha512FullBlocks bytes = bytes.take 128 :: sha512FullBlocks (bytes.drop 128) := by
  have count : bytes.length / 128 = (bytes.drop 128).length / 128 + 1 := by
    simp only [List.length_drop]
    omega
  unfold sha512FullBlocks
  rw [count, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.zero_mul, List.drop_zero]
  congr 1
  apply List.map_congr_left
  intro index _
  simp only [Function.comp_apply, List.drop_drop]
  congr 2
  omega

private theorem sha512_stream_from_empty (state : Sha512State) (fullBlocks : Nat) (bytes : Input)
    (fuel : Nat) (bounded : bytes.length ≤ fuel) :
    sha512StreamUpdate ⟨state, fullBlocks, []⟩ bytes =
      ⟨(sha512FullBlocks bytes).foldl sha512ReferenceCompress state, fullBlocks + bytes.length / 128,
        bytes.drop (bytes.length / 128 * 128)⟩ := by
  induction fuel generalizing state fullBlocks bytes with
  | zero =>
    have empty : bytes = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero bounded)
    subst bytes
    rfl
  | succ fuel ih =>
    by_cases short : bytes.length < 128
    · have length : bytes.length / 128 = 0 := Nat.div_eq_of_lt short
      have buffered := sha512_stream_update_at_most_block ⟨state, fullBlocks, []⟩ bytes
        (by change 0 < 128; decide) (by simpa using Nat.le_of_lt short)
      simpa [sha512FullBlocks, length, Nat.ne_of_lt short] using buffered
    · let first := bytes.take 128
      let rest := bytes.drop 128
      have enough := Nat.le_of_not_gt short
      have firstLength : first.length = 128 := by
        simp [first, Nat.min_eq_left enough]
      have splitInput : first ++ rest = bytes := List.take_append_drop _ _
      have firstStep : sha512StreamUpdate ⟨state, fullBlocks, []⟩ first =
          ⟨sha512ReferenceCompress state first, fullBlocks + 1, []⟩ := by
        simpa [firstLength] using sha512_stream_update_at_most_block ⟨state, fullBlocks, []⟩ first
          (by change 0 < 128; decide) (by simp [firstLength])
      have step : sha512StreamUpdate ⟨state, fullBlocks, []⟩ bytes =
          sha512StreamUpdate ⟨sha512ReferenceCompress state first, fullBlocks + 1, []⟩ rest := by
        rw [← splitInput, sha512StreamUpdate, List.foldl_append]
        exact congrArg (fun start => sha512StreamUpdate start rest) firstStep
      have restBounded : rest.length ≤ fuel := by
        simp only [rest, List.length_drop]
        omega
      rw [step, ih _ _ rest restBounded, sha512_full_blocks_cons bytes enough]
      have count : bytes.length / 128 = rest.length / 128 + 1 := by
        dsimp [rest]
        simp only [List.length_drop]
        omega
      have pendingEq : rest.drop (rest.length / 128 * 128) = bytes.drop (bytes.length / 128 * 128) := by
        change (bytes.drop 128).drop (rest.length / 128 * 128) = _
        rw [List.drop_drop, count]
        congr 1
        omega
      simp only [List.foldl_cons, pendingEq, count]
      congr 1
      omega

/-- A batch update compresses the complete blocks of the pending bytes and
new input, then retains the uncompressed suffix. -/
theorem sha512_stream_update_eager (stream : Sha512Stream) (bytes : Input)
    (fits : stream.pending.length < 128) :
    let joined := stream.pending ++ bytes
    sha512StreamUpdate stream bytes =
      ⟨(sha512FullBlocks joined).foldl sha512ReferenceCompress stream.state,
        stream.fullBlocks + joined.length / 128,
        joined.drop (joined.length / 128 * 128)⟩ := by
  intro joined
  have pendingOnly :
      sha512StreamUpdate ⟨stream.state, stream.fullBlocks, []⟩ stream.pending = stream := by
    cases stream with
    | mk state fullBlocks pending =>
      have short : pending.length < 128 := fits
      simpa [Nat.ne_of_lt short] using
        sha512_stream_update_at_most_block ⟨state, fullBlocks, []⟩ pending
          (by change 0 < 128; decide) (by simpa using Nat.le_of_lt short)
  have combined :
      sha512StreamUpdate ⟨stream.state, stream.fullBlocks, []⟩ joined =
        sha512StreamUpdate stream bytes := by
    change sha512StreamUpdate ⟨stream.state, stream.fullBlocks, []⟩ (stream.pending ++ bytes) = _
    simp only [sha512StreamUpdate, List.foldl_append] at pendingOnly ⊢
    rw [pendingOnly]
  exact combined.symm.trans
    (sha512_stream_from_empty stream.state stream.fullBlocks joined joined.length (Nat.le_refl _))

/-- Finalization after any partition of a message returns its reference
digest, with the same complete-block state and padded tail. -/
theorem sha512_stream_digest_refines (chunks : List Input) :
    sha512StreamFinish (chunks.foldl sha512StreamUpdate sha512StreamStart) =
      sha512ReferenceDigest chunks.flatten := by
  rw [sha512_stream_update_partition]
  unfold sha512StreamStart
  rw [sha512_stream_from_empty _ _ _ _ (Nat.le_refl chunks.flatten.length)]
  simp only [sha512StreamFinish, sha512ReferenceDigest, sha512PaddedBlocks, zero_add, List.foldl_append]

end HasteBootsExtractedStatement
