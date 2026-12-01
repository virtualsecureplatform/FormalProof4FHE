namespace HasteBootsSamplerDiagnostic
open Aeneas Aeneas.Std hasteboots_sampler

theorem iteration {State : Type} (callback : MutSliceFnMut State (Slice U8) Unit)
    (sampler : CanonicalSampler) (state next : State) (raw : Slice U8)
    (fits : sampler.bytes ≤ 16#usize) (width : raw.length = sampler.bytes.val)
    (read : ∀ input, input.length = sampler.bytes.val →
      callback.call_mut state input = .ok ((), next, raw)) :
    ∃ scratch : Array U8 16#usize,
      scratch.val = raw.val ++ List.replicate (16 - raw.length) (0#u8 : U8) ∧
      CanonicalSampler.sample_loop.body callback sampler state =
        .ok (let v := core.num.U128.from_le_bytes scratch &&& sampler.mask
          if v < sampler.p then .done (v, next) else .cont next) := by
  let zeroes := Array.repeat 16#usize 0#u8
  have spec := Array.index_mut_SliceIndexRangeToUsizeSlice zeroes ⟨sampler.bytes⟩ fits
  obtain ⟨⟨slice, restore⟩, indexed, _, sliceLength, restored⟩ := WP.spec_imp_exists spec
  refine ⟨restore raw, ?_, ?_⟩
  · rw [restored, Array.repeat_val]
    have rawFits : raw.val.length ≤ 16 := by
      change raw.length ≤ 16
      rw [width]
      exact (UScalar.le_equiv _ _).mp fits
    have sixteen : (16#usize).val = 16 := rfl
    simp only [List.setSlice!, List.take_zero, List.length_replicate, sixteen, Nat.sub_zero,
      Nat.min_eq_left rawFits, List.take_length, List.nil_append, Nat.zero_add, List.drop_replicate]
  · unfold CanonicalSampler.sample_loop.body
    dsimp only [zeroes] at indexed
    dsimp only
    rw [indexed]
    simp only [bind_tc_ok, read slice sliceLength, lift]
    split <;> rfl

end HasteBootsSamplerDiagnostic
namespace HasteBootsSamplerDiagnostic
open Aeneas Aeneas.Std hasteboots_sampler

def scratchOf (raw : Slice U8) (fits : raw.length ≤ 16) : Array U8 16#usize :=
  ⟨raw.val ++ List.replicate (16 - raw.length) (0#u8 : U8), by
    change (raw.val ++ List.replicate _ _).length = 16
    rw [List.length_append, List.length_replicate]
    change raw.length + (16 - raw.length) = 16
    omega⟩

def maskedValue (sampler : CanonicalSampler) (raw : Slice U8) (fits : raw.length ≤ 16) : U128 :=
  core.num.U128.from_le_bytes (scratchOf raw fits) &&& sampler.mask

theorem iteration_exact {State : Type} (callback : MutSliceFnMut State (Slice U8) Unit)
    (sampler : CanonicalSampler) (state next : State) (raw : Slice U8)
    (fits : sampler.bytes ≤ 16#usize) (width : raw.length = sampler.bytes.val)
    (read : ∀ input, input.length = sampler.bytes.val →
      callback.call_mut state input = .ok ((), next, raw)) :
    CanonicalSampler.sample_loop.body callback sampler state =
      .ok (let v := maskedValue sampler raw (width.trans_le ((UScalar.le_equiv _ _).mp fits))
        if v < sampler.p then .done (v, next) else .cont next) := by
  obtain ⟨scratch, padding, executed⟩ := iteration callback sampler state next raw fits width read
  have same : scratch = scratchOf raw (width.trans_le ((UScalar.le_equiv _ _).mp fits)) := Subtype.ext padding
  rw [executed, same]
  rfl

/-- Every rejected buffer remains in the trace, followed by exactly one
successful buffer. The callback state at each step is the returned state. -/
inductive SuccessfulReads {State : Type} (callback : MutSliceFnMut State (Slice U8) Unit)
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize) :
    State → List (Slice U8) → U128 → State → Prop
  | accepted (state next : State) (raw : Slice U8) (width : raw.length = sampler.bytes.val)
      (read : ∀ input, input.length = sampler.bytes.val → callback.call_mut state input = .ok ((), next, raw))
      (below : maskedValue sampler raw (width.trans_le ((UScalar.le_equiv _ _).mp fits)) < sampler.p) :
      SuccessfulReads callback sampler fits state [raw]
        (maskedValue sampler raw (width.trans_le ((UScalar.le_equiv _ _).mp fits))) next
  | rejected (state next : State) (raw : Slice U8) (width : raw.length = sampler.bytes.val)
      (read : ∀ input, input.length = sampler.bytes.val → callback.call_mut state input = .ok ((), next, raw))
      (above : ¬ maskedValue sampler raw (width.trans_le ((UScalar.le_equiv _ _).mp fits)) < sampler.p)
      {tail : List (Slice U8)} {value : U128} {final : State}
      (rest : SuccessfulReads callback sampler fits next tail value final) :
      SuccessfulReads callback sampler fits state (raw :: tail) value final

theorem sample_of_successful_reads {State : Type} {callback : MutSliceFnMut State (Slice U8) Unit}
    {sampler : CanonicalSampler} {fits : sampler.bytes ≤ 16#usize}
    {start final : State} {chunks : List (Slice U8)} {value : U128}
    (trace : SuccessfulReads callback sampler fits start chunks value final) :
    CanonicalSampler.sample callback sampler start = .ok (value, final) := by
  change loop (CanonicalSampler.sample_loop.body callback sampler) start = _
  induction trace with
  | accepted state next raw width read below =>
    rw [loop, iteration_exact callback sampler state next raw fits width read]
    simp only [below, ite_true]
  | rejected state next raw width read above rest ih =>
    rw [loop, iteration_exact callback sampler state next raw fits width read]
    simpa only [above, ite_false] using ih

/-- The ideal callback supplies a width-preserving read at every state.
Under this contract, loop success is exactly finite acceptance. -/
theorem sample_success_iff {State : Type} {callback : MutSliceFnMut State (Slice U8) Unit}
    {sampler : CanonicalSampler} (fits : sampler.bytes ≤ 16#usize)
    (reader : ∀ state, ∃ (next : State) (raw : Slice U8), raw.length = sampler.bytes.val ∧
      ∀ input, input.length = sampler.bytes.val → callback.call_mut state input = .ok ((), next, raw))
    (start final : State) (value : U128) :
    CanonicalSampler.sample callback sampler start = .ok (value, final) ↔
      ∃ chunks, SuccessfulReads callback sampler fits start chunks value final := by
  constructor
  · intro success
    let post := fun state (result : U128 × State) =>
      ∃ chunks, SuccessfulReads callback sampler fits state chunks result.1 result.2
    have all : ∀ state, WP.dspec (loop (CanonicalSampler.sample_loop.body callback sampler) state) (post state) := by
      apply loop.fixpoint_induct _ (fun run => ∀ state, WP.dspec (run state) (post state))
      · apply Lean.Order.admissible_pi
        intro state
        apply Lean.Order.admissible_apply (fun _ result => WP.dspec result (post state))
        apply Lean.Order.admissible_flatOrder
        trivial
      · intro run ih state
        obtain ⟨next, raw, width, read⟩ := reader state
        dsimp only
        rw [iteration_exact callback sampler state next raw fits width read]
        by_cases below : maskedValue sampler raw (width.trans_le ((UScalar.le_equiv _ _).mp fits)) < sampler.p
        · simp only [below, ite_true, WP.dspec_ok]
          exact ⟨[raw], SuccessfulReads.accepted state next raw width read below⟩
        · simp only [below, ite_false]
          cases returned : run next with
          | ok result =>
            have following := ih next
            rw [returned, WP.dspec_ok] at following
            obtain ⟨chunks, trace⟩ := following
            rw [WP.dspec_ok]
            exact ⟨raw :: chunks, SuccessfulReads.rejected state next raw width read below trace⟩
          | fail error =>
            have following := ih next
            rwa [returned] at following
          | div => trivial
    exact WP.dspec_imp_forall (all start) (value, final) success
  · rintro ⟨chunks, trace⟩
    exact sample_of_successful_reads trace

/-- Increasing byte indices have increasing powers of 256. -/
def decodeBytes (raw : List U8) : ℕ :=
  raw.foldr (fun byte rest => byte.val + 256 * rest) 0

private theorem fromLEBytes_nat (raw : List U8) :
    (BitVec.fromLEBytes (raw.map U8.bv)).toNat = decodeBytes raw := by
  induction raw with
  | nil => rfl
  | cons byte rest ih =>
    let tail := BitVec.fromLEBytes (rest.map U8.bv)
    let width := 8 * (byte.bv :: rest.map U8.bv).length
    change ((byte.bv.setWidth width) ||| ((tail.setWidth width) <<< 8)).toNat =
      byte.val + 256 * decodeBytes rest
    have tailWidth : 8 * (rest.map U8.bv).length ≤ width := by simp [width, Nat.mul_succ]
    have byteWidth : 8 ≤ width := by simp [width, Nat.mul_succ]
    rw [BitVec.toNat_or, BitVec.toNat_setWidth_of_le byteWidth, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth_of_le tailWidth]
    have byteSmall : byte.val < 2 ^ 8 := byte.bv.isLt
    have shifted : (tail.toNat <<< 8) < 2 ^ width := by
      have tailSmall : tail.toNat < 2 ^ (8 * rest.length) := by
        simpa only [List.length_map] using tail.isLt
      have wide : width = 8 * rest.length + 8 := by simp [width, Nat.mul_succ]
      rw [wide, pow_add, Nat.shiftLeft_eq]
      exact Nat.mul_lt_mul_of_pos_right tailSmall (by decide)
    rw [Nat.mod_eq_of_lt shifted]
    change (byte.val ||| (tail.toNat <<< 8)) = byte.val + 256 * decodeBytes rest
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt byteSmall, Nat.shiftLeft_eq]
    change tail.toNat * 256 + byte.val = _
    change tail.toNat = decodeBytes rest at ih
    rw [ih]
    omega

private theorem decodeBytes_zero_padding (raw : List U8) (extra : ℕ) :
    decodeBytes (raw ++ List.replicate extra (0#u8 : U8)) = decodeBytes raw := by
  have zero : decodeBytes (List.replicate extra (0#u8 : U8)) = 0 := by
    induction extra with
    | zero => rfl
    | succ extra ih =>
      rw [List.replicate_succ, decodeBytes, List.foldr_cons]
      change 0 + 256 * decodeBytes (List.replicate extra (0#u8 : U8)) = 0
      rw [ih]
  induction raw with
  | nil => exact zero
  | cons byte rest ih =>
    change byte.val + 256 * decodeBytes (rest ++ List.replicate extra (0#u8 : U8)) =
      byte.val + 256 * decodeBytes rest
    rw [ih]

theorem maskedValue_nat (sampler : CanonicalSampler) (raw : Slice U8) (fits : raw.length ≤ 16) :
    (maskedValue sampler raw fits).val = decodeBytes raw.val &&& sampler.mask.val := by
  unfold maskedValue
  change ((core.num.U128.from_le_bytes (scratchOf raw fits)).bv &&& sampler.mask.bv).toNat = _
  rw [BitVec.toNat_and]
  simp only [core.num.U128.from_le_bytes, UScalar.bv_mk_apply, BitVec.toNat_cast, fromLEBytes_nat]
  change (decodeBytes (raw.val ++ List.replicate (16 - raw.length) (0#u8 : U8)) &&& sampler.mask.val) = _
  rw [decodeBytes_zero_padding]

theorem maskedValue_canonical (sampler : CanonicalSampler) (raw : Slice U8) (fits : raw.length ≤ 16)
    (mask : sampler.mask.val = 2 ^ (sampler.p.val - 1).size - 1) :
    (maskedValue sampler raw fits).val = decodeBytes raw.val % 2 ^ (sampler.p.val - 1).size := by
  rw [maskedValue_nat, mask, Nat.and_two_pow_sub_one_eq_mod]

/-- A successful trace stops at the first raw chunk whose arithmetic
value is below the field characteristic. -/
theorem SuccessfulReads.first_canonical {State : Type} {callback : MutSliceFnMut State (Slice U8) Unit}
    {sampler : CanonicalSampler} {fits : sampler.bytes ≤ 16#usize}
    {start final : State} {chunks : List (Slice U8)} {value : U128}
    (trace : SuccessfulReads callback sampler fits start chunks value final)
    (mask : sampler.mask.val = 2 ^ (sampler.p.val - 1).size - 1) :
    let arithmetic := fun raw : Slice U8 => decodeBytes raw.val % 2 ^ (sampler.p.val - 1).size
    ∃ raw, chunks.find? (fun chunk => decide (arithmetic chunk < sampler.p.val)) = some raw ∧
      value.val = arithmetic raw ∧ value.val < sampler.p.val := by
  intro arithmetic
  have same (raw : Slice U8) (width : raw.length = sampler.bytes.val) :=
    maskedValue_canonical sampler raw (width.trans_le ((UScalar.le_equiv _ _).mp fits)) mask
  induction trace with
  | accepted state next raw width read below =>
    have under := (UScalar.lt_equiv _ _).mp below
    have test : arithmetic raw < sampler.p.val := by
      change decodeBytes raw.val % 2 ^ (sampler.p.val - 1).size < sampler.p.val
      rwa [← same raw width]
    exact ⟨raw, by simp [test], same raw width, under⟩
  | rejected state next raw width read above rest ih =>
    have test : ¬ arithmetic raw < sampler.p.val := by
      intro under
      apply above
      apply (UScalar.lt_equiv _ _).mpr
      rw [same raw width]
      exact under
    obtain ⟨accepted, found, output, below⟩ := ih
    exact ⟨accepted, by simpa [test] using found, output, below⟩

theorem constructed_sample_first_canonical {State : Type}
    (callback : MutSliceFnMut State (Slice U8) Unit) (p : U128) (valid : 1 < p.val)
    (start final : State) (value : U128)
    (reader : ∀ state, ∃ (next : State) (raw : Slice U8),
      raw.length = ((p.val - 1).size + 7) / 8 ∧
      ∀ input, input.length = ((p.val - 1).size + 7) / 8 →
        callback.call_mut state input = .ok ((), next, raw)) :
    ∃ sampler, CanonicalSampler.new p = .ok sampler ∧
      (CanonicalSampler.sample callback sampler start = .ok (value, final) →
        ∃ (fits : sampler.bytes ≤ 16#usize) (chunks : List (Slice U8)) (raw : Slice U8),
          SuccessfulReads callback sampler fits start chunks value final ∧
          chunks.find? (fun chunk => decide (decodeBytes chunk.val % 2 ^ (p.val - 1).size < p.val)) = some raw ∧
          value.val = decodeBytes raw.val % 2 ^ (p.val - 1).size ∧ value.val < p.val) := by
  obtain ⟨sampler, constructed, modulus, mask, byteCount⟩ :=
    HasteBootsExtractedSamplerConstructor.constructor_exact p valid
  refine ⟨sampler, constructed, ?_⟩
  intro success
  have modFits : p.val < 2 ^ 128 := p.bv.isLt
  have bits : (p.val - 1).size ≤ 128 := Nat.size_le.mpr (by omega)
  have fits : sampler.bytes ≤ 16#usize := by
    apply (UScalar.le_equiv _ _).mpr
    change sampler.bytes.val ≤ 16
    omega
  have feeds : ∀ state, ∃ (next : State) (raw : Slice U8), raw.length = sampler.bytes.val ∧
      ∀ input, input.length = sampler.bytes.val → callback.call_mut state input = .ok ((), next, raw) := by
    rw [byteCount]
    exact reader
  obtain ⟨chunks, trace⟩ := (sample_success_iff fits feeds start final value).mp success
  have canon := trace.first_canonical (by rwa [modulus])
  rw [modulus] at canon
  obtain ⟨raw, found, output, below⟩ := canon
  exact ⟨fits, chunks, raw, trace, found, output, below⟩

end HasteBootsSamplerDiagnostic
