namespace HasteBootsExtractedStatement
open FormalProof4FHE.HasteBoots
open Aeneas Aeneas.Std Result

private theorem profileStep (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (i : Std.Usize) :
    statement.proof_prefix_loop input profile version i =
      match statement.proof_prefix_loop.body input profile version i with
      | ok (.cont next) => statement.proof_prefix_loop input profile version next
      | ok (.done result) => ok result
      | fail e => fail e
      | div => div := by
  unfold statement.proof_prefix_loop
  rw [loop]
  cases step : statement.proof_prefix_loop.body input profile version i with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

private theorem profileLoop (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (i stop : Std.Usize) (fit : 64 ≤ input.val.length) :
    statement.proof_prefix_loop input profile version i = ok (some stop) ↔
      (∀ j : Nat, i.val ≤ j → (hj : j < 64) →
        input.val[j]'(by omega) = profile.val[j]'(by have := profile.property; change profile.val.length = 64 at this; omega)) ∧
      statement.word input 64#usize = ok (some (core.convert.num.FromU64U32.from version,stop)) := by
  rw [profileStep]
  by_cases small : i < 64#usize
  · have bound : i.val < 64 := (UScalar.lt_equiv ..).mp small
    have width : profile.val.length = 64 := profile.property
    obtain ⟨b,load,rfl⟩ := WP.spec_imp_exists (Slice.index_usize_spec input i (bound.trans_le fit))
    obtain ⟨p,expected,rfl⟩ := WP.spec_imp_exists (Array.index_usize_spec profile i (by change i.val < profile.val.length; omega))
    obtain ⟨next,advance,offset⟩ := WP.spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have off : next.val = i.val + 1 := offset
    by_cases same : input.val[i.val] = profile.val[i.val]
    · have test : ¬ ((input.val[i.val] != profile.val[i.val]) = true) := by simp [same]
      simp only [statement.proof_prefix_loop.body, small, ↓reduceIte, load, expected, bind_tc_ok, test, Bool.false_eq_true, advance]
      rw [profileLoop input profile version next stop fit]
      constructor
      · rintro ⟨tail,word⟩
        refine ⟨?_,word⟩
        intro j lo hi
        by_cases eq : j = i.val
        · subst j; exact same
        · exact tail j (by omega) hi
      · rintro ⟨all,word⟩
        exact ⟨fun j lo hi => all j (by omega) hi,word⟩
    · have neq : (input.val[i.val] != profile.val[i.val]) = true := by simpa using same
      simp only [statement.proof_prefix_loop.body, small, ↓reduceIte, load, expected, bind_tc_ok, neq]
      constructor
      · intro h; cases Result.ok.inj h
      · rintro ⟨all,_⟩; exact False.elim (same (all i.val (le_refl _) bound))
  · have large : 64 ≤ i.val := by simpa using small
    have vac : ∀ j : Nat, i.val ≤ j → (hj : j < 64) →
        input.val[j]'(by omega) = profile.val[j]'(by have w : profile.val.length = 64 := profile.property; omega) := by
      intro j lo hi; omega
    rw [and_iff_right vac]
    simp only [statement.proof_prefix_loop.body,small,↓reduceIte]
    cases read : statement.word input 64#usize with
    | div | fail _ => simp
    | ok result =>
      cases result with
      | none => simp
      | some pair =>
        obtain ⟨value,next⟩ := pair
        by_cases eq : value = core.convert.num.FromU64U32.from version <;> simp [lift,eq]
termination_by 64 - i.val
decreasing_by omega

/-- The extracted preflight accepts exactly a matching fixed-length digest
followed by a successful read of the independently expected version. -/
theorem proof_prefix_iff (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (stop : Std.Usize) :
    statement.proof_prefix input profile version = ok (some stop) ↔
      input.val.take 64 = profile.val ∧
      statement.word input 64#usize = ok (some (core.convert.num.FromU64U32.from version,stop)) := by
  have width : profile.val.length = 64 := profile.property
  by_cases short : input.len < 64#usize
  · have len : input.val.length < 64 := by simpa using short
    have diff : input.val.take 64 ≠ profile.val := by
      intro eq; have h := congrArg List.length eq; simp [width] at h; omega
    simp [statement.proof_prefix,short,diff]
  · have fit : 64 ≤ input.val.length := by simpa using short
    simp only [statement.proof_prefix,short,↓reduceIte,profileLoop _ _ _ _ _ fit]
    apply and_congr_left
    intro _
    constructor
    · intro all
      apply List.ext_getElem
      · simp [width,fit]
      · intro j hj hk
        have hi : j < 64 := by omega
        simpa using all j (Nat.zero_le _) hi
    · intro eq j _ hi
      have atJ := congrArg (fun xs : List Std.U8 => xs[j]?) eq
      simpa [List.getElem?_eq_getElem, hi, width, fit] using atJ

/-- Exact wire prefix of the submitted proof, including the remaining suffix. -/
theorem proof_prefix_bytes (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (stop : Std.Usize) (run : statement.proof_prefix input profile version = ok (some stop)) :
    input.val.map wireByte = profile.val.map wireByte ++
      NativeUsizeMessage.encode (wireWord (core.convert.num.FromU64U32.from version)) ++
      (input.val.drop stop.val).map wireByte := by
  obtain ⟨digest,word⟩ := (proof_prefix_iff ..).mp run
  have suffix := word_prefixes input _ _ _ word
  calc
    _ = ((input.val.take 64) ++ input.val.drop 64).map wireByte := by rw [List.take_append_drop]
    _ = _ := by rw [List.map_append,digest]; simpa [List.append_assoc] using congrArg (profile.val.map wireByte ++ ·) suffix

def profileDigest (profile : Array Std.U8 64#usize) : NativeRootMessage.Digest :=
  fun i => wireByte (profile.val[i.val]'(by have width : profile.val.length = 64 := profile.property; omega))

/-- Encode an oracle's profile digest as the fixed-size Rust wire array. -/
def profileWire (digest : NativeRootMessage.Digest) : Array Std.U8 64#usize :=
  Array.make 64#usize (List.ofFn fun i : Fin 64 => ⟨BitVec.ofFin (digest i)⟩)

@[simp] theorem profileDigest_profileWire (digest : NativeRootMessage.Digest) :
    profileDigest (profileWire digest) = digest := by
  funext i
  simp only [profileDigest, profileWire, wireByte, Array.make, List.getElem_ofFn]

private theorem profileDigest_bytes (profile : Array Std.U8 64#usize) :
    NativeByteCodec.digest.encode (profileDigest profile) = profile.val.map wireByte := by
  rw [NativeByteCodec.digest_encode]
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_map]; exact profile.property.symm
  · intro j _ _; simp only [List.getElem_ofFn,List.getElem_map,profileDigest]

/-- Running the two leading field codecs of the modeled complete proof gives
the expected profile, protocol version and the same unread suffix. -/
theorem proof_prefix_decode (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (stop : Std.Usize) (run : statement.proof_prefix input profile version = ok (some stop)) :
    (NativePrefixCodec.product NativeByteCodec.digest NativeGoldPbsSetupWire.bitsCodec).read
        (input.val.map wireByte) =
      some ((profileDigest profile, version.bv.toFin), (input.val.drop stop.val).map wireByte) := by
  have cast : wireWord (core.convert.num.FromU64U32.from version) =
      NativeGoldPbsSetupWire.bitsWord version.bv.toFin :=
    Fin.ext (core.convert.num.FromU64U32.from_val_eq version)
  have frame := proof_prefix_bytes input profile version stop run
  rw [← profileDigest_bytes,cast] at frame
  rw [frame]
  exact (NativePrefixCodec.product NativeByteCodec.digest NativeGoldPbsSetupWire.bitsCodec).read_encode
    (profileDigest profile,version.bv.toFin) _

private theorem profileLoop_total (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (i : Std.Usize) (fit : 64 ≤ input.val.length) :
    ∃ result, statement.proof_prefix_loop input profile version i = ok result := by
  rw [profileStep]
  by_cases small : i < 64#usize
  · have bound : i.val < 64 := (UScalar.lt_equiv ..).mp small
    have width : profile.val.length = 64 := profile.property
    obtain ⟨b,load,_⟩ := WP.spec_imp_exists (Slice.index_usize_spec input i (bound.trans_le fit))
    obtain ⟨p,expected,_⟩ := WP.spec_imp_exists
      (Array.index_usize_spec profile i (by change i.val < profile.val.length; omega))
    obtain ⟨next,advance,offset⟩ :=
      WP.spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have off : next.val = i.val + 1 := offset
    by_cases mismatch : (b != p) = true
    · exact ⟨none,by simp only [statement.proof_prefix_loop.body,small,↓reduceIte,load,expected,
        bind_tc_ok,mismatch]⟩
    · simp only [statement.proof_prefix_loop.body,small,↓reduceIte,load,expected,bind_tc_ok,mismatch,advance]
      exact profileLoop_total input profile version next fit
  · obtain ⟨result,read⟩ := word_total input 64#usize
    cases result with
    | none => exact ⟨none,by simp [statement.proof_prefix_loop.body,small,read]⟩
    | some pair =>
      obtain ⟨found,next⟩ := pair
      by_cases same : found = core.convert.num.FromU64U32.from version
      · exact ⟨some next,by simp only [statement.proof_prefix_loop.body,small,↓reduceIte,read,
          bind_tc_ok,lift,ite_eq_left same]⟩
      · exact ⟨none,by simp only [statement.proof_prefix_loop.body,small,↓reduceIte,read,
          bind_tc_ok,lift,ite_eq_right same]⟩
termination_by 64 - i.val
decreasing_by omega

/-- The extracted proof header scanner returns an option on every input. -/
theorem proof_prefix_total (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) : ∃ result, statement.proof_prefix input profile version = ok result := by
  by_cases short : input.len < 64#usize
  · exact ⟨none,by simp [statement.proof_prefix,short]⟩
  · simpa only [statement.proof_prefix,short,↓reduceIte] using
      profileLoop_total input profile version 0#usize (by simpa using short)

/-- The extracted header scanner accepts every canonical encoding of the
expected profile and version and leaves the exact original suffix. -/
theorem canonical_proof_prefix (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (tail : InputIndexedOracle.Input)
    (frame : input.val.map wireByte =
      (NativePrefixCodec.product NativeByteCodec.digest NativeGoldPbsSetupWire.bitsCodec).encode
        (profileDigest profile,version.bv.toFin) ++ tail) :
    ∃ stop, statement.proof_prefix input profile version = ok (some stop) ∧
      (input.val.drop stop.val).map wireByte = tail := by
  let value := wireWord (core.convert.num.FromU64U32.from version)
  have cast : value = NativeGoldPbsSetupWire.bitsWord version.bv.toFin :=
    Fin.ext (core.convert.num.FromU64U32.from_val_eq version)
  have bytes : input.val.map wireByte =
      profile.val.map wireByte ++ (NativeUsizeMessage.encode value ++ tail) := by
    simpa only [NativePrefixCodec.product,profileDigest_bytes,NativeGoldPbsSetupWire.bitsCodec,
      NativePrefixCodec.usize,← cast,List.append_assoc] using frame
  have width : (profile.val.map wireByte).length = 64 := by
    rw [List.length_map]
    exact profile.property
  have takeAt := congrArg (fun n => (profile.val.map wireByte ++
    (NativeUsizeMessage.encode value ++ tail)).take n) width
  have head := (congrArg (List.take 64) bytes).trans (takeAt.symm.trans List.take_left)
  rw [← List.map_take] at head
  have injective : Function.Injective wireByte :=
    fun _ _ h => UScalar.eq_of_val_eq (congrArg Fin.val h)
  have profileBytes : input.val.take 64 = profile.val :=
    (List.map_injective_iff.mpr injective) head
  have dropAt := congrArg (fun n => (profile.val.map wireByte ++
    (NativeUsizeMessage.encode value ++ tail)).drop n) width
  have rest := (congrArg (List.drop 64) bytes).trans (dropAt.symm.trans List.drop_left)
  rw [← List.map_drop] at rest
  obtain ⟨raw,stop,read,semantics,_⟩ := word_canonical input 64#usize value tail rest
  have same : raw = core.convert.num.FromU64U32.from version :=
    UScalar.eq_of_val_eq (congrArg Fin.val semantics)
  subst raw
  have run := (proof_prefix_iff input profile version stop).mpr ⟨profileBytes,read⟩
  have actual := word_prefixes input 64#usize _ stop read
  have suffix := List.append_cancel_left (actual.symm.trans rest)
  exact ⟨stop,run,suffix⟩

/-- Header rejection is exactly the absence of the expected canonical header. -/
theorem proof_prefix_reject_iff (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) :
    statement.proof_prefix input profile version = ok none ↔
      ¬ ∃ tail, input.val.map wireByte =
        (NativePrefixCodec.product NativeByteCodec.digest NativeGoldPbsSetupWire.bitsCodec).encode
          (profileDigest profile,version.bv.toFin) ++ tail := by
  constructor
  · rintro rejected ⟨tail,frame⟩
    obtain ⟨stop,accepted,_⟩ := canonical_proof_prefix input profile version tail frame
    rw [rejected] at accepted
    cases Result.ok.inj accepted
  · intro missing
    obtain ⟨result,run⟩ := proof_prefix_total input profile version
    cases result with
    | none => exact run
    | some stop =>
      have cast : wireWord (core.convert.num.FromU64U32.from version) =
          NativeGoldPbsSetupWire.bitsWord version.bv.toFin :=
        Fin.ext (core.convert.num.FromU64U32.from_val_eq version)
      have bytes := proof_prefix_bytes input profile version stop run
      rw [cast] at bytes
      exact False.elim (missing ⟨_,by
        simpa only [NativePrefixCodec.product,profileDigest_bytes,NativeGoldPbsSetupWire.bitsCodec,
          NativePrefixCodec.usize,List.append_assoc] using bytes⟩)

/-- On the pinned version 12, every matching header advances to offset 65,
independently of the contents or length of the following proof payload. -/
theorem calibrated_prefix_accepts (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (digest : input.val.take 64 = profile.val) (byte : input.val[64]? = some 12#u8) :
    statement.proof_prefix input profile 12#u32 = ok (some 65#usize) := by
  apply (proof_prefix_iff ..).mpr
  refine ⟨digest,?_⟩
  have bound : 64 < input.val.length := by
    by_contra! short
    simp [List.getElem?_eq_none short] at byte
  obtain ⟨tag,read,atPos⟩ := WP.spec_imp_exists (Slice.index_usize_spec input 64#usize bound)
  have same : tag = 12#u8 := atPos.trans (Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans byte))
  rw [same] at read
  apply word_small input 64#usize 65#usize 12#u8
  · simpa using bound
  · exact read
  · obtain ⟨next,exec,offset⟩ := WP.spec_imp_exists (Usize.add_spec (x := 64#usize) (y := 1#usize) (by scalar_tac))
    exact exec.trans (congrArg ok (UScalar.eq_imp _ _ offset))
  · decide

end HasteBootsExtractedStatement
