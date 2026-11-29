module
public import FormalProof4FHE.HasteBoots.NativeGoldProfileBasis
public import FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire
public import FormalProof4FHE.HasteBoots.ClassicalGoldDescriptor
@[expose] public section

/-! Native profile declaration order, including u128 basis coordinates and
the four-role *array*, which has no vector header. Text fields contain their
UTF-8 bytes; the constructor supplies the original fixed native strings.
Readers are structural prefix readers, not proof-byte deserializer refinement. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldProfileWire
open NativePrefixCodec (Codec Vector product vector transport usize)
open NativeUsizeMessage (Usize)
open NativeGoldPbsDigits (Bits)
open NativeGoldPbsSetupWire (bitsCodec)
open ClassicalGoldDescriptor (Backend RoleDescription Specification)
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian fromLittleEndian)

abbrev Wide := Fin (2^128)
def widen (value : Usize) : Wide := ⟨value.val,value.isLt.trans_le (by decide)⟩
def wideEncode (value : Wide) : Input :=
  if fits : value.val < 2^64 then usize.encode ⟨value.val,fits⟩ else 254 :: littleEndian 16 value.val

private theorem narrow_head (value : Usize) (suffix : Input) :
    (usize.encode value ++ suffix).head? ≠ some (254 : Byte) := by
  change (NativeUsizeMessage.encode value ++ suffix).head? ≠ _
  unfold NativeUsizeMessage.encode
  split
  · rename_i small
    intro same
    have raw := congrArg (fun entry : Option Byte => entry.map Fin.val) same
    change some value.val = some 254 at raw
    have equality := Option.some.inj raw
    omega
  · split <;> (try split) <;>
      (simp only [List.cons_append,List.head?_cons,ne_eq,Option.some.injEq]; decide)

def wideCodec : Codec Wide where
  encode := wideEncode
  read := fun bytes => if bytes.head? = some 254 then
    let digits := (bytes.drop 1).take 16
    if digits.length = 16 then
      if fits : fromLittleEndian digits < 2^128 then some (⟨fromLittleEndian digits,fits⟩,bytes.drop 17) else none
    else none
    else (usize.read bytes).map (fun pair => (widen pair.1,pair.2))
  read_encode := by
    intro value suffix
    unfold wideEncode
    split
    · rename_i fits
      rw [ite_eq_right (narrow_head ⟨value.val,fits⟩ suffix),usize.read_encode]
      rfl
    · have take : (littleEndian 16 value.val ++ suffix).take 16 = littleEndian 16 value.val := by simp [TranscriptFrame.littleEndian_length]
      have drop : (littleEndian 16 value.val ++ suffix).drop 16 = suffix := by simp [TranscriptFrame.littleEndian_length]
      have parsed : fromLittleEndian (littleEndian 16 value.val) = value.val :=
        TranscriptFrame.fromLittleEndian_littleEndian _ _ (by simpa only [show 256^16 = 2^128 by decide] using value.isLt)
      simp only [List.cons_append,List.head?_cons,ite_true,List.drop_succ_cons,List.drop_zero,take,
        TranscriptFrame.littleEndian_length,parsed,dite_eq_left value.isLt,drop]

def optional {A : Type} (codec : Codec A) : Codec (Option A) where
  encode := fun value => match value with | none => [0] | some value => 1 :: codec.encode value
  read := fun bytes => match bytes with
    | [] => none
    | tag :: tail => if tag = 0 then some (none,tail)
      else if tag = 1 then (codec.read tail).map (fun pair => (some pair.1,pair.2)) else none
  read_encode := by
    intro value suffix
    cases value with
    | none => rfl
    | some value => simp only [List.cons_append,ite_eq_right (by decide : (1 : Byte) ≠ 0),ite_true,codec.read_encode,Option.map_some]

def arrayFields {A : Type} : (Fin 4 → A) ≃ (A × A × A × A) where
  toFun value := (value 0,value 1,value 2,value 3)
  invFun value := ![value.1,value.2.1,value.2.2.1,value.2.2.2]
  left_inv value := by funext index; fin_cases index <;> rfl
  right_inv _ := rfl
def array4 {A : Type} (codec : Codec A) : Codec (Fin 4 → A) :=
  transport (product codec (product codec (product codec codec))) arrayFields.symm

def backendFields : Backend ≃ Fin 5 where
  toFun value :=
    match value with
    | .brakedown => 0
    | .polyfrim => 1
    | .fragmentedPipfri => 2
    | .polyfrimDictionary => 3
    | .fragmentedPipfriVirtual => 4
  invFun value := (![.brakedown,.polyfrim,.fragmentedPipfri,.polyfrimDictionary,.fragmentedPipfriVirtual] : Fin 5 → Backend) value
  left_inv value := by cases value <;> rfl
  right_inv value := by fin_cases value <;> rfl
def ordinal : Codec (Fin 5) where
  encode := fun value => bitsCodec.encode ⟨value.val,value.isLt.trans_le (by decide)⟩
  read := fun bytes => (bitsCodec.read bytes).bind (fun pair =>
    if fits : pair.1.val < 5 then some (⟨pair.1.val,fits⟩,pair.2) else none)
  read_encode := by
    intro value suffix
    rw [bitsCodec.read_encode]
    simp only [Option.bind_some,dite_eq_left value.isLt]
def backendCodec : Codec Backend := transport ordinal backendFields.symm

def roleFields : RoleDescription ≃ (Usize × Usize × Usize × Option Usize × Option Usize) where
  toFun value := (value.numVariables,value.width,value.queries,value.leftVariables,value.blockWidth)
  invFun value := ⟨value.1,value.2.1,value.2.2.1,value.2.2.2.1,value.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
def roleCodec : Codec RoleDescription := transport
  (product usize (product usize (product usize (product (optional usize) (optional usize))))) roleFields.symm
def specificationFields : Specification ≃ (Backend × (Fin 4 → RoleDescription) × Usize × Option Usize) where
  toFun value := (value.backend,value.roles,value.blowup,value.fragmentVariables)
  invFun value := ⟨value.1,value.2.1,value.2.2.1,value.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
def specificationCodec : Codec Specification := transport
  (product backendCodec (product (array4 roleCodec) (product usize (optional usize)))) specificationFields.symm

structure Profile where
  version : Bits
  specification : Specification
  prime : Vector Byte
  extensionDegree : Usize
  basisProducts : Vector Wide
  merkleSuite : Vector Byte
  transcriptSuite : Vector Byte

def profileFields : Profile ≃ (Bits × Specification × Vector Byte × Usize × Vector Wide × Vector Byte × Vector Byte) where
  toFun value := (value.version,value.specification,value.prime,value.extensionDegree,value.basisProducts,value.merkleSuite,value.transcriptSuite)
  invFun value := ⟨value.1,value.2.1,value.2.2.1,value.2.2.2.1,value.2.2.2.2.1,value.2.2.2.2.2.1,value.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
def profileCodec : Codec Profile := transport
  (product bitsCodec (product specificationCodec (product NativeByteCodec.bytes
    (product usize (product (vector wideCodec) (product NativeByteCodec.bytes NativeByteCodec.bytes)))))) profileFields.symm

theorem profile_prefix (profile : Profile) (suffix : Input) :
    profileCodec.read (profileCodec.encode profile ++ suffix) = some (profile,suffix) := profileCodec.read_encode _ _
theorem profile_injective : Function.Injective profileCodec.encode := profileCodec.encode_injective
theorem array_encode {A : Type} (codec : Codec A) (values : Fin 4 → A) :
    (array4 codec).encode values = codec.encode (values 0) ++ (codec.encode (values 1) ++
      (codec.encode (values 2) ++ codec.encode (values 3))) := rfl
theorem wide_narrow (value : Usize) : wideCodec.encode (widen value) = usize.encode value := by
  simp only [wideCodec,wideEncode,widen,dite_eq_left value.isLt]

end FormalProof4FHE.HasteBoots.NativeGoldProfileWire
