module
public import FormalProof4FHE.HasteBoots.NativeGoldPbsDigits
public import FormalProof4FHE.HasteBoots.NativeByteCodec
public import FormalProof4FHE.HasteBoots.NativeFieldRepresentation
@[expose] public section

/-! Original serde field order for the trusted complete-PBS setup, public
ciphertexts and retained raw source roots. These are typed transcript codecs,
not an adversarial proof decoder or a key-preprocessing security theorem. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire
open NativeUsizeMessage (Usize)
open NativeGoldPbsDigits (Bits)
open NativePrefixCodec (Codec Vector product vector transport usize)
open NativeRootMessage (Digest)
open NativeFieldRepresentation (GoldWord)
open InputIndexedOracle (Input)

def bitsWord (bits : Bits) : Usize := ⟨bits.val,bits.isLt.trans_le (by decide)⟩
def bitsCodec : Codec Bits where
  encode := fun bits => usize.encode (bitsWord bits)
  read := fun bytes => (usize.read bytes).bind (fun pair =>
    if fits : pair.1.val < 2^32 then some (⟨pair.1.val,fits⟩,pair.2) else none)
  read_encode := by
    intro bits suffix
    rw [usize.read_encode]
    simp only [Option.bind_some,bitsWord,dite_eq_left bits.isLt]

structure Config where
  n : Usize
  lwe : Usize
  brBits : Bits
  ksBits : Bits
  lutStep : Usize
  repetitions : Usize
  deriving DecidableEq
structure SwitchingConfig where
  n : Usize
  lwe : Usize
  bits : Bits
  repetitions : Usize
  deriving DecidableEq
structure BinaryKey where
  roots : Vector Digest
  context : Digest
  polynomialSize : Usize
  rounds : Usize
  basisBits : Bits
  deriving DecidableEq
structure SwitchingKey where
  config : SwitchingConfig
  context : Digest
  roots : Vector Digest
  deriving DecidableEq
structure Setup where
  config : Config
  br : BinaryKey
  ks : SwitchingKey
  deriving DecidableEq
structure Statement where
  leftA : Vector GoldWord
  leftB : GoldWord
  rightA : Vector GoldWord
  rightB : GoldWord
  outputA : Vector GoldWord
  outputB : GoldWord
  deriving DecidableEq
structure Sources where
  coefficients : Vector Digest
  evaluations : Vector Digest
  inputs : Vector Digest
  accumulators : Vector Digest
  finalAccumulator : Vector GoldWord
  deriving DecidableEq

def configFields : Config ≃ (Usize × Usize × Bits × Bits × Usize × Usize) where
  toFun value := (value.n,value.lwe,value.brBits,value.ksBits,value.lutStep,value.repetitions)
  invFun value := ⟨value.1,value.2.1,value.2.2.1,value.2.2.2.1,value.2.2.2.2.1,value.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
def configCodec : Codec Config := transport
  (product usize (product usize (product bitsCodec (product bitsCodec (product usize usize))))) configFields.symm

def switchingFields : SwitchingConfig ≃ (Usize × Usize × Bits × Usize) where
  toFun value := (value.n,value.lwe,value.bits,value.repetitions)
  invFun value := ⟨value.1,value.2.1,value.2.2.1,value.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
def switchingCodec : Codec SwitchingConfig := transport
  (product usize (product usize (product bitsCodec usize))) switchingFields.symm

def rootsCodec : Codec (Vector Digest) := vector NativeByteCodec.digest
def wordsCodec : Codec (Vector GoldWord) := vector usize

def binaryFields : BinaryKey ≃ (Vector Digest × Digest × Usize × Usize × Bits) where
  toFun value := (value.roots,value.context,value.polynomialSize,value.rounds,value.basisBits)
  invFun value := ⟨value.1,value.2.1,value.2.2.1,value.2.2.2.1,value.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
def binaryCodec : Codec BinaryKey := transport
  (product rootsCodec (product NativeByteCodec.digest (product usize (product usize bitsCodec)))) binaryFields.symm

def keyFields : SwitchingKey ≃ (SwitchingConfig × Digest × Vector Digest) where
  toFun value := (value.config,value.context,value.roots)
  invFun value := ⟨value.1,value.2.1,value.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
def keyCodec : Codec SwitchingKey := transport
  (product switchingCodec (product NativeByteCodec.digest rootsCodec)) keyFields.symm

def setupFields : Setup ≃ (Config × BinaryKey × SwitchingKey) where
  toFun value := (value.config,value.br,value.ks)
  invFun value := ⟨value.1,value.2.1,value.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
def setupCodec : Codec Setup := transport (product configCodec (product binaryCodec keyCodec)) setupFields.symm

def statementFields : Statement ≃ (Vector GoldWord × GoldWord × Vector GoldWord × GoldWord × Vector GoldWord × GoldWord) where
  toFun value := (value.leftA,value.leftB,value.rightA,value.rightB,value.outputA,value.outputB)
  invFun value := ⟨value.1,value.2.1,value.2.2.1,value.2.2.2.1,value.2.2.2.2.1,value.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
def statementCodec : Codec Statement := transport
  (product wordsCodec (product usize (product wordsCodec (product usize (product wordsCodec usize))))) statementFields.symm

def sourceFields : Sources ≃ (Vector Digest × Vector Digest × Vector Digest × Vector Digest × Vector GoldWord) where
  toFun value := (value.coefficients,value.evaluations,value.inputs,value.accumulators,value.finalAccumulator)
  invFun value := ⟨value.1,value.2.1,value.2.2.1,value.2.2.2.1,value.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
def sourceCodec : Codec Sources := transport
  (product rootsCodec (product rootsCodec (product rootsCodec (product rootsCodec wordsCodec)))) sourceFields.symm

theorem setup_prefix (setup : Setup) (suffix : Input) :
    setupCodec.read (setupCodec.encode setup ++ suffix) = some (setup,suffix) := setupCodec.read_encode _ _
theorem setup_injective : Function.Injective setupCodec.encode := setupCodec.encode_injective
theorem statement_prefix (statement : Statement) (suffix : Input) :
    statementCodec.read (statementCodec.encode statement ++ suffix) = some (statement,suffix) := statementCodec.read_encode _ _
theorem statement_injective : Function.Injective statementCodec.encode := statementCodec.encode_injective
theorem source_prefix (sources : Sources) (suffix : Input) :
    sourceCodec.read (sourceCodec.encode sources ++ suffix) = some (sources,suffix) := sourceCodec.read_encode _ _
theorem source_injective : Function.Injective sourceCodec.encode := sourceCodec.encode_injective
theorem config_encode (config : Config) : configCodec.encode config =
    usize.encode config.n ++ (usize.encode config.lwe ++ (bitsCodec.encode config.brBits ++
      (bitsCodec.encode config.ksBits ++ (usize.encode config.lutStep ++ usize.encode config.repetitions)))) := rfl
theorem setup_encode (setup : Setup) : setupCodec.encode setup =
    configCodec.encode setup.config ++ (binaryCodec.encode setup.br ++ keyCodec.encode setup.ks) := rfl
theorem statement_encode (statement : Statement) : statementCodec.encode statement =
    wordsCodec.encode statement.leftA ++ (usize.encode statement.leftB ++
      (wordsCodec.encode statement.rightA ++ (usize.encode statement.rightB ++
        (wordsCodec.encode statement.outputA ++ usize.encode statement.outputB)))) := rfl

end FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire
