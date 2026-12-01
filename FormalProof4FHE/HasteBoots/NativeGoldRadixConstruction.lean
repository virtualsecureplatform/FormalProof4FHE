module
public import FormalProof4FHE.HasteBoots.NativeGoldRadixBinding
public import FormalProof4FHE.HasteBoots.RadixLookupSources
@[expose] public section

/-! Native reconstruction coefficients, comparison tables and ordered source
registries are constructed from the actual radix configuration and borrow
roots. Powers use repeated native multiplication. No source slot, endpoint,
transition table or relation is supplied as an independent certificate. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction
open NativeGoldRadixBinding (Config Input Bound count)
open NativeUsizeMessage (Usize)
open NativePrefixCodec (Vector)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks goldilocksModulus)
open NativeGoldBlockCode (Stored)
open NativeSharedLookupParent (Oracle)
open NativeLookupRequestWire (Row Table Request)
open NativeGoldLinearWire (Relation Relations)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript)

def power (radix : GoldWord) : ℕ → GoldWord
  | 0 => 1
  | index+1 => NativeGoldArithmetic.mul (power radix index) radix
def index (value : ℕ) : Option Usize := NativeGoldPbsValidation.checked value
def term (config : Config) (i : ℕ) : Option (GoldWord × Usize) :=
  (index (i+1)).map (fun source => (power (NativePrimeRequest.goldWord (NativeGoldPbsDigits.radix config.bits)) i,source))
def termsFrom (radix : GoldWord) : ℕ → ℕ → GoldWord → Option (List (GoldWord × Usize))
  | 0,_,_ => some []
  | count+1,position,power => (index (position+1)).bind (fun source =>
      (termsFrom radix count (position+1) (NativeGoldArithmetic.mul power radix)).map (fun rest => (power,source)::rest))
def fieldTerms (radix : Goldilocks) : ℕ → ℕ → Goldilocks → List (Goldilocks × ℕ)
  | 0,_,_ => []
  | count+1,position,power => (power,position+1)::fieldTerms radix count (position+1) (power*radix)
def relations (config : Config) : Option Relations :=
  (count config).bind (fun digits =>
    (termsFrom (NativePrimeRequest.goldWord (NativeGoldPbsDigits.radix config.bits)) digits.val 0 1).bind (fun terms =>
      (NativeGoldNttRelationData.vector ((NativeGoldArithmetic.neg 1,0)::terms)).bind (fun reconstruction =>
        (index (digits.val+1)).bind (fun first => (index (2*digits.val+1)).map (fun last =>
          ⟨[reconstruction,⟨[(1,first)],by change 1 < 2^64; decide⟩,
            ⟨[(1,last)],by change 1 < 2^64; decide⟩],by change 3 < 2^64; decide⟩)))))

def modulusDigit (config : Config) (limb : ℕ) : ℕ :=
  (Nat.iterate (fun value => value/NativeGoldPbsDigits.radix config.bits) limb (goldilocksModulus-1))%NativeGoldPbsDigits.radix config.bits
def row (bound digit incoming : ℕ) : Row :=
  ⟨[NativePrimeRequest.goldWord digit,NativePrimeRequest.goldWord incoming,
    if bound < digit+incoming then 1 else 0],by change 3 < 2^64; decide⟩
def tableRows (config : Config) (limb : ℕ) : List Row :=
  let bound := modulusDigit config limb
  (List.range (NativeGoldPbsDigits.radix config.bits)).flatMap (fun digit =>
    [row bound digit 0,row bound digit 1])
def comparisonTable (config : Config) (limb : ℕ) : Option Table :=
  (count config).bind (fun digits => if limb < digits.val then NativeGoldNttRelationData.vector (tableRows config limb) else none)
def request (config : Config) (digits limb : ℕ) : Option Request :=
  (comparisonTable config limb).bind (fun table =>
    if NativeTupleLookupConfig.valid config.logicalLength config.repetitions.val table.values then
      (index limb).bind (fun digit => (index (digits+limb)).bind (fun incoming =>
      (index (digits+limb+1)).map (fun outgoing =>
        ⟨⟨config.logicalLength,table,config.repetitions⟩,
          ⟨[digit,incoming,outgoing],by change 3 < 2^64; decide⟩⟩)))
    else none)
def requests (config : Config) : Option (Vector Request) :=
  (count config).bind (fun digits => ((List.range digits.val).mapM (request config digits.val)).bind NativeGoldNttRelationData.vector)

def borrowFrame (parent : Transcript) (roots : Vector Digest) : Transcript :=
  NativeTranscript.appendBytes parent (NativeTranscript.utf8 "packed canonical decomposition borrow roots")
    ((NativePrefixCodec.vector NativeByteCodec.digest).encode roots)
structure Assembly where
  borrows : Vector (Oracle Stored)
  linear : Vector (Oracle Stored)
  registry : Vector (Oracle Stored)
  parent : Transcript
def assemble (input : Input) (bound : Bound) (roots : Vector Digest) : Option Assembly :=
  if roots.val.length = bound.geometry.digits.val+1 then
    let borrows := NativeGoldPbsParameters.publicSources input.borrow roots
    (NativeGoldNttRelationData.vector (input.source::(input.digits.val++borrows.val))).bind (fun linear =>
      (NativeGoldNttRelationData.vector (input.digits.val++borrows.val)).map (fun registry =>
        ⟨borrows,linear,registry,borrowFrame bound.parent roots⟩))
  else none

theorem power_value (radix : GoldWord) (i : ℕ) : goldValue (power radix i) = goldValue radix^i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [power,NativeGoldArithmetic.mul_value,ih,pow_succ]
theorem termsFrom_value (radix : GoldWord) (count position : ℕ) (power : GoldWord) (out : List (GoldWord × Usize))
    (computed : termsFrom radix count position power = some out) :
    out.map (fun term => (goldValue term.1,term.2.val)) = fieldTerms (goldValue radix) count position (goldValue power) := by
  induction count generalizing position power out with
  | zero => cases Option.some.inj computed; rfl
  | succ count ih =>
      obtain ⟨source,sourceAt,rest⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨tail,tailAt,same⟩ := Option.map_eq_some_iff.mp rest
      cases same
      have sourceVal := NativeGoldPbsValidation.checked_spec _ _ sourceAt
      simp only [List.map_cons,fieldTerms,sourceVal]
      rw [ih _ _ _ tailAt,NativeGoldArithmetic.mul_value]
theorem fieldTerms_power (radix power : Goldilocks) (count position : ℕ) :
    fieldTerms radix count position power = List.ofFn (fun i : Fin count => (power*radix^i.val,position+i.val+1)) := by
  induction count generalizing position power with
  | zero => rfl
  | succ count ih =>
      rw [fieldTerms,List.ofFn_succ,ih]
      simp only [Fin.val_zero,pow_zero,mul_one,Nat.add_zero,Fin.val_succ]
      congr 1
      apply congrArg List.ofFn
      funext i
      apply Prod.ext
      · simp only [pow_succ]
        ac_rfl
      · omega
theorem row_value (bound digit incoming : ℕ) (digitSmall : digit < goldilocksModulus) (incomingSmall : incoming < goldilocksModulus) :
    (row bound digit incoming).val.map goldValue =
      [(digit : Goldilocks),(incoming : Goldilocks),if bound < digit+incoming then 1 else 0] := by
  simp only [row,List.map_cons,List.map_nil,NativeFieldRepresentation.goldValue,NativePrimeRequest.goldWord_exact _ digitSmall,
    NativePrimeRequest.goldWord_exact _ incomingSmall]
  split <;> rfl
theorem tableRows_length (config : Config) (limb : ℕ) : (tableRows config limb).length = 2*NativeGoldPbsDigits.radix config.bits := by
  simp [tableRows,List.length_flatMap,Nat.mul_comm]
theorem comparisonTable_spec (config : Config) (limb : ℕ) (table : Table) (computed : comparisonTable config limb = some table) :
    ∃ digits, count config = some digits ∧ limb < digits.val ∧ table.val = tableRows config limb := by
  obtain ⟨digits,countAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  split at rest
  · exact ⟨digits,countAt,‹limb < digits.val›,NativeGoldNttRelationData.vector_spec _ _ rest⟩
  · cases rest
theorem requests_spec (config : Config) (out : Vector Request) (computed : requests config = some out) :
    ∃ digits, count config = some digits ∧ out.val.length = digits.val ∧
      List.Forall₂ (fun limb job => request config digits.val limb = some job) (List.range digits.val) out.val := by
  obtain ⟨digits,countAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨entries,entriesAt,packed⟩ := Option.bind_eq_some_iff.mp rest
  have same := NativeGoldNttRelationData.vector_spec _ _ packed
  have related := NativeGoldNttRelationData.mapM_related _ _ _ entriesAt
  refine ⟨digits,countAt,?_,?_⟩
  · rw [same]
    simpa only [List.length_range] using related.length_eq.symm
  · rw [same]
    exact related
theorem assemble_spec (input : Input) (bound : Bound) (roots : Vector Digest) (out : Assembly)
    (computed : assemble input bound roots = some out) :
    roots.val.length = bound.geometry.digits.val+1 ∧ out.borrows = NativeGoldPbsParameters.publicSources input.borrow roots ∧
      out.linear.val = input.source::(input.digits.val++out.borrows.val) ∧
      out.registry.val = input.digits.val++out.borrows.val ∧ out.parent = borrowFrame bound.parent roots := by
  unfold assemble at computed
  split at computed
  · rename_i counts
    obtain ⟨linear,linearAt,rest⟩ := Option.bind_eq_some_iff.mp computed
    obtain ⟨registry,registryAt,same⟩ := Option.map_eq_some_iff.mp rest
    cases same
    exact ⟨counts,rfl,NativeGoldNttRelationData.vector_spec _ _ linearAt,NativeGoldNttRelationData.vector_spec _ _ registryAt,rfl⟩
  · cases computed

end FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction
