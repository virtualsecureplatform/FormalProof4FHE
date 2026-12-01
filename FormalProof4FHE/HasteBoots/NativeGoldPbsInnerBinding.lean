module
public import FormalProof4FHE.HasteBoots.NativeGoldPbsValidation
public import FormalProof4FHE.HasteBoots.NativeCanonicalLookupWire
import all Init.Data.String.Defs
@[expose] public section

/-! Classical mode's actual `bind_inner`: revalidate trusted roles/setup,
check source/endpoint counts, compute all seventeen contexts, then append
the complete version-12 tuple. The incoming profile parent and earlier
public-input computations are outside this subroutine's boundary. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding
open NativeGoldPbsSetupWire (Setup Statement Sources setupCodec statementCodec sourceCodec rootsCodec bitsCodec)
open NativeGoldPbsParameters (Roles)
open NativeGoldPbsValidation (decomposition)
open NativePrefixCodec (Codec Vector product)
open NativeRootMessage (Digest)
open NativeUsizeMessage (Usize)
open NativeTranscript (Transcript)
open InputIndexedOracle (Input World)
open OracleProgram (Program bind run)

abbrev Message := Setup × Vector Digest × Statement × Sources
def messageCodec : Codec Message := product setupCodec (product rootsCodec (product statementCodec sourceCodec))
def label : Input := NativeTranscript.utf8 "HasteBoots complete classical-profile binary NAND PBS v12"
def payload (message : Message) : Input :=
  bitsCodec.encode 12 ++ (NativeUsizeMessage.encode 3 ++ messageCodec.encode message)
def append (parent : Transcript) (setup : Setup) (statement : Statement) (sources : Sources) (contexts : Vector Digest) : Transcript :=
  NativeTranscript.appendBytes parent label (payload (setup,contexts,statement,sources))

def counts (setup : Setup) (sources : Sources) (digits : Usize) : Bool :=
  decide (sources.coefficients.val.length = 2*digits.val+1) && decide (sources.evaluations.val.length = 2*digits.val+1) &&
    decide (sources.inputs.val.length = 2) && decide (sources.accumulators.val.length = 4) &&
    decide (sources.finalAccumulator.val.length = 2*setup.config.n.val)

structure Output where
  parent : Transcript
  contexts : Vector Digest

def start (pp : Roles) (setup : Setup) (statement : Statement) (sources : Sources) (parent : Transcript) : Program (Option Output) :=
  bind (NativeGoldPbsValidation.validate pp setup) (fun valid => if valid then
    match decomposition setup.config with
    | none => .pure none
    | some (_,digits) => if counts setup sources digits then
        bind (NativeGoldPbsParameters.contexts pp) (fun contexts => .pure (contexts.map (fun contexts =>
          ⟨append parent setup statement sources contexts,contexts⟩)))
      else .pure none
    else .pure none)

theorem payload_injective : Function.Injective payload := by
  intro left right same
  exact messageCodec.encode_injective (List.append_cancel_left (List.append_cancel_left same))

theorem append_input (parent : Transcript) (setup : Setup) (statement : Statement) (sources : Sources) (contexts : Vector Digest) :
    (append parent setup statement sources contexts).input =
      parent.input ++ TranscriptFrame.encode ⟨1,label,payload (setup,contexts,statement,sources)⟩ := rfl

theorem start_origin (pp : Roles) (setup : Setup) (statement : Statement) (sources : Sources) (parent : Transcript)
    (world : World) (output : Output)
    (computed : (run (start pp setup statement sources parent) world).run.1 = some output) :
    (run (NativeGoldPbsValidation.validate pp setup) world).run.1 = true ∧
      (∃ length digits, decomposition setup.config = some (length,digits) ∧ counts setup sources digits = true) ∧
      (run (NativeGoldPbsParameters.contexts pp) world).run.1 = some output.contexts ∧
      output.parent = append parent setup statement sources output.contexts := by
  simp only [start,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  cases valid : (run (NativeGoldPbsValidation.validate pp setup) world).run.1 with
  | false => simp only [valid,Bool.false_eq_true,ite_false,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | true =>
      simp only [valid,ite_true] at computed
      cases decomposed : decomposition setup.config with
      | none => simp only [decomposed,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
      | some pair =>
          rcases pair with ⟨length,digits⟩
          simp only [decomposed] at computed
          split at computed
          · rename_i checked
            simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at computed
            obtain ⟨contexts,contextAt,same⟩ := Option.map_eq_some_iff.mp computed
            cases same
            exact ⟨rfl,⟨length,digits,rfl,checked⟩,contextAt,rfl⟩
          · cases computed

theorem initialized (pp : Roles) (setup : Setup) (statement : Statement) (sources : Sources) (parent : Transcript)
    (world : World) (output : Output)
    (computed : (run (start pp setup statement sources parent) world).run.1 = some output) :
    output.contexts.val.length = 17 ∧
      List.Forall₂ (fun parameter digest =>
        (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameter) world).run.1 = some digest)
        (List.ofFn pp) output.contexts.val ∧
      output.parent.input = parent.input ++ TranscriptFrame.encode ⟨1,label,payload (setup,output.contexts,statement,sources)⟩ := by
  have origin := start_origin pp setup statement sources parent world output computed
  have contexts := NativeGoldPbsParameters.contexts_origin pp world output.contexts origin.2.2.1
  rw [origin.2.2.2]
  exact ⟨contexts.1,contexts.2,rfl⟩

theorem same_frame (parent : Transcript) (left right : Message)
    (leftFits : (payload left).length < TranscriptFrame.lengthLimit)
    (rightFits : (payload right).length < TranscriptFrame.lengthLimit)
    (same : (NativeTranscript.appendBytes parent label (payload left)).input =
      (NativeTranscript.appendBytes parent label (payload right)).input) : left = right :=
  payload_injective (NativeCanonicalLookupWire.append_injective parent label _ _ (by decide +kernel) leftFits rightFits same)

end FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding
