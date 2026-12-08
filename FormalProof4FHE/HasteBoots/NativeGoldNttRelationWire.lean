module
public import FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram
public import FormalProof4FHE.HasteBoots.NativeGoldPbsParameters
@[expose] public section

/-! Protocol-12 canonical NTT shape, raw proof fields and source binding.
The shape constructor calls the retained table backend; each binding loads
its plan root and recomputes both original parameter contexts in order.
This functional source model does not establish the Rust/cache refinement. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire
open NativeUsizeMessage (Usize)
open NativePrefixCodec (Codec Vector product transport usize)
open NativeGoldBlockCode (Stored Tables)
open NativeBrakedownContext (Parameters)
open NativeSharedLookupParent (Oracle)
open NativeLookupRequestWire (Table)
open NativeGoldBatchOpening (Opening)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript)
open InputIndexedOracle (Input World)
open OracleProgram (Program bind run)

structure Shape where
  polynomialSize : Usize
  width : Usize
  numPolynomials : Usize
  deriving DecidableEq

def shapeEquiv : (Usize × Usize × Usize) ≃ Shape where
  toFun := fun x => ⟨x.1,x.2.1,x.2.2⟩
  invFun := fun x => (x.polynomialSize,x.width,x.numPolynomials)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
def shapeCodec : Codec Shape := transport (product usize (product usize usize)) shapeEquiv
def log (n : ℕ) : ℕ := n.size-1
def powerOfTwo (n : ℕ) : Bool := decide (n ≠ 0 ∧ n = 2^(log n))
def coefficientVariables (shape : Shape) : ℕ := log (shape.polynomialSize.val/shape.width.val)
def rowVariables (shape : Shape) : ℕ := log shape.numPolynomials.val
def validate (shape : Shape) (pp : Parameters Stored) : Bool :=
  decide (pp.width = shape.width) && powerOfTwo shape.width.val && powerOfTwo shape.polynomialSize.val &&
    decide (shape.width.val ≤ shape.polynomialSize.val) && powerOfTwo shape.numPolynomials.val &&
    decide (pp.numVariables.val = coefficientVariables shape+rowVariables shape)

def construct (tables : Tables) (pp : Parameters Stored) (n : Usize) : Option Shape :=
  if powerOfTwo pp.width.val && powerOfTwo n.val && decide (pp.width.val ≤ n.val) then
    if pp.numVariables.val < 64 then
      let length := 2^pp.numVariables.val*pp.width.val
      if length < 2^64 ∧ n.val ≤ length ∧ length%n.val = 0 then
        if count : length/n.val < 2^64 then
          if tables.generate (log n.val) then
            if tables.initTable (log n.val) then some ⟨n,pp.width,⟨length/n.val,count⟩⟩ else none
          else none
        else none
      else none
    else none
  else none

structure Proof where
  coefficients : Table
  evaluations : Table
  coefficientOpening : Opening
  evaluationOpening : Opening

def proofEquiv : (Table × Table × Opening × Opening) ≃ Proof where
  toFun := fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩
  invFun := fun x => (x.coefficients,x.evaluations,x.coefficientOpening,x.evaluationOpening)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
def proofCodec : Codec Proof := transport
  (product NativeLookupRequestWire.tableCodec (product NativeLookupRequestWire.tableCodec
    (product NativeGoldBatchOpening.codec NativeGoldBatchOpening.codec))) proofEquiv

/-- The complete NTT child serializer emits both folded tables and
both authenticated batch openings in wire order. -/
def proofChunks (proof : Proof) : List Input :=
  NativeLookupRequestWire.tableWordChunks proof.coefficients ++
    NativeLookupRequestWire.tableWordChunks proof.evaluations ++
    NativeGoldBatchOpening.openingChunks proof.coefficientOpening ++
    NativeGoldBatchOpening.openingChunks proof.evaluationOpening

theorem proof_serialized_chunks (proof : Proof) :
    (proofChunks proof).flatten = proofCodec.encode proof := by
  simp only [proofChunks, List.flatten_append, NativeLookupRequestWire.table_word_chunks_encode,
    NativeGoldBatchOpening.opening_serialized_chunks, List.append_assoc]
  rfl

def payload (shape : Shape) (root : NativeGoldSolinas.Word) (contexts : Digest × Digest)
    (co ev : Oracle Stored) : Input :=
  NativeByteCodec.bytes.encode NativeBrakedownContext.modulus ++
    (shapeCodec.encode shape ++ (NativeFieldWire.gold (NativeGoldSolinas.raw root) ++
      (List.ofFn contexts.1 ++ (List.ofFn contexts.2 ++ (List.ofFn co.root ++ List.ofFn ev.root)))))
def append (parent : Transcript) (shape : Shape) (root : NativeGoldSolinas.Word) (contexts : Digest × Digest)
    (co ev : Oracle Stored) : Transcript :=
  NativeTranscript.appendBytes parent (NativeTranscript.utf8 "packed tensor NTT v2") (payload shape root contexts co ev)
def folded (parent : Transcript) (proof : Proof) : Transcript :=
  NativeTranscript.appendBytes parent (NativeTranscript.utf8 "packed NTT folded polynomials")
    (NativeLookupRequestWire.tableCodec.encode proof.coefficients ++ NativeLookupRequestWire.tableCodec.encode proof.evaluations)

structure Bound where
  root : NativeGoldSolinas.Word
  contexts : Digest × Digest
  parent : Transcript

def binding (tables : Tables) (parent : Transcript) (shape : Shape) (co ev : Oracle Stored) : Program (Option Bound) :=
  if validate shape co.parameters && validate shape ev.parameters then
    match tables.load (log shape.polynomialSize.val) with
    | none => .pure none
    | some root => bind (NativeBrakedownContext.context NativeGoldBlockCode.description.row co.parameters) (fun first => match first with
        | none => .pure none
        | some first => bind (NativeBrakedownContext.context NativeGoldBlockCode.description.row ev.parameters) (fun second => match second with
            | none => .pure none
            | some second => .pure (some ⟨root,(first,second),append parent shape root (first,second) co ev⟩)))
  else .pure none

theorem shape_encode (shape : Shape) : shapeCodec.encode shape = NativeUsizeMessage.encode shape.polynomialSize ++
    (NativeUsizeMessage.encode shape.width ++ NativeUsizeMessage.encode shape.numPolynomials) := rfl
theorem proof_prefix (proof : Proof) (suffix : Input) :
    proofCodec.read (proofCodec.encode proof ++ suffix) = some (proof,suffix) := proofCodec.read_encode _ _
theorem shape_prefix (shape : Shape) (suffix : Input) :
    shapeCodec.read (shapeCodec.encode shape ++ suffix) = some (shape,suffix) := shapeCodec.read_encode _ _

theorem construct_spec (tables : Tables) (pp : Parameters Stored) (n : Usize) (shape : Shape)
    (computed : construct tables pp n = some shape) :
    shape.polynomialSize = n ∧ shape.width = pp.width ∧
      shape.numPolynomials.val = 2^pp.numVariables.val*pp.width.val/n.val ∧
      tables.generate (log n.val) = true ∧ tables.initTable (log n.val) = true := by
  unfold construct at computed
  dsimp only at computed
  split at computed
  · split at computed
    · split at computed
      · split at computed
        · split at computed
          · split at computed
            · cases Option.some.inj computed
              exact ⟨rfl,rfl,rfl,‹tables.generate (log n.val) = true›,‹tables.initTable (log n.val) = true›⟩
            · contradiction
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

theorem binding_origin (tables : Tables) (parent : Transcript) (shape : Shape) (co ev : Oracle Stored)
    (world : World) (out : Bound) (computed : (run (binding tables parent shape co ev) world).run.1 = some out) :
    validate shape co.parameters = true ∧ validate shape ev.parameters = true ∧
      tables.load (log shape.polynomialSize.val) = some out.root ∧
      (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row co.parameters) world).run.1 = some out.contexts.1 ∧
      (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row ev.parameters) world).run.1 = some out.contexts.2 ∧
      out.parent = append parent shape out.root out.contexts co ev := by
  unfold binding at computed
  split at computed
  · rename_i valid
    cases loaded : tables.load (log shape.polynomialSize.val) with
    | none => simp only [loaded,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
    | some root =>
        simp only [loaded,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
        cases firstAt : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row co.parameters) world).run.1 with
        | none => simp only [firstAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
        | some first =>
            simp only [firstAt,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
            cases secondAt : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row ev.parameters) world).run.1 with
            | none => simp only [secondAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
            | some second =>
                simp only [secondAt,run,CanonicalTranscriptSampler.run_pure] at computed
                cases Option.some.inj computed
                have checks : validate shape co.parameters = true ∧ validate shape ev.parameters = true := by
                  simpa only [Bool.and_eq_true] using valid
                exact ⟨checks.1,checks.2,rfl,rfl,rfl,rfl⟩
  · cases computed

end FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire
