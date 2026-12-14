module
public import FormalProof4FHE.HasteBoots.WhirSeedOrder
public import FormalProof4FHE.HasteBoots.NativeForkAncestry
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAuxFork
open InputIndexedOracle NativeTranscript
open NativeUsizeMessage (Usize)
open NativePrefixCodec (usize product)
open NativeRootMessage (Digest)
open NativeForkAncestry (seedInput seedFrames seedInput_parsed identity_header)
open NativeChildSeedView (seededFrames HasHeader)
open TranscriptFrame (Frame Valid encodeMany)
open WhirSharedMachine (shared history seen exposed)
open WhirMerkleCache (cache cache_eq)
open WhirStoppedCache (frozenCache)
open WhirSeedOrder (Ordered recover risk)
open NativeFields (goldilocksModulus)
open scoped Classical
noncomputable section

def finishTag := utf8 "HasteBoots AuxZkBatch finish v1"
def label := utf8 "HasteBoots AuxZkBatch classical child v1"
def context := utf8 "AuxZkBatch"

/-- Rust tuple order is m_pad, cursor, gate count, aux, BR, KS, gate_c. -/
abbrev Finish := Usize × Usize × Usize × Digest × Digest × Digest × Digest
def codec :=
  let d := NativeByteCodec.digest
  product usize (product usize (product usize (product d (product d (product d d)))))

def finish (a : Finish) : Frame := ⟨1,finishTag,codec.encode a⟩

theorem finish_valid (a : Finish) : Valid (finish a) := by
  refine ⟨by change finishTag.length < _; decide +kernel,?_⟩
  change (codec.encode a).length < _
  simp only [codec,product,usize,NativeByteCodec.digest_encode,List.length_append,List.length_ofFn]
  have h := NativeUsizeMessage.encode_length a.1
  have i := NativeUsizeMessage.encode_length a.2.1
  have j := NativeUsizeMessage.encode_length a.2.2.1
  unfold TranscriptFrame.lengthLimit
  omega

structure Parent where
  prior : List Frame
  valid : ∀ f ∈ prior, Valid f
  fields : Finish

variable (pr : Digest) (p : Parent)
def parent := appendBytes ⟨encodeMany p.prior,pr⟩ finishTag (codec.encode p.fields)
def key := seedInput (parent pr p) label context

theorem concat (a b : List Frame) : encodeMany (a ++ b) = encodeMany a ++ encodeMany b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,encodeMany,ih,List.append_assoc]

theorem parsed : NativeParentInputView.parseParent (key pr p) =
    some (seedFrames (p.prior ++ [finish p.fields]) label context) := by
  apply seedInput_parsed
  · rw [concat]
    simp only [encodeMany,List.append_nil]
    rfl
  · intro f hf
    rcases List.mem_append.mp hf with h|h
    · exact p.valid f h
    · rw [List.mem_singleton.mp h]
      exact finish_valid _
  · decide +kernel
  · decide +kernel

theorem injective : Function.Injective (key pr) := by
  intro a b eq
  have h := congrArg NativeParentInputView.parseParent eq
  rw [parsed,parsed] at h
  unfold seedFrames at h
  have e := List.append_cancel_right (Option.some.inj h)
  have same := List.append_inj e (by
    have l := congrArg List.length e
    simp only [List.length_append,List.length_singleton] at l
    omega)
  have frame := List.cons.inj same.2 |>.1
  have fields : a.fields = b.fields := codec.encode_injective (congrArg Frame.message frame)
  cases a
  cases b
  congr 1
  exact same.1

def decode (x : Input) : Option Parent :=
  if h : ∃ a, key pr a = x then some h.choose else none

theorem decoded : decode pr (key pr p) = some p := by
  have h : ∃ a, key pr a = key pr p := ⟨p,rfl⟩
  rw [decode,dite_eq_left h,injective pr h.choose_spec]

def header (d : Digest) := encodeMany (seededFrames pr label context d)
def read (x : Input) : Digest :=
  (NativeChildSeedView.quote (x.take (header pr (fun _ => 0)).length)).getD (fun _ => 0)

theorem quoted (d : Digest) (extra : Input) : read pr (header pr d ++ extra) = d := by
  have size : (header pr (fun _ => 0)).length = (header pr d).length := by
    simp only [header,seededFrames,encodeMany,List.length_append,TranscriptFrame.encode_length,
      List.length_ofFn]
  have h := NativeChildSeedView.quote_complete pr label context d [] (by
    rw [List.append_nil]
    exact NativeChildSeedView.seededFrames_valid pr label context d (by decide +kernel) (by decide +kernel))
  rw [List.append_nil] at h
  rw [read,size,List.take_left,header,h,Option.getD_some]

def fork := TypedTranscriptChild.forkCore goldilocksModulus 4 7 (parent pr p) label context

variable (u : World)
def child := (TypedTranscriptChild.identityExecute goldilocksModulus 4 7 (shared u)
  (forkChild (shared u) (parent pr p) label context).run.1.2).1

theorem actual :
    (OracleProgram.run (fork pr p) (shared u)).run.1.2.bytes = some (child pr p u) := by
  rw [fork,TypedTranscriptChild.run_forkCore]
  rfl

theorem child_header :
    ∃ rest, (child pr p u).input = header pr (block u (key pr p) 0 64) ++ rest := by
  have h := NativeChildSeedView.forkChild_header (shared u) (parent pr p) label context
    (by decide +kernel) (by decide +kernel)
  obtain ⟨tail,_,eq⟩ := identity_header goldilocksModulus 4 7 _ _ _ _ _ _ h (by decide +kernel)
  rw [concat] at eq
  exact ⟨_,eq⟩

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)

def Observed :=
  (OracleProgram.run (fork pr p) (shared u)).run.2.Sublist (history step q start u).2

theorem cached (obs : Observed pr p u step start q) :
    cache step start q u (key pr p) = some (block u (key pr p) 0 64) := by
  rw [cache_eq]
  refine ⟨List.any_eq_true.mpr ⟨.output (key pr p) 0 (bytes (shared u) (key pr p) 0 64),
    obs.subset ?_,?_⟩,rfl⟩
  · rw [fork,TypedTranscriptChild.run_forkCore]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · simp only [exposed,bytes,List.length_ofFn,decide_eq_true_eq]
    exact ⟨trivial,by decide⟩

open WhirRowSearch (streamKey)
def lookup (old : WhirMultiProof.Cache) (xs : Input) :=
  decode pr (recover old (read pr xs))

theorem prefix_key (pre tag : Input) :
    streamKey pr tag pre = pre ++ streamKey pr tag [] := by
  unfold streamKey WhirRowSearch.source TypedFieldRequest.scalarPhase beginField
    NativeExtensionRequest.prepare TypedFieldRequest.prepare appendBytes absorb
  simp only [WriterT.run_mk,List.nil_append,List.append_assoc]

theorem bind_parent (ord : Ordered step start q (read pr) u)
    (obs : Observed pr p u step start q) (more tag post : Input) (z : WhirGoldFour.K)
    (done : WhirGamma.completed pr tag ((child pr p u).input ++ more) post z (shared u)
      (history step q start u).2) :
    let pre := (child pr p u).input ++ more
    let x := streamKey pr tag pre
    lookup pr (frozenCache step start q x u) pre = some p := by
  intro pre x
  have atPre (ys : Input) : read pr ((child pr p u).input ++ ys) = block u (key pr p) 0 64 := by
    obtain ⟨rest,h⟩ := child_header pr p u
    rw [h,List.append_assoc,quoted]
  have atKey : read pr x = block u (key pr p) 0 64 := by
    unfold x pre
    rw [prefix_key,List.append_assoc,atPre]
  have h := cached pr p u step start q obs
  rw [← atKey] at h
  have found := (ord x _ (WhirGamma.completed_observed step start pr q done).1 h).2
  rw [lookup,show read pr pre = read pr x from (atPre more).trans atKey.symm,found,decoded]

open MeasureTheory

theorem sound :
    ∃ exc : Set World, law exc ≤ risk q + risk q ∧
      ∀ w ∉ exc, ∀ a, Observed pr a w step start q →
      ∀ more tag post z,
      let pre := (child pr a w).input ++ more
      WhirGamma.completed pr tag pre post z (shared w) (history step q start w).2 →
      lookup pr (frozenCache step start q (streamKey pr tag pre) w) pre = some a := by
  obtain ⟨e,sz,h⟩ := WhirSeedOrder.order step start q (read pr)
  exact ⟨e,sz,fun w out a obs => bind_parent pr a w step start q (h w out) obs⟩

end
end FormalProof4FHE.HasteBoots.WhirAuxFork
