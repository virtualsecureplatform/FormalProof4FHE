module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceAssembly

@[expose] public section
/-! Identify circuit draws directly in the caller log. Byte requests avoid the separate projected seed label. Field requests are disjoint from seed requests by the frame tag alone. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls
open HayateRustRun (Effects)
open HayateRustTokens (Token)
open HayateFlow (identity receipt)
open HayateFieldRequest (address)
open HayateDomains (challenge framed)
open HayateHistory (frames)
open HayateCallList (effective)
open HayateConsistency (Log)
open NativeTranscript (Transcript utf8 requestInput absorb)
open TranscriptFrame (Frame lengthLimit littleEndian)
open Wire (Bytes)
open InputIndexedOracle (World)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 28000
set_option exponentiation.threshold 1024
variable {α S X : Type} {m : Model α} {fx : Effects α S} {out : Emission α S}
    {w : World} {s : Transcript} {x y z : HayateFlow.Cursor}
    {t : Token} {ts : List Token} {xs ys here : List Bytes}
    {enc : X ↪ Bytes} {log : Log X} {name body : Bytes} {n : ℕ}

namespace Draws

def ordinary : Token → Prop
  | .bytes a _ _ => a ≠ utf8 Seed.seedLabel
  | _ => True

def Released (m : Model α) (fx : Effects α S) (out : Emission α S) :=
  ∀ name c u z ts xs, name ≠ verifyProjected → m.primitive name c → fx.leaf name c u z →
    out name c u z ts xs → ∀ t ∈ ts, ordinary t

theorem clean {u z : S} (ops : History m fx out u z ts xs) (labels : Released m fx out) :
    ∀ t ∈ ts, ordinary t := by
  induction ops with
  | nil => simp
  | cons other res call send _ ih =>
    exact fun t mem => (List.mem_append.mp mem).elim
      (labels _ _ _ _ _ _ other res call send t) (ih t)

theorem last {k : Fin 9} (h : framed s)
    (valid : TranscriptFrame.Valid ⟨k,name,body⟩) :
    (frames (absorb s k name body).input).getLast? = some ⟨k,name,body⟩ := by
  have eq := (HayateParent.next (s := s) (HayateParent.decoded.of h.2.choose_spec).1 valid).2
  rw [eq]
  simp

theorem bytes (h : framed s) (fit : name.length < lengthLimit)
    (ordinary : name ≠ HayateSeeds.label ∧ name ≠ utf8 "classical child finish")
    (other : name ≠ utf8 Seed.seedLabel) :
    ByteOracle.framed (requestInput s name n) := by
  have got : TranscriptFrame.Valid ⟨2,name,littleEndian 8 n⟩ :=
    ⟨fit,by rw [TranscriptFrame.littleEndian_length]; decide⟩
  refine ⟨(HayateDomains.bytes h fit n).mpr ordinary,?_⟩
  change (frames (absorb s 2 name (littleEndian 8 n)).input).getLast? ≠ some _
  rw [last h got]
  intro eq
  exact other (congrArg (fun f : Frame => f.label) (Option.some.inj eq))

theorem field (h : framed s) (fit : name.length < lengthLimit)
    (used : name ≠ identity) :
    ByteOracle.framed (address s name n) := by
  refine ⟨(HayateDomains.field h fit HayateCollector.prime n).mpr used,?_⟩
  have valid := HayateRustFrames.field_valid fit n
  change (frames (absorb s 4 name
    (littleEndian 16 HayateCollector.prime ++ littleEndian 8 n)).input).getLast? ≠ some _
  rw [last h valid]
  intro eq
  cases Option.some.inj eq

theorem event (call : HayateRustTokens.Event w x t y xs)
    (h : CircuitFlow.Seen enc log x here) (ok : ordinary t) :
    y.draws = x.draws + (effective xs).length ∧
      ∀ a ∈ effective xs, ByteOracle.framed a := by
  cases call with
  | hash _ no => simp [effective,no]
  | snapshot => simp [effective,HayateRustTokens.snapshot,HayateDomains.checkpoint h.frame]
  | parent _ _ linked =>
    simp [effective,HayateRustTokens.snapshot,HayateDomains.checkpoint (h.parent linked)]
  | append => simp [HayateFlow.message,effective]
  | fork a b fit len =>
    simp [HayateFlow.split,effective,HayateDomains.seed h.frame fit len]
  | finish => simp [HayateFlow.join,effective,HayateDomains.finish h.frame]
  | bytes a n fit _ regular =>
    have addr := bytes (n := n) h.frame fit regular ok
    simp [HayateFlow.drawn,effective,addr.1,addr]
  | field a n r fit =>
    have no : ¬challenge (receipt r) := HayateDomains.receipt r.phase.consumed
    by_cases typed : a = identity
    · have off : ¬challenge (address x.current a n) :=
        fun y => (HayateDomains.field h.frame fit HayateCollector.prime n).mp y typed
      subst a
      simp [HayateFlow.drawn,effective,no,off]
    have addr := field (n := n) h.frame fit typed
    simp [HayateFlow.drawn,effective,no,typed,addr.1,addr]

theorem trace (h : HayateRustTokens.Trace w x ts y xs)
    (init : CircuitFlow.Seen enc log x here) (read : CircuitFlow.Logged enc log w xs)
    (ok : ∀ t ∈ ts, ordinary t) :
    y.draws = x.draws + (effective xs).length ∧
      ∀ a ∈ effective xs, ByteOracle.framed a := by
  induction h generalizing here with
  | nil => exact ⟨rfl,by simp [effective]⟩
  | @cons x mid z tok rest first later call _ ih =>
    obtain ⟨d,domain⟩ := event call init (ok _ List.mem_cons_self)
    have next := CircuitFlow.step call init (fun a mem => read _ (List.mem_append_left _ mem))
    obtain ⟨e,dom⟩ := ih next.1 (fun a mem => read _ (List.mem_append_right _ mem))
      (fun t mem => ok _ (List.mem_cons_of_mem _ mem))
    have eq : effective (first ++ later) = effective first ++ effective later := List.filter_append _ _
    rw [eq,List.length_append,e,d,Nat.add_assoc]
    exact ⟨rfl,fun a mem => (List.mem_append.mp mem).elim (domain a) (dom a)⟩

end Draws

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
