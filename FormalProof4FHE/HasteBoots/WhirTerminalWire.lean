module
public import FormalProof4FHE.HasteBoots.WhirTerminalCircuit
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirTerminalWire
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirClaimWords (word upper restore)
open WhirMultiProof (Raw raw raw_len raw_inj array array_len array_inj baseValue)
open WhirGateWire (ordinal)
open WhirPulled (Lane)
open WhirUsedSources (Bank Id)
open WhirLookupRegistration (Setup Branch verify)
open WhirGkrTerminal (Data)
open WhirGkrLayout (Chain)
open WhirGkrLink (Session Trace inputs segment Wired)
open WhirGkrExecution (Wires)
open WhirDeltaExecution (Built)
open WhirForkExecution (Passed returned sampled)
open WhirSharedMachine (shared)
noncomputable section

def tag := utf8 "LogUp-GKR hvzk terminal sources v1"

variable {p : ℕ} (b : Bank p)
structure Registry where
  length : ℕ
  bounded : length < 2^64
  used : Id b ↪o Fin length

variable (r : Registry b)
abbrev Flags := Fin r.length → Lane p → Bool
abbrev RawRows := Fin r.length → Lane p → Raw
def values := Function.extend r.used b.masked (fun _ _ => 0)

def encode (bits : Flags b r) : RawRows b r := fun i j => word (values b r i j) (bits i j)
def Matches (xs : RawRows b r) :=
  (∀ i j, baseValue (xs (r.used i) j) = b.masked i j) ∧
  (∀ i, (¬ ∃ k, r.used k = i) → ∀ j, baseValue (xs i j) = 0)

theorem valid (bits : Flags b r) : Matches b r (encode b r bits) := by
  constructor
  · intro i j
    rw [encode,WhirClaimWords.value,values,r.used.injective.extend_apply]
  · intro i h j
    rw [encode,WhirClaimWords.value,values,Function.extend_apply' _ _ _ h]

theorem complete (xs : RawRows b r) : Matches b r xs ↔ ∃ bits, encode b r bits = xs := by
  constructor
  · intro h
    refine ⟨fun i j => upper (xs i j),?_⟩
    funext i j
    have eq : values b r i j = baseValue (xs i j) := by
      by_cases used : ∃ k, r.used k = i
      · obtain ⟨k,rfl⟩ := used
        rw [values,r.used.injective.extend_apply,h.1]
      rw [values,Function.extend_apply' _ _ _ used,h.2 i used]
    rw [encode,eq,restore]
  · rintro ⟨bits,rfl⟩
    exact valid b r bits

def vector (xs : Lane p → Raw) := ordinal (4+p) ++ array raw xs
def payload (xs : RawRows b r) := ordinal r.length ++ array vector xs

theorem vector_length (xs : Lane p → Raw) :
    (vector xs).length = (ordinal (4+p)).length + (4+p)*8 := by
  rw [vector,List.length_append,array_len raw raw_len]

theorem vector_inj : Function.Injective (vector (p := p)) :=
  fun _ _ h => array_inj raw_len raw_inj (List.append_cancel_left h)

theorem payload_inj : Function.Injective (payload b r) :=
  fun _ _ h => array_inj vector_length vector_inj (List.append_cancel_left h)

variable {s : Setup} {n m : ℕ}
structure Message (d : Data s) where
  registry : Registry d.bank
  bits : Flags d.bank registry
  layers : Wires s

variable (d : Data s) (msg : Message d)
def frame := TranscriptFrame.encode
  ⟨1,tag,payload d.bank msg.registry (encode d.bank msg.registry msg.bits)⟩

def session : Session s := ⟨msg.layers,fun _ _ _ => .pure (some (frame d msg))⟩

variable (pr : Digest) (fuel attempts : ℕ) (w : World) (log : List Observation)
    (branch : Branch s) (x : Built) (c : Chain s n m)

def Aligned :=
  branch.layers = segment pr fuel (session d msg) ∧
  ∀ v, Trace pr fuel attempts w log branch (session d msg) x v → v = inputs c

def Logged := Trace pr fuel attempts w log branch (session d msg) x (inputs c)

theorem logged (h : Aligned d msg pr fuel attempts w log branch x c)
    (ok : Passed w log (verify s pr fuel attempts branch) x) :
    Logged d msg pr fuel attempts w log branch x c := by
  obtain ⟨v,t⟩ := WhirGkrLink.recorded pr fuel attempts (session d msg) h.1 ok
  rw [h.2 v t] at t
  exact t

theorem wired (h : Aligned d msg pr fuel attempts w log branch x c) :
    Wired pr fuel attempts w log branch x c :=
  ⟨session d msg,logged _ _ _ _ _ _ _ _ _ _ h⟩

def Recorded :=
  ∃ first mid post,
    Passed w log (WhirGkrExecution.execute pr fuel msg.layers (first ++ WhirLookupTop.frame c.stage.top))
      (mid,WhirGkrExecution.draws c) ∧
    WhirGamma.completed pr WhirDeltaParent.deltaTag (mid ++ frame d msg) post
      c.stage.delta (shared w) log

theorem from_log (t : Logged d msg pr fuel attempts w log branch x c) :
    Recorded d msg pr fuel w log c := by
  obtain ⟨first,mid,suffix,post,_,hl,hs,hz⟩ := t.2.2
  have eq : frame d msg = suffix := returned hs
  subst suffix
  exact ⟨first,mid,post,hl,sampled pr fuel hz⟩

theorem recorded (h : Aligned d msg pr fuel attempts w log branch x c)
    (ok : Passed w log (verify s pr fuel attempts branch) x) :
    Recorded d msg pr fuel w log c :=
  from_log _ _ _ _ _ _ _ _ _ _ (logged _ _ _ _ _ _ _ _ _ _ h ok)
end
end FormalProof4FHE.HasteBoots.WhirTerminalWire
