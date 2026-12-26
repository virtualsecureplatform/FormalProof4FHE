module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObservePack

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveSide
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeSymbols (Source polys opened mask)
open WhirHonestNativeTables (Shape make commitments boundRoots)
open WhirHonestNativeRead (stored)
open WhirHonestNativeRows (Issued encoded)
open WhirHonestNativeFold (fold)
open WhirHonestNativeVeil (otp wire)
open WhirHonestCompleteTables (src)
open WhirHonestCompleteSupply (covered)
open WhirHonestCompletePayload (produce)
open WhirHonestCompleteConstruct (Generated)
open WhirTableInput (Side passes parsed test_iff)
open WhirStageReader (Spec Message)
open WhirTableWire (Layout layout Payload)
open WhirMainInner (Readers)
open WhirAuxFork (Parent)
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

variable {S R : Type} {q g m p r : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (ctx : Digest) (fuel : ℕ)
    (cfg : Spec p r) (msg : Message cfg) (a : Source r) (s : Shape m r)

open WhirMultiProof (Descriptor)
open WhirHonestNativeContext (payload)
open WhirTableSlots (Tables Valid)
open WhirHonestNativeSide (row batch veil)

abbrev Heads (m : ℕ) := (Fin m → Digest) × (Fin m → Descriptor)

def tables (entry : Heads m) : Tables m :=
  ⟨ctx,s.rows,entry.1,entry.2⟩

def assemble (entry : Heads m) (valid : Valid (tables ctx s entry) (2^39))
    (w : World) : Side m :=
  let L : Layout m r := ⟨tables ctx s entry,2^39,valid,s.total⟩
  { tables := fun _ => tables ctx s entry
    cap := 2^39
    data := fun _ => (produce pr grind base ctx fuel cfg msg w L (opened a s) (mask a)
      (row cfg msg a) (batch cfg msg a) (veil cfg msg a)).getD (payload (tables ctx s entry)) }

theorem fixed (entry : Heads m) (valid : Valid (tables ctx s entry) (2^39)) :
    Stable (assemble pr grind base ctx fuel cfg msg a s entry valid) := by
  intro w
  let L : Layout m r := ⟨tables ctx s entry,2^39,valid,s.total⟩
  filter_upwards [WhirNativeFractionObservePack.produced pr grind base ctx fuel cfg msg L
    (opened a s) (mask a) (row cfg msg a) (batch cfg msg a) (veil cfg msg a) w] with v eq
  unfold assemble
  dsimp only
  rw [eq]

theorem dynamic {f : World → Heads m} (obs : Stable f) (w : World)
    (good : Valid (tables ctx s (f w)) (2^39)) :
    ∀ᶠ v in 𝓝 w, ∀ h : Valid (tables ctx s (f v)) (2^39),
      assemble pr grind base ctx fuel cfg msg a s (f v) h v =
        assemble pr grind base ctx fuel cfg msg a s (f w) good w := by
  filter_upwards [obs w,fixed pr grind base ctx fuel cfg msg a s (f w) good w] with v eq out
  rw [eq]
  exact fun _ => out

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveSide
