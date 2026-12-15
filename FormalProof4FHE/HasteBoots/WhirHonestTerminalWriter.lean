module
public import FormalProof4FHE.HasteBoots.WhirHonestLookupReplay

@[expose] public section
/-! Compute the terminal frame before the stage sampler runs. Inverting
the scalar layout recovers the table for each registered bank root. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestTerminalWriter
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirOtp (Memory)
open WhirHonestPointers (Plan get loaded Routed)
open WhirHonestChainWriter (Flags write)
open WhirPulled (Shape Table Lane lift)
open WhirJointSource (source)
open WhirUsedSources (Id)
open WhirStageReader (Spec Branch)
open WhirTerminalWire (Message)
open MatrixFold (Cube)
noncomputable section

variable {k : ℕ}

def cell (sh : Shape k) (row : Cube sh.vars) (lane : Lane sh.extra) : Cube k :=
  let e : sh.bits + sh.vars = k := (Nat.add_comm _ _).trans sh.size
  e ▸ LookupSourceFlattening.split.symm (ExtensionQuery.nativeLanes sh.width lane,row)

theorem address (sh : Shape k) (row : Cube sh.vars) (lane : Lane sh.extra) :
    source sh (cell sh row lane) = (row,lane) := by
  revert row lane
  rcases sh with ⟨b,p,v,h,e⟩
  have size : b+v = k := (Nat.add_comm _ _).trans e
  cases size
  intro row lane
  simp [source,cell]

variable {s : Setup} {n m r : ℕ} (a : Memory) (x : Plan s r)
    (d : Data s) (msg : Message d) (c : Chain s n m)

def table (root : Digest) : Table d.shape :=
  fun row lane => get x.v (x.layout root (cell d.shape row lane))

theorem recover (v : WhirLiftSource.Tables d)
    (ok : WhirGkrBooks.Agrees d v (WhirHonestPointers.words x)) (i : Id d.bank) :
    table x d (d.bank.root i) = v (d.bank.root i) := by
  funext row lane
  apply lift.injective
  have eq := congrFun (ok i) (cell d.shape row lane)
  rw [WhirJointSource.full_at,address] at eq
  rw [table,loaded]
  exact eq

def masked (i : Id d.bank) (l : Lane d.shape.extra) :=
  (WhirLiftSource.original c d).fold (table x d (d.bank.root i)) l +
    a ((WhirUsedSources.source d.bank i).off+l.val)

def send (v : Id d.bank → WhirPulled.Vector d.shape.extra) : Input :=
  let all := Function.extend msg.registry.used v (fun _ _ => 0)
  TranscriptFrame.encode ⟨1,WhirTerminalWire.tag,WhirTerminalWire.payload d.bank msg.registry
    (fun i j => WhirClaimWords.word (all i j) (msg.bits i j))⟩

def suffix := send d msg (masked a x d c)

variable {cfg : Spec d.shape.extra r} (b : Branch c d cfg) (f : Flags s)

theorem direct (layout : Routed x b) :
    masked a x d c = WhirHonestPhysical.bank a b x.v := by
  funext i l
  rw [masked,recover x d _ (WhirHonestPointers.agrees x b layout) i]
  rfl

theorem preserved : masked a x d (write c a x f) = masked a x d c := by
  funext i l
  simp only [masked,WhirLiftSource.original,WhirGkrTerminal.q,WhirGkrTerminal.point,
    WhirHonestChainWriter.coordinates]

theorem frame (layout : Routed x b) (src : WhirHonestPayload.Source cfg.book)
    (gamma : WhirGoldFour.K) (ok : WhirHonestPayload.Consistent cfg.book src a gamma)
    (rows : b.payload.values = WhirHonestPayload.values cfg.book src a)
    (values : src.v = x.v) :
    suffix a x d msg c = WhirTerminalWire.frame (WhirHonestRebind.data a b x f)
      (WhirHonestPackageWriter.terminal a b x f msg) := by
  have bank := WhirHonestRebind.bank a b x f src gamma ok rows
  rw [values,← direct a x _ _ _ (WhirHonestRebind.routed a b x f layout)] at bank
  have eq : (WhirHonestRebind.data a b x f).bank.masked = masked a x d (write c a x f) := bank
  rw [preserved] at eq
  rw [suffix,← eq]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestTerminalWriter
