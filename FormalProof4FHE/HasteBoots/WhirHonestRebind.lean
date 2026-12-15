module
public import FormalProof4FHE.HasteBoots.WhirHonestChainWriter

@[expose] public section
/-! Carry a registered stage across the chain and bank writers. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRebind
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirStageReader (Spec Branch)
open WhirHonestPointers (Plan Routed)
open WhirHonestChainWriter (Flags write)
open WhirStageWire (publicLayout)
open WhirGkrBooks (schema)
noncomputable section

variable {s : Setup} {n m r : ℕ} {c : Chain s n m} {d : Data s}
    {cfg : Spec d.shape.extra r} (a : Memory) (b : Branch c d cfg)
    (x : Plan s r) (f : Flags s)

structure Moved where
  stage : Branch (write c a x f) d cfg
  payload : stage.payload = b.payload
  layout : publicLayout (cfg.book.parts cfg.j) stage.reg =
    publicLayout (cfg.book.parts cfg.j) b.reg

/-- At depth zero the terminal point only uses mu. At positive depth
it uses the last layer's mu and rho. Both are preserved by the writer. -/
def move : Moved a b x f := by
  rcases s with ⟨keys,off,_|k,fit⟩ <;>
    exact ⟨⟨⟨b.reg.depth,b.reg.fits,b.reg.width,b.reg.count,b.reg.layout,b.reg.row,
      b.reg.query,b.reg.low,b.reg.off,b.reg.cap,b.reg.ref,b.reg.route,b.reg.number,b.reg.address⟩,
      b.payload⟩,rfl,rfl⟩

def data := WhirHonestBank.install a (move a b x f).stage

def branch : Branch (write c a x f) (data a b x f) cfg :=
  WhirHonestBank.branch a (move a b x f).stage

theorem payload : (branch a b x f).payload = b.payload := (move a b x f).payload

theorem description : schema (data a b x f) = schema d := rfl

theorem routed (h : Routed x b) : Routed x (branch a b x f) := by
  intro i
  let j : WhirLiftSource.Rep d := i
  have prev := h j
  rw [← (move a b x f).layout] at prev
  exact prev

theorem bank (src : WhirHonestPayload.Source cfg.book) (gamma : WhirGoldFour.K)
    (ok : WhirHonestPayload.Consistent cfg.book src a gamma)
    (written : b.payload.values = WhirHonestPayload.values cfg.book src a) :
    (data a b x f).bank.masked = WhirHonestPhysical.bank a (branch a b x f) src.v := by
  apply WhirHonestBank.installed a (move a b x f).stage src gamma ok
  rw [(move a b x f).payload,written]

end
end FormalProof4FHE.HasteBoots.WhirHonestRebind
