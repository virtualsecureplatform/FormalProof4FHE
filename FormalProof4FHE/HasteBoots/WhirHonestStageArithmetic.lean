module
public import FormalProof4FHE.HasteBoots.WhirHonestFractionWords

@[expose] public section
/-! Read all branch arithmetic from one set of generated messages.
Both the decoded stage and the physical lift use the same row frame. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStageArithmetic
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open NativeRootMessage (Digest)
open WhirStageReader (Spec Branch lift pre read check)
open WhirHonestStageInputs (Prover Issued)
open WhirHonestPayload (Source Consistent values cross)
open WhirHonestEntries (physicalTables)
open WhirHonestStageFrames (Bytes bytes)
open WhirGkrTree (leaf Nonzero)
open WhirHonestPointers (Routed top)
noncomputable section

variable {s : Setup} {n m r : ℕ} {c : Chain s n m} {d : Data s} {cfg : Spec d.shape.extra r}
    (a : Memory) (b : Branch c d cfg) (pr : Digest) (u : Prover s r)

def Frames :=
  let gamma := b.payload.out.gamma.2
  ∃ (src : Source cfg.book) (part : Bytes cfg pr),
    src.v = u.plan.v ∧ Consistent cfg.book src a gamma ∧
    b.payload.values = values cfg.book src a ∧ b.payload.cross = cross cfg.book src a gamma ∧
    cfg.gamma (pre cfg b.payload) = gamma ∧
    pre cfg b.payload = bytes cfg pr src a gamma part

def leaves := leaf c d (physicalTables b u.plan.v)

structure Written : Prop where
  desc : u.plan.desc = WhirGkrBooks.schema d
  layout : Routed u.plan b
  frames : Frames a b pr u
  deep : let y := read cfg pr (pre cfg b.payload)
         y.deep = WhirHonestDeep.deep 18 y.alpha u.plan.v u.tails
  bank : d.bank.masked = WhirHonestPhysical.bank a b u.plan.v
  evals : ∃ flags, c.stage.top.evals = top u.plan a c.stage.draws flags
  fractions : ∀ i, WhirHonestFractionWords.Written i c a
  levels : WhirHonestLevels.Written c a (leaves b u)
  mask : b.payload.rhs = WhirOtp.eval a (check cfg b.payload).ts

theorem issued (h : Written a b pr u) : Issued u a b pr := by
  obtain ⟨src,part,v,ok,_,_,gamma,wire⟩ := h.frames
  exact ⟨⟨h.desc,h.layout,h.evals,src,b.payload.out.gamma.2,part,v,ok,gamma,wire⟩,h.deep⟩

theorem folds (h : Written a b pr u) : WhirHonestTerminalRows.Folded a c d (lift b) := by
  obtain ⟨src,_,v,ok,rows,_⟩ := h.frames
  exact WhirHonestPhysical.foldedRows a b src _ ok rows (by rw [v]; exact h.bank)

theorem root (h : Written a b pr u) : WhirGkrTree.Root c d (physicalTables b u.plan.v) a := by
  obtain ⟨flags,eq⟩ := h.evals
  exact WhirHonestEntries.root a d _ c flags
    (eq.trans (WhirHonestPointers.computed u.plan b h.desc h.layout a flags))

theorem terminal (h : Written a b pr u) : WhirGkrTerminal.Valid c d a :=
  WhirHonestPhysical.terminal a b u.plan.v h.bank
    (WhirHonestLevels.trace c a _ (root a b pr u h) h.levels).2.1

theorem checks (h : Written a b pr u) : ∀ j, WhirGkrLayout.Checks c j :=
  (WhirHonestLevels.trace c a _ (root a b pr u h) h.levels).2.2

theorem trace (h : Written a b pr u) (nz : ∀ i, Nonzero (leaves b u) i) :
    WhirHonestGkrRows.Trace a c :=
  ⟨fun i => WhirHonestFractionWords.read _ i c a (root a b pr u h) (nz i) (h.fractions i),
    (WhirHonestLevels.trace c a _ (root a b pr u h) h.levels).1⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStageArithmetic
