module
public import FormalProof4FHE.HasteBoots.WhirHonestFractions

@[expose] public section
/-! Build multiplicities before constructing the parent. Only active
entries must agree with the later physical source. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestEntries
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (Req)
open WhirGkrTerminal (Data)
open WhirLiftSource (Tables)
open WhirHonestColumns (source)
open WhirHonestLookup (active Member pick mult)
open MatrixFold (Cube)
open scoped Classical
noncomputable section

structure Input (s : Setup) where
  logical : Req s.keys → ℕ
  raw : Req s.keys → Cube (s.layers+1) → List NativeFields.Goldilocks
  member : ∀ r u, (FlatMatrixFold.index _ u).val < logical r → raw r u ∈ (s.keys.get r).table
  tail : Memory

variable {s : Setup} (x : Input s) (a : Memory) (d : Data s) (t : Tables d)

def row := WhirHonestCounts.memory s.keys
  (fun r (u : Cube (s.layers+1)) => (FlatMatrixFold.index _ u).val < x.logical r)
  (fun r u => (s.keys.get r).table.idxOf (x.raw r u)) a x.tail s.off

structure Matches : Prop where
  lengths : x.logical = d.logical
  entries : ∀ r u, active d r u → x.raw r u = source d t r u

theorem member (h : Matches x d t) : Member d t := by
  intro r u hu
  rw [← h.entries r u hu]
  exact x.member r u (by rw [h.lengths]; exact hu)

theorem generated (h : Matches x d t) : row x a = mult d t a x.tail := by
  funext i
  unfold row mult WhirHonestCounts.memory WhirHonestCounts.count active pick
  rw [h.lengths]
  split
  · apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : (FlatMatrixFold.index _ u).val < d.logical r
    · simp only [h.entries r u hu]
      split_ifs <;> rfl
    · simp [hu]
  · rfl

open WhirStageReader (Spec Branch lift pre read)
open WhirStageWire (place unmasked)
open WhirJointWeights (actual compress)
open WhirJointSource (Values up physical)
open WhirLiftPhysical (tables)
open NativeRootMessage (Digest)
open WhirTopFraction (registration)
open WhirHonestMultiplicity (Equations)
open WhirGkrLayout (Chain)

variable {n m r : ℕ} {c : Chain s n m} {data : Data s} {cfg : Spec data.shape.extra r}
    (b : Branch c data cfg) (pr : Digest)

def physicalTables (v : Values r) :=
  tables c data (lift b) (physical c data (lift b)
    (place (cfg.book.parts cfg.j) b.reg b.payload.values) v)

open WhirGkrTerminal (inputs coordinates)
open WhirGkrRewind (halves tree)
open WhirGkrTree (leaf)
open WhirClaimWords (encode decoded)
open WhirTopFraction (Row)

def values (chain : Chain s n m) (i : Row s) :=
  halves (tree (leaf chain d t) 0 (Nat.zero_le _)) i
    (fun j => coordinates chain 0 (Nat.zero_le _) j.succ)

def words (chain : Chain s n m) (flags : Row s → Fin 4 → Fin 4 → Bool)
    (i : Row s) (j : Fin 4) :=
  encode (values d t chain i j + WhirOtp.pad a
    (inputs chain 0 (Nat.zero_le _) i j).off) (flags i j)

theorem root (chain : Chain s n m) (flags : Row s → Fin 4 → Fin 4 → Bool)
    (eq : chain.stage.top.evals = words a d t chain flags) :
    WhirGkrTree.Root chain d t a := by
  intro i
  funext j
  have cell : (inputs chain 0 (Nat.zero_le _) i j).value =
      WhirMultiProof.extValue (chain.stage.top.evals i j) := by
    fin_cases j <;> rfl
  change WhirAuxBuilder.unmask a _ = values d t chain i j
  rw [WhirAuxBuilder.unmask,cell,eq,words,decoded,add_sub_cancel_right]

def Honest :=
  let y := read cfg pr (pre cfg b.payload)
  ∃ (v : Values r) (z : WhirJointList.Bundle r),
    Matches x data (physicalTables b v) ∧
    (∃ flags, c.stage.top.evals = words a data (physicalTables b v) c flags) ∧
    (∀ i j, actual 18 y.pkt.weights (up v i) j = (y.pkt.claims i j).read a) ∧
    ∀ i l, WhirCosetEvaluation.value 18 (up v i) (y.alpha l) +
      (y.alpha l)^(2^18) * (z i).eval (y.alpha l) = y.deep i l

theorem branch (valid : WhirHonestFractions.Valid c a) (h : Honest x a b pr) :
    Equations (registration s c.stage.top c.stage.draws c.stage.delta) a (row x a) ∧
    WhirStatement.measured b pr a (row x a) := by
  obtain ⟨v,z,agree,⟨flags,eqn⟩,claims,deep⟩ := h
  rw [generated x a data _ agree]
  obtain ⟨id,eq⟩ := WhirHonestFractions.checks c data _ a x.tail valid (root a data _ c flags eqn)
    (member x data _ agree)
  refine ⟨eq,v,z,?_,id⟩
  intro i
  refine ⟨?_,deep i⟩
  rw [WhirStageWire.unmasked_eq,WhirStageRows.aggregate_eq,WhirJointWeights.linear]
  exact congrArg (fun f => WhirAuxLinear.combine f (read cfg pr (pre cfg b.payload)).beta)
    (funext (claims i))

open WhirLogSelection (Case)
open WhirRootRegistration (packets)
open WhirAuxFork (Parent)
open WhirHonestStatement (plan)

theorem checks (spec : Case) (p : Parent) (l : Input spec.br) (k : Input spec.ks)
    (g : Memory) (ok : WhirRadixRows.Valid (WhirPbsRelation.circuit spec p) a g)
    (left : Honest l a (packets spec.reg p).left spec.d)
    (right : Honest k a (packets spec.reg p).right spec.d) :
    WhirHonestMultiplicity.Checks a spec p (row l a) (row k a) := by
  let _ := spec.nz
  obtain ⟨bl,bk⟩ := WhirHonestFractions.compiled a (plan spec p) g ok
  obtain ⟨el,ml⟩ := branch l a _ _ bl left
  obtain ⟨ek,mk⟩ := branch k a _ _ bk right
  exact ⟨el,ek,ml,mk⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestEntries
