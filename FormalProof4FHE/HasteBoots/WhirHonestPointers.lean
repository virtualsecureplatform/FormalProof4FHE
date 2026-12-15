module
public import FormalProof4FHE.HasteBoots.WhirHonestStageFrames

@[expose] public section
/-! Generate lookup entries from a public schema and row pointers.
Matching the layout at the registered roots suffices for all columns. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPointers
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data Column)
open NativeRootMessage (Digest)
open NativeFields (Goldilocks)
open WhirJointSource (Values Layout Pointer up load)
open WhirPulled (lift)
open WhirStageReader (Spec Branch)
open WhirGkrBooks (Schema schema rename Agrees)
open WhirHonestColumns (entry)
open WhirHonestEntries (Matches physicalTables)
open WhirLookupLayout (Req)
open MatrixFold (Cube)
noncomputable section

variable {s : Setup} {n m r : ℕ}

def get (v : Values r) : Pointer r 18 → Goldilocks
  | none => 0
  | some (i,j) => v i j.val

theorem loaded (v : Values r) (p : Pointer r 18) : lift (get v p) = load (up v) p := by
  cases p with
  | none => exact map_zero _
  | some x => rfl

theorem renamed {D : Type} (root : D → Digest) (col : Column D) (v : Digest → Goldilocks) :
    entry v (rename root col) = entry (v ∘ root) col := by
  cases col <;> rfl

def raw (desc : Schema s) (layout : Layout s r 18) (v : Values r) (j : Req s.keys)
    (u : Cube (s.layers+1)) :=
  entry (fun dig => get v (layout dig u)) (desc.columns j)

structure Plan (s : Setup) (r : ℕ) where
  desc : Schema s
  layout : Layout s r 18
  v : Values r
  tail : WhirOtp.Memory
  member : ∀ j u, (FlatMatrixFold.index _ u).val < desc.logical j →
    raw desc layout v j u ∈ (s.keys.get j).table

variable (x : Plan s r) {c : Chain s n m} {d : Data s} {cfg : Spec d.shape.extra r}
    (b : Branch c d cfg)

def input : WhirHonestEntries.Input s :=
  ⟨x.desc.logical,raw x.desc x.layout x.v,x.member,x.tail⟩

def words : WhirGkrBooks.Words s := fun dig u => load (up x.v) (x.layout dig u)

def Routed := ∀ i : WhirLiftSource.Rep d,
  x.layout (WhirLiftPhysical.root d i) =
    WhirStageWire.publicLayout (cfg.book.parts cfg.j) b.reg (WhirLiftPhysical.root d i)

theorem agrees (h : Routed x b) : Agrees d (physicalTables b x.v) (words x) := by
  apply WhirGkrBooks.representatives
  intro i
  funext u
  rw [words,h i,WhirStageWire.fits _ _ b.payload.values i]
  exact WhirJointSource.scalar _ _ _ _ _ _ _

theorem matchesInput (desc : x.desc = schema d) (h : Routed x b) :
    Matches (input x) d (physicalTables b x.v) := by
  refine ⟨congrArg Schema.logical desc,?_⟩
  intro j u _
  change raw x.desc x.layout x.v j u = _
  rw [desc,raw,schema,renamed,WhirHonestColumns.source]
  apply congrArg (fun f => entry f (d.columns j))
  funext i
  apply lift.injective
  rw [Function.comp_apply,loaded,WhirHonestColumns.values,WhirHonestColumns.lifted]
  exact congrFun (agrees x b h i) u

open WhirTopFraction (Row)
open WhirOtp (Memory pad)
open WhirGkrRewind (tree halves)
open WhirClaimWords (encode)

def top (a : Memory) (draws : WhirLookupRegistration.Draws s)
    (flags : Row s → Fin 4 → Fin 4 → Bool) (i : Row s) (j : Fin 4) :=
  let t := tree (WhirGkrBooks.evaluate x.desc (words x) draws) 0 (Nat.zero_le _)
  encode (halves t i Fin.elim0 j + pad a (WhirTopFraction.start s + 28*i.val + 4*j.val))
    (flags i j)

theorem computed (desc : x.desc = schema d) (h : Routed x b)
    (a : Memory) (flags : Row s → Fin 4 → Fin 4 → Bool) :
    top x a c.stage.draws flags =
      WhirHonestEntries.words a d (physicalTables b x.v) c flags := by
  funext i j
  have e : (Fin.elim0 : Fin 0 → WhirGoldFour.K) =
      fun l : Fin 0 => WhirGkrTerminal.coordinates c 0 (Nat.zero_le _) l.succ :=
    funext fun l => Fin.elim0 l
  simp only [top,desc,WhirGkrBooks.evaluated c d _ _ (agrees x b h),e,
    WhirHonestEntries.words,WhirHonestEntries.values]
  fin_cases j <;> rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestPointers
