module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSharedDimension

@[expose] public section
/-! Gather the data and disjoint transcript loan kept across the last three calls before verification. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustAccepted (Surface)
open HayateRustRoles (singleGate)
open HayateRustCalls (Call)
open HayateRustSource (count)
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 62000
namespace MachineCode.Blocks.Fresh
open Parents (Before)
open Loop (overwrite producer signal unequal same_value)
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterRef
open Loop.Wiring (Wired taken keyState keyFixed keyBody)
open Loop.Wiring.Prelude (Transition Walk Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Scratch (Hop Protected safeAt plainStep)
variable {α S : Type} {i j k l d n t u fn slot src dst : Nat}
    {lib : Imports S} {mem origin after m₀ m₁ m₂ m₃ : Heap}
    {xs rows digits : List Datum} {ptr : Addr} {api : Surface} {packet : Datum}
    {radix : Radix} {other : Other} {keep pcs : List Nat}
    {pick : Decode α S} {entry : Input α S} {solo : Bool}
open Erasure (State written)
open HayateRustUllbcStore (replace)
open HayateRustUllbcEffects (effects)
open HayateRustTokens (Token)
open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
open Parents (Existing ambient localPointer)
open Loop.Wiring (front)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
    {ps : List (Passage S)} {p p' e : Passage S} {ev : Receipt}
    {a : Call α} {id tag : Nat} {fs : FoldSite}
    {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {pw : PowerMethods} {main : Bool} {gp : FoldParams}
open Loop (Incoming uniqueFrom)
open NativeRootMessage (Digest)
variable {ids : Fin 4 → Digest} {back : Incoming} {r : Passage S}
    {z : Datum} {result : List Datum} {t₁ t₂ : Heap} {P : Heap → Prop}
variable {ℓ : Nat} {proofs weights : List Datum} {keys gates : Datum}
    {shape : ShapeBuilder} {dims : Dimensions} {test₀ : DigitTest}
    {rs : List (List Datum)} {sh : Datum}
open HayateRustUllbcEffects (base)
variable {nf : Nat} {terms : List Datum} {q : Passage S} {ev₁ ev₂ : Receipt}

def FoldSite.transcript (fs : FoldSite) (id : Nat) : Root :=
  match fs with
  | .fused => .localSlot 145
  | .prefixed => .localSlot 165
  | .key => .allocation (2*(2*id)+1)

def FoldSite.childId (fs : FoldSite) (id : Nat) :=
  match fs with
  | .fused => 2*145
  | .prefixed => 2*165
  | .key => 2*(2*(2*id)+1)+1

def FoldSite.live (fs : FoldSite) :=
  [1,fs.paramSlot,fs.widthSlot,fs.digitsSlot,fs.weightsSlot,fs.proofSlot]

structure FoldContext (fs : FoldSite) (api : Surface) (ptr : Addr)
    (ℓ id num width : Nat) (z : Datum) (weights : List Datum) (mem : Heap) : Prop where
  profile : FoldProfile fs mem ptr num width
  columns : mem (.localSlot fs.widthSlot) = .bits width
  digits : mem (.localSlot fs.digitsSlot) = .bits fs.digitCount
  rows : mem (.localSlot fs.weightsSlot) = .vector weights
  reference : mem (.localSlot fs.proofSlot) = .pointer (fs.proofAddr api ℓ) none
  proof : (fs.proofAddr api ℓ).load mem = some z
  transcript : fs.main = false → mem (.localSlot 1) = transcriptRef id
  separate : base (migrate push (fs.proofAddr api ℓ)) ≠ some (.allocation (fs.childId id))

theorem FoldContext.kept (args : FoldContext fs api ptr ℓ id num width z weights mem)
    (saved : SavedSlots fs.live mem after) :
    FoldContext fs api ptr ℓ id num width z weights after :=
  ⟨args.profile.kept saved (by simp [FoldSite.live]),
    (saved.slot_eq (by simp [FoldSite.live])).trans args.columns,
    (saved.slot_eq (by simp [FoldSite.live])).trans args.digits,
    (saved.slot_eq (by simp [FoldSite.live])).trans args.rows,
    (saved.slot_eq (by simp [FoldSite.live])).trans args.reference,
    (saved.load (fs.packet_outer api ℓ)).trans args.proof,
    fun h => (saved.slot_eq List.mem_cons_self).trans (args.transcript h),args.separate⟩

theorem FoldPacket.disjoint (data : FoldPacket fs api packet ℓ mem) (id : Nat) :
    base (migrate push (fs.proofAddr api ℓ)) ≠ some (.allocation (fs.childId id)) := by
  have baseEq : base (migrate push (fs.proofAddr api ℓ)) = some (.allocation (2*ℓ+1)) := by
    cases fs <;> cases api <;> rfl
  rw [baseEq]
  intro conflict
  have same := Root.allocation.inj (Option.some.inj conflict)
  cases fs with
  | fused | prefixed => simp only [FoldSite.childId] at same;omega
  | key =>
    have out := data.separate rfl
    simp only [FoldSite.childId] at same
    simp only [shield, Bool.true_and, Bool.not_eq_true',beq_eq_false_iff_ne] at out
    omega

theorem KeyOrigin.fold_transcript (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (seen : Reach lib pick entry fs.parent x mem xs ans y a)
    (prior : Before lib fs.parent fs.vars (enter fs.parent mem xs) after) :
    ∃ id, fs.main = false → after (.localSlot 1) = transcriptRef id := by
  cases fs with
  | fused | prefixed => exact ⟨0,nofun⟩
  | key =>
    have root := (init.frame (solo := false) seen nofun).1
    obtain ⟨id,tx⟩ := (init.storage.key_live root std read prior (by decide +kernel)).transcript root
    exact ⟨id,fun _ => tx⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
