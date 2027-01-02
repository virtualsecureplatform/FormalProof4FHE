module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSharedRequest

@[expose] public section
/-! Relocate the product request into its callee, with isolated shape, proof and weight reads. -/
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
variable {build₀ : Nat → Nat → Nat → Option Datum}

theorem FoldSite.shape_apart (fs : FoldSite) (id : Nat) :
    base (migrate push (.root (.localSlot fs.shapeSlot))) ≠ some (.allocation (fs.childId id)) := by
  cases fs with
  | fused | prefixed => simp only [childId]; decide
  | key =>
    change some (Root.allocation (2*378)) ≠ some (.allocation (2*(2*(2*id)+1)+1))
    simp only [ne_eq,Option.some.injEq,Root.allocation.injEq]
    omega

theorem FoldSite.rows_apart (fs : FoldSite) (id : Nat) :
    base (migrate push (.root (.localSlot fs.weightsSlot))) ≠ some (.allocation (fs.childId id)) := by
  cases fs with
  | fused | prefixed => simp only [childId]; decide
  | key =>
    change some (Root.allocation (2*276)) ≠ some (.allocation (2*(2*(2*id)+1)+1))
    simp only [ne_eq,Option.some.injEq,Root.allocation.injEq]
    omega

def SharedInput (fs : FoldSite) (sh z : Datum) (rs : List (List Datum)) (mem : Heap) :=
  ∃ gp, FoldInput gp mem ∧ gp.layout = sh ∧ gp.data = z ∧ gp.rows = rs ∧ gp.count = fs.arity

theorem ProductRequest.entered (req : ProductRequest fs api ptr ℓ id
      (factorShape num width nf terms) (foldCell proofs keys gates) (roundCells rs) mem xs)
    (shapePush : value push (factorShape num width nf terms) = factorShape num width nf terms)
    (proofPush : value push (foldCell proofs keys gates) = foldCell proofs keys gates)
    (rowPush : value push (.vector (roundCells rs)) = .vector (roundCells rs)) :
    SharedInput fs (factorShape num width nf terms) (foldCell proofs keys gates) rs
      (enter 30 mem xs) := by
  let gp : FoldParams := ⟨fs.childId id,migrate push (profileRole ptr fs.profile),
    migrate push (.root (.localSlot fs.shapeSlot)),migrate push (fs.proofAddr api ℓ),
    migrate push (.root (.localSlot fs.weightsSlot)),num,width,nf,terms,proofs,keys,gates,rs,fs.arity⟩
  have shape₀ : (Addr.root (.localSlot fs.shapeSlot)).load mem =
      some (factorShape num width nf terms) := by rw [Addr.load,req.layout]; rfl
  have rows₀ : (Addr.root (.localSlot fs.weightsSlot)).load mem =
      some (.vector (roundCells rs)) := by rw [Addr.load,req.rows]; rfl
  refine ⟨gp,⟨?_,?_,?_,?_,?_,?_,
    ⟨outer_enter shape₀ shapePush 30 xs,fs.shape_apart id⟩,
    ⟨outer_enter req.data proofPush 30 xs,req.separate⟩,
    ⟨outer_enter rows₀ rowPush 30 xs,fs.rows_apart id⟩⟩,rfl,rfl,rfl,rfl⟩
  all_goals
    rw [req.args]
    dsimp only [gp]
    cases fs <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
