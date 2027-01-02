module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFactorOutcome

@[expose] public section
/-! Resolve the eight input cells of the shared terminal factor routine. -/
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
open HayateRustUllbcHashState (encode)
open HayateRustTokens (Token)
open Wire (Bytes)
open Loop.Wiring.Prelude (okValue)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {test : Heap → Prop} {compute : PairMethod} {label : Bytes}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
open Loop.Wiring.Prelude (ReadOnly)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
variable {pp : Addr} {q : Datum}
open Loop (Incoming uniqueFrom)
variable {ps : List (Passage S)} {p p' e : Passage S} {back : Incoming} {ev : Receipt}
    {a : Call α} {id tag : Nat}
open NativeRootMessage (Digest)
open Parents (Locals readPart ambient)
open Loop.Wiring.Scratch (splitSteps locals_kept)
variable {ids : Fin 4 → Digest} {lo len cell : Nat} {m : Heap} {arg body : Datum}
open HayateRustUllbcEffects (base)
open HayateRustSource (sourceBody)
open HayateRustUllbcStore (away root_eq)
open Parents (Prepared)
variable {pin total : Nat} {table₀ : Addr} {fields₀ : HeaderData}
    {dims : Dimensions} {test₀ : DigitTest} {mid₀ : Heap}
open HayateRustMir (Tick SiteRef)
open HayateRustVerifiers (role)
variable {ref : SiteRef} {x₁ y₁ : S} {qs : List (Passage S)} {ys : List Datum}
    {ans₁ : Reply} {a₁ : Call α} {fuel₁ depth₁ : Nat} {post₁ : Heap} {bb : Bool}
variable {pts input head₀ tail₀ : Datum} {reg : List Datum} {out : Option (List Datum)}
variable {build : SwitchBuilders} {P : Heap → Prop}
variable {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {arg₁ arg₂ : Datum} {r : Passage S} {m₄ m₅ m₆ m₇ m₈ : Heap}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
variable {cells₀ endRows : List Datum} {ty off : Nat} {place : Place}
variable {q₀ : Passage (State α T)} {ps₁ : List (Passage (State α T))}
variable {expected equality factorRow : List Datum} {ans₂ : Reply}
    {m₉ m₁₀ m₁₁ m₁₂ m₁₃ m₁₄ m₁₅ m₁₆ : Heap}
variable {shape : ShapeBuilder} {sh : Datum}
open Loop.Wiring.Prelude (keyConfig)
variable {a₀ b₀ z₀ : Datum} {cfgRef shapePtr endPtr : Addr}
    {answers : List Datum} {qvs : List Datum}
open Parents (localPointer)
variable {checks : EndChecks} {sub₀ : Datum}
variable {cfg₀ ac₀ mask₀ proof₀ : Addr} {acc masks values terms : List Datum}
    {scalar nf : Nat}
open Parents (apart)
def factorShape (num width nf : Nat) (terms : List Datum) :=
  Datum.data 153 none [.bits num,.bits width,.bits nf,.vector terms]

def factorList (num width : Nat) (acc masks : List Datum) (scalar : Nat)
    (rows values : List Datum) :=
  [keyConfig,.bits width,.bits num,.vector acc,.vector masks,.data 5 none [.bits scalar],
    .vector rows,.vector values]

def factorPoint (solo : Bool) :=
  (Addr.root (.localSlot (endSlot solo))).field (.adt 333 none) 0

def endView (addr : Addr) (xs : List Datum) := Datum.pointer addr (some xs.length)

def factorLoans (solo : Bool) := if solo then [9,10,239] else [9]

structure FactorData (solo : Bool) (cfg ac mask proof : Addr) (acc masks rows values : List Datum)
    (mem : Heap) : Prop where
  config : cfg.load mem = some keyConfig
  column : ac.load mem = some (.vector acc)
  vector : mask.load mem = some (.vector masks)
  query : (factorPoint solo).load mem = some (.vector rows)
  value : proof.load mem = some (.vector values)

theorem FactorData.evaluate_args
    (data : FactorData solo cfg₀ ac₀ mask₀ proof₀ acc masks rows values mem)
    (a : xs[0]? = some (.pointer cfg₀ none)) (b : xs[1]? = some (.bits width))
    (c : xs[2]? = some (.bits num)) (e : xs[3]? = some (endView ac₀ acc))
    (g : xs[4]? = some (endView mask₀ masks)) (h : xs[5]? = some (.data 5 none [.bits scalar]))
    (j : xs[6]? = some (endView (factorPoint solo) rows)) (k : xs[7]? = some (endView proof₀ values))
    (res : checks.make mem xs = some v) :
    ∃ out, checks.factors (factorList num width acc masks scalar rows values) = some out ∧
      v = factorReply out := by
  unfold EndChecks.make at res
  split at res <;> try contradiction
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at a b c e g h j k
  rw [a,b,c,e,g,h,j,k] at res
  have setup : borrowOne mem (.pointer cfg₀ none) = some keyConfig := data.config
  simp only [setup,endView,read_vector data.column,read_vector data.vector,read_vector data.query,
    read_vector data.value,Option.bind_eq_bind,Option.bind_some] at res
  obtain ⟨out,done,reply⟩ := Option.bind_eq_some_iff.mp res
  exact ⟨out,done,(Option.some.inj reply).symm⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
