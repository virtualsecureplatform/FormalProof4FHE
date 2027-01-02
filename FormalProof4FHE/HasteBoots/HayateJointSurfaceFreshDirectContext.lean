module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDirectWidth

@[expose] public section
/-! Link the direct product sites to the submitted proof, profile, transcript and digit count. -/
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
variable {b : Bool} {zv : Datum} {m₄ m₅ : Heap}
def directReceiver (b : Bool) (id : Nat) :=
  if b then localPointer 99 else transcriptRef id

def directChildId (b : Bool) (id : Nat) := if b then 2*99 else 2*(2*(2*id)+1)+1

structure DirectContext (b : Bool) (api : Surface) (ptr : Addr) (ℓ id num width : Nat)
    (z : Datum) (mem : Heap) : Prop where
  profile : FoldProfile (productSite b) mem ptr num width
  columns : b = true → mem (.localSlot 39) = .bits width
  digits : mem (.localSlot (directDigitSlot b)) = .bits (productSite b).digitCount
  reference : mem (.localSlot (directData b)) = .pointer ((productSite b).envelope api ℓ) none
  proof : (directAddr b api ℓ).load mem = some z
  transcript : b = false → mem (.localSlot 1) = transcriptRef id
  separate : base (migrate push (directAddr b api ℓ)) ≠ some (.allocation (directChildId b id))

theorem directAddr_outer (b : Bool) (api : Surface) (ℓ : Nat) : OuterRef (directAddr b api ℓ) := by
  cases b <;> cases api <;> intro _ <;> exact nofun

theorem directAddr_disjoint
    (safe : b = false → shield true [] (.allocation ℓ) = true) :
    base (migrate push (directAddr b api ℓ)) ≠ some (.allocation (directChildId b id)) := by
  have baseEq : base (migrate push (directAddr b api ℓ)) = some (.allocation (2*ℓ+1)) := by
    cases b <;> cases api <;> rfl
  rw [baseEq]
  intro conflict
  have same := Root.allocation.inj (Option.some.inj conflict)
  cases b with
  | true => change 2*ℓ+1 = 2*99 at same;omega
  | false =>
    have out := safe rfl
    change 2*ℓ+1 = 2*(2*(2*id)+1)+1 at same
    simp only [shield, Bool.true_and, Bool.not_eq_true',beq_eq_false_iff_ne] at out
    omega

theorem ProductSource.direct_context
    (src₀ : ProductSource lib pick entry (productSite b) packet 1 num width build₀)
    (stored : InHeaderPacket packet (directAddr b entry.api) z)
    (seen : Reach lib pick entry (role b .direct16) x mem xs ans y a)
    (prior : Before lib (role b .direct16) (directVars b) (enter (role b .direct16) mem xs) after) :
    ∃ ptr ℓ id, DirectContext b entry.api ptr ℓ id num width z after := by
  obtain ⟨_,stamps,geom⟩ := src₀.geometry
  obtain ⟨_,_,_,std,read,_⟩ := src₀.prelude
  have init := src₀.init
  cases b with
  | true =>
    have context := stamps.rotation_fields (v := .direct16) geom seen
    have saved := rotation_saved (v := .direct16) init.storage init.host prior (by decide +kernel)
    obtain ⟨arg,ptr,data⟩ := context.existing saved
    have site := (Parents.front_of_reach init.seed init.host.foreign init.fixed seen).direct rfl
    obtain ⟨ℓ,cell,ref⟩ := site.2.proof
    have present : enter (role true .direct16) mem xs (.allocation ℓ) ≠ .vacant := by rw [cell]; exact init.live
    have nums := src₀.numbers .direct16 _ _ _ _ _ _ _ _ seen prior (by decide +kernel)
    exact ⟨ptr,ℓ,0,.of_record arg data,fun _ => src₀.rotation_width seen prior,nums.digits,
      saved.proof.trans ref,stored ℓ _ ((saved.occupied _ present).trans cell),nofun,
      directAddr_disjoint nofun⟩
  | false =>
    obtain ⟨root,ℓ,out,cell,ref⟩ := init.frame (solo := true) seen (fun _ => rfl)
    have live := init.storage.key_live root std read prior (by decide +kernel)
    obtain ⟨id,tx⟩ := live.transcript root
    have context := stamps.switch_fields (solo := true) geom seen
    obtain ⟨arg,ptr,_,data⟩ := init.storage.extraction_profile (solo := true)
      (num := num) (width := width) root.transcript context prior (by decide +kernel)
    exact ⟨ptr,ℓ,id,.of_record arg data,nofun,live.digits,
      (live.inputs.slot (by decide)).trans ref,stored ℓ _ ((live.inputs (.allocation ℓ) out).trans cell),
      fun _ => tx,directAddr_disjoint (fun _ => out)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
