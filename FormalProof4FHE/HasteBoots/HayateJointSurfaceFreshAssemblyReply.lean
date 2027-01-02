module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshAssemblyReady

@[expose] public section
/-! An executed success extraction rules out the assembler error and fixes its entire result. -/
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
open Loop.Wiring.Prelude (okValue)
variable {build : SwitchBuilders} {reg points : List Datum} {arg result₀ : Datum}
open Parents (Locals)
variable {cols coeffs : List Datum} {m : Heap} {proof : Datum}
def FoldSite.errTag (fs : FoldSite) := if fs.main then 36 else 583

def FoldSite.claimTail (fs : FoldSite) := [fs.branchClaims,fs.tagClaims,fs.copyClaims]

theorem FoldSite.claim_failure (path : Walk lib fs.parent fs.claimTail mem after)
    (live : v.present = some v)
    (err : mem (.localSlot (fs.claimsReply - 1)) = .data (fs.flowClaims + 1) (some 1) [v]) : False := by
  obtain ⟨m,branch,path⟩ := path.uncons
  obtain ⟨m',tag,last⟩ := path.uncons
  let bad := Datum.data fs.flowClaims (some 1) [.data fs.errTag (some 1) [v]]
  have broke : m (.localSlot fs.claimsFlow) = bad := by
    exact branch.observed (d := fs.claimsFlow) (by
      intro x fuel depth
      rw [←overwrite err]
      cases v <;> try contradiction
      all_goals cases fs <;> rfl)
  have flow : m' (.localSlot fs.claimsFlow) = bad := by
    exact tag.observed (d := fs.claimsFlow) (by
      intro x fuel depth
      rw [←overwrite broke]
      cases fs <;> rfl)
  obtain ⟨p,_,_,valid,pc,rfl,_⟩ := last.single
  have exec : (source fs.parent fs.copyClaims).bind
      (fun b => localSteps b.body p.mem) = some p.middle := by
    rw [←pc,valid.hit,Option.bind_some,valid.localRun]
  rw [←overwrite flow] at exec
  have no : (source fs.parent fs.copyClaims).bind
      (fun b => localSteps b.body (replace p.mem (.localSlot fs.claimsFlow) bad)) =
        none := by cases fs <;> rfl
  rw [no] at exec
  contradiction

theorem FoldSite.claim_success (path : Walk lib fs.parent fs.claimTail mem after)
    (ok : mem (.localSlot (fs.claimsReply - 1)) = okValue (fs.flowClaims + 1) (.vector reg)) :
    after (.localSlot fs.claimsSlot) = .vector reg := by
  obtain ⟨m,branch,path⟩ := path.uncons
  obtain ⟨m',tag,last⟩ := path.uncons
  have good : m (.localSlot fs.claimsFlow) = .data fs.flowClaims (some 0) [.vector reg] := by
    apply branch.observed
    intro x fuel depth
    rw [←overwrite ok]
    cases fs <;> rfl
  have flow : m' (.localSlot fs.claimsFlow) = .data fs.flowClaims (some 0) [.vector reg] := by
    apply tag.observed
    intro x fuel depth
    rw [←overwrite good]
    cases fs <;> rfl
  apply last.single.observed
  intro x fuel depth
  rw [←overwrite flow]
  cases fs <;> rfl

theorem FoldSite.claims_accepted {out : Option (List Datum)}
    (path : Walk lib fs.parent (fs.mapClaims :: fs.claimTail) mem after)
    (slot₀ : after (.localSlot fs.claimsSlot) = .vector reg)
    (reply : mem (.localSlot fs.claimsReply) = claimResult false out) : out = some reg := by
  obtain ⟨m,map₀,rest⟩ := path.uncons
  cases out with
  | none =>
    obtain ⟨err,live,bad⟩ := map_error_step (src := fs.claimsReply)
      (dst := fs.claimsReply - 1) (fromTag := 213) (ty := fs.flowClaims + 1)
      map₀ (by cases fs <;> rfl) (by rw [←overwrite reply]; cases fs <;> rfl)
    exact (claim_failure rest live bad).elim
  | some cs =>
    have same : m (.localSlot (fs.claimsReply - 1)) =
        okValue (fs.flowClaims + 1) (.vector cs) := by
      apply map₀.observed
      intro x fuel depth
      rw [←overwrite reply]
      cases fs <;> rfl
    exact congrArg some (Datum.vector.inj ((claim_success rest same).symm.trans slot₀))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
