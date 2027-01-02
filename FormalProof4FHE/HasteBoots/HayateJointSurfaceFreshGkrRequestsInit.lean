module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRequests

@[expose] public section
/-! Allocate an empty output using the top slice length and test the request cursor. -/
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

open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcHashState (message)
open HayateRustUllbcRelocate (map_eq)
open NativeTranscript (utf8)
variable {pp₀ : Addr} {c₀ arg : Datum} {bytes : Bytes} {top : List Datum}
open Parents (localPointer)
variable {tr₀ : Addr} {pts cur : List Datum}
variable {tree : TreeOperations}
open HayateLeaves (Sextic)
open Loop.Wiring (front)
variable {layer₀ : Nat} {polys rhos : List Datum} {claim update : Sextic} {poly : Datum}
    {addr₀ : Addr} {flag : Bool} {r₀ : List Datum}
variable {alg : CubicOperations}
open HayateRustUllbcEffects (base)
open HayateRustUllbcEval (tagOrBits)
variable {proof : Addr} {pairs weights : List Datum} {p₀ v₀ : Addr}
    {weight expected result₀ : Sextic} {qs : List Datum} {sum₀ : Sextic} {ns₀ : List Nat}
variable {cub : CubicOperations} {layer : LayerOperations}
variable {la : LayerArgs}
variable {read₀ : CubicRead}
variable {apply₀ : List Datum → List Datum → Option Sextic} {out eq₀ prod : Sextic}
variable {layers seen pts' cur' : List Datum}
variable {pw table : List Datum} {ns' : List Nat}
open Erasure (Base instrument)
variable {draw : DrawOperations}
variable {rep : RepeatOperations} {ra : RepeatArgs} {u₀ lhs rhs : Sextic} {mults : List Datum}
variable {ta : TopArgs} {logical reps : Nat} {slots : List Datum}
theorem TopInput.initialize
    (args : TopInput ta mem) (calls : TopMethods machine)
    (ran : Resumes machine 68 post stop (some 0) mem start) :
    ∃ mid m, SameSession start mid [] ∧ TopState ta 0 [] m ∧
      Resumes machine 68 post stop (some 5) m mid := by
  obtain ⟨_,locals⟩ := ran.locals
  obtain ⟨m,save,eq,_⟩ := front_suffix (off := 14) (keep := [1,2,3,4]) locals (by decide +kernel)
  have p := (save.slot_eq (by decide)).trans args.top
  have step₀ := front_step (i := 68) (j := 0) (off := 14)
    (by intro b hit; cases hit; rfl)
    (borrow_run (dst := 7) (a := 57613) (b := 31297) (c := 533) (e := 57614) p)
  have wire := eq.trans step₀
  have sent : Wired 68 0 mem [endView ta.evals ta.top] [1,2,3,4] := by
    constructor <;> rw [taken,wire]
    · rfl
    exact save.trans ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,m₀,s₁,k₁,_,len,tail⟩ := ran.slice_size (d := 6) (fn := 1536) (pc := some 2)
    calls.length (by decide +kernel) (fun _ => rfl) sent (by decide)
  have alloc : Wired 68 2 m₀ [.bits ta.top.length] [1,2,3,4] := by
    rw [←overwrite len]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,m₁,v,held,read,s₂,_,rest⟩ :=
    tail.read (d := 5) (fn := 1974) (pc := some 4) calls.allocate (by decide +kernel)
      (fun _ => rfl) alloc
  have empty : Datum.vector [] = v := Option.some.inj read
  subst v
  obtain ⟨_,⟨saved,pos⟩,out⟩ := rest.local_step (pc := some 5)
    (test := fun after => SavedSlots [1,2,3,4,5] (replace m₁ (.localSlot 5) (.vector [])) after ∧
      after (.localSlot 8) = .bits 0) (by
      intro _ _
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  have keep := (held.write (d := 5) (.vector []) (by decide)).trans (saved.thin (by decide))
  exact ⟨_,_,s₁.silent s₂,⟨⟨args.kept (k₁.trans keep),pos⟩,saved.slot_eq (by decide)⟩,out⟩

theorem TopState.size_read
    (st : TopState ta idx seen mem)
    (calls : TopMethods machine)
    (ran : Resumes machine 68 post stop (some 5) mem start) :
    ∃ mid m, SameSession start mid [] ∧ TopState ta idx seen m ∧
      m (.localSlot 10) = .bits idx ∧ m (.localSlot 11) = .bits ta.rows.length ∧
      ta.rows.length < 2^64 ∧ Resumes machine 68 post stop (some 7) m mid := by
  let m := replace (replace (replace (replace (replace mem (.localSlot 9) .vacant)
    (.localSlot 10) .vacant) (.localSlot 10) (.bits idx)) (.localSlot 11) .vacant)
    (.localSlot 12) .vacant
  have h : m (.localSlot 2) = endView ta.requests ta.rows := st.requests
  have first : front 68 5 mem = lastFront 68 5 5 m := by
    unfold m; rw [←overwrite st.current]; rfl
  have step₀ := front_step (i := 68) (j := 5) (off := 5)
    (by intro b hit; cases hit; rfl)
    (borrow_run (dst := 12) (a := 57610) (b := 19642) (c := 533) (e := 57100) h)
  have eq := first.trans step₀
  have wire : Wired 68 5 mem [endView ta.requests ta.rows] topKeep := by
    constructor <;> rw [taken,eq]
    · rfl
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,_,_,live,read,same,rfl,rest⟩ :=
    ran.read (d := 11) (fn := 1335) (pc := some 7) calls.size (by decide +kernel)
      (fun _ => rfl) wire
  simp only [sliceSize,endView] at read
  split at read <;> try contradiction
  cases read
  exact ⟨_,_,same,st.kept (live.write (d := 11) (.bits ta.rows.length) (by decide)),
    by rw [taken,eq]; rfl,root_eq ..,by assumption,rest⟩

theorem TopState.guard
    (args : TopState ta idx seen mem)
    (index₀ : mem (.localSlot 10) = .bits idx) (length₀ : mem (.localSlot 11) = .bits ta.rows.length)
    (ran : Resumes lib 68 post y (some 7) mem x)
    (le : idx ≤ ta.rows.length) (fit : ta.rows.length < 2^64) :
    ∃ m, TopState ta idx seen m ∧
      Resumes lib 68 post y (some (if idx < ta.rows.length then 10 else 11)) m x := by
  apply ran.local_exit (check := fun m => SavedSlots topKeep mem m ∧
    m (.localSlot 9) = .bits (Visitor.ltWord idx ta.rows.length)) rfl
  · rw [←overwrite index₀,←overwrite length₀]
    exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩
  rintro m ⟨keep,bit⟩
  simp only [Visitor.ltWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (le.trans_lt fit),
    Nat.mod_eq_of_lt fit] at bit
  suffices ∃ m', runExit lib 68 7 m =
      some (some (if idx < ta.rows.length then 10 else 11),m') ∧ SavedSlots topKeep m m' by
    obtain ⟨_,hit,save⟩ := this
    exact ⟨_,hit,args.kept (keep.trans save)⟩
  rw [←overwrite bit]
  by_cases lt : idx < ta.rows.length
  · rw [ite_eq_left lt,decide_eq_true lt]
    exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  rw [ite_eq_right lt,decide_eq_false lt]
  exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
