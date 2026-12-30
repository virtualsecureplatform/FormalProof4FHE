module
public import FormalProof4FHE.HasteBoots.HayateRustSource.External
public import FormalProof4FHE.HasteBoots.HayateRustPrivacy

@[expose] public section
/-!
# Resolve monitored external calls against release declarations
-/
namespace FormalProof4FHE.HasteBoots.HayateRustExternalSites

open HayateRustCalls HayateRustMir HayateRustSource
open HayateRustPrivacy (places slots)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

open HayateRustSource.External (Kind Declaration atBlock)
variable {i j : Nat} {bb : Block} {ref : SiteRef} {op : Instruction}
    {name : String} {mode : Option Poll}
/-- Synthetic comparisons and return markers originate in the
    caller's MIR and have no separate function declaration. -/
def localMarker (s : String) :=
  s == "mir::return" || s == "mir::dimension" || s == "mir::version" ||
    s == "mir::empty_trailer"

def matchesPoll : Kind → Option Poll → Bool
  | .result, some .result => true
  | .boolean, some .expectTrue | .boolean, some .expectFalse => true
  | .boolean, none | .value, none => true
  | _,_ => false

def valid (i j : Nat) (ref : SiteRef) (mode : Option Poll) :=
  let site := (methods i).sites ref.letter
  match site.target with
  | .body _ => true
  | .foreign name =>
    if localMarker name then true else
    match atBlock i j,site.operands[ref.form]? with
    | some entry,some args =>
      ref.point == 2 * j && entry.letter == ref.letter &&
        entry.decl.symbol == name && entry.decl.inputs.length == args.length &&
        matchesPoll entry.decl.kind mode
    | _,_ => false

def check (i j : Nat) : Instruction → Bool
  | .invoke ref _ how worker =>
    valid i j ref (some how) && worker.all (fun cb => valid i j cb none)
  | .visit ref => valid i j ref none
  | _ => true

def trailer (i j : Nat) : Terminator → Bool
  | .bool _ _ _ (some ref) => valid i j ref none
  | _ => true

def block (i : Nat) (bb : Block) :=
  bb.instructions.all (check i bb.number) && trailer i bb.number bb.endOp

set_option maxHeartbeats 380000000 in
set_option maxRecDepth 66000 in
theorem verified : (List.range count).all (fun i =>
    (methods i).blocks.all (block i)) = true := by
  decide +kernel
/-- Transfer the polling convention of the exact instruction, including
    calls made by workers, return markers, and conditional exit hooks. -/
def Position (bb : Block) (ref : SiteRef) : Option Poll → Prop
  | some how => ∃ d worker, Instruction.invoke ref d how worker ∈ bb.instructions
  | none => Instruction.visit ref ∈ bb.instructions ∨
    (∃ main d how, Instruction.invoke main d how (some ref) ∈ bb.instructions) ∨
    ∃ d y n, bb.endOp = .bool d y n (some ref)

theorem checked (top : i < count) (hit : bb ∈ (methods i).blocks)
    (site : ref ∈ places bb) :
    ∃ mode, Position bb ref mode ∧ valid i bb.number ref mode = true := by
  have all := List.all_eq_true.mp verified i (List.mem_range.mpr top)
  have ⟨body,exit⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ hit)
  rcases List.mem_append.mp site with op|out
  · obtain ⟨ins,member,inSlot⟩ := List.mem_flatMap.mp op
    have ok := List.all_eq_true.mp body _ member
    cases ins with
    | put | unwrap => cases inSlot
    | visit f =>
      have same : ref = f := List.mem_singleton.mp inSlot
      subst f
      exact ⟨none,.inl member,ok⟩
    | invoke main d how worker =>
      obtain ⟨call,workers⟩ := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp inSlot with rfl|inside
      · exact ⟨some how,⟨d,worker,member⟩,call⟩
      cases worker with
      | none => cases inside
      | some cb =>
        have eq : ref = cb := List.mem_singleton.mp inside
        subst cb
        exact ⟨none,.inr (.inl ⟨_,_,_,member⟩),workers⟩
  · split at out
    · rename_i d y n f atExit
      have eq : ref = f := List.mem_singleton.mp out
      subst f
      rw [atExit] at exit
      exact ⟨none,.inr (.inr ⟨_,_,_,atExit⟩),exit⟩
    · cases out
/-- The block uniquely selects the declaration even for overloaded
    names. Its declared arity counts the projected operand slots. -/
def Resolved (i : Nat) (bb : Block) (ref : SiteRef) (name : String)
    (decl : Declaration) :=
  atBlock i bb.number = some ⟨ref.letter,decl⟩ ∧ ref.point = 2 * bb.number ∧
    decl.symbol = name ∧
    (∃ args, ((methods i).sites ref.letter).operands[ref.form]? = some args ∧
      decl.inputs.length = args.length) ∧
    ∃ mode, Position bb ref mode ∧ matchesPoll decl.kind mode = true

theorem resolved (top : i < count) (hit : bb ∈ (methods i).blocks)
    (site : ref ∈ places bb) (fn : ((methods i).sites ref.letter).target = .foreign name)
    (external : localMarker name = false) :
    ∃ decl, Resolved i bb ref name decl ∧
      ∀ other, Resolved i bb ref name other → other = decl := by
  obtain ⟨mode,pos,ok⟩ := checked top hit site
  simp only [valid,fn,external,Bool.false_eq_true,ite_false] at ok
  split at ok
  · rename_i entry actual loc args
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨point,letter⟩,symbol⟩,arity⟩,reply⟩ := ok
    refine ⟨entry.decl,⟨?_,point,symbol,⟨_,args,arity⟩,mode,pos,reply⟩,?_⟩
    · rw [loc,← letter]
    intro next h
    exact congrArg External.Link.decl (Option.some.inj (h.1.symm.trans loc))
  · contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustExternalSites
