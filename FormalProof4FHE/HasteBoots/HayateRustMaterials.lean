module
public import FormalProof4FHE.HasteBoots.HayateRustAssembly

@[expose] public section
/-!
# Key columns and parameter lists

The transcript receives the parameter contexts in a fixed order.
The commitment builder receives references to every root in the
corresponding public key. Follow both data paths through the wrappers.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustMaterials

open HayateRustCalls HayateRustFlow HayateRustRun HayateRustChain HayateRustSource
open HayateRustEntry (Entry)
open HayateRustRoles (singleGate)
open HayateRustDeferred (path)
open HayateRustSchedule (extension)
open HayateRustVerifiers

set_option maxHeartbeats 3200000
set_option maxRecDepth 26000

variable {α S : Type} {m : Model α} {fx : Effects α S} {a : Call α} {r : Local α}
    {t : List (Event (Call α))} {b : Bool} {k : Entry} {x y z : S}

variable {c : Call α}


open HayateRustAssembly (keyListId)
open HayateRustDeferred (active)
abbrev keyColumns := "snarks::packed_oracle::key_columns"
def publicKey (b : Bool) (a : Call α) := if b then (a.arg 1).get 1 else a.arg 2

def rootList (b : Bool) (a : Call α) := (publicKey b a).get (if b then 0 else 2)

theorem oracle_call (pre : Chain (At m fx b k a r t) (head b k) x y) :
    ∃ u v c, c.arg 0 = (params b a).get 2 ∧ c.arg 1 = publicKey b a ∧
    r (keyListId b k) = c.out ∧
    Run library m fx (.body (if b then mainOracles.id else switchOracles.id)) c u v := by
  have seen : Present (keyListId b k) (head b k) := by
    cases b <;> cases k <;> simp [Present,head,path,keyListId,offset,singleGate]
  obtain ⟨u,v,c,_,⟨out,_,args⟩,run⟩ := from_path pre seen
  refine ⟨u,v,c,?_⟩
  cases b <;> cases k <;> exact ⟨args.1,args.2.1,out,run⟩

theorem oracles
    (h : Run library m fx (.body (if b then mainOracles.id else switchOracles.id)) a x y) :
    ∃ u v c, c.arg 0 = a.arg 0 ∧ c.arg 1 = (a.arg 1).get (if b then 0 else 2) ∧
      a.out = c.out ∧ Run library m fx (.foreign keyColumns) c u v := by
  obtain ⟨r,t,tr,seq⟩ := decompose h
  have through : Follows (path [1,2,3]) t := by
    cases b
    · exact switchOracles.order (active tr)
    exact mainOracles.order (active tr)
  obtain ⟨u,_,rest⟩ := (seq _ through).next
  obtain ⟨v,⟨c,_,⟨ret,_,args⟩,run⟩,tail⟩ := rest.next
  obtain ⟨_,⟨_,_,⟨_,_,out⟩,_⟩,_⟩ := tail.next
  refine ⟨u,v,c,?_⟩
  cases b <;> exact ⟨args.1,args.2.1,out.1.trans ret,run⟩

theorem key_call (pre : Chain (At m fx b k a r t) (head b k) x y) :
    ∃ u v c, c.arg 0 = (params b a).get 2 ∧ c.arg 1 = rootList b a ∧
      r (keyListId b k) = c.out ∧ Run library m fx (.foreign keyColumns) c u v := by
  obtain ⟨_,_,_,hp,hk,ho,run⟩ := oracle_call pre
  obtain ⟨u,v,c,hp',hr,ho',pass⟩ := oracles run
  exact ⟨u,v,c,hp'.trans hp,hr.trans (by rw [hk];rfl),ho.trans ho',pass⟩
def switchParams (v : Value α) :=
  [v.get 0,v.get 1,v.get 2,v.get 3,v.get 4,v.get 5]

def mainParams (v : Value α) :=
  switchParams v ++ [(v.get 6).get 0,(v.get 6).get 1,(v.get 6).get 2,(v.get 6).get 3,v.get 7] ++
    switchParams (v.get 8)

def manifestIndex (k : Entry) := match k with
  | .direct16 => 10
  | .batch => 16
  | .general17 => 21
theorem remaining {R : S → S → Prop} {T : Nat → S → S → Prop} {ps : Plan} {i : Nat}
    (h : Chain T ps x y) (has : Present i ps) (refl : ∀ t, R t t)
    (trans : ∀ {u v w}, R u v → R v w → R u w)
    (step : ∀ {j u v}, T j u v → R u v) :
    ∃ u v, T i u v ∧ R v y := by
  induction h with
  | nil => contradiction
  | cons _ mem call tail ih =>
    rcases has with eq|later
    · rw [eq] at mem
      cases List.mem_singleton.mp mem
      exact ⟨_,_,call,tail.fold refl trans step⟩
    · exact ih later

theorem main_call {R : S → S → Prop}
    (pre : Chain (At m fx true k a r t) (head true k) x y)
    (refl : ∀ v, R v v) (trans : ∀ {u v w}, R u v → R v w → R u w)
    (step : ∀ {name c u v}, fx.leaf name c u v → R u v) :
    ∃ u v c, c.arg 0 = .fields (mainParams (a.arg 0)) ∧ r (manifestIndex k) = c.out ∧
      Run library m fx (.body paramContexts.id) c u v ∧ R v y := by
  have seen : Present (manifestIndex k) (head true k) := by
    cases k <;> simp [Present,head,path,manifestIndex]
  obtain ⟨u,w,⟨h,_,bound,run⟩,after⟩ := remaining pre seen refl trans (by
    rintro _ _ _ ⟨_,_,_,call⟩
    exact call.fold refl trans (fun _ leaf => step leaf))
  have args : h.arg 0 = a.arg 0 ∧ r (manifestIndex k) = h.out := by
    cases k <;> exact ⟨bound.2.2.1,bound.1⟩
  have nested : Run library m fx (.body parentContexts.id) h u w := by cases k <;> exact run
  obtain ⟨s,es,tr,seq⟩ := decompose nested
  have through : Follows (path [1,2]) es := parentContexts.order (active tr)
  obtain ⟨v,⟨c,_,⟨ret,_,inputs⟩,pass⟩,tail⟩ := (seq _ through).next
  obtain ⟨_,⟨_,_,⟨_,_,out⟩,done⟩,endPath⟩ := tail.next
  rw [← endPath.done] at after
  refine ⟨_,v,c,?_,args.2.trans (out.1.trans ret),pass,
    trans (done.fold refl trans (fun _ leaf => step leaf)) after⟩
  rw [← args.1]
  exact inputs.1

theorem batch_call (many : singleGate k = false)
    (pre : Chain (At m fx false k a r t) (head false k) x y) :
    ∃ u v c, c.arg 0 = .fields (switchParams (a.arg 1)) ∧ r 16 = c.out ∧
      Run library m fx (.body paramContexts.id) c u v := by
  have seen : Present 16 (head false k) := by
    cases k
    · cases many
    all_goals simp [Present,head,path]
  obtain ⟨u,v,c,_,⟨out,_,args⟩,pass⟩ := from_path pre seen
  cases k
  · cases many
  all_goals exact ⟨u,v,c,args.1,out,pass⟩
end FormalProof4FHE.HasteBoots.HayateRustMaterials
