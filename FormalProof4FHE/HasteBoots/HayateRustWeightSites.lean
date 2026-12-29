module
public import FormalProof4FHE.HasteBoots.HayateRustWhirProfile
public import FormalProof4FHE.HasteBoots.HayateRustDominance
public import FormalProof4FHE.HasteBoots.HayateRustBatchPath
public import FormalProof4FHE.HasteBoots.HayateRustSchedule

@[expose] public section
/-!
# Certify the paths that supply parameters, registries and points to sparse weights
-/
namespace FormalProof4FHE.HasteBoots.HayateRustWeightSites

open HayateRustFlow HayateRustCalls HayateRustSource
open HayateRustReservedLabels (letters occurs)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α D : Type} {i j k : Nat} {a : Call α} {r : Local α} {m : Model α}
    {es : List (Event D)} {e : Event D}
/-- Ancestors of a sparse-weight call. The four unprepared examples
    have no incoming call from a verifier. -/
def excluded (i : Nat) : Bool :=
  [callDirect.id,callBatch.id,callPrefix.id,callWired.id].contains i

def tracks (i : Nat) : Bool :=
  excluded i || [callReadyDirect.id,callReadyBatch.id,callReadyPrefix.id,callReadyWired.id,
    serveDirect.id,serveBatch.id,servePrefix.id,serveWired.id,v16.id,batch16.id,v17.id,
    general.id,wired.id,direct.id,fused.id,prefixed.id,handoff.id,handoffs.id,key.id,
    keyBatch.id,plainEntryTrait.id,liftEntryTrait.id,plainEntry.id,liftEntry.id,
    dispatch.id,batchFold.id,batchFoldPlain.id,stageWeights.id].contains i

def needs : Target → Bool
  | .body i => tracks i
  | .foreign _ => false

def last : List (Nat × Nat) :=
  [(dispatch.id,11),(dispatch.id,12),(batchFold.id,6),(batchFoldPlain.id,6)]

def routes : List (Nat × Nat) := HayateRustWidths.wrappers ++ HayateRustWidths.parameters ++
  HayateRustWhirProfile.entries ++ last

def covered (i l : Nat) :=
  if needs ((library i).sites l).target then excluded i || decide ((i,l) ∈ routes) else true

set_option maxHeartbeats 95000000 in
set_option maxRecDepth 65000 in
private theorem all : (List.range 183).all (fun i =>
    (letters (library i).plan).all (covered i)) = true := by decide +kernel

theorem coverage {D : Type} {es : List (Event D)} {e : Event D} (top : i < 183)
    (order : Follows (library i).plan es) (used : e ∈ es) (input : excluded i = false)
    (active : needs ((library i).sites e.letter).target = true) : (i,e.letter) ∈ routes := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_range.mpr top))
    _ (occurs order _ used)
  rw [covered,ite_eq_left active] at check
  rw [input,Bool.false_or] at check
  exact of_decide_eq_true check
open HayateRustDominance (Dominates verify)
set_option maxHeartbeats 45000000

theorem serveBatch_1_2 : Dominates serveBatch.id 1 2 :=
  verify (mask := 0x100a) (by decide +kernel)

theorem direct_5_21 : Dominates direct.id 5 21 :=
  verify (mask := 0xc0000000000000000000fffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000077fdfdf66f) (by decide +kernel)

theorem direct_6_21 : Dominates direct.id 6 21 :=
  verify (mask := 0xc000000000000000003ffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000002aff7fdfdf66f) (by decide +kernel)

theorem direct_23_21 : Dominates direct.id 23 21 :=
  verify (mask := 0xe01fffffffffffffffffffffffffffffffffffff522249319ab798debfeef7f6d7eaeffff7db5fa6b6df55db35fb7fabcc6bebfff7fbfeff7fdfdf66f) (by decide +kernel)

theorem fused_18_14 : Dominates fused.id 18 14 :=
  verify (mask := 0xc000000000000000000000007ffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dfdffffffee6f) (by decide +kernel)

theorem fused_19_14 : Dominates fused.id 19 14 :=
  verify (mask := 0xc0000000000000000000001ffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000abfdfdffffffee6f) (by decide +kernel)

theorem fused_17_14 : Dominates fused.id 17 14 :=
  verify (mask := 0xe00fffffffffffffffffffffffffffffffffffffffffd48449225555fffbff98df6bffdafd2119aedaffefb75bff7777effeefffffffffffb79dbffffef5fce6fffdfeffbfdfdffffffee6f) (by decide +kernel)

theorem prefixed_25_19 : Dominates prefixed.id 25 19 :=
  verify (mask := 0x600000000000000000000000000003fffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dfdffee6f) (by decide +kernel)

theorem prefixed_26_19 : Dominates prefixed.id 26 19 :=
  verify (mask := 0x6000000000000000000000000000fffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000abfdfdffee6f) (by decide +kernel)

theorem prefixed_24_19 : Dominates prefixed.id 24 19 :=
  verify (mask := 0x7007fffffffffffffffffffffffffffffffffffffffffffffffffa908924492affbe5f3fbecdc7367baeb7ff7736dadffb3868d356e66f6d7f6dbf99afb6bfb75bff7777effeefffffffffff66bffeaf98eb7f6dffffffffffdffdfeffbfdfdffee6f) (by decide +kernel)

theorem key_3_16 : Dominates key.id 3 16 :=
  verify (mask := 0x7ffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000afffd666beb) (by decide +kernel)

theorem key_17_16 : Dominates key.id 17 16 :=
  verify (mask := 0x7ffffffffffffffffffffffffffffffffc0000002bfeef5912fa6bf6bfb19afb6dafdb6dbf5aed9af6fbf6d7fbfdbfffffffefefffd666beb) (by decide +kernel)

theorem keyBatch_18_15 : Dominates keyBatch.id 18 15 :=
  verify (mask := 0x7fffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bebbbbbbd7b) (by decide +kernel)

theorem keyBatch_17_15 : Dominates keyBatch.id 17 15 :=
  verify (mask := 0xfffffffffffffffffffffffffffffffffffffc0001b5ff6be911132aadf33adffbbbbf7ff77fffffeeffffffffffeefbfff7bddfebbcedffff6bed7db5fd7ebebbbbbbd7b) (by decide +kernel)

theorem batchFold_1_6 : Dominates batchFold.id 1 6 :=
  verify (mask := 0x3e00000000000000a) (by decide +kernel)

theorem batchFold_5_6 : Dominates batchFold.id 5 6 :=
  verify (mask := 0x7fe00000002abd5d7b) (by decide +kernel)

theorem batchFoldPlain_1_6 : Dominates batchFoldPlain.id 1 6 :=
  verify (mask := 0x7800000000000a) (by decide +kernel)

theorem batchFoldPlain_5_6 : Dominates batchFoldPlain.id 5 6 :=
  verify (mask := 0x3f8000000055d7b) (by decide +kernel)
/-- The plain and lifted calls are alternatives in the same mandatory
    slot. Neither can be repeated in an earlier or later loop. -/
def alternatives (j k : Nat) : Plan → Bool
  | [] => true
  | p :: ps => decide (j ∉ p.loop ∧ k ∉ p.loop) &&
      decide ((j ∈ p.must → k ∉ letters ps) ∧ (k ∈ p.must → j ∉ letters ps)) &&
      alternatives j k ps

theorem separate {ps : Plan} {f : Event D} (one : alternatives j k ps = true)
    (order : Follows ps es) (x : e ∈ es) (y : f ∈ es) (left : e.letter = j)
    (right : f.letter = k) (ne : j ≠ k) : False := by
  subst j k
  induction order with
  | nil => cases x
  | repeatCall _ here _ ih =>
    have ok := one
    simp only [alternatives,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases List.mem_cons.mp x with rfl|hx
    · exact ok.1.1.1 here
    rcases List.mem_cons.mp y with rfl|hy
    · exact ok.1.1.2 here
    exact ih hx hy one
  | advance _ here tail ih =>
    simp only [alternatives,Bool.and_eq_true,decide_eq_true_eq] at one
    rcases List.mem_cons.mp x with rfl|hx <;> rcases List.mem_cons.mp y with rfl|hy
    · exact ne rfl
    · exact one.1.2.1 here (occurs tail _ hy)
    · exact one.1.2.2 here (occurs tail _ hx)
    · exact ih hx hy one.2
theorem direct_lifted (role : HayateRustDispatch.Configured true ((a.arg 0).get 0))
    (order : Follows (library direct.id).plan es)
    (active : Accepts ((library direct.id).active m a r) es)
    (used : e ∈ es) : e.letter ≠ 20 := by
  have config : (((a.arg 0).get 0).get 7).tag = 1 := role.scheme
  have control : Accepts (narrow direct.code direct.guards direct.lifting) es := by
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ active
    intro g _ ok
    unfold direct.lifting
    split
    next eq => simpa only [eq,eval,config] using ok
    · rfl
  obtain ⟨f,mem,letter⟩ := direct.layouts control
  intro eq
  exact separate (j := 20) (k := 21) (by decide +kernel) order used mem eq letter (by decide)

theorem fused_lifted (role : HayateRustDispatch.Configured true ((a.arg 0).get 0))
    (order : Follows (library fused.id).plan es)
    (active : Accepts ((library fused.id).active m a r) es)
    (used : e ∈ es) : e.letter ≠ 13 := by
  have config : (((a.arg 0).get 0).get 7).tag = 1 := role.scheme
  have control : Accepts (narrow fused.code fused.guards fused.lifting) es := by
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ active
    intro g _ ok
    unfold fused.lifting
    split
    next eq => simpa only [eq,eval,config] using ok
    · rfl
  obtain ⟨f,mem,letter⟩ := fused.layouts control
  intro eq
  exact separate (j := 13) (k := 14) (by decide +kernel) order used mem eq letter (by decide)

theorem prefixed_lifted (role : HayateRustDispatch.Configured true ((a.arg 0).get 0))
    (order : Follows (library prefixed.id).plan es)
    (active : Accepts ((library prefixed.id).active m a r) es)
    (used : e ∈ es) : e.letter ≠ 18 := by
  have config : (((a.arg 0).get 0).get 7).tag = 1 := role.scheme
  have control : Accepts (narrow prefixed.code prefixed.guards prefixed.lifting) es := by
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ active
    intro g _ ok
    unfold prefixed.lifting
    split
    next eq => simpa only [eq,eval,config] using ok
    · rfl
  obtain ⟨f,mem,letter⟩ := prefixed.layouts control
  intro eq
  exact separate (j := 18) (k := 19) (by decide +kernel) order used mem eq letter (by decide)
theorem fused_gates (active : Accepts ((library fused.id).active m a r) es) :
    ((a.arg 3).get 3).len = (a.arg 2).len := by
  have tests := fused.tests (f := fun g => g.admits (eval m a r g.expr).tag) active
  have pass := tests 7 (by decide)
    ⟨23,25,.unequal (.length (.field 3 (.arg 3))) (.length (.arg 2)),false,[1]⟩ rfl
  by_contra ne
  simp [Guard.admits,eval,Value.num,Value.tag,ne] at pass

theorem prefixed_gates (active : Accepts ((library prefixed.id).active m a r) es) :
    ((a.arg 3).get 3).len = (a.arg 2).len := by
  have tests := prefixed.tests (f := fun g => g.admits (eval m a r g.expr).tag) active
  have pass := tests 7 (by decide)
    ⟨83,86,.unequal (.length (.field 3 (.arg 3))) (.length (.arg 2)),false,[1]⟩ rfl
  by_contra ne
  simp [Guard.admits,eval,Value.num,Value.tag,ne] at pass
end
end FormalProof4FHE.HasteBoots.HayateRustWeightSites
