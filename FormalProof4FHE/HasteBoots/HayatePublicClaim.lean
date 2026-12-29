module
public import FormalProof4FHE.HasteBoots.HayateParentRoots

@[expose] public section
/-!
# A page-local representative of a public claim

For the prefix layout, use the combined input and an all-zero
second input. Original claims can still be used for wiring and
for the extraction statement. Both recovery functions agree,
including the exact trace when successful.
-/
namespace FormalProof4FHE.HasteBoots.HayatePublicClaim

open NativePublic (add frontend)
open WhirMultiProof (baseValue)
open HayateLocations (Version)
open HayateCircuit (Claim)
open HayateStatementWords (Inputs Key Acc inputs value handoff allowed)
open HayateParentBytes (Primary Secondary)
open HayateSetupBytes (Setup mainContexts keyContexts)
open HayateExtractor (recover)
open HayateKnowledge (Witness relation)
open HayateSecurity (fails)
open scoped Classical
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 1500000

variable {k : ℕ} (v : Version)

def pair (t : Inputs) : Inputs :=
  match v with
  | .fused => t
  | .prefixed => (add t.1 t.2,⟨0,0⟩)

def normal (c : Claim k) : Claim k :=
  { c with statement := { c.statement with inputs := pair v ∘ c.statement.inputs } }

theorem same (t : Inputs) :
    add (pair v t).1 (pair v t).2 = add t.1 t.2 := by
  cases v
  · rfl
  simp [pair,add]

theorem front (stride : ℕ) (t : Inputs) :
    frontend (n := 1024) stride (pair v t).1 (pair v t).2 = frontend stride t.1 t.2 := by
  unfold frontend
  rw [same]

theorem trace (c : Claim k) (w : Witness k) :
    relation (normal v c) w ↔ relation c w := by
  apply forall_congr'
  intro i
  simp only [normal,Protocol15BatchSecurity.GoldPbsBatchInstance.gate,Function.comp_apply,
    CanonicalPBS.Relation,front]

theorem recovered (c : Claim k) : recover (normal v c) = recover c := by
  have eq (w : Witness k) : recover (normal v c) = some w ↔ recover c = some w := by
    rw [HayateExtractor.sound,HayateExtractor.sound,trace]
  cases h : recover (normal v c) with
  | some w => exact ((eq w).mp h).symm
  | none =>
    cases u : recover c with
    | none => rfl
    | some w => exact h.symm.trans ((eq w).mpr u)

theorem failure (c : Claim k) : fails (normal v c) ↔ fails c := by
  rw [← HayateExtractor.failure,← HayateExtractor.failure,recovered]

variable {v} (key : Key) (x : Primary v k) (y : Secondary v k)

def recorded : Claim k := HayateStatementWords.claim v key x.2.2.1 x.2.2.2.2.2.2

def validated (x : Primary v k) :=
  x.2.1 = mainContexts x.1 (x.2.1 5) (x.2.1 16) ∧ ∀ i, allowed v (x.2.2.1 i).1

def repeated :=
  y.1 = x.1.2.2 ∧ y.2.1 = keyContexts x.1.2.2 (x.2.1 16) ∧
    ∀ i, handoff (y.2.2.1 i) = handoff (x.2.2.2.2.2.2 i) ∧
      value (y.2.2.2.1 i,y.2.2.2.2.1 i) = value (x.2.2.1 i).2

theorem sent (c : Claim k)
    (ok : HayateStatementWords.Matches v key x.2.2.1 x.2.2.2.2.2.2 c) :
    recorded key x = normal v c := by
  have h : (fun i => inputs v (x.2.2.1 i).1) = pair v ∘ c.statement.inputs := by
    funext i
    have e := (ok.2.2 i).1
    cases v
    · exact Prod.ext e.1 e.2
    exact Prod.ext e.1 rfl
  have a := funext fun i => (ok.2.2 i).2.1
  have o := funext fun i => (ok.2.2 i).2.2
  simp only [recorded,HayateStatementWords.claim,normal,h,ok.1,ok.2.1,a,o]

theorem repeats (ok : repeated x y) (i : Fin k) :
    handoff (y.2.2.1 i) = (recorded key x).handoff i ∧
    value (y.2.2.2.1 i,y.2.2.2.2.1 i) = (recorded key x).outputs i :=
  ok.2.2 i

theorem same_statement (c : Claim k) (eq : recorded key x = normal v c) (ok : repeated x y)
    (i : Fin k) :
    handoff (y.2.2.1 i) = c.handoff i ∧
      value (y.2.2.2.1 i,y.2.2.2.2.1 i) = c.outputs i := by
  have h := repeats key x y ok i
  rw [eq] at h
  exact h

end
end FormalProof4FHE.HasteBoots.HayatePublicClaim
