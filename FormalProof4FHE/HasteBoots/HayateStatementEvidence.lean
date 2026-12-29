module
public import FormalProof4FHE.HasteBoots.HayateFrameCheck

@[expose] public section
/-!
# Evidence obtained from a successful statement reader

All the bytes below occur in the page at the given address. In
particular, the switching page repeats the rotation statement and
can be checked against the original pair of inputs even in v17.
-/
namespace FormalProof4FHE.HasteBoots.HayateStatementEvidence

open HayateLocations (Version)
open HayateHistory (Page)
open HayateProfiles (Tape)
open HayatePayload (parent child atSlot)
open HayateParentBytes (Primary Secondary direct firstBorrow lastBorrow name secondary
  main_exact key_exact)
open HayateStatementWords (Key Matches)
open HayatePublicClaim (normal recorded validated repeated)
open HayateStatementReader (rotation switching mainHeader keyHeader context liftLabel plainLabel)
open HayateCircuit (Claim)
open HayateSetupBytes (roots)
open HayateParameterLog (Parameters)
open HayateDigestLog (logged)
open WhirMultiProof (Cache)
open HayateLoggedReader (rotationLog switchingLog mainOrder keyOrder)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1750000
set_option maxRecDepth 23000

variable {v : Version} {k : ℕ} (small : k ≤ 1024) (key : Key) (c : Claim k) (z : Page)

structure Main (x : Primary v k) : Prop where
  bytes : atSlot (parent z) (name v k) 0 = some ((HayateParentBytes.rotation v k small).encode x)
  valid : validated x
  compared : Matches v key x.2.2.1 x.2.2.2.2.2.2 c

structure Both (x : Primary v k) (y : Secondary v k) : Prop extends Main small key c z x where
  second : atSlot (parent z) (secondary v k) 0 = some ((HayateParentBytes.key v k small).encode y)
  repeats : repeated x y

theorem main_unique {x y : Primary v k} (a : Main small key c z x) (b : Main small key c z y) :
    x = y := HayateParentBytes.main_once v k small _ _ _ a.bytes b.bytes

theorem key_unique {x : Primary v k} {y y' : Secondary v k} (a : Both small key c z x y)
    (b : Both small key c z x y') :
    y = y' := HayateParentBytes.key_once v k small _ _ _ a.second b.second

theorem inputs {x : Primary v k} {y : Secondary v k} (ok : Both small key c z x y) :
    HayateFrameCheck.accept x y (fun i => (c.statement.inputs i,c.outputs i)) = true := by
  exact (HayateFrameCheck.claim x y c ok.compared.1 (fun i => (ok.compared.2.2 i).2.1)).mpr
    ⟨ok.valid,ok.repeats,ok.compared.1,rfl,ok.compared.2.2⟩

variable (v) (params : Parameters) (e : ℕ) (db : Cache) (l : List Tape)

def Initial :=
  ∃ (x : Primary v k), ∃ d ctx, Main small key c z x ∧
    (direct v k → atSlot (parent z) firstBorrow 0 = some ((roots 2 (by decide)).encode d)) ∧
    context (child z) liftLabel = some ctx ∧
    rotationLog (logged db) params e (mainHeader x d ctx) z ∧
    mainOrder e l small (mainHeader x d ctx) z ∧
    rotation v k small key z l = some (mainHeader x d ctx,normal v c)

def Final :=
  ∃ (x : Primary v k) (y : Secondary v k), ∃ d ctx, Both small key c z x y ∧
    (direct v k → atSlot (parent z) lastBorrow 0 = some ((roots 12 (by decide)).encode d)) ∧
    context (child z) plainLabel = some ctx ∧
    switchingLog (logged db) v params e (keyHeader y d ctx) z ∧
    keyOrder e l small v (keyHeader y d ctx) z ∧
    switching v k small key z l = some (keyHeader y d ctx,normal v c)

theorem primary (late : 19 ≤ l.length)
    (ok : HayateLoggedReader.main small params e (rotation v k small key) db (normal v c) z l) :
    Initial v small key c z params e db l := by
  obtain ⟨h,read,log,order⟩ := ok
  obtain ⟨x,d,ctx,hx,valid,tr,context,rfl,eq⟩ :=
    (HayateStatementReader.primary _ _ _ _ _ _ _ _).mp read
  have m := (HayateStatementMatch.exact_match key x c valid).mp eq
  refine ⟨x,d,ctx,⟨(main_exact ..).mp hx,valid,m⟩,?_,context,log,order,read⟩
  intro solo
  have r := (HayateStatementReader.trailing ..).mp tr
  rw [ite_eq_left (And.intro solo late)] at r
  exact r

theorem switched (late : 17 ≤ l.length)
    (ok : HayateLoggedReader.key small v params e (switching v k small key) db (normal v c) z l) :
    Final v small key c z params e db l := by
  obtain ⟨h,read,log,order⟩ := ok
  obtain ⟨x,y,d,ctx,hx,hy,valid,rep,tr,context,rfl,eq⟩ :=
    (HayateStatementReader.secondary _ _ _ _ _ _ _ _).mp read
  have m := (HayateStatementMatch.exact_match key x c valid).mp eq
  refine ⟨x,y,d,ctx,⟨⟨(main_exact ..).mp hx,valid,m⟩,(key_exact ..).mp hy,rep⟩,
    ?_,context,log,order,read⟩
  intro solo
  have r := (HayateStatementReader.trailing ..).mp tr
  rw [ite_eq_left (And.intro solo late)] at r
  exact r

end
end FormalProof4FHE.HasteBoots.HayateStatementEvidence
