module
public import FormalProof4FHE.HasteBoots.HayateArchiveTapes

@[expose] public section
/-!
# Checking phase announcements one execution at a time

A format can be specified by a partial encoder and a deterministic
projection of the transcript bytes. Its binding proof is independent
of the adversary, oracle, verifier state and set of accepted runs.
Only a single public comparison is needed at each request.
-/
namespace FormalProof4FHE.HasteBoots.HayatePublication

open InputIndexedOracle (Input)
open HayateByteDomain (D left)
open HayateHistory (Page read)
open HayateProfiles (Tape)
open HayateRole (Role)
open HayateRolePrefix (Seen)
open HayateStagePrefix (Format)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateExecution (bill)
open HayateNamed (Schema aligned)
open HayateRebase (result)
open HayateCommitted (suffix)
open HayateParcel (Parcel)
open HayateRoleHistory (Runs Names raw data publicData equations)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 21000

variable {S G P X Y : Type} {m d r g j n k : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h} {u : Seen v} {fmt : Format d r bs}
    (s : Schema cert u fmt)

def project (t : Parcel fmt) (p : P) (l : List Tape) (db : Cache) :=
  let w := t.supply.read db
  s.label.data (s.put.put (fmt.stage w) p) w l

structure Policy (s : Schema cert u fmt) where
  announced : Fin (bill v).length → Page → List Tape → Parcel fmt → P →
    HayateInstructions.Label u.Data → Prop
  binding : ∀ i z l t p y t' p' y', announced i z l t p y → announced i z l t' p' y' →
    ∀ db, y.read db = y'.read db
  correct : ∀ i z l t p y, announced i z l t p y →
    ∀ old final, WhirCacheAgreement.Extends old final → ¬ WhirMultiProof.Collision final →
      ∀ tape, t.sent.check.verify old tape → y.read final = some (project s t p l final)

def literal
    (test : Fin (bill v).length → Page → List Tape → Parcel fmt → P → Prop)
    (bound : ∀ i z l t p t' p', test i z l t p → test i z l t' p' →
      ∀ db, project s t p l db = project s t' p' l db) : Policy s where
  announced i z l t p y := test i z l t p ∧ y = HayateNamed.report s t p l
  binding := by
    rintro i z l t p _ t' p' _ ⟨a,rfl⟩ ⟨b,rfl⟩ db
    exact congrArg some (bound _ _ _ _ _ _ _ a b db)
  correct := by
    rintro _ _ _ _ _ _ ⟨_,rfl⟩ _ _ _ _ _ _
    rfl

abbrev Index (v : P → Role r d g j n bs X Y xs ys) := Fin (bill v).length

structure Encoding (s : Schema cert u fmt) where
  select : Index v → Page → List Tape → Option Input
  write : Index v → List Tape → Parcel fmt → P → Option Input
  determined : ∀ i l t p t' p' x, write i l t p = some x → write i l t' p' = some x →
    ∀ db, project s t p l db = project s t' p' l db

def ofEncoding (e : Encoding s) : Policy s :=
  literal s (fun i z l t p => ∃ bytes, e.select i z l = some bytes ∧ e.write i l t p = some bytes)
    (by
      rintro i z l t p t' p' ⟨x,one,ex⟩ ⟨y,two,ey⟩
      obtain rfl := Option.some.inj (one.symm.trans two)
      exact e.determined _ _ _ _ _ _ _ ex ey)

def ofReader (decode : Index v → Page → List Tape → Option (Cache → u.Data)) :
    Policy s :=
  literal s (fun i z l t p => decode i z l = some (project s t p l))
    (fun _ _ _ _ _ _ _ a b db => congrFun (Option.some.inj (a.symm.trans b)) db)

def valid (t : Parcel fmt) (p : P) (l : List Tape) (old : Cache) (claim : Claim k) :=
  let z := v p
  let x := result z l True
  aligned (v := v) t p l ∧ HayateNamed.passes t z x ∧ t.sent.check.verify old (suffix z l) ∧
    ∃ pub, t.pins pub old ∧ cert.check pub p x.x claim

def posted {s : Schema cert u fmt} (policy : Policy s) (t : Parcel fmt) (p : P)
    (l : List Tape) (old : Cache) (xs : Index v → Input) :=
  ∀ i, ∃ z, (read (xs i)).read old = some z ∧
    ∃ y, policy.announced i z (l.take i.val) t p y

variable (policy : Policy s) (a : Runs m S G) (t : G → Parcel fmt) (msg : G → P)
    (name : Names m S (bill v))

theorem agreement
    (ok : ∀ x, posted policy (t x) (msg x) (raw a name x) (a.log x)
      (left m ∘ name (a.state x)))
    (verified : ∀ x, (t x).sent.check.verify (a.log x)
      (suffix (v (msg x)) (raw a name x))) :
    publicData s a t msg name := by
  let page := fun x i => (ok x i).choose
  let label := fun x i => (ok x i).choose_spec.2.choose
  have issued : ∀ x i,
      policy.announced i (page x i) ((raw a name x).take i.val) (t x) (msg x) (label x i) :=
    fun x i => (ok x i).choose_spec.2.choose_spec
  refine ⟨label,?_,?_⟩
  · intro i z x y one two prev
    have eq : page x i = page y i :=
      (Option.some.inj ((ok x i).choose_spec.1.symm.trans one)).trans
        (Option.some.inj (two.symm.trans (ok y i).choose_spec.1))
    have h := issued x i
    rw [eq,prev] at h
    exact policy.binding _ _ _ _ _ _ _ _ _ h (issued y i)
  intro x i final le free
  exact policy.correct _ _ _ _ _ _ (issued x i) _ _ le free _ (verified x)

theorem equations_iff (x : G) (claim : Claim k) :
    equations (cert := cert) a t msg name x claim ↔
      valid (cert := cert) (t x) (msg x) (raw a name x) (a.log x) claim := Iff.rfl

end
end FormalProof4FHE.HasteBoots.HayatePublication
