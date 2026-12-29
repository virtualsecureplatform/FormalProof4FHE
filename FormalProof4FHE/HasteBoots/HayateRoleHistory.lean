module
public import FormalProof4FHE.HasteBoots.HayateDerivation

@[expose] public section
/-!
# A history criterion for the role equations

Separate the single proof check on each run from a pairwise
property of public data. The latter uses the phase projection
of the role, so that later commitments and responses can vary.
A public label can be the literal observation or a bounded probe
that reconstructs it on valid extensions.
-/
namespace FormalProof4FHE.HasteBoots.HayateRoleHistory

open InputIndexedOracle (Input)
open HayateByteDomain (D left)
open HayateHistory (Page read)
open HayateChronology (Segment)
open HayateProfiles (Tape)
open HayateRole (Role)
open HayateRolePrefix (Seen)
open HayateStagePrefix (Format)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateExecution (bill)
open HayateNamed (Schema report aligned)
open HayateRebase (result)
open HayateCommitted (suffix)
open HayateParcel (Parcel)
open HayateDerivation (Family)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 23000

variable {S G P X Y : Type} {m d r g j n k : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h} {u : Seen v} {fmt : Format d r bs}

structure Runs (m : ℕ) (S G : Type) where
  state : G → S
  log : G → Cache
  tape : G → D m → Tape

abbrev Names (n : ℕ) (S : Type) (bs : List Bool) := S → Fin bs.length → D n

variable (s : Schema cert u fmt) (a : Runs m S G) (t : G → Parcel fmt) (msg : G → P)
    (name : Names m S (bill v))

def raw {b : List Bool} (ids : Names m S b) (x : G) :=
  List.ofFn (a.tape x ∘ ids (a.state x))

abbrev Labels (u : Seen v) (G : Type) :=
  G → Fin (bill v).length → HayateInstructions.Label u.Data

def original : Labels u G := fun x i =>
  report s (t x) (msg x) ((raw a name x).take i.val)

def data (x : G) (i : Fin (bill v).length) (cache : Cache) :=
  let w := (t x).supply.read cache
  s.label.data (s.put.put (fmt.stage w) (msg x)) w ((raw a name x).take i.val)

def determined (labels : Labels u G) :=
  ∀ (i : Fin (bill v).length) (p : Page) (x y : G),
    (read (left m (name (a.state x) i))).read (a.log x) = some p →
    (read (left m (name (a.state y) i))).read (a.log y) = some p →
    (raw a name x).take i.val = (raw a name y).take i.val →
    ∀ cache, (labels x i).read cache = (labels y i).read cache

/-- Labels must be uniformly determined on every cache. They have to
    reproduce the actual observations on every collision-free extension.
    These quantifiers permit a jointly committed table to be recovered
    before its individual digest is announced. -/
def publicData := ∃ labels : Labels u G, determined a name labels ∧
  ∀ x i final, WhirCacheAgreement.Extends (a.log x) final → ¬ WhirMultiProof.Collision final →
    (labels x i).read final = some (data s a t msg name x i final)

theorem direct (ok : ∀ (i : Fin (bill v).length) (p : Page) (x y : G),
    (read (left m (name (a.state x) i))).read (a.log x) = some p →
    (read (left m (name (a.state y) i))).read (a.log y) = some p →
    (raw a name x).take i.val = (raw a name y).take i.val →
    ∀ cache, data s a t msg name x i cache = data s a t msg name y i cache) :
    publicData s a t msg name := by
  refine ⟨original s a t msg name,?_,fun _ _ _ _ _ => rfl⟩
  intro i p x y one two same cache
  exact congrArg some (ok i p x y one two same cache)

def family : Family m S G u where
  name := name
  state := a.state
  log := a.log
  tape := a.tape
  label := if ok : publicData s a t msg name then ok.choose else original s a t msg name

def trace {b : List Bool} (ids : Names m S b) :=
  ∀ x, Segment (a.log x) (left m) (ids (a.state x))

theorem labels_eq (ok : publicData s a t msg name) :
    (family s a t msg name).label = ok.choose := by
  simp only [family,dite_eq_left ok]

theorem agree (ok : publicData s a t msg name) : (family s a t msg name).agrees := by
  intro i p x y one two same cache
  rw [labels_eq _ _ _ _ _ ok]
  exact ok.choose_spec.1 i p x y one two same cache

def equations (x : G) (claim : Claim k) :=
  let l := raw a name x
  let z := v (msg x)
  let out := result z l True
  aligned (v := v) (t x) (msg x) l ∧ HayateNamed.passes (t x) z out ∧
    (t x).sent.check.verify (a.log x) (suffix z l) ∧
    ∃ pub, (t x).pins pub (a.log x) ∧ cert.check pub (msg x) out.x claim

theorem checks (ok : publicData s a t msg name) (seen : trace a name)
    (x : G) (claim : Claim k) (valid : equations (cert := cert) a t msg name x claim) :
    HayateNamed.checks s (t x) (msg x) (family s a t msg name).reader
      (a.tape x) (a.state x) (a.log x) claim := by
  refine ⟨?_,valid⟩
  intro i
  dsimp only
  intro final le free
  have h := (family s a t msg name).match_at (agree _ _ _ _ _ ok) seen x i
  refine (HayateInstructions.same h le free).trans ?_
  rw [labels_eq _ _ _ _ _ ok]
  exact ok.choose_spec.2 x i final le free

end
end FormalProof4FHE.HasteBoots.HayateRoleHistory
