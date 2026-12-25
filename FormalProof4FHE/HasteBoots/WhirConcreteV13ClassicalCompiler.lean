module
public import FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalMachine

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalCompiler
open InputIndexedOracle MeasureTheory
open WhirDynamicScript (Salt Reply Op)
open WhirDynamicGame (Entry Registry Realization decideReply advance)
open WhirConcreteV13Protocol (Pair Pads Command Client encode compile)
open WhirConcreteV13Profile (config)
open WhirHonestNativePublic (Trusted)
open WhirHonestStreamDesign (Request)
open WhirConcreteV13ClassicalDomain (Raw route session outside)
open scoped Classical
noncomputable section

open WhirConcreteV13ClassicalMachine
open WhirConcreteV13ClassicalDomain (Address read)
variable {n : ℕ} {S : Type} (fit : n ≤ 2^64)

def query (a : Address n) (off len : ℕ) :=
  Command.query a.s a.online (read a.msg off len)

def answer : Reply → Input
  | .inl bs => bs
  | _ => []

/-- For a fixed outside tape, the simulator is a client without access
to private salt coins or the session tape. -/
def simulate (t : Trusted) (v : World) (m : Machine n S) : ℕ → S → Client n
  | 0,_ => .stop
  | fuel+1,s =>
    match m s with
    | .halt => .stop
    | .localStep k => simulate t v m fuel k
    | .publicKey k => simulate t v m fuel (k t)
    | .read x off len k =>
      match route fit x with
      | none => simulate t v m fuel (k (bytes v x off len))
      | some a => .step a.i (query a off len) fun r => simulate t v m fuel (k (answer r))
    | .register i xy k => .step i (.register xy) fun r => simulate t v m fuel (k r)
    | .submit i q k => .step i (.submit q) fun r => simulate t v m fuel (k r)

abbrev Message (n : ℕ) := Fin n × Command × Reply

def project : Receipt n → Option (Message n)
  | .localStep | .publicKey => none
  | .read x off len y => (route fit x).map fun a =>
      (a.i,query a off len,WhirDynamicScript.bytes y)
  | .register i xy r => some (i,.register xy,r)
  | .submit i q r _ => some (i,.submit q,r)

variable (t : Trusted) (pads : Fin n → Pads) (z : Realization n)

def transcript : Client n → Registry n → List (Message n)
  | .stop,_ => []
  | .step i cmd f,d =>
    let r := reply t pads z d i cmd
    (i,cmd,r) :: transcript (f r) (update pads d i cmd r)

variable (x : Raw n)

theorem readReply (d : Registry n) (msg : Input) (off len : ℕ) (a : Address n)
    (h : route fit msg = some a) :
    reply t pads (session fit x) d a.i (query a off len) =
      WhirDynamicScript.bytes (bytes x.2 msg off len) := by
  rw [← WhirConcreteV13ClassicalDomain.routed fit h]
  exact congrArg WhirDynamicScript.bytes (WhirConcreteV13ClassicalDomain.stream fit x a off len)

theorem unchanged (d : Registry n) (a : Address n) (off len : ℕ) (r : Reply) :
    update pads d a.i (query a off len) r = d := by
  simp [update,query,encode,advance]

variable (v : World) (m : Machine n S)

theorem exactTrace (fuel : ℕ) (s : S) (d : Registry n) :
    transcript t pads (session fit x) (simulate fit t (outside fit v x.2) m fuel s) d =
      (run t pads (session fit x) x.2 m fuel s d).trace.filterMap (project fit) := by
  induction fuel generalizing s d with
  | zero => rfl
  | succ j ih =>
    rw [simulate,run]
    cases m s with
    | halt => rfl
    | read msg off len k =>
      cases h : route fit msg with
      | none =>
        simp only [record,List.filterMap_cons,project,h,Option.map_none,
          WhirConcreteV13ClassicalDomain.external fit v x.2 msg off len h,ih]
      | some a =>
        simp only [record,List.filterMap_cons,project,h,Option.map_some,transcript,
          readReply fit t pads x d msg off len a h,unchanged,answer,WhirDynamicScript.bytes,ih]
    | _ => simp only [record,List.filterMap_cons,project,transcript,ih]

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalCompiler
