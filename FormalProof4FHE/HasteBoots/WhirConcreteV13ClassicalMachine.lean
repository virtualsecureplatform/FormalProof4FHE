module
public import FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalDomain

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalMachine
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

/-- An arbitrary classical transition function. Memory can include code,
nonuniform advice, random coins and the complete previous transcript.
Only public answers are passed to continuations. -/
inductive Instruction (n : ℕ) (S : Type) where
  | halt
  | localStep (next : S)
  | publicKey (next : Trusted → S)
  | read (x : Input) (offset count : ℕ) (next : Input → S)
  | register (i : Fin n) (pair : Pair) (next : Reply → S)
  | submit (i : Fin n) (proof : Request) (next : Reply → S)

abbrev Machine (n : ℕ) (S : Type) := S → Instruction n S

/-- Verifier effort is kept in the analysis log. The machine only learns
the reply, so rejection timing is not an extra communication channel. -/
inductive Receipt (n : ℕ) where
  | localStep
  | publicKey
  | read (x : Input) (offset count : ℕ) (answer : Input)
  | register (i : Fin n) (pair : Pair) (reply : Reply)
  | submit (i : Fin n) (proof : Request) (reply : Reply) (checks : ℕ)

structure Output (n : ℕ) (S : Type) where
  state : S
  registry : Registry n
  trace : List (Receipt n)
  bad : Prop

variable {n : ℕ} {S : Type}

def record (e : Receipt n) (ok : Prop) (o : Output n S) : Output n S :=
  {o with trace := e :: o.trace, bad := ¬ ok ∨ o.bad}

def stop (s : S) (d : Registry n) : Output n S := ⟨s,d,[],False⟩

variable (t : Trusted) (pads : Fin n → Pads) (z : Realization n)

def reply (d : Registry n) (i : Fin n) (a : Command) :=
  decideReply t config (z i) (d i) (encode (pads i) a)

def update (d : Registry n) (i : Fin n) (a : Command) (r : Reply) :=
  Function.update d i (advance (d i) (encode (pads i) a) r)

def valid (d : Registry n) (i : Fin n) (a : Command) :=
  WhirConcreteV13Security.obligation t (pads i) (z i) (d i) a

def verification (d : Registry n) (i : Fin n) (q : Request) :=
  match d i with
  | none => 0
  | some (j,s,p) =>
    let v := WhirDynamicLocal.decoder t config j p
    if WhirDynamicBinding.matchesPair t j q then
      WhirHonestAdaptivePlan.cost (WhirMultiFeedback.check v.profile v.parse q) ((z i).2 s).2
    else 0

variable (u : World) (m : Machine n S)

/-- Direct execution with a raw shared SHAKE interface. A digest is
the offset-zero read of 64 bytes. Preprocessing may query before the
public key is requested, and no state is cleared when it is requested. -/
def run : ℕ → S → Registry n → Output n S
  | 0,s,d => stop s d
  | fuel+1,s,d =>
    match m s with
    | .halt => stop s d
    | .localStep k => record .localStep True (run fuel k d)
    | .publicKey k => record .publicKey True (run fuel (k t) d)
    | .read x off len k =>
      let a := bytes u x off len
      record (.read x off len a) True (run fuel (k a) d)
    | .register i xy k =>
      let a := Command.register xy
      let r := reply t pads z d i a
      record (.register i xy r) (valid t pads z d i a)
        (run fuel (k r) (update pads d i a r))
    | .submit i q k =>
      let a := Command.submit q
      let r := reply t pads z d i a
      record (.submit i q r (verification t z d i q)) (valid t pads z d i a)
        (run fuel (k r) (update pads d i a r))

/-- Two consecutive phases share the same oracle, registry and memory. -/
theorem resume (pre live : ℕ) (s : S) (d : Registry n) :
    let a := run t pads z u m pre s d
    let b := run t pads z u m live a.state a.registry
    run t pads z u m (pre + live) s d =
      {b with trace := a.trace ++ b.trace, bad := a.bad ∨ b.bad} := by
  induction pre generalizing s d with
  | zero => simp [run,stop]
  | succ pre ih =>
    rw [Nat.succ_add]
    cases h : m s with
    | halt => cases live <;> simp [run,h,stop]
    | _ =>
      simp only [run,h,ih,record,List.cons_append,or_assoc]

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalMachine
