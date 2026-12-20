module
public import FormalProof4FHE.HasteBoots.WhirConcreteV13Profile
public import FormalProof4FHE.HasteBoots.WhirDynamicLifetime

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13Protocol
open InputIndexedOracle MeasureTheory
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirDynamicScript (Salt Plan Slot Op Reply bit)
open WhirDynamicGame (Game Entry Registry Realization advance decideReply)
open WhirHonestStreamDesign (Request)
open WhirDynamicLifetime (valid protectedRun)
open WhirConcreteV13Profile (config)
open WhirMultiComplete (Job)
open WhirHonestAdaptivePlan (cost value)
open WhirDynamicLocal (packet roots publish)
open scoped Classical
noncomputable section

abbrev Pads := Fin 9 → WhirOtp.Memory
abbrev Pair := Ciphertext 728 × Ciphertext 728

/-- Three initial memories, two mask streams, two tails, switching rows,
and the final honest mask. Each stream holds realized field samples. -/
def job (a : Pads) (xy : Pair) : Job where
  x := xy.1
  y := xy.2
  mem := a 0
  first := a 1
  second := a 2
  m i := WhirOtp.pad (a 3) (4*i)
  tail i := WhirOtp.pad (a 4) (4*i.val)
  u := ⟨fun i => WhirOtp.pad (a 5) (4*i),fun i => WhirOtp.pad (a 6) (4*i.val),
    fun j k => a 7 (j.val*228+k.val)⟩

def plan (a : Pads) : Plan := fun _ p =>
  .pure ⟨roots p,0,fun i => WhirOtp.pad (a 8) (4*i)⟩

variable (t : Trusted) (a : Pads) (xy : Pair) (u : Slot)

theorem selector (s : Salt) (p : WhirDynamicLocal.Packet) (w : World) :
    cost (plan a s p) w = 0 ∧ (value (plan a s p) w).roots = roots p := ⟨rfl,rfl⟩

def register := packet t config (job a xy) (u.2 u.1).1

def guarded (g : Prop) (f : g → Option Request) := if h : g then f h else none

theorem release {g : Prop} (h : g) (f : g → Option Request) : guarded g f = f h :=
  dite_eq_left h

def sender (h : WhirMultiNative.good t (job a xy).x (job a xy).y (register t a xy u).1) : Option Request :=
  let j := job a xy
  let p := (register t a xy u).1
  WhirHonestNativeMaskProtocol.send t xy.1 xy.2 p.2.2.1 p.2.2.2
      config j.mem j.first j.second j.m j.tail j.u h (roots (register t a xy u))
      0 (fun i => WhirOtp.pad (a 8) (4*i)) (u.2 u.1).2

def prove := guarded _ (sender t a xy u)

def verify (q : Request) := decideReply t config u
  (some (job a xy,u.1,(register t a xy u).1)) (.submit q)

theorem complete (ok : valid t config u none (.register (job a xy) (plan a))) :
    ∃ q, prove t a xy u = some q ∧ verify t a xy u q = bit true := by
  obtain ⟨h,_,q,sent,_,yes⟩ := ok (Nat.zero_le _)
  refine ⟨q,?_,yes⟩
  exact (release h (sender t a xy u)).trans sent

def result (j : Job) := CanonicalPBS.evaluate 8 5 1 (by decide : 728 ≤ 1024) t.key (j.x,j.y)

theorem sound (j : Job) (s : Salt) (p : WhirMultiRegistration.Public) (q : Request)
    (ok : valid t config u (some (j,s,p)) (.submit q))
    (yes : decideReply t config u (some (j,s,p)) (.submit q) = bit true) :
    q.table.design.claim = WhirDynamicBinding.statement t j (result t j) := by
  obtain ⟨⟨o,eq⟩,out,_⟩ := ok yes
  rw [eq] at out ⊢
  exact congrArg (WhirDynamicBinding.statement t j) (show o = result t j from out)

inductive Command where
  | query (s : Salt) (online : Bool) (p : OracleProgram.Program Input)
  | register (xy : Pair)
  | submit (q : Request)

def encode : Command → Op
  | .query s b p => .query s b p
  | .register inputs => .register (job a inputs) (plan a)
  | .submit q => .submit q

inductive Client (n : ℕ) where
  | stop
  | step (i : Fin n) (op : Command) (next : Reply → Client n)

variable {n : ℕ} (coins : Fin n → Pads)

def compile : Client n → Game n
  | .stop => .stop
  | .step i op f => .step i (encode (coins i) op) fun r => compile (f r)

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13Protocol
