module
public import FormalProof4FHE.HasteBoots.HayateObservedView

@[expose] public section
/-!
# Realization from the same pages used by claim verification

The context at the first GKR draw fixes the jobs. The first opening
draw supplies a request and a history long enough to reconstruct the
point for these jobs.
-/
namespace FormalProof4FHE.HasteBoots.HayateViewPages

open HayateProfiles (Tape)
open HayateRole (Role)
open HayateRolePrefix (Early Late)
open HayateStagePrefix (Format)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRebase (Update result)
open HayateRepresentable (serial mapped taken)
open HayatePublication (Index)
open HayateHistory (Page)
open HayateSubmissions (Fields jobs)
open HayatePublicMessages (Contents sent)
open HayateReadPhases (Parts Matches mid)
open HayateBranches (announced)
open HayateNativeReader (Context reader parsed)
open HayateExecution (bill)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

variable {P X Y A : Type} {k r d g j n : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h}
    {u : Update cert} {a : Early v} {b : Late v}
    {fmt : Format d r bs}



open HayateClaimBinding (Binding)
open HayateObservedView (MainView KeyView)
open HayateParameterLog (Parameters)
open HayateLoggedReader (Primary Secondary)
open HayateOpeningIndex (Checked beginAt)
open HayateLocations (Version count keyCount)
open HayateAuthenticated (Main Key)
open HayateNativeReader (Rotation Switch header)
open HayateLookupPoint (early)
open HayateStage (mainBill keyBill)
open WhirMultiProof (Cache)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)

section General
variable {s : Contents fmt} {f : Fields u a b}

def Pages (rule : Binding s f) (x : s.Source) (p : P) (c : Claim k)
    (db : Cache) (l : List Tape) :=
  l.length = (bill v).length ∧ ∀ i : Index v, ∃ z : Page, rule.present db c z (l.take i.val) ∧
    rule.parse i z (l.take i.val) = some (sent s f x p (l.take i.val))

theorem exposed (rule : Binding s f) {slot : ℕ}
    (check : Cache → Claim k → Page → List Tape → Prop)
    (run : Page → A → Parts s f) (provide : Context A)
    (eq : rule.parse = reader slot run provide)
    {x : s.Source} {p : P} {c : Claim k} {db : Cache} {l : List Tape}
    (ok : Pages (rule.restrict check) x p c db l) :
    Checked s f slot run provide x p l (check db c) := by
  intro i
  obtain ⟨z,⟨_,test⟩,read⟩ := ok.2 i
  exact ⟨z,test,by rw [← eq]; exact read⟩

end General

variable {ver : Version} {e : ℕ} {pr : Parameters} {small : k ≤ 1024}
    {c : Claim k} {prof : Protocol16BlowupProfile} {db : Cache} {l : List Tape}

section MainRole

variable {role : P → Role (count ver k) 18 g 17 (20+e) (mainBill (count ver k)) X Y xs ys}
    {rd : Reading role (@Claim.main k)} {token : Certificate rd}
    {edit : Update token} {first : Early role} {last : Late role}
    {fields : Fields edit first last} {size : count ver k ≤ 138*1024+192}
    {ctx : Primary ver k} {fn : Claim k → A} {p : P}

def MainAt (role : P → Role (count ver k) 18 g 17 (20+e) (mainBill (count ver k)) X Y xs ys)
    (p : P) (m : Main prof (count ver k)) (w : Key prof k)
    (size : (count ver k) ≤ 138*1024+192) (small : k ≤ 1024) (l : List Tape) :=
  MainView ver m w size small ((role p).registry (result (role p) l True).x).data
      ((role p).play.run l).out.tree.point

theorem rotation (m : Main prof (count ver k)) (w : Key prof k)
    (run : Page → Rotation (count ver k) × A →
      Parts (HayatePublicMessages.main prof size small) fields)
    (head : ∀ z b, (run z b).header = header b.1.rows)
    (reg : ∀ z b, (run z b).registry = b.1.lookup)
    (openAt : ∀ z b, (run z b).opening = HayateNativeReader.rotate b.1 z)
    (fit : k ≤ 2^e) (time : xs.length = early true k)
    (len : l.length = (bill role).length)
    (read : Checked _ fields 0 run (HayateViewContext.rotate e xs.length small fn ctx)
      (m,w) p l (HayateLoggedReader.main small pr e ctx db c)) :
    MainAt role p m w size small l := by
  unfold MainAt
  obtain ⟨z,i,h,sent⟩ := HayateOpeningIndex.middle _ _ _ _ _ _ _ _ _ len read
  rw [reg] at sent
  have proof := HayateViewContext.rotation_jobs h _ sent
  obtain ⟨z,i,guard,h,hd,op⟩ := HayateOpeningIndex.opening _ _ _ _ _ _ _ _ _ len read
  rw [head] at hd
  rw [openAt] at op
  apply HayateObservedView.main m w size _ _ fit _ proof h guard hd op
  exact HayateLookupPoint.observed true k e l (role p) time (by
    change early true k + _ ≤ xs.length + _ + _
    rw [← time]
    exact Nat.le_add_right _ _)

end MainRole

section KeyRole

variable {role : P → Role (keyCount k) 11 g 12 (10+e) keyBill X Y xs ys}
    {rd : Reading role (@Claim.key k)} {token : Certificate rd}
    {edit : Update token} {first : Early role} {last : Late role}
    {fields : Fields edit first last} {size : r ≤ 138*1024+192}
    {ctx : Secondary k} {fn : Claim k → A} {p : P}

def KeyAt (ver : Version) (role : P → Role (keyCount k) 11 g 12 (10+e) keyBill X Y xs ys)
    (p : P) (m : Main prof r) (w : Key prof k)
    (size : r ≤ 138*1024+192) (small : k ≤ 1024) (l : List Tape) :=
  KeyView ver m w size small ((role p).registry (result (role p) l True).x).data
      ((role p).play.run l).out.tree.point

theorem switching (m : Main prof r) (w : Key prof k)
    (run : Page → Switch (keyCount k) × A →
      Parts (HayatePublicMessages.key prof size small) fields)
    (head : ∀ z b, (run z b).header = header b.1.rows)
    (reg : ∀ z b, (run z b).registry = b.1.lookup)
    (openAt : ∀ z b, (run z b).opening = HayateNativeReader.switch b.1 z)
    (fit : k ≤ 2^e) (time : xs.length = early false k)
    (len : l.length = (bill role).length)
    (read : Checked _ fields 1 run (HayateViewContext.switch ver e xs.length small fn ctx)
      (m,w) p l (HayateLoggedReader.key small ver pr e ctx db c)) :
    KeyAt ver role p m w size small l := by
  unfold KeyAt
  obtain ⟨z,i,h,sent⟩ := HayateOpeningIndex.middle _ _ _ _ _ _ _ _ _ len read
  rw [reg] at sent
  have proof := HayateViewContext.switching_jobs h _ sent
  obtain ⟨z,i,guard,h,hd,op⟩ := HayateOpeningIndex.opening _ _ _ _ _ _ _ _ _ len read
  rw [head] at hd
  rw [openAt] at op
  apply HayateObservedView.key m w size _ _ fit _ proof h guard hd op
  exact HayateLookupPoint.observed false k e l (role p) time (by
    change early false k + _ ≤ xs.length + _ + _
    rw [← time]
    exact Nat.le_add_right _ _)

end KeyRole

end
end FormalProof4FHE.HasteBoots.HayateViewPages
