module
public import FormalProof4FHE.HasteBoots.HayateOpeningPage

@[expose] public section
/-!
# Extract the source layout at an actual opening

The initial preview may omit delayed roots. After the early phase
the comparison concerns the full layout. Recover it on the very
page read by the inspector, even on the retry branch.
-/
namespace FormalProof4FHE.HasteBoots.HayateOpeningHeader

open HayateNativeReader (Context reader parsed Rotation Switch header)
open HayateLocations (Version count keyCount)
open HayateLoggedReader (Primary Secondary)
open HayateAnnouncements (Header)
open HayateProfiles (Tape)
open HayateHistory (Page)
open HayateLookupRequests (Spec)
open HayateOpeningIndex (beginAt bound)
open HayateOpeningPage (reached previous)
open HayateArchive (Book cache tapes)
open HayateClaimBinding (Binding)
open HayateRole (Role)
open HayateRolePrefix (Early Late)
open HayateStagePrefix (Format)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRebase (Update)
open HayatePublication (Index)
open HayateSubmissions (Fields)
open HayatePublicMessages (Contents sent)
open HayateReadPhases (Parts)
open HayateExecution (bill)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 19000

variable {P X Y A H : Type} {k r d g j n : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h}
    {u : Update cert} {a : Early v} {b : Late v}
    {fmt : Format d r bs} {s : Contents fmt} {f : Fields u a b}

def From (rule : Binding s f) (source : Context (H × Claim k)) (view : H → Header) :=
  ∀ (i : Index v) (z : Page) (l : List Tape) (x : s.Source) p y c,
    xs.length ≤ l.length → source z l = some (y,c) →
    rule.parse i z l = some (sent s f x p l) → view y = s.initial x

theorem decoded (rule : Binding s f) (source : Context (H × Claim k)) (view : H → Header)
    (slot : ℕ) (run : Page → A → Parts s f) (provide : Context A)
    (eq : rule.parse = reader slot run provide)
    (rows : ∀ z l y c info, source z l = some (y,c) → provide z l = some info →
      (run z info).header = view y) :
    From rule source view := by
  intro i z l x p y c time seen read
  rw [eq] at read
  obtain ⟨info,ctx,hd,_⟩ := (parsed ..).mp read
  rw [← rows z l y c info seen ctx]
  exact HayatePublicMessages.full s (not_lt.mpr time) _ _ hd

variable {ver : Version} {small : k ≤ 1024} {e start : ℕ}

def main (small : k ≤ 1024) (x : HayateRecordedNames.Main ver k) :=
  header (HayateGeometryPlans.rotation ver k small x.header)

def key (small : k ≤ 1024) (x : HayateRecordedNames.Key k) :=
  header (HayateGeometryPlans.switching k small x.header)

theorem rotation (rule : Binding s f) (src : Primary ver k) (fn : Claim k → A)
    (run : Page → Rotation (count ver k) × A → Parts s f)
    (eq : rule.parse = reader 0 run (HayateViewContext.rotate e start small fn src))
    (rows : ∀ z info, (run z info).header = header info.1.rows) :
    From rule src (main small) := by
  apply decoded _ _ _ _ _ _ eq
  intro z l y c info read ctx
  obtain ⟨_,mapped,rfl⟩ := Option.map_eq_some_iff.mp ctx
  obtain ⟨_,geom,rfl⟩ := Option.map_eq_some_iff.mp mapped
  obtain ⟨_,g,_,_,rfl⟩ := (HayateGeometryReader.rotated ..).mp geom
  simp only [HayatePackedReader.project,HayateLoggedReader.rotate,read,Option.map_some,
    Option.some.injEq] at g
  subst_vars
  rw [rows]
  rfl

theorem switching (rule : Binding s f) (src : Secondary k) (fn : Claim k → A)
    (run : Page → Switch (keyCount k) × A → Parts s f)
    (eq : rule.parse = reader 1 run (HayateViewContext.switch ver e start small fn src))
    (rows : ∀ z info, (run z info).header = header info.1.rows) :
    From rule src (key small) := by
  apply decoded _ _ _ _ _ _ eq
  intro z l y c info read ctx
  obtain ⟨_,mapped,rfl⟩ := Option.map_eq_some_iff.mp ctx
  obtain ⟨_,geom,rfl⟩ := Option.map_eq_some_iff.mp mapped
  obtain ⟨_,g,_,rfl⟩ := (HayateGeometryReader.switched ..).mp geom
  simp only [HayatePackedReader.project,HayateLoggedReader.switch,read,Option.map_some,
    Option.some.injEq] at g
  subst_vars
  rw [rows]
  rfl

theorem at_page {m off w : ℕ} {spec : Fin (j+1) → Spec w} {lift : Bool}
    {rule : Binding s f} {source : Context (H × Claim k)} {view : H → Header}
    {x : s.Source} {p : P} {claim : Claim k} {rdr : Book m} {domain : 34 ≤ m} {z : Page}
    {test : Cache → Claim k → Page → List Tape → Prop}
    (uses : From rule source view)
    (ok : HayateLeafCheck.inspected spec lift (rule.restrict test) x p claim rdr domain off)
    (page : reached v rdr domain off z)
    {y c} (read : source z (previous v rdr domain off) = some (y,c)) :
    view y = s.initial x := by
  obtain ⟨z',hz,_,parsed,_⟩ := ok.2.2.2 ⟨_,bound v⟩
  unfold reached at page
  obtain rfl := Option.some.inj (page.symm.trans hz)
  apply uses ⟨_,bound v⟩ _ _ _ p _ _ _ read parsed
  rw [previous,List.length_take,tapes,List.length_ofFn,min_eq_left (bound v).le]
  unfold beginAt
  omega

end
end FormalProof4FHE.HasteBoots.HayateOpeningHeader
