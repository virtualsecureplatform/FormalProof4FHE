module
public import FormalProof4FHE.HasteBoots.WhirPreludeObserved

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirBranchReview
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirSharedMachine (shared)
open WhirLookupRegistration (Setup Branch verify)
open WhirGkrLink (Session Trace inputs Inputs)
open WhirForkExecution (Check Passed returned scalar split)
open WhirDeltaExecution (Built beginChild)
open WhirDeltaParent (child deltaTag)
open WhirGkrExecution (execute)
open WhirLookupRetry (challenges)
open WhirLookupLayout (rows)
open WhirLookupTop (frame)
open WhirTopFraction (registration)
open OracleProgram (run)
noncomputable section

variable {A : Type} {w : World} {log : List Observation} {s : Setup}
    (pr : Digest) (fuel attempts : ℕ) {b : Branch s} {x : Built}

/-- Reconstruct all groups and sums from the actual successful branch.
Only the delta field has to be read back from the registration. -/
theorem rebuild (ok : Passed w log (verify s pr fuel attempts b) x)
    {first ds}
    (hd : Passed w log (challenges pr fuel attempts _ (rows s.keys) (child pr b.parent w).input)
      (first,ds)) :
    x.1 = registration s b.top ds x.1.delta := by
  obtain ⟨t,ht,h⟩ := split ok
  have eq : t = child pr b.parent w :=
    Option.some.inj (ht.1.symm.trans (WhirPreludeTrace.began ok).1)
  subst t
  obtain ⟨a,ha,h⟩ := split h
  obtain rfl := Option.some.inj (ha.1.symm.trans hd.1)
  obtain ⟨_,_,h⟩ := split h
  obtain ⟨_,_,h⟩ := split h
  obtain ⟨_,_,h⟩ := split h
  rw [← returned h]
  rfl

/-- Reject a replay step if its observations are missing or out of order. -/
def read (w : World) (log : List Observation) (p : Check A) : Option A :=
  let r := (run p (shared w)).run
  if r.2.Sublist log then r.1 else none

theorem read_iff {p : Check A} {a : A} : read w log p = some a ↔ Passed w log p a := by
  unfold read Passed
  dsimp only
  split <;> simp_all

def replay (w : World) (log : List Observation) (b : Branch s) (u : Session s) :
    Option (Inputs s) :=
  (read w log (challenges pr fuel attempts _ (rows s.keys) (child pr b.parent w).input)).bind fun ds =>
  (read w log (execute pr fuel u.wire (ds.1 ++ frame b.top))).bind fun mid =>
  (read w log (u.terminal mid.1 ds.2 mid.2)).bind fun suffix =>
  (read w log (scalar pr fuel deltaTag (mid.1 ++ suffix))).bind fun z =>
  some ⟨b.top,ds.2,mid.2,z.2⟩

theorem bind_iff {B : Type} {a : Option A} {f : A → Option B} {y : B} :
    a.bind f = some y ↔ ∃ x, a = some x ∧ f x = some y := by
  cases a <;> simp

theorem exact_trace (ok : Passed w log (verify s pr fuel attempts b) x)
    (u : Session s) (v : Inputs s) :
    Trace pr fuel attempts w log b u x v ↔
      replay pr fuel attempts w log b u = some v ∧ x.1.delta = v.delta := by
  unfold replay
  simp only [bind_iff,read_iff]
  constructor
  · obtain ⟨top,tables,layers,delta⟩ := v
    rintro ⟨eq,reg,first,mid,suffix,post,hd,hl,hs,hz⟩
    change top = b.top at eq
    subst top
    exact ⟨⟨_,hd,_,hl,_,hs,_,hz,rfl⟩,congrArg WhirMultiplicity.Registration.delta reg⟩
  · rintro ⟨⟨⟨first,ds⟩,hd,⟨mid,ls⟩,hl,suffix,hs,⟨post,z⟩,hz,eq⟩,delta⟩
    obtain rfl := Option.some.inj eq
    have reg := rebuild pr fuel attempts ok hd
    change x.1.delta = z at delta
    rw [delta] at reg
    exact ⟨rfl,reg,first,mid,suffix,post,hd,hl,hs,hz⟩

open WhirGoldFour (K basis)

local instance fieldEq : DecidableEq K := fun a b =>
  decidable_of_iff (basis.equivFun a = basis.equivFun b) basis.equivFun.injective.eq_iff

local instance topEq {n : ℕ} : DecidableEq (WhirLookupTop.Top n) := by
  rintro ⟨a,b,c,d⟩ ⟨i,j,k,l⟩
  rw [WhirLookupTop.Top.mk.injEq]
  infer_instance

local instance layerEq {n : ℕ} : DecidableEq (WhirGkrLayout.Layer s n) := by
  rintro ⟨a,b,c,d,e⟩ ⟨i,j,k,l,m⟩
  rw [WhirGkrLayout.Layer.mk.injEq]
  infer_instance

local instance drawsEq : DecidableEq (WhirGkrExecution.Draws s) := by
  rintro ⟨a,b,c⟩ ⟨i,j,k⟩
  rw [WhirGkrExecution.Draws.mk.injEq]
  infer_instance

local instance inputsEq : DecidableEq (Inputs s) := by
  rintro ⟨a,b,c,d⟩ ⟨i,j,k,l⟩
  rw [Inputs.mk.injEq]
  infer_instance

/-- The only comparisons after replay involve finite branch data and a field element. -/
def check (w : World) (log : List Observation) (b : Branch s) (x : Built)
    (u : Session s) (v : Inputs s) : Bool :=
  decide (replay pr fuel attempts w log b u = some v ∧ x.1.delta = v.delta)

theorem check_iff (ok : Passed w log (verify s pr fuel attempts b) x)
    (u : Session s) (v : Inputs s) :
    check pr fuel attempts w log b x u v = true ↔ Trace pr fuel attempts w log b u x v := by
  rw [check,decide_eq_true_eq,exact_trace pr fuel attempts ok]

end
end FormalProof4FHE.HasteBoots.WhirBranchReview
