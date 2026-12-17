module
public import FormalProof4FHE.HasteBoots.WhirHonestParentSubmission
public import FormalProof4FHE.HasteBoots.WhirHonestParentPublic

@[expose] public section
/-! Use the existing checked collectors and lookup prelude. Take the public rows from the parent before the scalar checks. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestParentChecked
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value cost result charge)
open WhirHonestStreamProfile (Profile profile)
open WhirHonestStreamDesign (Request prepare)
open WhirHonestStreamEightyGame (rows)
open WhirHonestStreamEightyPublic (correct)
open WhirHonestParentRegistry (Entry rule data matchAt binding)
open WhirHonestParentReplay (respond resume same reached)
open WhirHonestParentSubmission (read)
open WhirHonestParentChoice (boot)
open WhirHonestParentPrice (bound)
open WhirHonestParentKernel (run)
open WhirHonestParentCase (decode)
open WhirFixedAssignment (compiled)
open WhirForkExecution (Check next)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Result)
open WhirRepresentative (step)
open WhirSharedMachine (history)
open scoped Classical
noncomputable section

variable (r : Profile) (parse : Input → Option WhirPbsCase.Request) (fuel : ℕ)

/-- Stage gates inspect the lookup log, so both registered draws must be
replayed within that log even if the collector already sampled them. -/
def receipts (c : WhirLogSelection.Case) (a : Parent) : Check Unit :=
  let pkg := WhirRootRegistration.packets c.reg a
  next (WhirHonestStageSampler.replay _ c.d c.fuel pkg.left.payload) fun _ =>
  next (WhirHonestStageSampler.replay _ c.d c.fuel pkg.right.payload) fun _ =>
  .pure (some ())

def staged (c : WhirLogSelection.Case) : WhirLogSelection.Case :=
  {c with mode := WhirWirePrelude.extend c.mode (receipts c)}

def initial (a : Request) : Check (Parent × Wire r.k) :=
  let _ := r.nz
  if rows a.table then
    next (prepare a) fun f =>
      match decode r (staged (compiled f)) with
      | some s => if s.fuel = fuel then boot r.d s else .pure none
      | none => .pure none
  else .pure none

def finish (a : Request) : Option (Parent × Wire r.k) → Check (Result r.k)
  | none => .pure none
  | some (b,v) =>
    let _ := r.nz
    match read r parse b with
    | none => .pure none
    | some e => if e.request.claim = a.table.design.claim then
        respond r.pow18 r.d (data e) bound fuel b v else .pure none

def verify (a : Request) := OracleProgram.bind (initial r fuel a) (finish r parse fuel a)

def accepted (a : Request) (w : World) :=
  ∃ z, (history (step r.k) WhirHonestStreamPrice.cap (verify r parse fuel a) w).1 = .inr (some z)

theorem decodeAccepted (a : Request) (w : World) (ok : accepted r parse fuel a w) :
    let _ := r.nz
    ∃ b v e, value (initial r fuel a) w = some (b,v) ∧ read r parse b = some e ∧
      e.request.claim = a.table.design.claim ∧
      ∃ j o, value (respond r.pow18 r.d (data e) bound fuel b v) w = some (b,j,o) ∧
        cost (initial r fuel a) w + cost (respond r.pow18 r.d (data e) bound fuel b v) w ≤
          WhirHonestStreamPrice.cap := by
  let _ := r.nz
  obtain ⟨⟨x,j,o⟩,ok⟩ := ok
  rw [WhirPrefixCongruence.done] at ok
  change cost (verify r parse fuel a) w ≤ _ ∧ value (verify r parse fuel a) w = some (x,j,o) at ok
  unfold verify at ok
  rw [charge,result] at ok
  cases h : value (initial r fuel a) w with
  | none => rw [h] at ok; cases ok.2
  | some t =>
    obtain ⟨b,v⟩ := t
    rw [h,finish] at ok
    cases d : read r parse b with
    | none => rw [d] at ok; cases ok.2
    | some e =>
      rw [d] at ok
      by_cases c : e.request.claim = a.table.design.claim
      · simp only [ite_eq_left c] at ok
        have eq := reached r.pow18 r.d (data e) bound fuel b v w (x,j,o) ok.2
        change x = b at eq
        subst x
        exact ⟨b,v,e,rfl,d,c,j,o,ok.2,ok.1⟩
      · simp only [ite_eq_right c] at ok
        cases ok.2

variable {X : Type} (p : Program X) (route : X → Request)

def forged : Set World := {w | cost p w ≤ 2^42 ∧
  let a := route (value p w)
  accepted r parse fuel a w ∧ ¬ correct a.table}

def produce := OracleProgram.bind p fun x => initial r fuel (route x)

set_option maxHeartbeats 900000 in
theorem sound (size : r.n ≤ 2^94) : law (forged r parse fuel p route) ≤ 1 / 2^80 := by
  let _ := r.nz
  rcases Set.eq_empty_or_nonempty (forged r parse fuel p route) with empty|⟨w,_,ok,_⟩
  · rw [empty,measure_empty]
    exact zero_le
  obtain ⟨_,_,fallback,_⟩ := decodeAccepted r parse fuel _ w ok
  let pub := rule (read r parse) fallback
  obtain ⟨e,se,he⟩ := WhirHonestParentKernel.machine r.pow18 r.d pub bound fuel
    (produce r fuel p route) (by decide)
  refine (measure_mono ?_).trans (se.trans (WhirHonestParentPrice.full r.pow18 r.n size))
  rintro u ⟨small,hit,no⟩
  by_contra out
  obtain ⟨a,v,d,first,hd,claim,j,o,yes,le⟩ := decodeAccepted r parse fuel _ u hit
  have matchPub := matchAt (read r parse) fallback a d hd
  have good := he u out a j o
  have acceptedRun : (history (step r.k) bound (run r.pow18 r.d pub bound fuel
      (produce r fuel p route)) u).1 = .inr (some (a,j,o)) := by
    rw [WhirPrefixCongruence.done,WhirHonestParentReplay.split]
    change cost (OracleProgram.bind _ _) u ≤ bound ∧ value (OracleProgram.bind _ _) u = _
    unfold produce
    rw [charge,charge,result,result,result,first,resume,Nat.add_assoc]
    rw [same r.pow18 r.d pub (data d) bound fuel a v matchPub]
    exact ⟨(Nat.add_le_add small le).trans (by decide),yes⟩
  have reg := (binding d a).2
  rw [← matchPub.2.1] at reg
  have right := good acceptedRun d.request.claim reg
  rw [claim] at right
  exact no ⟨right,WhirHonestStreamContactBase.canonical _ right⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestParentChecked
