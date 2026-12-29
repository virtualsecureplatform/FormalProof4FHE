module
public import FormalProof4FHE.HasteBoots.HayateCallSecurity
public import FormalProof4FHE.HasteBoots.HayateRustSegments

@[expose] public section
/-!
# Bounding arbitrary proof evidence from a finite record

An existential witness to acceptance may depend on the byte world.
For soundness we select a failing packet, if one is present, using only
the final state and its finite query book. A second recording of the
same computation produces exactly that book. This makes the selected
packet one fixed output function of a verifier that satisfies the
chronology and finite-read hypotheses of the query theorem.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustEnvelope

open InputIndexedOracle (Input World law)
open HayateByteDomain (D left)
open HayateXofReader (Verifier run old)
open HayateRole (Role)
open HayateRolePrefix (Seen)
open HayateStage (mainBill keyBill)
open HayateStagePrefix (Format)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateExecution (bill)
open HayateNamed (Schema)
open HayateParcel (Parcel)
open HayatePublication (Policy posted valid)
open HayateOnce (Proof)
open HayateObserved (Packet)
open HayateClean (Work)
open HayateCalls (names tape)
open HayateArchive (State Book calls table cache ids tapes flagged capture boot book)
open WhirMultiProof (Collision)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500

open HayateConformance (Conforms Valid)
open HayateInspection (included histories)
open HayateLong (Circuit)
open HayateFull (probability)
open HayateSecurity (fails)
open HayateFiniteRead (cost)
open HayateFinitePath (Reads)
open MeasureTheory

variable {m l : ℕ} {B S : Type} [Fintype B] [DecidableEq B]
    {p : Circuit m l B} {q : ℕ}

abbrev Event (m : ℕ) (B : Type) := World → Work (D m) (HayateByteDomain.X m) B → Prop

/-- An integrable event of bounded mass covering every realization.
    No measurability premise on a relation on Rust proof objects is used. -/
def Bounded (p : Circuit m l B) (q : ℕ) (ε : ℝ) (e : Event m B) :=
  ∃ f : Event m B, (∀ w x, e w x → f w x) ∧ (∀ x, HayateFiniteRead.Witness m (fun w => f w x)) ∧
    (∫ w, cost p q f w ∂law) ≤ ε

variable {e f : Event m B} {ε : ℝ}

theorem Bounded.mono (h : Bounded p q ε e) (sub : ∀ w x, f w x → e w x) :
    Bounded p q ε f := by
  obtain ⟨g,maps,rest⟩ := h
  exact ⟨g,fun w x a => maps _ _ (sub w x a),rest⟩

theorem Bounded.probability (h : Bounded p q ε e) (meas : Integrable (cost p q e) law) :
    (∫ w, cost p q e w ∂law) ≤ ε := by
  obtain ⟨g,maps,ready,bound⟩ := h
  exact (integral_mono meas (HayateFiniteRead.integrable _ _ _ ready) (fun w => HayateWave.mono (maps w) _)).trans bound

theorem Bounded.relax (h : Bounded p q ε e) {δ : ℝ} (le : ε ≤ δ) : Bounded p q δ e := by
  obtain ⟨g,maps,ready,bound⟩ := h
  exact ⟨g,maps,ready,bound.trans le⟩

theorem empty (pos : 0 ≤ ε) (none : ∀ w x, ¬ e w x) : Bounded p q ε e := by
  have zero : cost p q e = 0 := by
    funext w
    simp [cost,HayateWave.mass,HayateWave.cut,none]
  refine ⟨e,fun _ _ => id,?_,?_⟩
  · intro x w h
    exact False.elim (none w x h)
  simpa only [zero,Pi.zero_def,integral_zero] using pos

theorem marked {a b : List Bool} (v : Verifier m S) (w : World) (s : S) (j : ℕ) :
    HayateRustSegments.Marked w a b (tape v w s j) ↔ flagged a b (book v w s j) := by
  unfold flagged HayateRustSegments.Marked
  rw [HayateArchive.list]
  refine exists_congr (fun x => and_congr_right (fun hx => ?_))
  rw [HayateArchive.read _ _ _ _ (HayateArchive.mem _ _ hx)]
  refine or_congr_right (exists_congr (fun y => and_congr_right (fun hy => ?_)))
  rw [HayateArchive.read _ _ _ _ hy]

open HayateArchive (result)
open HayateDriverHistory (recorded)
open HayateQueryEvents (Within)

section
omit [Fintype B] [DecidableEq B]
variable (v : Verifier m S) (j : ℕ) (init : Work (D m) (HayateByteDomain.X m) B → S)
    (verify : S → Prop)

theorem twice (w : World) (s : S) :
    result (capture v) w (s,[]) j = (result v w s j,book v w s j) :=
  Prod.ext (HayateArchive.value _ _ _ _) (HayateQueryLog.captured _ _ _ _)

variable (calls : ℕ)

def permit (z : State m S) := verify z.1 ∧ z.2.length ≤ calls

theorem reads (h : Reads v j init verify) :
    Reads (capture v) j (boot init) (permit verify calls) :=
  fun w x ok => recorded v j init verify h w x ok.1

theorem linked (h : histories v j init verify) :
    histories (capture v) j (boot init) (permit verify calls) := by
  apply (HayateDriverHistory.exact _ _ _ _).mpr
  intro w x
  rw [boot,twice]
  intro pass
  exact (HayateDriverHistory.exact _ _ _ _).mp h w x pass.1

theorem budget : Within (capture v) j (calls) (boot init) (permit verify calls) := by
  intro w x pass
  rw [HayateQueryLog.count,boot,HayateQueryLog.captured]
  exact pass.2

end

variable {k r : ℕ} {P P' : Type} {prof : Protocol16BlowupProfile}
variable {X Y X' Y' : Type} {g j n g' j' n' : ℕ} {xs ys xs' ys' : List Bool}
    {v : P → Role r 18 g j n (mainBill r) X Y xs ys}
    {w : P' → Role (26*k+13) 11 g' j' n' keyBill X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {cert : Certificate main} {cert' : Certificate key}
    {u : Seen v} {u' : Seen w}
    (size : r ≤ 138*1024+192) (small : k ≤ 1024)
    {rot : Schema cert u (HayateStagePrefix.main prof r)}
    {sw : Schema cert' u' (HayateStagePrefix.key prof small)}
    (first : Policy rot) (second : Policy sw)
    (domain : 34 ≤ m)
    (verifier : Verifier m S) (steps : ℕ)
    (init : Work (D m) (HayateByteDomain.X m) B → S) (verify : S → Prop)

/-- Membership is a property of one observable record. In particular,
    it does not refer to the world used to evaluate the verifier. -/
def Bad (z : State m S) :=
  ∃ out : Packet S P P' prof r k, fails (out z.1).1 ∧
    included size small first second domain out z

def choose (fallback : Claim k) : Packet (State m S) P P' prof r k := fun z =>
  if h : Bad size small first second domain z then h.choose z.1 else (fallback,none)

local notation "pick" => choose size small first second domain

theorem selected (fallback : Claim k) (z : State m S)
    (h : Bad size small first second domain z) :
    fails (pick fallback z).1 ∧
      included size small first second domain (pick fallback) (z,z.2) := by
  simpa only [HayateInspection.included,HayateInspection.complete,HayateInspection.packet,
    choose,dite_eq_left h] using h.choose_spec

def breach (calls : ℕ) : Event m B := fun world x =>
  let z := result verifier world (init x) steps
  permit verify calls z ∧ Bad size small first second domain z

theorem secure (calls : ℕ) (pos : 0 ≤ ε) (read : Reads verifier steps init verify)
    (seen : histories verifier steps init verify)
    (sound : ∀ (out : Packet (State m (State m S)) P P' prof r k)
        (accept : State m (State m S) → Prop),
      Within (capture (capture verifier)) steps calls (boot (boot init)) accept →
      Conforms size small rot sw domain out (capture (capture verifier))
        steps (boot (boot init)) accept →
      probability (capture (capture verifier)) steps p q (boot (boot init)) accept
        (fun z => (out z).1) fails ≤ ε) :
    Bounded p q ε (breach size small first second domain verifier steps init verify calls) := by
  by_cases present : ∃ world x, breach size small first second domain verifier steps init verify calls world x
  · obtain ⟨_,input,_,out,_⟩ := present
    let fallback := (out (init input)).1
    let selectedOut : Packet (State m S) P P' prof r k := pick fallback
    let accept := HayateInspection.accept size small first second domain selectedOut (permit verify calls)
    have cap := HayateQueryPq128.captured _ _ _ _ (budget verifier steps init verify calls)
      accept (fun _ h => h.1)
    have reader := reads verifier steps init verify calls read
    have ok := HayateInspection.conforms size small first second domain selectedOut
      (capture verifier) steps (boot init) (permit verify calls) reader
      (linked verifier steps init verify calls seen)
    have full := sound _ accept cap ok
    refine ⟨_,?_,?_,full⟩
    · intro world x h
      unfold HayateFull.loss
      change let z := result (capture verifier) world (init x,[]) steps
             accept z ∧ fails (selectedOut z.1).1
      rw [twice]
      obtain ⟨failed,check⟩ := selected size small first second domain fallback _ h.2
      exact ⟨⟨h.1,check⟩,failed⟩
    exact HayateFiniteRead.witnessed _ _ _ accept (fun z => (selectedOut z.1).1)
      (HayateFinitePath.finishes _ _ _ accept _
      (fun world x h => recorded _ _ _ _ reader world x h.1)) fails
  exact empty pos (fun world x h => present ⟨world,x,h⟩)

end
end FormalProof4FHE.HasteBoots.HayateRustEnvelope
