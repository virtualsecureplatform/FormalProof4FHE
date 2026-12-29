module
public import FormalProof4FHE.HasteBoots.HayateExceptions
public import FormalProof4FHE.HasteBoots.HayateDecoding

@[expose] public section
/-!
# Registration using public requests and database probes

The verifier records the name of each challenge in its output.
When interpreting a request we blank just this address. The parser
receives that address, the request number and the rest of the public
table. Its only access to the compressed hash state is through a
probe. It returns data for the current phase, not an error bound.
-/
namespace FormalProof4FHE.HasteBoots.HayateRequests

open InputIndexedOracle (Input)
open HayateProfiles (Tape)
open HayateGoldSix (K)
open HayateGuide (Guide)
open HayateScript (Script Runs)
open HayatePresentation (View)
open HayateDatabase (Probe cache)
open HayateVerifier (wide)
open HayateSide (Space Visible)
open HayateProbeFinding (Rule)
open HayateExceptions (Tests loss)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option exponentiation.threshold 1024

variable {D V P A X B : Type} {bs : List Bool} {play : P → Script A bs}

def pureProbe (a : A) : Probe A (2^40) where
  read _ := a
  watch _ := ∅
  bound _ := by simp
  stable _ _ _ _ _ := rfl

structure Reader (D V : Type) (u : View play) where
  name : V → Fin bs.length → D
  prev : Fin bs.length → (D → Tape) → D → K
  parse : Fin bs.length → (D → Tape) → D → Probe (Option u.Data) (2^40)

namespace Reader
variable [DecidableEq D] {u : View play} (r : Reader D V u)

def blank (f : D → Tape) (x : D) := Function.update f x 0

theorem same (f : D → Tape) (x : D) (y : Tape) :
    blank (Function.update f x y) x = blank f x := by simp [blank]

def halt (i : Fin bs.length) : Rule D Tape V where
  name z := r.name z i
  read f x := pureProbe (HayateStops.stop (r.prev i (blank f x) x))
  fixed _ _ _ := by rw [same]

def query (i : Fin bs.length) : Rule D Tape V where
  name z := r.name z i
  read f x := (r.parse i (blank f x) x).map (fun data => (HayateDecoding.read u i data).bad)
  fixed _ _ _ := by rw [same]

def tests : Tests D Tape V bs where
  interrupt := r.halt
  test := r.query
  few i f x _ := HayateStops.rate (r.prev i (blank f x) x)
  price i f x old := by
    let value := (r.parse i (blank f x) x).read old
    change HayateTape.fraction (HayateDecoding.read u i value).bad ≤ _
    by_cases big : i ∈ wide bs
    · rw [HayateCosts.charge,ite_eq_left big]
      exact (HayateDecoding.read u i _).small.trans (le_add_of_nonneg_left (by positivity))
    rw [HayateCosts.charge,ite_eq_right big,add_zero]
    exact HayateDecoding.narrow _ _ big _

variable (f : D → Tape) (z : V)

def raw := List.ofFn (fun i => f (r.name z i))

omit [DecidableEq D] in
theorem length : (r.raw f z).length = bs.length := List.length_ofFn

def stopped := ∃ i, let x := r.name z i
  HayateStops.stop (r.prev i (blank f x) x) (f x)

def displayed (old : Cache) (a : P) :=
  ∀ i : Fin bs.length, let x := r.name z i
    ∃ data, (r.parse i (blank f x) x).read old = some data ∧
      u.shows a ((r.raw f z).take i.val) data

def log (a : P) : HayateChecks.Log := fun y p =>
  ∃ i : Fin bs.length, y = f (r.name z i) ∧ p = ((play a).current ((r.raw f z).take i.val)).bad

omit [DecidableEq D] in
theorem runs (a : P) : Runs (r.log f z a) (play a) ((play a).run (r.raw f z)) := by
  apply Runs.replay _ _ (r.length f z)
  intro i
  refine ⟨⟨i.val,i.isLt.trans_eq (r.length f z)⟩,?_,rfl⟩
  simp only [raw,List.getElem_ofFn]

variable (enc : X ↪ Input) (a : Reader D (Visible X B) u) (s : Space X B)
    (free : s.2.CollisionFree) (clean : ¬ loss enc a.tests f s)
include free clean

theorem uninterrupted : ¬ a.stopped f s.1 := by
  rintro ⟨i,hit⟩
  exact clean ⟨i,Or.inl ((Rule.on_free enc (a.halt i) f s free).mpr hit)⟩

theorem safe {w : P} (h : a.displayed f s.1 (cache enc s.2) w) : HayateChecks.Safe (a.log f s.1 w) := by
  rintro y p ⟨i,rfl,rfl⟩ bad
  let x := a.name s.1 i
  let value := (a.parse i (blank f x) x).read (cache enc s.2)
  have showData : HayateDecoding.represents u i value (w,(a.raw f s.1).take i.val) :=
    ⟨by simp only [List.length_take,a.length,min_eq_left i.isLt.le],h i⟩
  apply clean
  refine ⟨i,Or.inr ((Rule.on_free enc (a.query i) f s free).mpr ?_)⟩
  exact (congrFun (HayateDecoding.determined u i value _ showData) (f x)).mpr bad

end Reader
end
end FormalProof4FHE.HasteBoots.HayateRequests
