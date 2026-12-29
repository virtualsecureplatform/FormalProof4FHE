module
public import FormalProof4FHE.HasteBoots.HayateProfileBytes

@[expose] public section
/-!
# Parameter hash inputs of the four native PQ128 roles

The unit-column and BatchFold flags apply only to roles 0 and 2.
The other two parameter structures occur in the public frame even
when no helper is opened by the stacked proof. The outer LiftWHIR
context uses fixed encoding and the inner WHIR contexts use
the standard integer encoding.
-/
namespace FormalProof4FHE.HasteBoots.HayateParameterBytes

open InputIndexedOracle (Input)
open TranscriptFrame (littleEndian)
open HayatePayload (ordinal)
open HayateParameterLog (Parameters modulus innerInput liftedInput)
open HayateDigestLog (matrixInput)
open HayateProfileBytes (beta blowup t words text)
open HayateProfiles (generator)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirParameters (WhirSchedule)
open HayateRounds (schedule)
set_option maxHeartbeats 1400000
set_option maxRecDepth 21500

variable (p : Protocol16BlowupProfile)

/-- The query formula uses integer ceiling after the ten per cent margin. -/
def scaled (extra : ℕ) :=
  if extra = 0 then t p else
    let denominator := (beta p + extra)*10
    max 1 ((t p * beta p * 11 + denominator - 1) / denominator)

def helper (lift : Bool) : WhirSchedule :=
  if lift then
    ⟨21,beta p,[1,4,4,4,2],[0,0,2,4,6].map (scaled p),6,[1,2,2,2,1]⟩
  else
    ⟨14,beta p,[2,3,3],[0,1,3].map (scaled p),6,[1,1,1]⟩

def geometry (lift opened : Bool) :=
  if opened then schedule p true lift else helper p lift

def rate (s : WhirSchedule) (i : ℕ) := s.roundLogInvRate i - s.logBlowup

theorem queries (lift opened : Bool) :
    let s := geometry p lift opened
    s.queries = (List.range s.numRounds).map (fun i => scaled p (rate s i)) := by
  cases p <;> cases lift <;> cases opened <;> decide +kernel

theorem sizes (lift opened : Bool) :
    let s := geometry p lift opened
    s.numVars = (if lift then (if opened then 18 else 21) else (if opened then 11 else 14)) ∧
    s.logBlowup = beta p ∧ s.finalVars = 6 ∧
    s.foldingFactors.sum + s.finalVars = s.numVars ∧
    s.queries.length = s.numRounds ∧ s.domainShifts.length = s.numRounds ∧
    1 ≤ s.numVars + s.logBlowup ∧ s.numVars + s.logBlowup ≤ 24 := by
  cases p <;> cases lift <;> cases opened <;> decide +kernel

def integer (fixed : Bool) (n : ℕ) : Input :=
  if fixed then littleEndian 8 n else ordinal n

def sequence (fixed : Bool) (l : List ℕ) :=
  integer fixed l.length ++ l.flatMap (integer fixed)

def domain (s : WhirSchedule) := generator (s.numVars + s.logBlowup)

theorem order (lift opened : Bool) :
    let s := geometry p lift opened
    domain s ^ (2^(s.numVars+s.logBlowup-1) : ℕ) = -1 := by
  have h := (sizes p lift opened).2.2.2.2.2.2
  exact HayateProfiles.half h.1 (h.2.trans (by decide))

def whir (fixed : Bool) (s : WhirSchedule) :=
  integer fixed s.numVars ++ integer fixed (2^s.logBlowup) ++
  sequence fixed s.foldingFactors ++ sequence fixed s.domainShifts ++ sequence fixed s.queries ++
  integer fixed s.finalVars ++ littleEndian 8 (domain s).val ++ integer fixed 0 ++ integer fixed 0

def liftBody (fixed : Bool) (s : WhirSchedule) :=
  [s.numVars+3,3,8].flatMap (integer fixed) ++ whir fixed s ++ integer fixed 0

def matrix (lift opened : Bool) :=
  let s := geometry p lift opened
  let dims := if lift then s.numVars else s.numVars-3
  let inner := if lift then [1] ++ liftBody false s else [0] ++ whir false s
  ordinal dims ++ [8,3] ++ text modulus ++ [6] ++ words (littleEndian 8) ++
    [0] ++ inner ++ (if opened then [1] else [])

def parameters : Parameters where
  rotation := matrix p true true
  rotationHelper := matrix p true false
  switching := matrix p false true
  switchingHelper := matrix p false false
  inner := whir false (schedule p true true)
  lifted := liftBody true (schedule p true true)
  plain := whir false (schedule p true false)

/-- Inputs in the order used by the native serialization test. -/
def inputs :=
  let a := parameters p
  [HayateProfileBytes.input p,matrixInput a.rotation,matrixInput a.rotationHelper,
   matrixInput a.switching,matrixInput a.switchingHelper,innerInput a.inner,
   liftedInput a.lifted,innerInput a.plain]

theorem disjoint (x : Input) (h : x ∈ inputs p) : ¬ HayateDomains.challenge x := by
  simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact HayateProfileBytes.tagged p
  all_goals
    first
    | exact HayateHashInputs.matrixParameters _
    | exact HayateHashInputs.whirParameters _
    | exact HayateHashInputs.liftParameters _

end FormalProof4FHE.HasteBoots.HayateParameterBytes
