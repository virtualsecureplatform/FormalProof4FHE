module
public import FormalProof4FHE.HasteBoots.HayateRustQueries
public import FormalProof4FHE.HasteBoots.HayateProfiles

@[expose] public section
/-!
# The public PQ128 schedule and the WHIR operand projections

Compare the release domain computation and wrapping usize operations
to the seven index widths and query counts in each concrete schedule.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustLayout

open HayateRustCalls HayateRustQueries WhirClassicalRounds
open WhirParameters (WhirSchedule)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateRounds (schedule)

set_option maxHeartbeats 2800000
set_option maxRecDepth 32000

abbrev Profile := Protocol16BlowupProfile

def params (p : Profile) (b : Bool) := schedule p true b
def words {α : Type} (xs : List Nat) : Value α := .fields (xs.map Value.word)

variable {α : Type} {p : Profile} {b : Bool} {i : Nat} {v : Value α}

structure Matches (p : Profile) (b : Bool) (v : Value α) : Prop where
  dimension : v.get 0 = .word (params p b).numVars
  blowup : v.get 1 = .word (2^(params p b).logBlowup)
  factors : v.get 2 = words (params p b).foldingFactors
  shifts : v.get 3 = words (params p b).domainShifts
  queries : v.get 4 = words (params p b).queries
  remaining : v.get 5 = .word (params p b).finalVars
  root : ((v.get 6).num : NativeFields.Goldilocks) =
    HayateProfiles.generator ((params p b).numVars + (params p b).logBlowup)
  grinding : v.get 7 = .word 0
  beep : v.get 8 = .word 0

def bits (s : WhirSchedule) (j : Nat) :=
  Nat.log2 ((2 ^ (s.numVars % 64) * 2 ^ s.logBlowup % 2^64) >>>
    (((s.domainShifts.take j).sum) % 64))

theorem sizes (p : Profile) (b : Bool) :
    let s := params p b
    s.numVars = (if b then 18 else 11) ∧
    s.foldingFactors = (if b then [0,4,4,4] else [0,3,2]) ∧
    s.numRounds = (if b then 4 else 3) ∧
    ∀ j : Fin s.numRounds,
      s.foldingFactors[j.val]? = some (factor s j) ∧
      s.queries[j.val]? = some (draws s j) ∧
      bits s j = s.roundDomainBits j ∧
      sub (bits s j) (factor s j) = indexBits s j ∧
      shift (indexBits s j) = 2^indexBits s j ∧
      shift (factor s j) = 2^factor s j ∧
      indexBits s j < 32 ∧ factor s j ≤ 4 ∧ 80 ≤ draws s j ∧ draws s j ≤ 576 := by
  cases p <;> cases b <;> decide +kernel

theorem elem {xs : List Nat} {n : Nat} (h : xs[i]? = some n) :
    (words (α := α) xs).get i = .word n := by
  simp [words,Value.get,List.getElem?_map,h]

theorem Matches.bits_eq (m : Matches p b v) (i : Nat) :
    domainBits v i = bits (params p b) i := by
  simp [domainBits,m.dimension,m.blowup,m.shifts,Value.num,words,bits,List.map_map,
    ← List.map_take,Function.comp_def]

structure Measured (p : Profile) (b : Bool) (i : Nat) (u : Input α) : Prop where
  index : u.round = i
  height : u.height = indexBits (params p b) i
  fold : u.factor = factor (params p b) i
  count : u.count = .word (draws (params p b) i)
  domain : shift u.height = 2^indexBits (params p b) i
  width : shift u.factor = 2^factor (params p b) i

theorem measures {u : Input α} (args : Matches p b u.params)
    (round : u.round = i) (hi : i < (params p b).numRounds) :
    Measured p b i u := by
  obtain ⟨hk,ht,_,bits,domain,width,_⟩ := (sizes p b).2.2.2 ⟨i,hi⟩
  have k : u.factor = factor (params p b) i := by
    rw [Input.factor,args.factors,round,elem hk]; rfl
  have h : u.height = indexBits (params p b) i := by
    rw [Input.height,args.bits_eq,round,k]
    exact bits
  exact ⟨round,h,k,by rw [Input.count,args.queries,round,elem ht],
    by rw [h]; exact domain,by rw [k]; exact width⟩


open NativeFields (Goldilocks goldilocksModulus)

theorem scalar_shape (p : Profile) (b : Bool) :
    let s := params p b
    s.numVars + s.logBlowup ≤ 32 ∧
    ∀ j : Fin s.numRounds,
      (s.domainShifts.take j).sum ≤ s.numVars + s.logBlowup ∧
      indexBits s j + factor s j = s.roundDomainBits j ∧
      wrappingSub s.numVars (s.foldingFactors.take (j.val+1)).sum = s.roundVars (j.val+1) ∧
      s.roundVars j = s.roundVars (j.val+1) + factor s j ∧
      (s.foldingFactors.take j).sum + s.roundVars j = s.numVars := by
  cases p <;> cases b <;> decide +kernel

theorem wordSum (xs : List Nat) (i : Nat) :
    prefixSum (words (α := α) xs) i = (xs.take i).sum := by
  simp [prefixSum,words,← List.map_take,List.map_map,Function.comp_def,Value.num]

theorem Matches.remaining_eq (m : Matches p b v) (hi : i < (params p b).numRounds) :
    remainingVars v (i+1) = (params p b).roundVars (i+1) := by
  rw [remainingVars,m.dimension,m.factors,wordSum]
  exact ((scalar_shape p b).2 ⟨i,hi⟩).2.2.1

theorem Matches.generator_eq {w : Value α} (m : Matches p b v)
    (hi : i < (params p b).numRounds) (gen : Generator v i w) :
    (w.num : Goldilocks) = HayateProfiles.generator
      (indexBits (params p b) i + factor (params p b) i) := by
  let s := params p b
  have cap : s.numVars + s.logBlowup ≤ 32 := (scalar_shape p b).1
  obtain ⟨shift,width,_⟩ := (scalar_shape p b).2 ⟨i,hi⟩
  change (s.domainShifts.take i).sum ≤ s.numVars + s.logBlowup at shift
  have h := (ZMod.natCast_eq_natCast_iff' w.num _ goldilocksModulus).mpr gen
  rw [h,Nat.cast_pow,m.shifts,wordSum,m.root,width,WhirSchedule.roundDomainBits,
    HayateProfiles.generator,HayateProfiles.generator,← pow_mul,← pow_add]
  congr 2
  change 32 - (s.numVars + s.logBlowup) + (s.domainShifts.take i).sum =
    32 - (s.numVars + s.logBlowup - (s.domainShifts.take i).sum)
  omega

end FormalProof4FHE.HasteBoots.HayateRustLayout
