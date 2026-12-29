module
public import FormalProof4FHE.HasteBoots.HayateRustArchive
public import FormalProof4FHE.HasteBoots.HayateRustParts
public import FormalProof4FHE.HasteBoots.HayateOnline

@[expose] public section
/-!
# Reading a role from an accepted source execution

The four intervals use absolute addresses in one recorded transcript.
Each parsed value uses only the page read at that address and the earlier
replies. The equations are checked on the first opening page.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustReader

open InputIndexedOracle (Input World)
open HayateRustScript (At Read phases Sizes Established)
open HayateRustArchive (addresses)
open HayateRustAccess (page)
open HayateHistory (Page)
open HayateProfiles (Tape)
open WhirMultiProof (Cache)
open HayateArchive (Book ids tapes cache)
open HayateLookupRequests (Spec)
open HayateGkr (Data)
open HayateBundles (Tuple)
open HayateStage (Stage)
open HayateRole (Role)
open HayateRolePrefix (Early Late)
open HayateStagePrefix (Format)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRebase (Update)
open HayateSubmissions (Fields jobs)
open HayatePublicMessages (Contents sent publicHeader stamp)
open HayateClaimBinding (Binding)
open HayatePublication (Index)
open HayateExecution (bill)
open HayateLeafPages (Equations)
open HayateOpeningIndex (beginAt)
open HayateReadPhases (Parts Matches mid)
open HayateBranches (announced)
open HayateByteDomain (left)
open scoped Classical
noncomputable section

set_option maxRecDepth 22000
set_option maxHeartbeats 450000

variable {db : Cache} {w : World} {f h l m ds : List Input} {z : Page} {i : ℕ}
    {P X Y : Type} {d r g j n k : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {audit : Reading v goal} {cert : Certificate audit}
    {u : Update cert} {a : Early v} {b : Late v}
    {fmt : Format d r bs} {s : Contents fmt} {fields : Fields u a b}
    {width : ℕ} {spec : Fin (j+1) → Spec width} {lift : Bool}
    {rule : Binding s fields} {x : s.Source} {q : P} {claim : Claim k}
    {pkt : Data (Tuple r) j n} {t : Stage d r bs}
theorem slice {test : ℕ → Page → Prop} (r : Read db ds test) (lt : i < ds.length) :
    ∃ z, At db ds i z ∧ test i z := by
  obtain ⟨z,seen,ok⟩ := r i _ (List.getElem?_eq_getElem lt)
  exact ⟨z,⟨_,List.getElem?_eq_getElem lt,seen⟩,ok⟩

theorem front (h₀ : At db f i z) : At db (f ++ h) i z := by
  obtain ⟨addr,hit,seen⟩ := h₀
  exact ⟨addr,(List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose).trans hit,seen⟩

theorem back (h₀ : At db h i z) : At db (f ++ h) (f.length+i) z := by
  obtain ⟨addr,hit,seen⟩ := h₀
  refine ⟨addr,?_,seen⟩
  rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,hit]

theorem interval {test : ℕ → Page → Prop} (r : Read db f test)
    (s₀ : At db f i z) : test i z := by
  obtain ⟨addr,hit,seen⟩ := s₀
  obtain ⟨z',eq,ok⟩ := r i addr hit
  cases Option.some.inj (eq.symm.trans seen)
  exact ok

theorem early_at (lt : i < f.length) (seen : At db (phases f h l m) i z) :
    At db f i z := by
  obtain ⟨addr,hit,r⟩ := seen
  rw [phases,List.getElem?_append_left lt] at hit
  exact ⟨addr,hit,r⟩

theorem opening_at (seen : At db (phases f h l m) i z)
    (lo : f.length + h.length + l.length ≤ i) :
    At db m (i-f.length-h.length-l.length) z := by
  obtain ⟨addr,hit,r⟩ := seen
  rw [phases,List.getElem?_append_right (show f.length ≤ i by omega),
    List.getElem?_append_right (show h.length ≤ i-f.length by omega),
    List.getElem?_append_right (show l.length ≤ i-f.length-h.length by omega)] at hit
  exact ⟨addr,hit,r⟩

theorem size (len : Sizes f h l m d j n bs xs ys) (v : P → Role r d g j n bs X Y xs ys) :
    (phases f h l m).length = (bill v).length := by
  simp only [phases,bill,HayateRole.calls,List.length_append,len.early,len.lookup,len.late,len.opening]

theorem at_zero (len : Sizes f h l m d j n bs xs ys)
    (seen : At db (phases f h l m) i z) (eq : i = beginAt xs j n ys) :
    At db m 0 z := by
  rw [beginAt,← len.early,← len.lookup,← len.late] at eq
  have h₀ := opening_at seen eq.symm.le
  rw [show i-f.length-h.length-l.length = 0 by omega] at h₀
  exact h₀
/-- Decoding and checks on the exact input list, before choosing an
    offset in the verifier's private history. -/
structure Collected (db : Cache) (w : World) (spec : Fin (j+1) → Spec width) (lift : Bool)
    (rule : Binding s fields) (x : s.Source) (q : P) (claim : Claim k)
    (ds : List Input) : Prop where
  length : ds.length = (bill v).length
  aligned : HayateNamed.aligned (v := v) (s.wrap x) q (ds.map (page w))
  verified : (s.wrap x).sent.check.verify db (HayateCommitted.suffix (v q) (ds.map (page w)))
  reads : ∀ i : Index v, ∃ z, At db ds i.val z ∧
    rule.present db claim z ((ds.map (page w)).take i.val) ∧
    rule.parse i z ((ds.map (page w)).take i.val) =
      some (sent s fields x q ((ds.map (page w)).take i.val)) ∧
    (i.val = beginAt xs j n ys → Equations spec lift (v q) (ds.map (page w)) z)

theorem Collected.online (c : Collected db w spec lift rule x q claim ds)
    {M : ℕ} (rdr : Book M) (domain : 34 ≤ M) (off : ℕ)
    (same : cache rdr = db)
    (addr : addresses rdr domain off (bill v) = ds)
    (answers : tapes rdr domain off (bill v) = ds.map (page w)) :
    HayateOnline.online spec lift rule x q claim rdr domain off := by
  unfold HayateOnline.online
  rw [answers,same]
  refine ⟨c.aligned,c.verified,?_⟩
  intro i
  obtain ⟨z,⟨a,hit,read⟩,ok⟩ := c.reads i
  have key : left M (ids rdr domain off (bill v) i) = a := by
    rw [← addr,addresses,List.getElem?_ofFn] at hit
    simpa only [dite_eq_left i.isLt,Function.comp_apply,Fin.eta,Option.some.injEq] using hit
  exact ⟨z,key.symm ▸ read,ok⟩
def InSlot (slot : ℕ) (x : s.Source) (q : P) (pkt : Data (Tuple r) j n)
    (view : Page → ℕ → Parts s fields) (i : ℕ) (z : Page) :=
  let y := (HayateGkr.calls j n).length
  let after := i-xs.length
  let tail := after-y
  let p := view z after
  if i < xs.length then p.introAt i = some (fields.introData q i)
  else if after < y then mid n slot z p.registry after = some (announced pkt after)
  else if tail < ys.length then p.finalAt tail = some (fields.finalData q tail)
  else p.opening (tail-ys.length) = some (s.opening x (tail-ys.length))

structure Slots (db : Cache) (slot : ℕ) (x : s.Source) (q : P) (pkt : Data (Tuple r) j n)
    (view : Page → ℕ → Parts s fields) (f h l m : List Input) : Prop where
  early : Read db f (fun i z => (view z 0).introAt i = some (fields.introData q i))
  lookup : Read db h fun i z => mid n slot z (view z i).registry i = some (announced pkt i)
  late : Read db l fun i z => (view z (h.length + i)).finalAt i = some (fields.finalData q i)
  opening : Read db m fun i z =>
    (view z (h.length + (l.length + i))).opening i = some (s.opening x i)

variable {slot : ℕ} {view : Page → ℕ → Parts s fields}

theorem Slots.scan (reads : Slots db slot x q pkt view f h l m)
    (len : Sizes f h l m d j n bs xs ys) (lt : i < (phases f h l m).length) :
    ∃ z, At db (phases f h l m) i z ∧ InSlot slot x q pkt view i z := by
  rw [phases,List.length_append,List.length_append,List.length_append] at lt
  unfold InSlot
  rw [← len.early,← len.lookup,← len.late]
  by_cases ef : i < f.length
  · obtain ⟨z,atF,ok⟩ := slice reads.early ef
    refine ⟨z,front atF,?_⟩
    simp only [ite_eq_left ef,Nat.sub_eq_zero_of_le ef.le]
    exact ok
  by_cases eh : i-f.length < h.length
  · obtain ⟨z,atH,ok⟩ := slice reads.lookup eh
    have hit := back (f := f) (front (h := l ++ m) atH)
    rw [Nat.add_sub_of_le (Nat.le_of_not_lt ef)] at hit
    refine ⟨z,hit,?_⟩
    simp only [ite_eq_right ef,ite_eq_left eh]
    exact ok
  by_cases el : i-f.length-h.length < l.length
  · obtain ⟨z,atL,ok⟩ := slice reads.late el
    have hit := back (f := f) (back (f := h) (front (h := m) atL))
    rw [Nat.add_sub_of_le (Nat.le_of_not_lt eh),Nat.add_sub_of_le (Nat.le_of_not_lt ef)] at hit
    refine ⟨z,hit,?_⟩
    rw [Nat.add_sub_of_le (Nat.le_of_not_lt eh)] at ok
    simp only [ite_eq_right ef,ite_eq_right eh,ite_eq_left el]
    exact ok
  have em : i-f.length-h.length-l.length < m.length := by omega
  obtain ⟨z,atM,ok⟩ := slice reads.opening em
  have hit := back (f := f) (back (f := h) (back (f := l) atM))
  rw [Nat.add_sub_of_le (Nat.le_of_not_lt el),Nat.add_sub_of_le (Nat.le_of_not_lt eh),
    Nat.add_sub_of_le (Nat.le_of_not_lt ef)] at hit
  rw [Nat.add_sub_of_le (Nat.le_of_not_lt el),Nat.add_sub_of_le (Nat.le_of_not_lt eh)] at ok
  refine ⟨z,hit,?_⟩
  simp only [ite_eq_right ef,ite_eq_right eh,ite_eq_right el]
  exact ok
variable {A : Type} {run : Page → A → Parts s fields} {provide : HayateNativeReader.Context A}

structure SameAt (i : ℕ) (a b : Parts s fields) : Prop where
  introAt : a.introAt = b.introAt
  registry : a.registry = b.registry
  finalAt : a.finalAt = b.finalAt
  opening : beginAt xs j n ys ≤ i → a.opening = b.opening

theorem SameAt.matches {z : Page} {p : Parts s fields} {past : List Tape}
    (header : publicHeader s (i < xs.length) p.header = stamp s (i < xs.length) x)
    (same : SameAt i p (view z (i-xs.length)))
    (hit : past.length = i) (observed : InSlot slot x q pkt view i z)
    (eq : jobs (v := v) q past = pkt) :
    Matches s fields slot z past p x q := by
  unfold Matches
  rw [hit]
  refine ⟨header,?_⟩
  unfold InSlot at observed
  dsimp only at observed ⊢
  rw [same.introAt,same.registry,same.finalAt,eq]
  split
  · split at observed <;> assumption
  next h₁ =>
    rw [ite_eq_right h₁] at observed
    split
    · split at observed <;> assumption
    next h₂ =>
      rw [ite_eq_right h₂] at observed
      split
      · split at observed <;> assumption
      next h₃ =>
        rw [ite_eq_right h₃] at observed
        rw [same.opening (by unfold beginAt;omega)]
        exact observed

/-- The page fixes the public data, header and plan before the decoder
    looks up the value for the current phase. -/
structure Prepared (db : Cache) (w : World) (rule : Binding s fields) (x : s.Source)
    (claim : Claim k) (ds : List Input) (slot : ℕ) (run : Page → A → Parts s fields)
    (provide : HayateNativeReader.Context A) (view : Page → ℕ → Parts s fields) : Prop where
  decoder : rule.parse = HayateNativeReader.reader slot run provide
  pageData : ∀ (i : ℕ) (z : Page), At db ds i z →
    let past := (ds.map (page w)).take i
    rule.present db claim z past ∧
    ∃ a, provide z past = some a ∧ SameAt i (run z a) (view z (i-xs.length)) ∧
      publicHeader s (i < xs.length) (run z a).header = stamp s (i < xs.length) x

structure Opened (db : Cache) (w : World) (s : Contents fmt) (x : s.Source)
    (m : List Input) : Prop where
  verified : (s.wrap x).sent.check.verify db (m.map (page w))

theorem collect
    (est : Established w spec lift pkt (At db m 0) f h l m t (v q))
    (stage : (s.wrap x).sent.stage = t)
    (verified : Opened db w s x m)
    (reads : Slots db slot x q pkt view f h l m)
    (prep : Prepared db w rule x claim (phases f h l m) slot run provide view) :
    Collected db w spec lift rule x q claim (phases f h l m) := by
  have len := size est.sizes v
  refine ⟨len,?_,?_,?_⟩
  · unfold HayateNamed.aligned
    rw [stage]
    exact est.aligned
  · rw [est.sizes.suffix]
    exact verified.verified
  intro i
  have lt : i.val < (phases f h l m).length := len.symm ▸ i.isLt
  obtain ⟨z,reach,ok⟩ := reads.scan est.sizes lt
  obtain ⟨pub,a,info,parts,header⟩ := prep.pageData i.val z reach
  refine ⟨z,reach,pub,?_,fun eq => est.checked z (at_zero est.sizes reach eq)⟩
  rw [prep.decoder,HayateNativeReader.parsed]
  refine ⟨a,info,?_⟩
  have hit : ((phases f h l m).map (page w) |>.take i.val).length = i.val := by
    rw [List.length_take,List.length_map,Nat.min_eq_left lt.le]
  exact SameAt.matches header parts hit ok (est.data _)
end
end FormalProof4FHE.HasteBoots.HayateRustReader
