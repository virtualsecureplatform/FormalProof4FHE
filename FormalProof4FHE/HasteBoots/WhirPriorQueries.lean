module
public import FormalProof4FHE.HasteBoots.WhirQueryBits

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPriorQueries
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirLogSelection (Trace seen chosen record fixed)
open WhirPreludeCases (logs tape)
open WhirLifetimeSearch (path on_path)
open WhirGroundQueries (answer mine unused)
open WhirAuxFinish (cell)
open WhirPartialQueries (weight agrees fraction freeCount)
open WhirJointQueries (Seed Nonce queryInput)
open scoped Classical
noncomputable section

variable {A : Type} (p : Program A) (keep : A → Prop) (key : A → Input)
  (bits count : ℕ) (good : Trace → A → Finset (Fin (2^bits)))

def accepted := (logs (record p)).filter fun l => keep (chosen p l)

def hit : Set World := {w | keep (answer p w) ∧
  w ∈ agrees bits (good (path p w) (answer p w)) (key (answer p w)) count}

def price (l : Trace) :=
  weight bits (good l (chosen p l)) l (key (chosen p l)) count

theorem exact_risk :
    law (hit p keep key bits count good) =
      ∑ l ∈ accepted p keep, law (cell l) * price p key bits count good l := by
  rw [WhirAdaptiveSearch.partition p,accepted,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l hl
  by_cases ok : keep (chosen p l)
  · rw [ite_eq_left ok]
    have eq : cell l ∩ hit p keep key bits count good =
        cell l ∩ agrees bits (good l (chosen p l)) (key (chosen p l)) count := by
      ext w
      simp only [hit,Set.mem_inter_iff,Set.mem_ofPred_eq]
      apply and_congr_right
      intro hw
      rw [show answer p w = chosen p l from fixed p l hl w hw,
        (on_path p _ hl w).mp hw,and_iff_right ok]
    rw [eq]
    exact WhirPartialQueries.posterior _ _ _ _ _
  · rw [ite_eq_right ok]
    have eq : cell l ∩ hit p keep key bits count good = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro w ⟨hw,h,_⟩
      exact ok ((show answer p w = chosen p l from fixed p l hl w hw) ▸ h)
    rw [eq,measure_empty]

theorem mass :
    law {w | keep (answer p w)} = ∑ l ∈ accepted p keep, law (cell l) := by
  rw [WhirAdaptiveSearch.partition p,accepted,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l hl
  have eq (w) (h : w ∈ cell l) : answer p w = chosen p l := fixed p l hl w h
  split
  next yes =>
    exact congrArg law (Set.inter_eq_self_of_subset_left fun w hw =>
      show keep (answer p w) by rw [eq w hw]; exact yes)
  next no =>
    have empty : cell l ∩ {w | keep (answer p w)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w h => no ((eq w h.1) ▸ h.2)
    rw [empty,measure_empty]

theorem transfer (r : ENNReal)
    (localBound : ∀ l ∈ accepted p keep, price p key bits count good l ≤ r) :
    law (hit p keep key bits count good) ≤ law {w | keep (answer p w)} * r := by
  rw [exact_risk,mass p keep,Finset.sum_mul]
  exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (localBound l hl) zero_le

theorem budget (fits : bits ≤ 64) (a : ENNReal) (k : ℕ)
    (size : ∀ l ∈ accepted p keep, fraction bits (good l (chosen p l)) ≤ a)
    (leak : ∀ l ∈ accepted p keep, WhirQueryBits.total bits l (key (chosen p l)) count ≤ k) :
    law (hit p keep key bits count good) ≤ law {w | keep (answer p w)} * (2^k * a^count) := by
  apply transfer
  intro l hl
  refine (WhirQueryBits.bound bits l (key (chosen p l)) _ fits count).trans ?_
  exact mul_le_mul' (pow_le_pow_right₀ (by norm_num) (leak l hl))
    (pow_le_pow_left₀ zero_le (size l hl) _)

theorem untouched (fits : bits ≤ 64) (a : ENNReal) (ha : a ≤ 1) (m : ℕ)
    (size : ∀ l ∈ accepted p keep, fraction bits (good l (chosen p l)) ≤ a)
    (free : ∀ l ∈ accepted p keep, m ≤ freeCount bits l (key (chosen p l)) count) :
    law (hit p keep key bits count good) ≤ law {w | keep (answer p w)} * a^m := by
  apply transfer
  intro l hl
  refine (WhirPartialQueries.bound bits _ l (key (chosen p l)) fits count).trans ?_
  exact (pow_le_pow_left₀ zero_le (size l hl) _).trans
    (pow_le_pow_of_le_one zero_le ha (free l hl))

/-- An appended log with no responses at x leaves all earlier
observations at that input unchanged. -/
theorem same_seen (l r : Trace) (x : Input) (fresh : x ∉ WhirMerkleCache.keys r)
    (j : ℕ) : Sum.inl (x,j) ∈ seen (l ++ r) ↔ Sum.inl (x,j) ∈ seen l := by
  have no : Sum.inl (x,j) ∉ seen r := fun m => fresh (WhirAdaptiveInputs.touched _ _ _ m)
  have eq : seen (l ++ r) = seen l ∪ seen r := by
    simp only [seen,ObservationReplay.footprint,List.map_append,List.toFinset_append,
      Finset.union_biUnion]
  rw [eq,Finset.mem_union,or_iff_left no]

theorem same_weight (l r : Trace) (x : Input) (fresh : x ∉ WhirMerkleCache.keys r)
    (w : World) (hw : w ∈ cell l) (both : w ∈ cell (l ++ r)) (g : Finset (Fin (2^bits))) :
    weight bits g (l ++ r) x count = weight bits g l x count := by
  have eq (i : Fin count) : WhirPartialQueries.fill (l ++ r) x i = WhirPartialQueries.fill l x i := by
    funext a j
    unfold WhirPartialQueries.fill WhirPartialQueries.coord
    simp only [same_seen l r x fresh]
    split
    next m => exact (both _ ((same_seen _ _ _ fresh _).mpr m)).symm.trans (hw _ m)
    next => rfl
  simp only [weight,WhirPartialQueries.chance,eq]

abbrev Result := Seed × Option Nonce

variable (select : Program Transcript) (b q : ℕ)

def search := OracleProgram.bind select fun tr => mine b tr q

theorem result (w : World) :
    answer (search select b q) w = answer (mine b (answer select w) q) w := by
  unfold answer search
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]

theorem trace (w : World) :
    path (search select b q) w =
      path select w ++ path (mine b (answer select w) q) w := by
  unfold path search
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]
  rfl

def done (a : Result) := a.2 ≠ none

def query (a : Result) := queryInput a.1 (a.2.getD 0) count

def prior (l : Trace) := path select (tape l)

theorem cost_before (l : Trace) (hl : l ∈ logs (record (search select b q)))
    (g : Finset (Fin (2^bits))) :
    let x := query count (chosen (search select b q) l)
    weight bits g l x count = weight bits g (prior select l) x count := by
  let w := tape l
  let p := search select b q
  let r := path (mine b (answer select w) q) w
  let x := query count (chosen p l)
  have h : w ∈ cell l := fun _ _ => rfl
  have eq : prior select l ++ r = l :=
    (trace select b q w).symm.trans ((on_path p _ hl w).mp h)
  have no : x ∉ WhirMerkleCache.keys r := by
    have e : chosen p l = answer (mine b (answer select w) q) w := result select b q w
    unfold x query
    rw [e]
    exact unused b _ q count w _
  have h' : w ∈ cell (prior select l) :=
    (on_path select _ (WhirLifetimeSearch.member select w) w).mpr rfl
  have both : w ∈ cell (prior select l ++ r) := by rw [eq]; exact h
  have same := same_weight bits count (prior select l) r x no w h' both g
  rw [eq] at same
  exact same

attribute [local irreducible] search

variable (allowed : Trace → Result → Finset (Fin (2^bits)))

def allAgree : Set World := {w |
  let a := answer (search select b q) w
  done a ∧ ∀ j ∈ (WhirJointQueries.positions a.1 (a.2.getD 0) bits count w).mergeSort.dedup,
    j ∈ (allowed (path (search select b q) w) a).image Fin.val}

theorem event_eq :
    allAgree bits count select b q allowed =
      hit (search select b q) done (query count) bits count allowed := by
  ext w
  simp only [allAgree,hit,Set.mem_ofPred_eq,WhirJointQueries.unique_iff,WhirGroundLaw.ordered]
  apply and_congr_right
  intro _
  let a := answer (search select b q) w
  let d := WhirGroundLaw.draws bits count a.1 (a.2.getD 0) w
  let g := allowed (path (search select b q) w) a
  change (∀ j ∈ (List.ofFn d).map Fin.val, j ∈ g.image Fin.val) ↔ ∀ i, d i ∈ g
  constructor
  · intro h i
    obtain ⟨k,m,e⟩ := Finset.mem_image.mp (h _
      (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩))
    exact (Fin.ext e : k = d i) ▸ m
  intro h j m
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
  exact Finset.mem_image_of_mem _ (h i)

theorem adaptive :
    law (allAgree bits count select b q allowed) =
      ∑ l ∈ accepted (search select b q) done,
        let a := chosen (search select b q) l
        law (cell l) * weight bits (allowed l a) (prior select l) (query count a) count := by
  rw [event_eq,exact_risk]
  apply Finset.sum_congr rfl
  intro l hl
  unfold price
  exact congrArg (fun z => law (cell l) * z)
    (cost_before bits count select b q l (Finset.mem_filter.mp hl).1 _)

theorem completion (grind : b = 17 ∨ b = 18) :
    law {w | ¬ done (answer (search select b (2^b * 384)) w)} ≤ 1 / 2^128 := by
  refine (measure_mono ?_).trans (WhirPowRetries.transcript b grind (answer select))
  intro w h
  apply (WhirGroundQueries.failed b (answer select w) _ w).mp
  rw [← result]
  exact not_not.mp h

theorem adaptive_bits (fits : bits ≤ 64) (a : ENNReal) (k : ℕ)
    (size : ∀ l ∈ accepted (search select b q) done,
      fraction bits (allowed l (chosen (search select b q) l)) ≤ a)
    (leak : ∀ l ∈ accepted (search select b q) done, WhirQueryBits.total bits
      (prior select l) (query count (chosen (search select b q) l)) count ≤ k) :
    law (allAgree bits count select b q allowed) ≤
      law {w | done (answer (search select b q) w)} * (2^k * a^count) := by
  rw [adaptive,mass (search select b q) done,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l hl
  apply mul_le_mul_of_nonneg_left _ zero_le
  refine (WhirQueryBits.bound bits (prior select l) _ _ fits count).trans ?_
  exact mul_le_mul' (pow_le_pow_right₀ (by norm_num) (leak l hl))
    (pow_le_pow_left₀ zero_le (size l hl) _)

end
end FormalProof4FHE.HasteBoots.WhirPriorQueries
