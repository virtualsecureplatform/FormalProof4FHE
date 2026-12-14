module
public import FormalProof4FHE.HasteBoots.WhirJointQueries
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNonceSearch
open WhirJointQueries WhirMachinePrefixes InputIndexedOracle NativeTranscript
open ObservationReplay MeasureTheory

noncomputable section

theorem pow_inj (s : Seed) : Function.Injective (powInput s) := by
  intro a b h
  unfold powInput at h
  have eq := congrArg TranscriptFrame.fromLittleEndian (List.append_cancel_left h)
  have fit (i : Nonce) : i.val < 256^8 := by
    rw [show 256^8 = 2^64 by norm_num]
    exact i.isLt
  rw [TranscriptFrame.fromLittleEndian_littleEndian _ _ (fit a),
    TranscriptFrame.fromLittleEndian_littleEndian _ _ (fit b)] at eq
  exact Fin.ext eq

theorem query_inj (s : Seed) (t : ℕ) : Function.Injective (fun a => queryInput s a t) := by
  intro a b h
  unfold queryInput requestInput afterNonce appendBytes absorb at h
  have eq := List.append_cancel_left (List.append_cancel_right h)
  have valid (i : Nonce) : TranscriptFrame.Valid
      ⟨1,utf8 "WHIR PoW nonce v1", NativeUsizeMessage.encode i⟩ := by
    constructor
    · change (utf8 "WHIR PoW nonce v1").length < _
      decide +kernel
    · change (NativeUsizeMessage.encode i).length < _
      exact (NativeUsizeMessage.encode_length i).trans_lt (by decide)
  exact NativeUsizeMessage.encode_injective
    (congrArg TranscriptFrame.Frame.message (TranscriptFrame.encode_injective _ _ (valid a) (valid b) eq))

variable {S : Type} (step : S → OracleMachine.Command S Bool)

def key : Coordinate → Input ⊕ Input
  | .inl (x,_) => .inl x
  | .inr (x,_) => .inr x

theorem same_key (r : S ⊕ Bool) (a b : Coordinate)
    (ha : a ∈ requested step r) (hb : b ∈ requested step r) : key a = key b := by
  let log := (next step r (fun _ => 0)).run.2
  have short : log.length ≤ 1 := by
    cases r with
    | inl s => exact OracleMachineExposure.log_length_le step 1 s _
    | inr b => exact Nat.zero_le _
  obtain ⟨oa,ma,hca⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨ob,mb,hcb⟩ := Finset.mem_biUnion.mp hb
  have h : oa = ob := by
    have ua : oa ∈ log := List.mem_toFinset.mp ma
    have ub : ob ∈ log := List.mem_toFinset.mp mb
    clear_value log
    cases log with
    | nil => simp at ua
    | cons u us =>
      have hu : us = [] := by simpa using short
      simp [hu] at ua ub
      exact ua.trans ub.symm
  subst ob
  cases oa with
  | start => simp [coordinates] at hca
  | output =>
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hca
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hcb
    rfl
  | hash =>
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hca
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hcb
    rfl

variable (s : Seed) (t : ℕ)

def request (a : Nonce) := coord (powInput s a) (queryInput s a t) t

structure Routing where
  map : Coordinate → Coordinate
  inj : Function.Injective map
  separate : ∀ a b i j,
    key (map (request s t a i)) = key (map (request s t b j)) → a = b

def independent : Routing s t where
  map := id
  inj := Function.injective_id
  separate := by
    intro a b i j eq
    cases i <;> cases j <;> simp only [id, request, coord, key, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq] at eq
    · exact pow_inj s eq
    · exact query_inj s t eq

variable (route : Routing s t)

def touches (r : S ⊕ Bool) (a : Nonce) :=
  ∃ i, route.map (request s t a i) ∈ requested step r

theorem unique (r : S ⊕ Bool) (a b : Nonce)
    (ha : touches step s t route r a) (hb : touches step s t route r b) : a = b := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have eq := same_key step r _ _ hi hj
  exact route.separate a b i j eq

theorem exists_pick (r : S ⊕ Bool) : ∃ a, ∀ b, touches step s t route r b → a = b := by
  by_cases h : ∃ a, touches step s t route r a
  · obtain ⟨a,ha⟩ := h
    exact ⟨a,fun b hb => unique step s t route r a b ha hb⟩
  exact ⟨0,fun b hb => (h ⟨b,hb⟩).elim⟩

def pick (r : S ⊕ Bool) : Nonce := (exists_pick step s t route r).choose

theorem picked (r : S ⊕ Bool) (a : Nonce) (h : touches step s t route r a) :
    pick step s t route r = a := (exists_pick step s t route r).choose_spec a h

variable (start : S)

def seen (w : World) (i : ℕ) := footprint (past step start i w).run.2

theorem first (w : World) (a : Nonce) (q : ℕ)
    (hit : ∃ j, route.map (request s t a j) ∈ seen step start w q) :
    ∃ i : Fin q,
      pick step s t route (past step start i.val w).run.1 = a ∧
        ∀ j, route.map (request s t a j) ∉ seen step start w i.val := by
  classical
  induction q with
  | zero =>
    have e : seen step start w 0 = ∅ := by
      unfold seen past
      rw [OracleMachine.take]
      cases step start <;> rfl
    simp [e] at hit
  | succ q ih =>
    by_cases h : ∃ j, route.map (request s t a j) ∈ seen step start w q
    · obtain ⟨i,hi,hf⟩ := ih h
      exact ⟨i.castSucc, hi, hf⟩
    push Not at h
    refine ⟨⟨q,by omega⟩, picked step s t route _ a ?_, h⟩
    obtain ⟨j,hj⟩ := hit
    refine ⟨j,?_⟩
    unfold seen past at hj
    rw [OracleMachine.take_resume, OracleProgram.run_bind, ObservationReplay.run_bind] at hj
    change route.map (request s t a j) ∈ footprint ((past step start q w).run.2 ++
      (WhirMachinePrefixes.next step (past step start q w).run.1 w).run.2) at hj
    rw [footprint, List.toFinset_append, Finset.union_biUnion, Finset.mem_union] at hj
    rw [← requested_eq step _ w]
    exact hj.resolve_left (h j)


variable {bits : ℕ}
def candidate (q : ℕ) (out : Log (S ⊕ Bool) → Nonce) (i : ℕ) (p : Log (S ⊕ Bool)) :=
  if i = q then out p else pick step s t route p.1

/-- First exposure charges the combined digest and draw event even if the
query block is probed before the digest. Include one final output attempt
that could be entirely unqueried. The seed and transcript are fixed here. -/
theorem search (q cut : ℕ) (fits : bits ≤ 64) (out : Log (S ⊕ Bool) → Nonce)
    (allowed : Nonce → Finset (Fin (2^bits))) (n : ℕ)
    (cap : ∀ a, (allowed a).card ≤ n) :
    law {w | let a := out (past step start q w).run
             success cut (allowed a) (observe (powInput s a) (queryInput s a t) t (fun c => w (route.map c)))} ≤
      ((q+1 : ℕ) : ENNReal) * ENNReal.ofReal (budget cut t bits n : ℝ) := by
  classical
  let select := candidate step s t route q out
  let events := fun i : Fin (q+1) => {w : World |
    let a := select i.val (past step start i.val w).run
    (∀ j, route.map (request s t a j) ∉ seen step start w i.val) ∧
      success cut (allowed a) (observe (powInput s a) (queryInput s a t) t (fun c => w (route.map c)))}
  have rate (i : Fin (q+1)) : law (events i) ≤ ENNReal.ofReal (budget cut t bits n : ℝ) :=
    adaptive route.map route.inj (past := past step start i.val) (OracleProgram.run_replay _)
      (fun p => powInput s (select i.val p))
      (fun p => queryInput s (select i.val p) t) t cut fits
      (fun p => allowed (select i.val p)) n (fun _ => cap _)
  refine (measure_mono ?_).trans ((measure_iUnion_fintype_le law events).trans ?_)
  · intro w hw
    let a := out (past step start q w).run
    apply Set.mem_iUnion.mpr
    by_cases hit : ∃ j, route.map (request s t a j) ∈ seen step start w q
    · obtain ⟨i,hp,hf⟩ := first step s t route start w a q hit
      refine ⟨i.castSucc, ?_⟩
      have ne : i.val ≠ q := Nat.ne_of_lt i.isLt
      simpa only [events, select, candidate, Set.mem_ofPred_eq, Fin.val_castSucc,
        ite_eq_right ne, hp] using And.intro hf hw
    · push Not at hit
      refine ⟨⟨q,by omega⟩, ?_⟩
      simpa only [events, select, candidate, Set.mem_ofPred_eq, ite_true, a] using And.intro hit hw
  · simpa [Finset.sum_const] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => rate i)


theorem far_search {N lanes : ℕ} (pos : 0 < lanes)
    (layout : Fin (2^bits) × Fin lanes ≃ Fin N) (agree : Finset (Fin N))
    (agr : ℚ) (far : (agree.card : ℚ) / N ≤ agr)
    (q b : ℕ) (fits : bits ≤ 64) (grinding : b = 17 ∨ b = 18)
    (out : Log (S ⊕ Bool) → Nonce) :
    law {w | let a := out (past step start q w).run
             powPass (2^(24-b)) (sha512 w (powInput s a)) ∧
             ∀ j ∈ (positions s a bits t w).mergeSort.dedup,
               j ∈ (whole lanes layout agree).image Fin.val} ≤
      ((q+1 : ℕ) : ENNReal) * ENNReal.ofReal ((agr^t / ((2^b : ℕ) : ℚ) : ℚ) : ℝ) := by
  simp only [unique_iff]
  refine (measure_mono ?_).trans ((search step s t (independent s t) start q (2^(24-b)) fits out
    (fun _ => whole lanes layout agree) _ (fun _ => le_rfl)).trans ?_)
  · rintro w ⟨hp,hq⟩
    refine ⟨hp,?_⟩
    rw [positions_eq] at hq
    intro i
    have mem := hq _ (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩)
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp mem
    exact (Fin.ext he : a = _) ▸ ha
  · apply mul_le_mul_of_nonneg_left _ bot_le
    apply WhirRomSecurity.ofReal_rat_le_of_le
    unfold budget
    have eq : ((2^(24-b) : ℕ) : ℚ) / 256^3 = 1 / ((2^b : ℕ) : ℚ) := by
      rcases grinding with rfl | rfl <;> norm_num
    rw [eq, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      ((whole_fraction pos layout agree).trans far) _) (by positivity)

end
end FormalProof4FHE.HasteBoots.WhirNonceSearch
