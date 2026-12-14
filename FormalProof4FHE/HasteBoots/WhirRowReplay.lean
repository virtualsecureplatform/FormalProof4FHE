module
public import FormalProof4FHE.HasteBoots.WhirRowSearch
public import FormalProof4FHE.HasteBoots.NativeFieldObservationScope

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRowReplay
open InputIndexedOracle NativeTranscript OracleMachine WhirJointQueries WhirGoldFour
open WhirSharedMachine WhirParameters OracleHistoryCharge ObservationReplay WhirRowSearch
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open MeasureTheory ProbabilityTheory Finset TranscriptFrame
open scoped Classical
noncomputable section

variable (profile : Digest) (tag : Input)

def stride := (streamKey profile tag []).length + (17 + tag.length + 80)

theorem key_length (pre : Input) :
    (streamKey profile tag pre).length = pre.length + (streamKey profile tag []).length := by
  unfold streamKey source TypedFieldRequest.scalarPhase beginField NativeExtensionRequest.prepare
    TypedFieldRequest.prepare appendBytes absorb
  simp only [WriterT.run_mk,List.length_append,List.length_nil,zero_add,Nat.add_assoc]

theorem extension {pre post : Input} {fuel : ℕ} {u : World} {st : NativeFieldVector.State}
    (done : (draw profile tag pre fuel u).1 = .finished st ⟨post,profile⟩) :
    post.length = pre.length + stride profile tag ∧ post.take pre.length = pre := by
  let parent := NativeExtensionRequest.prepare (TypedFieldRequest.prepare ⟨pre,profile⟩ .scalar) 4 7
  have result := NativeFieldVector.request_finished_parent goldilocksModulus fuel parent tag 4 u
    st ⟨post,profile⟩ done
  have eq := congrArg NativeFieldVector.stateOf done
  unfold draw TypedFieldRequest.extension NativeExtensionRequest.request at eq
  simp only [one_mul,NativeFieldVector.run_request,NativeFieldVector.driveExecute,
    NativeFieldVector.finish_state] at eq
  have header := NativeFieldVector.header_preserved goldilocksModulus fuel
    (NativeFieldVector.initial (source profile tag pre) 4) u
  change (NativeFieldVector.execute goldilocksModulus fuel
    (NativeFieldVector.initial (source profile tag pre) 4) u).1 = st at eq
  rw [eq] at header
  have out := congrArg Transcript.input result
  simp only [finishField,receipt,ObservationReplay.run_bind,NativeTranscript.query,WriterT.run_mk,
    CanonicalTranscriptSampler.run_pure,absorb,header.1,header.2,NativeFieldVector.initial] at out
  change post = streamKey profile tag pre ++ encode ⟨5,tag,_⟩ at out
  constructor
  · rw [out,List.length_append,key_length,encode_length]
    simp only [List.length_append,littleEndian_length,bytes_length,stride,Nat.add_assoc]
  · rw [out]
    unfold streamKey source TypedFieldRequest.scalarPhase beginField NativeExtensionRequest.prepare
      TypedFieldRequest.prepare appendBytes absorb
    simp only [WriterT.run_mk,List.append_assoc,List.take_left]

variable {W : Type} [AddCommGroup W] [Module K W]
variable (L : ℕ) (rows : Input → ℕ → W) (offset : Input → W) (fuel : ℕ)

def index (pre : Input) := (pre.length - L) / stride profile tag
def prior (pre : Input) := pre.take (pre.length - stride profile tag)

theorem shorter (pre : Input) (h : 0 < pre.length) :
    (prior profile tag pre).length < pre.length := by
  simp only [prior,List.length_take,stride]
  omega

def row (pre : Input) := rows (pre.take L) (index profile tag L pre)

def collect (pre : Input) (u : World) :=
  OracleProgram.run (NativeFieldVector.collect goldilocksModulus fuel
    (NativeFieldVector.initial (source profile tag pre) 4)) u

def scalarOf (st : NativeFieldVector.State) := TypedFieldRequest.scalarValue basis st.values

/-- Only the coefficient streams of strictly shorter prefixes are
replayed. Receipt hashes are never queried during reconstruction. -/
def acc : ℕ → Input → World → Execution W
  | 0, pre, _ => pure (offset pre)
  | d+1, pre, u => do
    if pre.length = 0 then return 0
    let p := prior profile tag pre
    let a ← acc d p u
    let st ← collect profile tag fuel p u
    return a + scalarOf st • row profile tag L rows p

theorem replay (d : ℕ) (pre : Input) : Replayable (acc profile tag L rows offset fuel d pre) := by
  induction d generalizing pre with
  | zero => exact pure_replay _
  | succ d ih =>
    rw [show acc profile tag L rows offset fuel (d+1) pre = _ from funext (fun u => acc.eq_2 profile tag L rows offset fuel pre u d)]
    split
    · exact pure_replay _
    · apply bind_replay (ih _)
      intro a
      exact bind_replay (OracleProgram.run_replay _) (by intro; exact pure_replay _)

theorem untouched (d : ℕ) (pre target : Input) (le : pre.length ≤ target.length) (u : World) :
    CausalStreamExposure.seen (acc profile tag L rows offset fuel d pre u).run.2
      (streamKey profile tag target) = false := by
  induction d generalizing pre with
  | zero => rfl
  | succ d ih =>
    rw [acc]
    split
    · rfl
    next h =>
      have lt := shorter profile tag pre (Nat.pos_of_ne_zero h)
      simp only [ObservationReplay.run_bind,collect,NativeFieldVector.run_collect,
        CanonicalTranscriptSampler.run_pure,List.append_nil]
      apply NativeFieldObservationScope.unseen_after_collect _ _ _ _ _ _ (ih _ (by omega))
      change streamKey profile tag (prior profile tag pre) ≠ streamKey profile tag target
      intro eq
      have := WhirRowSearch.injective profile tag eq
      rw [this] at lt
      omega

theorem collect_done {pre : Input} {f : ℕ} {u : World} {st : NativeFieldVector.State}
    {tr : Transcript} (le : f ≤ fuel)
    (done : (draw profile tag pre f (shared u)).1 = .finished st tr) :
    (collect profile tag fuel pre u).run.1 = st := by
  let init := NativeFieldVector.initial (source profile tag pre) 4
  have eq := congrArg NativeFieldVector.stateOf done
  unfold draw TypedFieldRequest.extension NativeExtensionRequest.request at eq
  simp only [one_mul,NativeFieldVector.run_request,NativeFieldVector.driveExecute,
    NativeFieldVector.finish_state,collect_shared] at eq
  change (NativeFieldVector.execute goldilocksModulus f init u).1 = st at eq
  have status := NativeFieldVector.request_status goldilocksModulus f
    (NativeExtensionRequest.prepare (TypedFieldRequest.prepare ⟨pre,profile⟩ .scalar) 4 7) tag 4 (shared u)
  change NativeFieldVector.StatusValid (draw profile tag pre f (shared u)).1 at status
  rw [done] at status
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold collect
  rw [NativeFieldVector.run_collect,NativeFieldVector.execute_add]
  change (NativeFieldVector.execute goldilocksModulus extra
    (NativeFieldVector.execute goldilocksModulus f init u).1 u).1 = st
  rw [eq,NativeFieldVector.execute_complete _ _ _ _ status]

def rebuild (pre : Input) := acc profile tag L rows offset fuel (index profile tag L pre) pre

theorem next {pre post : Input} {f : ℕ} {u : World} {st : NativeFieldVector.State}
    (start : L ≤ pre.length) (le : f ≤ fuel)
    (done : (draw profile tag pre f (shared u)).1 = .finished st ⟨post,profile⟩) :
    index profile tag L post = index profile tag L pre + 1 ∧ post.take L = pre.take L ∧
    (rebuild profile tag L rows offset fuel post u).run.1 =
      (rebuild profile tag L rows offset fuel pre u).run.1 + scalarOf st • row profile tag L rows pre := by
  obtain ⟨len,take⟩ := extension profile tag done
  have pos : 0 < stride profile tag := by unfold stride; omega
  have prev : prior profile tag post = pre := by
    rw [prior,len,Nat.add_sub_cancel,take]
  have inc : index profile tag L post = index profile tag L pre + 1 := by
    unfold index
    rw [len,show pre.length + stride profile tag - L = pre.length - L + stride profile tag by omega,
      Nat.add_div_right _ pos]
  refine ⟨inc,?_,?_⟩
  · simpa only [List.take_take,min_eq_left start] using congrArg (List.take L) take
  · unfold rebuild
    rw [inc,acc,ite_eq_right (by omega),prev,ObservationReplay.run_bind,ObservationReplay.run_bind,
      collect_done profile tag fuel le done,CanonicalTranscriptSampler.run_pure]

variable {S A : Type} (step : S → Command S A) (s : S)

def select (h : Log (S ⊕ A)) :=
  Function.invFun (streamKey profile tag) ((first step h).getD [])

section
variable {V : Type} (inspect : Input → World → Execution V)
    (certified : ∀ pre, Replayable (inspect pre))
    (safe : ∀ pre u, CausalStreamExposure.seen (inspect pre u).run.2 (streamKey profile tag pre) = false)
    (test : Input → V → K → Prop) (E : ℕ)
    (small : ∀ pre v, (univ.filter (test pre v)).card ≤ E)

def augment (v : Saved S A) (u : World) : Execution ((Input × V) ⊕ Unit) := do
  let pre := select profile tag step (recover v)
  let a ← inspect pre u
  return .inl (pre,a)

def past (i : ℕ) (u : World) : Execution ((Input × V) ⊕ Unit) :=
  OracleProgram.run (take (compile step) i (s,[])) u >>= fun v =>
    augment profile tag step inspect v u

include certified in
theorem past_replay (i : ℕ) : Replayable (past profile tag step s inspect i) := by
  apply bind_replay (OracleProgram.run_replay (take (compile step) i (s,[])))
  intro v
  exact bind_replay (certified _) (by intro; exact pure_replay _)

def probe (v : Input × V) : Command (Input × V) Unit :=
  .read (streamKey profile tag v.1) 0 1 (fun _ => v)

theorem past_eq (i : ℕ) (u : World) (pre : Input)
    (found : first step (history step i s u) = some (streamKey profile tag pre)) :
    (past profile tag step s inspect i u).run =
      (.inl (pre,(inspect pre u).run.1),
        (history step i s u).2.map view ++ (inspect pre u).run.2) := by
  simp only [past,ObservationReplay.run_bind,simulation,augment,recover_pack,select,
    found,Option.getD_some,Function.leftInverse_invFun (WhirRowSearch.injective profile tag) pre,
    CanonicalTranscriptSampler.run_pure,List.append_nil]
  rfl

include safe in
theorem fresh (i : ℕ) (u : World) (pre : Input)
    (found : first step (history step i s u) = some (streamKey profile tag pre)) :
    CausalStreamExposure.firstRead (probe (V := V) profile tag)
      (past profile tag step s inspect i u).run = some (streamKey profile tag pre) := by
  rw [past_eq profile tag step s inspect i u pre found]
  have old : (history step i s u).2.any (exposed (streamKey profile tag pre)) = false := by
    unfold first at found
    split at found <;> simp at found
    · obtain ⟨⟨_,h⟩,rfl⟩ := found
      simpa using h
    · obtain ⟨h,rfl⟩ := found
      simpa using h
  have free := safe pre u
  simp [CausalStreamExposure.firstRead,probe,CausalSeedExposure.request,
    show ∀ l r x, CausalStreamExposure.seen (l ++ r) x =
      (CausalStreamExposure.seen l x || CausalStreamExposure.seen r x) by
        intros; simp [CausalStreamExposure.seen],exposure,old,free]

def failure (i : ℕ) : Set World := {u | ∃ pre z,
  first step (history step i s u) = some (streamKey profile tag pre) ∧
  sampled profile tag pre (shared u) z ∧
  test pre (inspect pre u).run.1 z}

include certified safe small in
theorem adaptive (i : ℕ) :
    law (failure profile tag step s inspect test i) ≤ (E : ENNReal) / goldExt4Size := by
  let p := past profile tag step s inspect i
  have rp : Replayable p := past_replay profile tag step s inspect certified i
  let _inst := histories_countable rp
  let e := failure profile tag step s inspect test i
  let b := (E : ENNReal) / goldExt4Size
  have localBound (h : Histories p) : law (fiber p h ∩ e) ≤ law (fiber p h) * b := by
    rcases Set.eq_empty_or_nonempty (fiber p h ∩ e) with empty|⟨u,hu,pre,z,found,_⟩
    · rw [empty,measure_empty]
      exact bot_le
    change (p u).run = h.val at hu
    let a := (inspect pre u).run.1
    let event := test pre a
    have sub : fiber p h ∩ e ⊆ fiber p h ∩
        {x | ∃ f, (values f 1 (source profile tag pre) x).elim False (fun v => event (v 0))} := by
      rintro x ⟨hx,other,y,firstX,sampleX,bad⟩
      refine ⟨hx,?_⟩
      change (p x).run = h.val at hx
      have same := congrArg Prod.fst (hx.trans hu.symm)
      unfold p at same
      rw [past_eq _ _ _ _ _ _ _ _ firstX,past_eq _ _ _ _ _ _ _ _ found] at same
      obtain ⟨rfl,eq⟩ := Prod.mk.inj (Sum.inl.inj same)
      obtain ⟨f,hf⟩ := sampled_values sampleX
      refine ⟨f,?_⟩
      rw [hf]
      rw [eq] at bad
      exact bad
    refine (measure_mono sub).trans ?_
    unfold fiber
    rw [← hu,← cond_mul_eq_inter (ObservationReplay.fiber_measurable rp u),mul_comm]
    exact mul_le_mul_of_nonneg_left (scalar (probe profile tag) rp u (source profile tag pre)
      (fresh profile tag step s inspect safe i u pre found) event E (small _ _)) bot_le
  calc
    law e = law (⋃ h, fiber p h ∩ e) := by rw [← Set.iUnion_inter, fibers_cover, Set.univ_inter]
    _ ≤ ∑' h, law (fiber p h ∩ e) := measure_iUnion_le _
    _ ≤ ∑' h, law (fiber p h) * b := ENNReal.tsum_le_tsum localBound
    _ = b := by rw [ENNReal.tsum_mul_right, ← measure_iUnion (fibers_disjoint p)
                    (OracleHistoryCharge.fiber_measurable rp), fibers_cover, measure_univ, one_mul]

end

open WhirAgreement
variable {I : Type} (C : Input → I → Submodule K W) (E : ℕ) (line : ∀ root, Line (C root) E)

def data (u : World) (pre : Input) :=
  ((rebuild profile tag L rows offset fuel pre u).run.1,row profile tag L rows pre)

def loss (i : ℕ) : Set World := {u | ∃ pre z,
  first step (history step i s u) = some (streamKey profile tag pre) ∧
  sampled profile tag pre (shared u) z ∧
  fails (C (pre.take L)) (data profile tag L rows offset fuel u pre).1 (row profile tag L rows pre) z}

include line in
theorem charge (i : ℕ) :
    law (loss profile tag L rows offset fuel step s C i) ≤ (E : ENNReal) / goldExt4Size := by
  exact adaptive profile tag step s (rebuild profile tag L rows offset fuel)
    (fun _ => replay _ _ _ _ _ _ _ _)
    (fun _ _ => untouched _ _ _ _ _ _ _ _ _ le_rfl _)
    (fun pre a => fails (C (pre.take L)) a (row profile tag L rows pre)) E
    (fun _ _ => line _ _ _) i

/-- No accumulator or scalar decoding function is supplied. The log
covers the completed requests, with no common retry cap. -/
def Draws (u : World) (log : List Observation) : (m : ℕ) → Input → (Fin m → K) → Prop
  | 0, _, _ => True
  | m+1, pre, t =>
    ∃ f st post, (draw profile tag pre f u).1 = .finished st ⟨post,profile⟩ ∧
      t 0 = scalarOf st ∧ (∀ o ∈ (draw profile tag pre f u).2, o ∈ log) ∧
      Draws u log m post (Fin.tail t)

def slice (pre : Input) (m : ℕ) (j : Fin m) :=
  rows (pre.take L) (index profile tag L pre + j.val)

/-- Prefixes outside the selected chain have zero direction, hence
cannot witness a failed transfer for that chain. -/
def scopedData (u : World) (root pre : Input) : W × W :=
  if pre.take L = root then data profile tag L rows offset fuel u pre else (0,0)

theorem reconstruct (q : ℕ) (u : World) (m : ℕ) (pre : Input) (t : Fin m → K)
    (start : L ≤ pre.length) (draws : Draws profile tag (shared u) (history step q s u).2 m pre t) :
    ∃ f, ∀ F ≥ f, Run step s profile tag q (scopedData profile tag L rows offset F u (pre.take L)) u m
      (rebuild profile tag L rows offset F pre u).run.1 (slice profile tag L rows pre m) t := by
  induction m generalizing pre with
  | zero => exact ⟨0,fun _ _ => trivial⟩
  | succ m ih =>
    rw [Draws] at draws
    obtain ⟨f,st,post,done,hz,logs,rest⟩ := draws
    have len := (extension profile tag done).1
    obtain ⟨n,tail⟩ := ih post (Fin.tail t) (by omega) rest
    refine ⟨max f n,fun F hF => ?_⟩
    obtain ⟨hf,hn⟩ := max_le_iff.mp hF
    obtain ⟨inc,short,accEq⟩ := next profile tag L rows offset F start hf done
    have head : slice profile tag L rows pre (m+1) 0 = row profile tag L rows pre := rfl
    have eq : Fin.tail (slice profile tag L rows pre (m+1)) = slice profile tag L rows post m := by
      funext j
      change rows (pre.take L) (index profile tag L pre + j.succ.val) = _
      rw [slice,inc,short,Fin.val_succ,show index profile tag L pre + 1 + j.val =
        index profile tag L pre + (j.val+1) by omega]
    rw [Run]
    rw [short] at tail
    refine ⟨⟨pre,?_,?_,f,st,_,done,hz⟩,?_⟩
    · rw [scopedData,ite_eq_left rfl]
      rfl
    · obtain ⟨o,mem,h⟩ := List.any_eq_true.mp (WhirRowSearch.read profile tag pre f (shared u) st _ done)
      exact List.any_eq_true.mpr ⟨o,logs o mem,h⟩
    · rw [head,hz,← accEq,eq]
      exact tail F hn

def event (q : ℕ) : Set World := {u | ∃ m pre t, pre.length = L ∧
  Draws profile tag (shared u) (history step q s u).2 m pre t ∧
  rowBad (C pre) (offset pre) (fun j : Fin m => rows pre j.val) t}

include line in
theorem bound (q : ℕ) :
    law (event profile tag L rows offset step s C q) ≤ (q : ENNReal) * ((E : ENNReal) / goldExt4Size) := by
  let hit := fun F (i : Fin q) => loss profile tag L rows offset F step s C i
  let all := fun n : ℕ => {u | ∀ F ≥ n, u ∈ ⋃ i, hit F i}
  have mono : Monotone all := fun _ _ h _ hu F hF => hu F (h.trans hF)
  have cover : event profile tag L rows offset step s C q ⊆ ⋃ n, all n := by
    rintro u ⟨m,pre,t,len,draws,bad⟩
    obtain ⟨n,stable⟩ := reconstruct profile tag L rows offset step s q u m pre t len.ge draws
    refine Set.mem_iUnion.mpr ⟨n,fun F hf => ?_⟩
    have run := stable F hf
    have idx : index profile tag L pre = 0 := by simp [index,len]
    have eq : pre.take L = pre := by rw [← len,List.take_length]
    unfold slice at run
    simp only [rebuild,idx,acc,CanonicalTranscriptSampler.run_pure,eq,zero_add] at run
    obtain ⟨p,z,seenKey,hz,h⟩ := locate step s profile tag q _ u (C pre) m _ _ _ run bad
    obtain ⟨i,hi⟩ := first_observation step _ q s u seenKey
    unfold scopedData at h
    split at h
    next same =>
      exact Set.mem_iUnion.mpr ⟨i,p,z,hi,hz,by rw [same]; exact h⟩
    next =>
      obtain ⟨j,_,no⟩ := h
      exact (no (C pre j).zero_mem).elim
  refine (measure_mono cover).trans ?_
  rw [mono.measure_iUnion]
  apply iSup_le
  intro n
  refine (measure_mono (show all n ⊆ ⋃ i, hit n i from fun _ h => h n le_rfl)).trans
    ((measure_iUnion_fintype_le law (hit n)).trans ?_)
  simpa [Finset.sum_const] using Finset.sum_le_sum (s := Finset.univ)
    (fun i : Fin q => fun _ => charge profile tag L rows offset n step s C E line i)

open Polynomial WhirClassicalRounds
open NativeFields (Goldilocks)

/-- On a close folded word the witnesses can be recovered with exactly
the same simultaneous agreement set and no additive offset. -/
theorem transfer {n k m A : ℕ} (xs : Fin n → K) (distinct : Function.Injective xs)
    (hk : 1 < k) (threshold : k-1 < A) (words : Fin m → Fin n → K) (t : Fin m → K)
    (ok : ¬ rowBad (code xs (k-1) A) 0 words t)
    (p : K[X]) (dp : p.natDegree < k) (size : A ≤ (matchesAt xs (mix words t) p).card) :
    ∃ v : Fin m → K[X], (∀ j, (v j).natDegree < k) ∧ p = mix v t ∧
      ∀ i, i ∈ matchesAt xs (mix words t) p ↔ ∀ j, (v j).eval (xs i) = words j i := by
  let s : Positions n A := ⟨_,size⟩
  have hit : (0 : Fin n → K) + mix words t ∈ code xs (k-1) A s := by
    rw [zero_add]
    exact ⟨p,by omega,fun _ hi => (mem_filter.mp hi).2⟩
  have each (j : Fin m) : ∃ v : K[X], v.natDegree ≤ k-1 ∧ ∀ i ∈ s.val, v.eval (xs i) = words j i := by
    change words j ∈ code xs (k-1) A s
    by_contra h
    exact ok ⟨s,hit,Or.inr ⟨j,h⟩⟩
  choose v dv hv using each
  have degree : (mix v t).natDegree ≤ k-1 :=
    natDegree_sum_le_of_forall_le univ (fun j => t j • v j) fun j _ => (natDegree_smul_le _ _).trans (dv j)
  have eval (i : Fin n) (h : ∀ j, (v j).eval (xs i) = words j i) :
      (mix v t).eval (xs i) = mix words t i := by
    simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,eval_finsetSum,eval_smul,h,
      Finset.sum_apply,Pi.smul_apply]
  have eq := identified xs _ distinct p (mix v t) (by omega) degree (threshold.trans_le size)
    (fun i hi => eval i (fun j => hv j i hi))
  refine ⟨v,fun j => by have := dv j; omega,eq,fun i => ⟨fun hi j => hv j i hi,fun h => ?_⟩⟩
  exact mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact eval i h⟩

theorem correlated (q : ℕ) {b k : ℕ} {agr : ℚ} (c : Certificate (2^b) k agr)
    (width : b ≤ 32) (ok : WhirOrdinary.Checked c)
    (w : Goldilocks) (shift : ℕ) (pos : 0 < b+shift) (half : w^(2^(b+shift-1)) = -1)
    (words : Input → ℕ → Fin (2^b) → K) :
    let xs := WhirDomain.points b w shift
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * ((((2^b)^2*2^32-1 : ℕ) : ENNReal) / goldExt4Size) ∧
      ∀ u ∉ exc, ∀ m (pre : Input) t, pre.length = L →
        Draws profile tag (shared u) (history step q s u).2 m pre t →
        let v := fun j : Fin m => words pre j.val
        ∀ p : K[X], p.natDegree < k → c.A ≤ (matchesAt xs (mix v t) p).card →
          ∃ r : Fin m → K[X], (∀ j, (r j).natDegree < k) ∧ p = mix r t ∧
            ∀ i, i ∈ matchesAt xs (mix v t) p ↔ ∀ j, (r j).eval (xs i) = v j i := by
  intro xs
  have distinct : Function.Injective xs := WhirDomain.checked (by omega) pos half
  have line := WhirOrdinary.gold_line c xs distinct ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  refine ⟨_,bound profile tag L words (fun _ => 0) step s (fun _ => _) _ (fun _ => line) q,?_⟩
  intro u outside m pre t len draws v
  have ka := (WhirClassicalRounds.numeric c).1.1
  have hk := c.degree
  exact transfer xs distinct hk (by omega) v t (fun h => outside ⟨m,pre,t,len,draws,h⟩)


theorem affine (q : ℕ) {b k : ℕ} {agr : ℚ} (c : Certificate (2^b) k agr)
    (width : b ≤ 32) (ok : WhirOrdinary.Checked c)
    (w : Goldilocks) (shift : ℕ) (pos : 0 < b+shift) (half : w^(2^(b+shift-1)) = -1)
    (init : Input → Fin (2^b) → K) (words : Input → ℕ → Fin (2^b) → K) :
    let xs := WhirDomain.points b w shift
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * ((((2^b)^2*2^32-1 : ℕ) : ENNReal) / goldExt4Size) ∧
      ∀ u ∉ exc, ∀ m (pre : Input) t, pre.length = L →
        Draws profile tag (shared u) (history step q s u).2 m pre t →
        let v := fun j : Fin m => words pre j.val
        ∀ p : K[X], p.natDegree < k → c.A ≤ (matchesAt xs (init pre + mix v t) p).card →
          ∃ a : K[X], ∃ r : Fin m → K[X], a.natDegree < k ∧
            (∀ j, (r j).natDegree < k) ∧ p = a + mix r t ∧
            ∀ i, i ∈ matchesAt xs (init pre + mix v t) p ↔
              a.eval (xs i) = init pre i ∧ ∀ j, (r j).eval (xs i) = v j i := by
  intro xs
  have distinct : Function.Injective xs := WhirDomain.checked (by omega) pos half
  have line := WhirOrdinary.gold_line c xs distinct ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  refine ⟨_,bound profile tag L words init step s (fun _ => _) _ (fun _ => line) q,?_⟩
  intro u outside m pre t len draws v
  have ka := (WhirClassicalRounds.numeric c).1.1
  have hk := c.degree
  intro p dp size
  have good : ¬ rowBad (code xs (k-1) c.A) (init pre) v t :=
    fun h => outside ⟨m,pre,t,len,draws,h⟩
  obtain ⟨a,r,da,dr,e,h⟩ := affine_full xs (init pre) v distinct (show k-1 < c.A by omega)
    t good p (by omega) size
  exact ⟨a,r,by omega,fun j => by have := dr j; omega,e,h⟩

end
end FormalProof4FHE.HasteBoots.WhirRowReplay
