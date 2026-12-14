module
public import FormalProof4FHE.HasteBoots.WhirBooleanRows
public import FormalProof4FHE.HasteBoots.WhirCandidateLedger

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGamma
open WhirRowReplay WhirRowSearch WhirSharedMachine WhirParameters
open WhirCandidateLedger (Slot Candidates Candidate)
open WhirGoldFour (K)
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory Finset
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

def firstTag := utf8 "LiftWHIR DEEP batch gamma"
def secondTag := utf8 "LiftWHIR DEEP batch gamma round 2"

variable {S R V : Type} (step : S → OracleMachine.Command S R) (start : S)
    (profile : Digest) (q : ℕ)

def observed (tag pre : Input) (u : World) (z : K) :=
  seen step (streamKey profile tag pre) q start u = true ∧ sampled profile tag pre (shared u) z

/-- Charge the first observation even when the required side information
is recovered only in the limit of increasing replay budgets. -/
theorem trials (tag : Input) (inspect : ℕ → Input → World → Execution V)
    (certified : ∀ f pre, Replayable (inspect f pre))
    (safe : ∀ f pre u, CausalStreamExposure.seen (inspect f pre u).run.2 (streamKey profile tag pre) = false)
    (test : Input → V → K → Prop) (E : ℕ)
    (small : ∀ pre v, (univ.filter (test pre v)).card ≤ E) :
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * ((E : ENNReal) / goldExt4Size) ∧
      ∀ u ∉ exc, ∀ pre z, observed step start profile q tag pre u z →
        ∀ v, (∃ n, ∀ f ≥ n, (inspect f pre u).run.1 = v) → ¬ test pre v z := by
  let hit := fun f (i : Fin q) => failure profile tag step start (inspect f) test i
  let all := fun n : ℕ => {u | ∀ f ≥ n, u ∈ ⋃ i, hit f i}
  have mono : Monotone all := fun _ _ h _ hu f hf => hu f (h.trans hf)
  refine ⟨⋃ n, all n,?_,?_⟩
  · rw [mono.measure_iUnion]
    apply iSup_le
    intro n
    refine (measure_mono (show all n ⊆ ⋃ i, hit n i from fun _ h => h n le_rfl)).trans
      ((measure_iUnion_fintype_le law (hit n)).trans ?_)
    simpa [Finset.sum_const] using Finset.sum_le_sum (s := Finset.univ)
      (fun i : Fin q => fun _ => adaptive profile tag step start (inspect n)
        (certified n) (safe n) test E small i)
  · rintro u outside pre z ⟨key,sample⟩ v ⟨n,stable⟩ bad
    obtain ⟨i,hi⟩ := first_observation step _ q start u key
    apply outside
    exact Set.mem_iUnion.mpr ⟨n,fun f hf => Set.mem_iUnion.mpr
      ⟨i,pre,z,hi,sample,by rw [stable f hf]; exact bad⟩⟩

def cancels {F : Type} [Field F] (c : Candidates) (a b : Candidate → F) (z : F) :=
  ∃ p, c.accepts p ∧ b p ≠ 0 ∧ a p + z*b p = 0

theorem count {F : Type} [Field F] [Fintype F] (c : Candidates) (a b : Candidate → F) :
    (univ.filter (cancels c a b)).card ≤ 2^36 := by
  let root := fun j : Slot => -(a (c.slot j)) / b (c.slot j)
  have sub : univ.filter (cancels c a b) ⊆ univ.image root := by
    intro z hz
    rw [mem_filter] at hz
    obtain ⟨p,hp,ne,eq⟩ := hz.2
    obtain ⟨j,rfl⟩ := c.covers p hp
    refine mem_image.mpr ⟨j,mem_univ _,?_⟩
    exact (div_eq_iff ne).mpr (by linear_combination -eq)
  exact (card_le_card sub).trans (card_image_le.trans (by simp [Slot]))

variable {W : Type} [AddCommGroup W] [Module K W]
    (tag : Input) (L m : ℕ) (rows : Input → ℕ → W) (init : Input → W)

/-- Row-chain completion including the final prefix. -/
def chain (u : World) (log : List Observation) (last : Input) :
    (n : ℕ) → Input → (Fin n → K) → Prop
  | 0, pre, _ => last = pre
  | n+1, pre, t => ∃ f st post,
    (draw profile tag pre f u).1 = .finished st ⟨post,profile⟩ ∧
    t 0 = scalarOf st ∧ (∀ o ∈ (draw profile tag pre f u).2, o ∈ log) ∧
    chain u log last n post (Fin.tail t)

theorem draws_of_chain {u : World} {log : List Observation} {last pre : Input} {t : Fin m → K}
    (h : chain profile tag u log last m pre t) : Draws profile tag u log m pre t := by
  induction m generalizing pre with
  | zero => trivial
  | succ n ih =>
    rw [chain] at h
    obtain ⟨f,st,post,hd,hz,obs,rest⟩ := h
    rw [Draws]
    exact ⟨f,st,post,hd,hz,obs,ih rest⟩

open WhirAgreement (mix)
theorem complete {u : World} {log : List Observation} {last pre : Input} {t : Fin m → K}
    (len : L ≤ pre.length) (h : chain profile tag (shared u) log last m pre t) :
    last.length = pre.length + m * stride profile tag ∧ last.take pre.length = pre ∧
    ∃ n, ∀ f ≥ n, (rebuild profile tag L rows init f last u).run.1 =
      (rebuild profile tag L rows init f pre u).run.1 + mix (slice profile tag L rows pre m) t := by
  induction m generalizing pre with
  | zero =>
    rw [chain] at h
    subst last
    simp [mix]
  | succ n ih =>
    rw [chain] at h
    obtain ⟨f,st,post,hd,hz,_,rest⟩ := h
    obtain ⟨sz,old⟩ := extension profile tag hd
    obtain ⟨endLen,endPre,N,stable⟩ := ih (by omega) rest
    refine ⟨by rw [endLen,sz,Nat.succ_mul]; omega,?_,max f N,?_⟩
    · have part := congrArg (List.take pre.length) endPre
      rw [List.take_take,min_eq_left (by omega),old] at part
      exact part
    intro F hF
    obtain ⟨hf,hn⟩ := max_le_iff.mp hF
    obtain ⟨inc,short,accEq⟩ := WhirRowReplay.next profile tag L rows init F len hf hd
    rw [stable F hn,accEq]
    simp only [mix,LinearMap.coe_mk,AddHom.coe_mk]
    rw [Fin.sum_univ_succ (n := n),← add_assoc,hz]
    congr 1
    apply sum_congr rfl
    intro j _
    change t j.succ • rows (post.take L) (index profile tag L post + j.val) = _
    rw [short,inc,show index profile tag L pre + 1 + j.val =
      index profile tag L pre + j.succ.val by rw [Fin.val_succ]; omega]
    rfl

theorem earlier {pre key : Input} (le : pre.length ≤ key.length)
    (f : ℕ) (u : World) :
    CausalStreamExposure.seen (rebuild profile tag L rows init f pre u).run.2 key = false := by
  have aux (d : ℕ) (x : Input) (fits : d * stride profile tag ≤ x.length)
      (short : x.length ≤ key.length) :
      CausalStreamExposure.seen (acc profile tag L rows init f d x u).run.2 key = false := by
    induction d generalizing x with
    | zero => rfl
    | succ d ih =>
      rw [Nat.succ_mul] at fits
      have len : (prior profile tag x).length = x.length - stride profile tag := by
        simp [prior]
      rw [acc]
      split
      · rfl
      simp only [ObservationReplay.run_bind,collect,NativeFieldVector.run_collect,
        CanonicalTranscriptSampler.run_pure,List.append_nil]
      apply NativeFieldObservationScope.unseen_after_collect _ _ _ _ _ _ (ih _ (by omega) (by omega))
      change streamKey profile tag (prior profile tag x) ≠ key
      apply ne_of_apply_ne List.length
      rw [key_length,len]
      unfold stride at *
      omega
  exact aux _ pre ((Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)) le

def rowEnd (pre : Input) := pre.take (L + m * stride profile tag)

def folded (f : ℕ) (pre : Input) := rebuild profile tag L rows init f (rowEnd profile tag L m pre)

theorem folded_safe (f : ℕ) (pre key : Input) (le : pre.length ≤ key.length) (u : World) :
    CausalStreamExposure.seen (folded profile tag L m rows init f pre u).run.2 key = false :=
  earlier profile tag L rows init (pre := rowEnd profile tag L m pre) (by unfold rowEnd; rw [List.length_take]; omega) f u

theorem folded_eq {u : World} {log : List Observation} {last pre : Input} {t : Fin m → K}
    (len : pre.length = L) (h : chain profile tag (shared u) log last m pre t) (suffix : Input) :
    (last ++ suffix).take L = pre ∧
    ∃ n, ∀ f ≥ n, (folded profile tag L m rows init f (last ++ suffix) u).run.1 =
      init pre + mix (fun j : Fin m => rows pre j.val) t := by
  obtain ⟨sz,old,n,stable⟩ := complete profile tag L m rows init len.ge h
  have eq : rowEnd profile tag L m (last ++ suffix) = last := by
    rw [rowEnd,← len,← sz,List.take_left]
  constructor
  · rw [← len,List.take_append_of_le_length (by omega),old]
  refine ⟨n,fun f hf => ?_⟩
  rw [folded,eq,stable f hf]
  have idx : index profile tag L pre = 0 := by simp [index,len]
  have take : pre.take L = pre := by rw [← len,List.take_length]
  unfold slice
  simp only [rebuild,idx,acc,CanonicalTranscriptSampler.run_pure,take,zero_add]

def second (f : ℕ) (post : Input) (u : World) : Execution (W × K) := do
  let pre := prior profile firstTag post
  let a ← folded profile tag L m rows init f pre u
  if post.length < stride profile firstTag then return (a,0)
  let st ← collect profile firstTag f pre u
  return (a,scalarOf st)

theorem second_replay (f : ℕ) (post : Input) :
    Replayable (second profile tag L m rows init f post) := by
  unfold second
  apply bind_replay (replay profile tag L rows init f _ _)
  intro a
  split
  · exact pure_replay _
  · exact bind_replay (OracleProgram.run_replay _) (by intro; exact pure_replay _)

theorem second_safe (f : ℕ) (post : Input) (u : World) :
    CausalStreamExposure.seen (second profile tag L m rows init f post u).run.2
      (streamKey profile secondTag post) = false := by
  have le : (prior profile firstTag post).length ≤ (streamKey profile secondTag post).length := by
    rw [key_length,prior,List.length_take]
    omega
  have free := folded_safe profile tag L m rows init f _ _ le u
  unfold second
  dsimp only
  split
  · simpa only [ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,List.append_nil] using free
  next h =>
    simp only [ObservationReplay.run_bind,collect,NativeFieldVector.run_collect,
      CanonicalTranscriptSampler.run_pure,List.append_nil]
    apply NativeFieldObservationScope.unseen_after_collect _ _ _ _ _ _ free
    change streamKey profile firstTag (prior profile firstTag post) ≠ streamKey profile secondTag post
    apply ne_of_apply_ne List.length
    rw [key_length,key_length profile secondTag post,prior,List.length_take]
    unfold stride at h ⊢
    omega

def completed (label pre post : Input) (z : K) (u : World) (log : List Observation) :=
  ∃ f st, (draw profile label pre f u).1 = .finished st ⟨post,profile⟩ ∧
    z = scalarOf st ∧ ∀ o ∈ (draw profile label pre f u).2, o ∈ log

theorem completed_observed {label pre post : Input} {z : K} {u : World}
    (done : completed profile label pre post z (shared u) (history step q start u).2) :
    observed step start profile q label pre u z := by
  obtain ⟨f,st,hd,hz,logs⟩ := done
  obtain ⟨o,mem,h⟩ := List.any_eq_true.mp (WhirRowSearch.read profile label pre f (shared u) st _ hd)
  exact ⟨List.any_eq_true.mpr ⟨o,logs o mem,h⟩,f,st,_,hd,hz⟩

theorem second_eq {pre post : Input} {g : K} {u : World} {log : List Observation} {v : W}
    (done : completed profile firstTag pre post g (shared u) log)
    (stable : ∃ n, ∀ f ≥ n, (folded profile tag L m rows init f pre u).run.1 = v) :
    prior profile firstTag post = pre ∧
    ∃ n, ∀ f ≥ n, (second profile tag L m rows init f post u).run.1 = (v,g) := by
  obtain ⟨n,st,hd,rfl,_⟩ := done
  obtain ⟨len,old⟩ := extension profile firstTag hd
  have prev : prior profile firstTag post = pre := by rw [prior,len,Nat.add_sub_cancel,old]
  obtain ⟨a,ha⟩ := stable
  refine ⟨prev,max a n,fun f hf => ?_⟩
  obtain ⟨left,right⟩ := max_le_iff.mp hf
  simp only [second,prev,ObservationReplay.run_bind,ha f left,
    show ¬post.length < stride profile firstTag by omega,ite_false,
    collect_done profile firstTag f right hd,CanonicalTranscriptSampler.run_pure]

variable (list : Input → W → Candidates) (a b c : Input → W → Candidate → K)

def firstBad (pre : Input) (v : W) :=
  cancels (list pre v) (a pre v) (b pre v)

def secondBad (post : Input) (vg : W × K) :=
  let pre := prior profile firstTag post
  cancels (list pre vg.1) (fun p => a pre vg.1 p + vg.2*b pre vg.1 p) (c pre vg.1)

def risk (q : ℕ) := (q : ENNReal) * (((2^36 : ℕ) : ENNReal) / goldExt4Size)

/-- Either an incorrect second DEEP value cancels at the second
challenge, or an incorrect first value cancels at the first one. -/
theorem two :
    ∃ exc : Set World, law exc ≤ risk q + risk q ∧
      ∀ u ∉ exc, ∀ (pre last suffix post final : Input) (t : Fin m → K) (g h : K),
        pre.length = L →
        chain profile tag (shared u) (history step q start u).2 last m pre t →
        completed profile firstTag (last ++ suffix) post g (shared u) (history step q start u).2 →
        completed profile secondTag post final h (shared u) (history step q start u).2 →
        let v := init pre + mix (fun j : Fin m => rows pre j.val) t
        let key := last ++ suffix
        ∀ p, (list key v).accepts p →
          a key v p + g*b key v p + h*c key v p = 0 →
          a key v p = 0 ∧ b key v p = 0 ∧ c key v p = 0 := by
  obtain ⟨ex1,s1,ok1⟩ := trials step start profile q firstTag (folded profile tag L m rows init)
    (fun _ _ => replay _ _ _ _ _ _ _ _)
    (fun f pre u => folded_safe profile tag L m rows init f pre _ (by rw [key_length]; omega) u)
    (firstBad list a b) (2^36) (fun _ _ => count _ _ _)
  obtain ⟨ex2,s2,ok2⟩ := trials step start profile q secondTag (second profile tag L m rows init)
    (second_replay profile tag L m rows init) (second_safe profile tag L m rows init)
    (secondBad profile list a b c) (2^36) (fun _ _ => count _ _ _)
  refine ⟨ex1 ∪ ex2,(measure_union_le _ _).trans (add_le_add s1 s2),?_⟩
  intro u out pre last suffix post final t g h len runs d1 d2 v key p hp eq
  have stable := (folded_eq profile tag L m rows init len runs suffix).2
  obtain ⟨prev,both⟩ := second_eq profile tag L m rows init d1 stable
  have good2 := ok2 u (fun he => out (Or.inr he)) post h
    (completed_observed step start profile q d2) (v,g) both
  have hc : c key v p = 0 := by
    by_contra ne
    apply good2
    simp only [secondBad,prev]
    exact ⟨p,hp,ne,eq⟩
  rw [hc,mul_zero,add_zero] at eq
  have hb : b key v p = 0 := by
    by_contra ne
    exact ok1 u (fun he => out (Or.inl he)) key g (completed_observed step start profile q d1)
      v stable ⟨p,hp,ne,eq⟩
  rw [hb,mul_zero,add_zero] at eq
  exact ⟨eq,hb,hc⟩

end
end FormalProof4FHE.HasteBoots.WhirGamma
