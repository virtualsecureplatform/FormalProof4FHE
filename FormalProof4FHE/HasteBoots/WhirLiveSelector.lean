module
public import FormalProof4FHE.HasteBoots.WhirAdaptivePool

@[expose] public section
/-! Apply a byte view to the selector's continuations while recording
the real oracle answers. The verifier still runs on the original tape. -/
namespace FormalProof4FHE.HasteBoots.WhirLiveSelector
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirLogSelection (Trace Case seen)
open WhirSelectionProfile (View oracle mask bits)
open WhirSharedMachine (shared)
open OracleMachine (Command take)
open OracleProgram (run)
open WhirDisclosure (Pool)
open scoped Classical
noncomputable section

variable (f : View)

def slice (x : Input) (off n : ℕ) (xs : Input) : Input :=
  List.ofFn fun i : Fin n => f (.inl (x,off+i.val)) (xs[i.val]?.getD 0)

theorem slice_bytes (x : Input) (off n : ℕ) (w : World) :
    slice f x off n (bytes (shared w) x off n) = bytes (shared (oracle f w)) x off n := by
  simp only [slice,bytes]
  apply congrArg List.ofFn
  funext i
  simp only [List.getElem?_ofFn,i.isLt,↓reduceDIte,Fin.eta,Option.getD_some]
  rfl

def visible : Observation → Observation
  | .start x => .start x
  | .output x i xs => .output x i (slice f x i xs.length xs)
  | .hash x xs => .hash x (slice f x 0 xs.length xs)

theorem footprint (l : Trace) : seen (l.map (visible f)) = seen l := by
  have eq (o : Observation) :
      ObservationReplay.coordinates (WhirSharedMachine.view (visible f o)) =
        ObservationReplay.coordinates (WhirSharedMachine.view o) := by
    cases o <;> simp [visible,WhirSharedMachine.view,ObservationReplay.coordinates,slice]
  ext i
  simp [seen,ObservationReplay.footprint,eq]

variable {S A : Type} (step : S → Command S A)

def filtered (s : S) : Command S A :=
  match step s with
  | .done a => .done a
  | .start x t => .start x t
  | .read x i n k => .read x i n (fun xs => k (slice f x i n xs))
  | .hash x k => .hash x (fun d => k fun i => f (.inl (x,0+i.val)) (d i))

theorem replay (s : S) (q : ℕ) (w : World) :
    let real := (run (take (filtered f step) q s) (shared w)).run
    (run (take step q s) (shared (oracle f w))).run = (real.1,real.2.map (visible f)) := by
  dsimp only
  induction q generalizing s with
  | zero =>
    cases h : step s <;> simp only [take,filtered,h,run,CanonicalTranscriptSampler.run_pure,List.map_nil]
  | succ q ih =>
    cases h : step s with
    | done a => simp only [take,filtered,h,run,CanonicalTranscriptSampler.run_pure,List.map_nil]
    | start x t =>
      simp only [take,filtered,h,run,ObservationReplay.run_bind,ObservationReplay.start,
        WriterT.run_mk,ih,List.singleton_append,List.map_cons,visible]
    | read x i n k =>
      have len : (bytes (shared w) x i n).length = n := List.length_ofFn
      simp only [take,filtered,h,run,ObservationReplay.run_bind,ObservationReplay.read,
        WriterT.run_mk,ih,List.singleton_append,List.map_cons,visible,len,slice_bytes]
    | hash x k =>
      have eq : slice f x 0 64 (List.ofFn (sha512 (shared w) x)) =
          List.ofFn (sha512 (shared (oracle f w)) x) := slice_bytes f x 0 64 w
      simp only [take,filtered,h,run,ObservationReplay.run_bind,ObservationReplay.hash,
        WriterT.run_mk,ih,List.singleton_append,List.map_cons,visible,List.length_ofFn,eq]
      rfl

theorem requests (s : S) (q : ℕ) (w : World) :
    let raw := (run (take (filtered f step) q s) (shared w)).run.2
    let shown := (run (take step q s) (shared (oracle f w))).run.2
    shown.length = raw.length ∧ seen shown = seen raw := by
  simp only [replay,List.length_map,footprint,and_self]

open WhirAdaptivePool (returns exception)
open WhirDisclosure (admits single)

variable (choose : S → Command S Pool) (start : S)

theorem release {q : ℕ} {w : World} {p : Pool} {l : Trace}
    (out : (run (take (filtered f choose) q start) (shared w)).run = (.inr p,l)) :
    returns choose start f q w p (l.map (visible f)) := by
  unfold returns WhirLifetimeSearch.prefixAt
  rw [replay,out]

/-- The pool and disclosure check can both be read from the selector's
actual result and log, followed by joint verification on the same oracle. -/
theorem certified {q : ℕ} {w : World} {p : Pool} {l : Trace}
    (outside : w ∉ exception choose start f)
    (out : (run (take (filtered f choose) q start) (shared w)).run = (.inr p,l))
    {c : Case} (hc : c ∈ p.cases)
    (ok : admits f (l.map (visible f)) c (p.allot c) ((c.withMode true).trace w))
    (b : Bool) : (c.withMode b).Certified w :=
  WhirAdaptivePool.certified choose start f outside (release f choose start out) hc ok b

variable (width : Coordinate → ℕ)

theorem low {q : ℕ} {w : World} {p : Pool} {l : Trace}
    (outside : w ∉ exception choose start (mask width))
    (out : (run (take (filtered (mask width) choose) q start) (shared w)).run = (.inr p,l))
    {c : Case} (hc : c ∈ p.cases)
    (ok : WhirCompactSelection.charge c * 2^(bits width l ((c.withMode true).trace w)) ≤
      p.allot c) (b : Bool) : (c.withMode b).Certified w := by
  apply WhirAdaptivePool.low choose start width outside (release _ choose start out) hc _ b
  simpa only [bits,footprint] using ok

/-- There is no bound on how many distinct cases the machine might
return. On each run only one case and its actual overlap are tested. -/
theorem single_risk :
    law {w | ∃ q, ∃ c : Case, ∃ l,
      (run (take (filtered (mask width) choose) q start) (shared w)).run = (.inr (single c),l) ∧
      WhirCompactSelection.small c ∧
      bits width l ((c.withMode true).trace w) ≤ (if c.pow18 then 4 else 3) ∧
      ∃ b, ¬ (c.withMode b).Certified w} ≤ 1 / 2^80 := by
  refine le_trans (measure_mono ?_) (WhirAdaptivePool.risk choose start (mask width))
  rintro w ⟨q,c,l,out,h,ok,b,no⟩
  by_contra outside
  exact no (low choose start width outside out (c := c) (by simp [single])
    (WhirDisclosure.allowance l c width _ h ok) b)

/-- An unchanged selection rule can depend arbitrarily on the full
oracle. A second selector is used only to account for its possible outputs. -/
def supported (c : Case) (w : World) :=
  ∃ q p l, (run (take (filtered f choose) q start) (shared w)).run = (.inr p,l) ∧
    c ∈ p.cases ∧ admits f (l.map (visible f)) c (p.allot c) ((c.withMode true).trace w)

variable (actual : World → Option Case)

def missing : Set World :=
  {w | ∃ c, actual w = some c ∧
    (run (c.withMode true).verifier (shared w)).run.1 ≠ none ∧ ¬ supported f choose start c w}

theorem comparison :
    law {w | ∃ c, actual w = some c ∧ ∃ b, ¬ (c.withMode b).Certified w} ≤
      law (WhirAdaptivePool.finished choose start f) * (1 / 2^80) +
        law (missing f choose start actual) := by
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add (WhirAdaptivePool.lifetime choose start f) le_rfl))
  rintro w ⟨c,eq,b,no⟩
  by_cases h : w ∈ exception choose start f
  · exact .inl h
  have miss : w ∈ WhirCompactSelection.event c := by
    apply WhirCompactSelection.both c b
    by_contra good
    exact no (Case.valid _ _ good)
  refine .inr ⟨c,eq,miss.1,?_⟩
  rintro ⟨q,p,l,out,hc,ok⟩
  exact no (certified f choose start h out hc ok b)

end
end FormalProof4FHE.HasteBoots.WhirLiveSelector
