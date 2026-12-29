module
public import FormalProof4FHE.HasteBoots.HayateRustVerifiers
public import FormalProof4FHE.HasteBoots.HayateRustOffsets

@[expose] public section
/-!
# Effects outside designated calls

A finite check over the release graph bounds the functions that can
publish a lookup registry, a packed proof, or draw a challenge. At each append site it
checks the label argument, including inside loops. The path theorems
apply these bounds to a complete subroutine or a segment of a caller.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustFilter

open HayateRustCalls HayateRustRun HayateRustFlow HayateRustSource
open HayateRustIdentity (canon indexed)
open HayateRustChain (Child Chain)
open HayateRustGkr (requests backend multiplicities linearName)
open HayateRustOffsets (post)

set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

inductive Policy
  | registry
  | packed
  | draws

def packedLabels := ["packed zero first message","packed round"]
def labels := [requests,backend,multiplicities,linearName]
def bytes (s : String) := s.toUTF8.data.toList.map fun v => v.toNat % 256
def changes := ["helper::transcript::impl::get_challenge",
  "helper::transcript::impl::get_vec_challenge","helper::transcript::impl::get_challenge_bytes",
  "helper::transcript::impl::fork_classical_extension",
  "helper::transcript::impl::finish_classical_child"]

def other (labels : List String) : List (List Expr) → Bool
  | [.hole :: .bytes v :: _] => labels.all fun tag => v != bytes tag
  | _ => false

def active : Policy → List Nat
  | .registry => [v16.id,batch16.id,wired.id,v17.id,general.id,direct.id,fused.id,prefixed.id,pair.id,
    batchPair.id,single.id,batchSingle.id,handoff.id,handoffs.id,key.id,keyBatch.id,
    lookup.id,stacked.id,algebra.id,stackedAlgebra.id,callDirect.id,callBatch.id,
    callPrefix.id,callWired.id,directPreflight.id,multChild.id,stackedPreflight.id,
    directIssue.id,stackedIssue.id,directBind.id,stackedBind.id,callReadyDirect.id,
    callReadyBatch.id,callReadyPrefix.id,callReadyWired.id,serveDirect.id,serveBatch.id,
    servePrefix.id,serveWired.id]
  | .packed => [v16.id,batch16.id,wired.id,v17.id,general.id,direct.id,fused.id,prefixed.id,hadamard.id,
    relation.id,monomial.id,prefixMono.id,handoff.id,handoffs.id,key.id,keyBatch.id,zero.id,
    packedRounds.id,packedVisits.id,zeroRounds.id,checks.id,callDirect.id,callBatch.id,
    callPrefix.id,callWired.id,rotationLoop.id,rotationStep.id,extractLoop.id,helper40.id,
    extractStep.id,callReadyDirect.id,callReadyBatch.id,callReadyPrefix.id,callReadyWired.id,
    serveDirect.id,serveBatch.id,servePrefix.id,serveWired.id]
  | .draws => [v16.id,batch16.id,wired.id,v17.id,general.id,direct.id,fused.id,prefixed.id,hadamard.id,
    relation.id,accumulator.id,monomial.id,prefixMono.id,pair.id,batchPair.id,single.id,
    batchSingle.id,handoff.id,handoffs.id,key.id,keyBatch.id,lookup.id,stacked.id,algebra.id,
    stackedAlgebra.id,zero.id,packedRounds.id,packedVisits.id,zeroRounds.id,checks.id,
    batchFold.id,batchFoldPlain.id,lift.id,plain.id,liftChecks.id,plainChecks.id,
    liftOutsideFold.id,plainOutsideFold.id,liftChecksOutsideFold.id,
    plainChecksOutsideFold.id,plainEntry.id,liftEntry.id,dispatch.id,plainEntryTrait.id,
    liftEntryTrait.id,callDirect.id,callBatch.id,callPrefix.id,callWired.id,plainStep.id,
    liftStep.id,beep.id,liftStepOutsideFold.id,plainStepOutsideFold.id,taus.id,
    rotationLoop.id,accBind.id,rotationStep.id,matrixPoint.id,knownPoint.id,knownLoop.id,
    extractLoop.id,multChild.id,topProducts.id,startProducts.id,productLayers.id,
    lookupFinish.id,helper39.id,helper40.id,beginDeferred.id,plainGamma.id,liftGamma.id,
    helper44.id,helper45.id,knownStep.id,extractStep.id,lookupChild.id,repeatProducts.id,
    productLayer.id,helper54.id,variablePoint.id,helper58.id,helper59.id,tupleDraw.id,
    productCubics.id,variableStep.id,helper69.id,helper70.id,quadraticSteps.id,helper73.id,
    proofOfWork.id,indices.id,extensionCoin.id,drawRows.id,helper81.id,helper85.id,
    helper86.id,helper88.id,helper89.id,helper101.id,helper102.id,helper110.id,
    callReadyDirect.id,callReadyBatch.id,callReadyPrefix.id,callReadyWired.id,serveDirect.id,
    serveBatch.id,servePrefix.id,serveWired.id]

def inside (mode : Policy) (i : Nat) := ! (active mode).contains (canon i).val

def clean (mode : Policy) (site : Site) : Bool :=
  match site.target with
  | .body i => inside mode i
  | .foreign name =>
    match mode with
    | .registry => name != post || other labels site.operands
    | .packed => name != post || other packedLabels site.operands
    | .draws => !changes.contains name

def approve (mode : Policy) (i l : Nat) := clean mode ((library i).sites l)

def safe (mode : Policy) (i : Nat) (ps : Plan) :=
  ps.all fun st => st.loop.all (approve mode i) && st.must.all (approve mode i)

def cert (mode : Policy) (i : Nat) :=
  !(inside mode i) || safe mode i (library i).plan

theorem checked (mode : Policy) (i : Fin HayateRustSource.count) : cert mode i.val = true := by
  cases mode <;> revert i <;> decide +kernel

theorem accepted {mode : Policy} {i : Nat} (ok : inside mode i = true) :
    safe mode i (library i).plan = true := by
  have h := checked mode (canon i)
  have same : inside mode (canon i).val = inside mode i := by
    unfold inside
    have eq : canon (canon i).val = canon i := by
      apply Fin.ext
      exact (by simp [canon])
    rw [eq]
  rw [cert,same,ok] at h
  unfold safe approve at *
  rw [indexed i]
  exact h
variable {α S : Type} {m : Model α} {fx : Effects α S} {a c : Call α}
    {mode : Policy} {target : Target} {i l : Nat} {r : Local α} {x y : S}
    {ps : Plan} {ts : List (Event (Call α))} {R : S → S → Prop}

def Allows (mode : Policy) (name : String) (c : Call α) :=
  match mode with
  | .registry => name = post → ∀ tag ∈ labels, c.arg 1 ≠ Value.bytes (bytes tag)
  | .packed => name = post → ∀ tag ∈ packedLabels, c.arg 1 ≠ Value.bytes (bytes tag)
  | .draws => name ∉ changes

def Allowed (mode : Policy) (target : Target) (c : Call α) :=
  match target with
  | .foreign name => Allows mode name c
  | .body j => inside mode j = true

theorem bound {site : Site} (ok : clean mode site = true)
    (h : Bound m a r site l c) : Allowed mode site.target c := by
  unfold clean at ok
  cases e : site.target with
  | body j => rw [e] at ok;exact ok
  | foreign name =>
    rw [e] at ok
    cases mode with
    | draws =>
      change (!changes.contains name) = true at ok
      simpa [Allowed,Allows] using ok
    | registry | packed =>
      intro nameEq tag mem
      subst name
      simp at ok
      have diff := ok
      have args := h.2.2
      generalize site.operands = es at diff args
      unfold other at diff
      split at diff
      next v _ =>
        have arg : c.arg 1 = Value.bytes v := args.1
        exact fun eq => bne_iff_ne.mp ((List.all_eq_true.mp diff) tag mem)
          (Value.bytes.inj (arg.symm.trans eq))
      contradiction

theorem peel {p : Stage} (h : safe mode i (p::ps) = true) :
    (p.loop.all (approve mode i) = true ∧ p.must.all (approve mode i) = true) ∧
      safe mode i ps = true := by
  simpa only [safe,List.all_cons,Bool.and_eq_true] using h

theorem each {A : Type} {events : List (Event A)}
    (h : Follows ps events) (check : safe mode i ps = true) :
    ∀ e ∈ events, approve mode i e.letter = true := by
  induction h with
  | nil => simp
  | repeatCall _ mem _ ih =>
    have chk := (peel check).1.1
    intro e he
    rcases List.mem_cons.mp he with rfl|rest
    · exact List.all_eq_true.mp chk _ mem
    exact ih check _ rest
  | advance _ mem _ ih =>
    have chk := (peel check).1.2
    intro e he
    rcases List.mem_cons.mp he with rfl|rest
    · exact List.all_eq_true.mp chk _ mem
    exact ih (peel check).2 _ rest

theorem whole
    (refl : ∀ s, R s s) (trans : ∀ {s t u}, R s t → R t u → R s u)
    (primitive : ∀ {name c s t}, Allows mode name c → fx.leaf name c s t → R s t)
    (run : Run library m fx target c x y) (ok : Allowed mode target c) : R x y := by
  induction run with
  | foreign _ call => exact primitive ok call
  | @frame id c _ _ r es _ _ path seq args _ ih =>
    have order := (library id).certified (accepts_widen
      (fun _ h => (List.mem_filter.mp h).1) path)
    have valid := each order (accepted (i := id) (mode := mode) ok)
    exact seq.fold refl trans fun e he => ih e he (order.passed e he)
      (bound (valid e he) (args e he (order.passed e he)))

theorem site
    (refl : ∀ s, R s s) (trans : ∀ {s t u}, R s t → R t u → R s u)
    (primitive : ∀ {name c s t}, Allows mode name c → fx.leaf name c s t → R s t)
    (call : Child library m fx i a r ts l x y) (ok : approve mode i l = true) : R x y := by
  obtain ⟨_,_,arg,run⟩ := call
  exact whole refl trans primitive run (bound ok arg)

theorem segment
    (refl : ∀ s, R s s) (trans : ∀ {s t u}, R s t → R t u → R s u)
    (primitive : ∀ {name c s t}, Allows mode name c → fx.leaf name c s t → R s t)
    (chain : Chain (Child library m fx i a r ts) ps x y)
    (ok : safe mode i ps = true) : R x y := by
  induction chain with
  | nil => exact refl _
  | cons loop mem call _ ih =>
    obtain ⟨⟨loopOk,stepOk⟩,rest⟩ := peel ok
    exact trans (loop.maintain (inv := R _) (refl _) (fun j hj _ _ a b =>
      trans a (site refl trans primitive b (List.all_eq_true.mp loopOk j hj))))
      (trans (site refl trans primitive call (List.all_eq_true.mp stepOk _ mem)) (ih rest))
end FormalProof4FHE.HasteBoots.HayateRustFilter
