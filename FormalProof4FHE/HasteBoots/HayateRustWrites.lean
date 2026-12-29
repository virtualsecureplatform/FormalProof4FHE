module
public import FormalProof4FHE.HasteBoots.HayateRustFilter
public import FormalProof4FHE.HasteBoots.HayateRustAssembly

@[expose] public section
/-!
# Parent transcript writes in the release graph

The fields below occur in the public statement and in the terminal
checks. A call marked silent cannot add any of them, including
through an indirect child or a repeated loop body.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustWrites

open HayateRustCalls HayateRustRun HayateRustFlow HayateRustSource
open HayateRustIdentity (canon indexed)
open HayateRustChain (Child Chain)
open HayateRustOffsets (post)
open HayateRustFilter (bytes other)
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 28000

inductive Topic where
  | directMain
  | fusedMain
  | prefixMain
  | directKey
  | batchKey
  | pairRoots
  | keyRoots
  | oneProduct
  | mainProduct
  | prefixProduct
  | keyProduct
  | oneInput
  | batchInput
  | mainEvals
  | keyEvals
  | cmux
  | monomial
  | prefixEvals
  deriving DecidableEq, Repr

def Topic.name : Topic → String
  | .directMain => "HasteBoots Virtual-CMux Role-0 v16"
  | .fusedMain => "HasteBoots Fused Batched Virtual-CMux Role-0 v16"
  | .prefixMain => "HasteBoots v17 prefix-acc fused multi-pbs v1"
  | .directKey => "HasteBoots virtual-input key switch v16"
  | .batchKey => "HasteBoots Fused Batched Virtual-Input Role-2 v16"
  | .pairRoots => "packed canonical virtual decomposition pair interior borrow roots v16"
  | .keyRoots => "packed canonical virtual decomposition single interior borrow roots v16"
  | .oneProduct => "packed relation terminal values"
  | .mainProduct => "HasteBoots fused Role-0 shared-key hadamard evals v16"
  | .prefixProduct => "HasteBoots v17 fused Role-0 shared-key hadamard evals"
  | .keyProduct => "HasteBoots fused Role-2 shared-key product evals v16"
  | .oneInput => "canonical key-switch virtual input digit evals v16"
  | .batchInput => "HasteBoots fused Role-2 virtual input digit evals v16"
  | .mainEvals => "HasteBoots fused Role-0 GKR per-gate evals v17-ro"
  | .keyEvals => "HasteBoots fused Role-2 GKR per-gate evals v16"
  | .cmux => "virtual-cmux accumulator terminal values v16"
  | .monomial => "virtual-cmux monomial terminal values v16"
  | .prefixEvals => "HasteBoots prefix-acc fused monomial values v17"

def topics := [Topic.directMain,Topic.fusedMain,Topic.prefixMain,Topic.directKey,Topic.batchKey,
    Topic.pairRoots,Topic.keyRoots,Topic.oneProduct,Topic.mainProduct,
    Topic.prefixProduct,Topic.keyProduct,Topic.oneInput,Topic.batchInput,Topic.mainEvals,
    Topic.keyEvals,Topic.cmux,Topic.monomial,Topic.prefixEvals]

theorem listed (t : Topic) : t ∈ topics := by
  cases t <;> decide +kernel

def active := [v16.id,batch16.id,wired.id,v17.id,general.id,direct.id,fused.id,prefixed.id,hadamard.id,
    relation.id,accumulator.id,monomial.id,prefixMono.id,pair.id,batchPair.id,single.id,
    batchSingle.id,handoff.id,handoffs.id,key.id,keyBatch.id,callDirect.id,callBatch.id,
    callPrefix.id,callWired.id,rotationLoop.id,rotationStep.id,inputBind.id,
    callReadyDirect.id,callReadyBatch.id,callReadyPrefix.id,callReadyWired.id,
    serveDirect.id,serveBatch.id,servePrefix.id,serveWired.id]

def silent (i : Nat) := !(active.contains (canon i).val)

def quiet (site : Site) :=
  match site.target with
  | .body j => silent j
  | .foreign name => name != post || other (topics.map Topic.name) site.operands

def clean (i l : Nat) := quiet ((library i).sites l)

def safe (i : Nat) (ps : Plan) :=
  ps.all fun st => st.loop.all (clean i) && st.must.all (clean i)

def cert (i : Nat) :=
  !(silent i) || safe i (library i).plan

theorem checked (i : Fin HayateRustSource.count) : cert i.val = true := by
  revert i
  decide +kernel

theorem accepted {i : Nat} (ok : silent i = true) :
    safe i (library i).plan = true := by
  have h := checked (canon i)
  have same : silent (canon i).val = silent i := by
    unfold silent
    have eq : canon (canon i).val = canon i := by
      apply Fin.ext
      exact (by simp [canon])
    rw [eq]
  rw [cert,same,ok] at h
  unfold safe clean at *
  rw [indexed i]
  exact h
variable {α S : Type} {m : Model α} {fx : Effects α S} {a c : Call α}
    {target : Target} {i l : Nat} {r : Local α} {x y : S}
    {ps : Plan} {ts : List (Event (Call α))} {R : S → S → Prop}

def Avoid (name : String) (c : Call α) :=
  name = post → ∀ topic : Topic, c.arg 1 ≠ Value.bytes (bytes topic.name)

def Clear (target : Target) (c : Call α) :=
  match target with
  | .foreign name => Avoid name c
  | .body j => silent j = true

theorem bound {site : Site} (ok : quiet site = true)
    (h : Bound m a r site l c) : Clear site.target c := by
  unfold quiet at ok
  cases e : site.target with
  | body j => rw [e] at ok;exact ok
  | foreign name =>
    rw [e] at ok
    intro nameEq tag
    subst name
    simp at ok
    have diff := ok
    have args := h.2.2
    generalize site.operands = es at diff args
    unfold other at diff
    split at diff
    next v _ =>
      have arg : c.arg 1 = Value.bytes v := args.1
      have mem := List.mem_map_of_mem (f := Topic.name) (listed tag)
      exact fun eq => bne_iff_ne.mp ((List.all_eq_true.mp diff) tag.name mem)
        (Value.bytes.inj (arg.symm.trans eq))
    contradiction

theorem peel {p : Stage} (h : safe i (p::ps) = true) :
    (p.loop.all (clean i) = true ∧ p.must.all (clean i) = true) ∧
      safe i ps = true := by
  simpa only [safe,List.all_cons,Bool.and_eq_true] using h

theorem each {A : Type} {events : List (Event A)}
    (h : Follows ps events) (check : safe i ps = true) :
    ∀ e ∈ events, clean i e.letter = true := by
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
    (primitive : ∀ {name c s t}, Avoid name c → fx.leaf name c s t → R s t)
    (run : Run library m fx target c x y) (ok : Clear target c) : R x y := by
  induction run with
  | foreign _ call => exact primitive ok call
  | @frame id c _ _ r es _ _ path seq args _ ih =>
    have order := (library id).certified (accepts_widen
      (fun _ h => (List.mem_filter.mp h).1) path)
    have valid := each order (accepted (i := id) ok)
    exact seq.fold refl trans fun e he => ih e he (order.passed e he)
      (bound (valid e he) (args e he (order.passed e he)))

theorem site
    (refl : ∀ s, R s s) (trans : ∀ {s t u}, R s t → R t u → R s u)
    (primitive : ∀ {name c s t}, Avoid name c → fx.leaf name c s t → R s t)
    (call : Child library m fx i a r ts l x y) (ok : clean i l = true) : R x y := by
  obtain ⟨_,_,arg,run⟩ := call
  exact whole refl trans primitive run (bound ok arg)

theorem segment
    (refl : ∀ s, R s s) (trans : ∀ {s t u}, R s t → R t u → R s u)
    (primitive : ∀ {name c s t}, Avoid name c → fx.leaf name c s t → R s t)
    (chain : Chain (Child library m fx i a r ts) ps x y)
    (ok : safe i ps = true) : R x y := by
  induction chain with
  | nil => exact refl _
  | cons loop mem call _ ih =>
    obtain ⟨⟨loopOk,stepOk⟩,rest⟩ := peel ok
    exact trans (loop.maintain (inv := R _) (refl _) (fun j hj _ _ a b =>
      trans a (site refl trans primitive b (List.all_eq_true.mp loopOk j hj))))
      (trans (site refl trans primitive call (List.all_eq_true.mp stepOk _ mem)) (ih rest))
end
end FormalProof4FHE.HasteBoots.HayateRustWrites
