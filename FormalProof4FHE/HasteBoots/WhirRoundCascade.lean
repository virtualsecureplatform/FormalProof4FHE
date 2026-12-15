module
public import FormalProof4FHE.HasteBoots.WhirRoundUnpack

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundCascade
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedMachine (shared history seen)
open WhirStoppedCache (frozenCache)
open WhirMultiProof (Cache)
open WhirRoundReceipt (scalar)
open WhirRootReader (digest)
open WhirAgreement (Cube reduce Line layerBad base delta tensorBad descend)
open WhirForkExecution (Passed split sampled returned)
open WhirProofLoop (execute Record challenges)
open WhirPublicRounds (Poly)
open WhirSharedSumcheck (alphaTag)
open WhirRowSearch (streamKey)
open WhirRoundUnpack (trim trim_eq prior_eq)
open scoped Classical
noncomputable section

variable {S A W I : Type} [AddCommGroup W] [Module K W]
    (step : S → OracleMachine.Command S A) (start : S) (q : ℕ)

/-- A prefix can be selected from any exposed key, even if the exposure
order differs from the verifier's execution order. -/
def Fixed {B : Type} (read : Input → Cache → B) (P : World → Input → B → Prop) (r : ENNReal) :=
  ∀ pick : Input → Input, ∃ exc : Set World, law exc ≤ r ∧
    ∀ u ∉ exc, ∀ x, seen step x q start u = true →
      ∀ b, P u (pick x) b → read (pick x) (frozenCache step start q x u) = b

variable (pr : Digest) (round : ℕ)

def prior (j : ℕ) (post : Input) :=
  trim (trim post (WhirRowReplay.stride pr alphaTag)) (WhirAlphaPlan.width round j)

def advance {h : ℕ} (j : ℕ) (read : Input → Cache → Cube (h+1) → W) (post : Input)
    (old : Cache) :=
  reduce (read (prior pr round j post) old) (scalar old (digest post))

def next {h : ℕ} (j : ℕ) (P : World → Input → (Cube (h+1) → W) → Prop)
    (u : World) (post : Input) (g : Cube h → W) :=
  ∃ pre p z f, P u pre f ∧
    WhirGamma.completed pr alphaTag (pre ++ WhirPublicRounds.frame round j p) post z
      (shared u) (history step q start u).2 ∧ g = reduce f z

theorem advance_fixed {h j : ℕ} {read : Input → Cache → Cube (h+1) → W}
    {P : World → Input → (Cube (h+1) → W) → Prop} {r : ENNReal}
    (fixed : Fixed step start q read P r) :
    Fixed step start q (advance pr round j read) (next step start q pr round j P)
      (r + WhirCacheAgreement.risk q) := by
  intro pick
  obtain ⟨e,se,old⟩ := fixed (fun x => prior pr round j (pick x))
  obtain ⟨d,sd,safe⟩ := WhirRoundReceipt.protect step start q (fun x => digest (pick x)) 0 (by decide)
  refine ⟨e ∪ d,(measure_union_le _ _).trans (add_le_add se sd),?_⟩
  rintro u outside x seenX _ ⟨pre,p,z,f,hf,done,rfl⟩
  have back : prior pr round j (pick x) = pre := by
    rw [prior,prior_eq done]
    exact trim_eq (List.prefix_append _ _) (by rw [List.length_append,WhirAlphaPlan.size])
  have eq := old u (fun a => outside (.inl a)) x seenX
  rw [back] at eq
  rw [advance,back,eq _ hf,WhirRoundReceipt.completed step start q done
    (safe u (fun a => outside (.inr a)) x seenX)]

def budget (a : ENNReal) : ℕ → ENNReal → ENNReal
  | 0, _ => 0
  | h+1, r => (a+r) + budget a h (r + WhirCacheAgreement.risk q)

variable {E : ℕ} {C : I → Submodule K W}

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
theorem cascade (line : Line C E) {h : ℕ} (j : ℕ) {read : Input → Cache → Cube h → W}
    {P : World → Input → (Cube h → W) → Prop} {r a : ENNReal}
    (fixed : Fixed step start q read P r) (rate : WhirPriorScalars.rate q E ≤ a) :
    ∃ exc : Set World, law exc ≤ budget q a h r ∧
      ∀ u ∉ exc, ∀ (fuel : ℕ) (msg : Fin h → Poly) pre sigma (out : Record h) f,
        Passed u (history step q start u).2 (execute pr round fuel h msg j pre sigma) out →
        P u pre f → challenges out ∉ tensorBad C h f := by
  induction h generalizing j r with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    intro u _ fuel msg pre sigma out f _ _ hit
    obtain ⟨i,hi,k,miss⟩ := (Finset.mem_filter.mp hit).2
    have eq : k = Fin.elim0 := by funext l; exact Fin.elim0 l
    rw [eq] at miss
    exact miss hi
  | succ h ih =>
    let key := streamKey pr alphaTag
    let strip := fun xs => trim xs (WhirAlphaPlan.width round j)
    let bad := fun xs old (_ : WhirPriorScalars.View 0) =>
      let f := read (strip xs) old
      layerBad C (base f) (delta f)
    obtain ⟨e,se,good⟩ := WhirStoppedCache.charge step start q pr alphaTag
      (Fin.elim0 : Fin 0 → WhirPriorScalars.Request) bad E
      (fun _ _ _ => WhirAgreement.layer_bound line _ _)
    obtain ⟨d,sd,held⟩ := fixed (fun x => strip (Function.invFun key x))
    obtain ⟨t,st,tail⟩ := ih (j+1) (advance_fixed step start q pr round (j := j) fixed)
    refine ⟨(e ∪ d) ∪ t,(measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add (se.trans rate) sd)) st),?_⟩
    intro u outside fuel msg pre sigma out f run init hit
    rw [execute] at run
    obtain ⟨x,hx,rest⟩ := split (WhirProofProgram.ensured u run).2
    obtain ⟨xs,run',ret⟩ := split rest
    obtain rfl := returned ret
    have done := sampled pr fuel hx
    let input := pre ++ WhirPublicRounds.frame round j (msg 0)
    have back : strip input = pre :=
      trim_eq (List.prefix_append _ _) (by rw [List.length_append,WhirAlphaPlan.size])
    have eq := held u (fun a => outside (.inl (.inr a))) (key input)
      (WhirGamma.completed_observed step start pr q done).1
    have inj : Function.Injective key := WhirRowSearch.injective _ _
    rw [Function.leftInverse_invFun inj input,back] at eq
    have clean := good u (fun a => outside (.inl (.inl a))) input x.1 x.2 done
      Fin.elim0 (fun i => Fin.elim0 i)
    dsimp only [bad] at clean
    rw [back,eq f init] at clean
    have down := descend C (h := h) f (challenges (Fin.cons x xs)) hit clean
    exact tail u (fun a => outside (.inr a)) fuel _ _ _ xs (reduce f x.2) run'
      ⟨pre,msg 0,x.2,f,init,done,rfl⟩ down

end
end FormalProof4FHE.HasteBoots.WhirRoundCascade
