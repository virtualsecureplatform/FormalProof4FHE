module
public import FormalProof4FHE.HasteBoots.WhirFinalPath
public import FormalProof4FHE.HasteBoots.NativeFieldRepresentation

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirClaimWords
open NativeFields (Goldilocks goldilocksModulus)
open NativeFieldRepresentation (goldValue goldValue_val goldCanonical)
open WhirGoldFour (K basis)
open WhirMultiProof (Quartic Raw extValue baseValue)
open WhirGateWire (Four)
open WhirBatchBridge (Data)
open WhirInstanceFrame (weighted Claims)
noncomputable section

/-- Select the upper representative only where it fits in a raw word. -/
def word (x : Goldilocks) (upper : Bool) : Raw :=
  if h : upper = true ∧ x.val + goldilocksModulus < 2^64 then
    ⟨x.val + goldilocksModulus,h.2⟩
  else ⟨x.val,x.val_lt.trans (by decide +kernel)⟩

theorem value (x : Goldilocks) (upper : Bool) : baseValue (word x upper) = x := by
  unfold word baseValue
  split <;> simp only [Nat.cast_add,ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val]

def upper (a : Raw) := decide (goldilocksModulus ≤ a.val)

theorem restore (a : Raw) : word (baseValue a) (upper a) = a := by
  apply Fin.ext
  change (word (goldValue a) (upper a)).val = a.val
  unfold word upper
  simp only [goldValue_val,goldCanonical,decide_eq_true_eq]
  have fit := a.isLt
  split_ifs <;> simp only <;> omega

abbrev Flags := Fin 4 → Fin 4 → Bool
def encode (x : K) (f : Fin 4 → Bool) : Quartic := fun i => word (basis.equivFun x i) (f i)

theorem decoded (x : K) (f : Fin 4 → Bool) : extValue (encode x f) = x := by
  simp only [extValue,encode,value,LinearEquiv.symm_apply_apply]

def combine (a : Data) (beta : K) (f : Flags) : Four :=
  fun i => encode (weighted (a.sent i) beta) (f i)

theorem computed (a : Data) (beta : K) (f : Flags) : Claims a beta (combine a beta f) :=
  fun _ => decoded _ _

theorem complete (a : Data) (beta : K) (p : Four) :
    Claims a beta p ↔ ∃ f, combine a beta f = p := by
  constructor
  · intro h
    refine ⟨fun i j => upper (p i j),?_⟩
    funext i j
    rw [combine,← h i,encode,extValue,LinearEquiv.apply_symm_apply]
    exact restore _
  · rintro ⟨f,rfl⟩
    exact computed _ _ _

open WhirSharedPath (Instance suffix pack)
open WhirFinalPath (Run Setup)
open WhirGroupSlots (Info)
open WhirSharedMachine (history)
open WhirAuthenticatedChain (Slot)
open NativeRootMessage (Digest)
open InputIndexedOracle (World)
open WhirAuxWire (Context Proof Path firstInput data instanceAt)
open WhirGateLoop (Checks result)
open WhirGateLayout (terminal)
open WhirGateCubic (Correct)
open WhirEtaBase (Extraction cross)
open WhirPriorScalars (View Ready)
open WhirCacheAgreement (oldAt)
open WhirSharedSumcheck (etaTag)
open NativeTranscript (Observation)
open InputIndexedOracle (Input law)
open MeasureTheory

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (slots : Fin 8 → Slot S R) {g : ℕ}
variable {r n m k : ℕ} [NeZero k] (pr : Digest) (s : Context r n m k)

theorem scheduled (setup : Setup S R q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q ∧
      ∀ world ∉ exc, ∀ (proof : Proof k)
        (path : Path pr s world (history step q start world).2 proof) (v : View r)
        (groups : Info) (f : Flags) (root : Digest) (mask : Quartic),
        let pe := path.c ++ path.later
        let old := oldAt step start q pr etaTag pe world
        let claims := combine (data pr s proof path v) path.beta f
        let inst : Instance := ⟨s.roots (firstInput pr s proof path),groups,claims,root,mask⟩
        let a := data pr s proof path v
        let c := instanceAt pr s proof path v
        let P := pack inst old a path.beta
        path.later = suffix inst →
        Ready pr pe s.old world v → Checks proof.batch →
        Run step start q slots world (Setup.build q setup) inst old a path.beta path.eta →
        (∀ i, WhirMultiProof.metadata inst.commitments.ctx old (inst.commitments.roots i) = groups i) ∧
        ∃ extraction : Extraction (P.frame (Setup.build q setup).first.toConfig),
          (cross extraction P.weights P.sent).actual = P.sent ∧
          ((terminal c (result proof.batch)).bind (extraction.base 0) (extraction.base 3)).Consistent ∧
          (∀ i, (c.equations i).value (extraction.base 0) (extraction.base 3) = 0) ∧
          Correct c (extraction.base 0) (extraction.base 3) := by
  obtain ⟨e,se,he⟩ := WhirFinalPath.scheduled step start q slots pr s setup hq
  refine ⟨e,se,?_⟩
  intro world out proof path v groups f root mask pe old claims inst a c P framed prior checks trace
  exact he world out proof path v groups claims root mask framed (computed a path.beta f) prior checks trace

end
end FormalProof4FHE.HasteBoots.WhirClaimWords
