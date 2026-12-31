module
public import FormalProof4FHE.HasteBoots.HayateJointExecuted
public import FormalProof4FHE.HasteBoots.HayateRustBatch

@[expose] public section
/-! The physical field has the same nested vector type as
deferred row evaluations. Normalize only the values returned by
physical_rows. Raw transcript and sumcheck payloads remain available. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open Wire Wire.Replay
open HayateDeferredBytes (Layout Evaluations Transforms)
open HayatePayload (Stream)
open HayateStagePrefix (Size)
open HayateDeferredStages (stages)
open HayateDeferredParser (dimension)
open HayateDeferredLayout (Source)
open HayateProfiles (Tape)
open WhirProofBytes (Vec)
set_option maxRecDepth 36000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

namespace NativeBatch

variable {r t d n i : ℕ} {w : Fin 1024} {lift : Bool} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof}

def map {A B : Type} (f : A → B) (xs : Vec A) : Vec B :=
  ⟨xs.val.map f, by rw [List.length_map]; exact xs.property⟩

def canonicalize : Vectors.Physical → Evaluations :=
  map (map (map (map Rust.canonical)))

theorem canonical (xs : Vec WhirMultiProof.Raw) :
    HayateDeferredLayout.Canonical (map Rust.canonical xs) := by
  intro x hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
  exact (WhirMultiProof.baseValue v).val_lt

theorem canonical_value (xs : Vec WhirMultiProof.Raw) :
    (map Rust.canonical xs).val.map WhirMultiProof.baseValue =
      xs.val.map WhirMultiProof.baseValue := by
  simp only [map,List.map_map,Function.comp_def,Rust.preserved]

structure Input (p : HayateReadRows.Plan r) where
  ctx : Digest
  claim : HayateDeferredBytes.Claim
  transforms : Option Transforms
  layouts : Option (Fin p.count → HayateDeferredBytes.Layout)
  explicit : Bool

def Input.source (u : Input p) (pf : Vectors.Proof) : HayateDeferredLayout.Source p :=
  ⟨u.claim,u.transforms,u.layouts,if p.layout.lift then canonicalize pf.physical else u.claim.2.2⟩

variable {u : Input p}

def dim (p : HayateReadRows.Plan r) := dimension p.layout.lift

structure Valid (u : Input p) (pf : Vectors.Proof) : Prop where
  physical : p.layout.lift = false → pf.physical.val = []
  layout : HayateDeferredStages.Valid (u.source pf) p.layout.lift
  terms : (stages (u.source pf) layout).total ≤ 320*1024+96
  rounds : pf.rounds.val.length = dim p
  targets : pf.targets.val.length = r

def scenario (v : Valid u pf) := stages (u.source pf) v.layout

def sent (d : ℕ) (pf : Vectors.Proof) (j : Fin d) :=
  HayateReadBatch.coeff ((pf.rounds.val[j.val]?).getD (0,0))

def batch (v : Valid u pf) : (scenario v).size.Sparse (dim p) r :=
  ⟨(scenario v).request (dim p),sent _ pf,Rust.elems r pf.targets.val,v.terms,
    le_of_lt (HayateDeferredStages.bounded _ v.layout).1,le_rfl⟩

theorem polynomial_order (v : Valid u pf) :
    List.ofFn (batch v).sent = pf.rounds.val.map HayateReadBatch.coeff := by
  rw [← Rust.takeN_order (0,0) v.rounds,List.map_ofFn]
  rfl

theorem targets_order (v : Valid u pf) :
    List.ofFn (batch v).opened = pf.targets.val.map value :=
  Rust.elems_order v.targets

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
