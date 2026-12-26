module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAuthLimit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAuthBudget
open WhirHonestSiblings (Shape)
open WhirHonestAdaptivePlan (value cost)
open WhirNativeFractionAuthLimit (Bounded path limit)
open WhirNativeFractionAuthBase (chain row mask reduce)
open WhirNativeFractionPath (visits visitBound sizes)
open WhirNativeFractionRootMeter (meter)
open WhirNativeFractionInstanceGroups (groups)
open WhirGroupSlots (Row Table Accepted)
open WhirProofRounds (Opening authenticate)
open WhirCacheAgreement (Commitments)
open WhirProofProgram (Base base)
open WhirForkExecution (Check)
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
noncomputable section

variable (w : World) (f : ℕ → ℕ)

theorem allRows (work : Row → Check Unit) (tail : Check Unit) (a b : ℕ)
    (rowAt : ∀ r, Bounded w f (work r) a) (rest : Bounded w f tail b) (rs : List Row) :
    Bounded w f (chain work tail rs) (rs.length * a + b) := by
  induction rs with
  | nil => rw [chain,List.length_nil,zero_mul,zero_add]; exact rest
  | cons i is ih =>
    rw [chain,List.length_cons,Nat.succ_mul,Nat.add_comm (_*_),Nat.add_assoc]
    exact (rowAt i).link ih

def basePrice (js : List ℕ) := 4 * limit f 120 js 15 + limit f 212 js 15

theorem baseWeight (c : Commitments) (mr : Digest) (t : Table) (js : List ℕ) (b : Base)
    (prepared : Accepted (groups c) t) (shape : Shape 15 js) :
    Bounded w f (base (groups c) c mr t js b) (basePrice f js) := by
  rw [reduce c t mr js b prepared]
  apply Bounded.guarded
  have rows (r : Row) : Bounded w f (row c js b r) (limit f 120 js 15) :=
    path w f (fun i => WhirMultiProof.plain c.ctx i) (fun i (_ : Fin 1) => b.blocks js r i)
      120 (fun i => WhirNativeFractionRootMeter.plainWidth c.ctx i _) js (c.roots r)
      15 (b.paths[r.val]?.getD []) shape
  have m : Bounded w f (mask c mr js b) (limit f 212 js 15) := by
    apply Bounded.guarded
    exact path w f (fun i => WhirMultiProof.plain c.ctx i) (WhirOpeningRows.lanes (b.mask js))
      212 (fun i => WhirNativeFractionMaskMeter.plainWidth c.ctx i _) js mr 15 b.maskPath shape
  exact allRows w f _ _ _ _ rows m [0,1,2,3]

theorem extWeight {k d : ℕ} (ctx rt : Digest) (r : ℕ) (js : List ℕ) (op : Opening k)
    (shape : Shape d js) :
    Bounded w f (authenticate ctx rt r d js op) (limit f (88+40*2^k) js d) := by
  apply Bounded.guarded
  exact path w f (fun i => WhirMultiProof.ext ctx r i) (WhirProofRounds.values op js)
    _ (fun i => WhirNativeFractionExtensionCode.extensionWidth ctx r i _ _) js rt d op.path shape

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAuthBudget
