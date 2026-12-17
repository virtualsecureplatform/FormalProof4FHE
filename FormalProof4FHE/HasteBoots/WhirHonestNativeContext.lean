module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeResult
public import FormalProof4FHE.HasteBoots.WhirHonestNativeConfig

@[expose] public section
/-! Initial transcript and reader templates for the direct setup. They do not certify a checked proof. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeContext
open WhirMainInner (Reader Readers Round generator half)
open WhirOodBinding (Root)
open WhirClassicalRounds (main13)
open LiftWhirAndGkr (round7AgreementUpper)
open NativeRootMessage (Digest)
open WhirHonestCommitPlan (Gap Fields)
open WhirHonestNativeConfig (Context)
noncomputable section

def reader (b : ℕ) : Reader b :=
  ⟨0,Fin.elim0,fun _ _ => ⟨0,0⟩,fun _ _ _ => ⟨0,0,0,0⟩,0⟩

def round {S R : Type} {q b k d : ℕ} (dst : Root d) : Round S R q b k d :=
  ⟨reader b,fun _ _ => dst,fun _ _ => ⟨([],⟨[],0⟩),0,0,0,[],0,0,0⟩,
    fun _ _ _ => ⟨0,0,0,0,⟨0,0,0,0⟩⟩⟩

def readers {S R : Type} {q : ℕ} : Readers S R q where
  first := round ⟨15,4,generator 19,round7AgreementUpper 2,main13 (1 : Fin 4),
    by decide +kernel,by decide,by decide,half 19 (by decide) (by decide),0⟩
  second := round ⟨13,4,generator 17,round7AgreementUpper 4,main13 (2 : Fin 4),
    by decide +kernel,by decide,by decide,half 17 (by decide) (by decide),0⟩
  third := round ⟨12,3,generator 15,round7AgreementUpper 6,main13 (3 : Fin 4),
    by decide +kernel,by decide,by decide,half 15 (by decide) (by decide),0⟩
  last := reader 12
  pick := fun _ _ => ⟨([],⟨[],0⟩),0,0,0,0⟩

set_option maxHeartbeats 800000 in
def body : WhirMultiplicity.Body 11 := by
  repeat' (first | exact 0 | exact [] | exact default | (intro) | constructor)

set_option maxHeartbeats 800000 in
def payload {n : ℕ} (m : WhirTableSlots.Tables n) : WhirTableWire.Payload m := by
  repeat' (first | exact 0 | exact [] | exact default | constructor)

def side {n : ℕ} (ctx : Digest) (rows : Fin n → ℕ) : WhirTableInput.Side n :=
  let m : WhirTableSlots.Tables n := ⟨ctx,rows,0,fun _ => ⟨0,0,1⟩⟩
  ⟨fun _ => m,2^39,fun _ => payload m⟩

def gap : Gap := ⟨[],by simp⟩

def fields (cursor : Fin 32265) : Fields 0 11 :=
  ⟨gap,rfl,15,gap,gap,WhirHonestNativeResult.header gap cursor,body⟩

def initial (profile aux lc rc : Digest) (pow18 : Bool) (cursor : Fin 32265) : Context :=
  ⟨profile,aux,lc,rc,pow18,2^42,0,fields cursor,readers,readers,
    side lc (fun i => if i.val < 22 then 5 else 4),side rc (fun _ => 1)⟩

theorem parameters (p a l r : Digest) (b : Bool) (i : Fin 32265) :
    (initial p a l r b i).budget = 2^42 ∧ (initial p a l r b i).fields.header =
      WhirHonestNativeResult.header gap i := ⟨rfl,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeContext
