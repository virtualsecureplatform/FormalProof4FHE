module
public import FormalProof4FHE.HasteBoots.HayateClean
public import FormalProof4FHE.HasteBoots.HayateXor

@[expose] public section
/-! A coherent query to a random function with any response width.
Both address classes return the complete response. Only a digest is used at
the second class of addresses by the verifier. Condition on the independent
suffixes there, with no restriction on the adversary's use of them. -/
namespace FormalProof4FHE.HasteBoots.HayateWide

open NativeRootMessage (Digest)
open HayatePurification (Hash)
open HayateWave (Wave amp mass cut)
open HayateChallenge (Box response)
open HayateSide (Visible)
open HayateTwoOracles (Op Program)
open HayateAverage (mean)
open Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

variable {D X Y T R : Type}


abbrev Oracle (D X Y : Type) := D ⊕ X → Y
abbrev Registers (D X Y R : Type) := ((D ⊕ X) × Y) × R
abbrev State (D X Y R : Type) := Visible X (Registers D X Y R)

variable [AddCommGroup Y] [AddCommGroup T] (e : Y ≃+ Digest × T)

def table (f : D → Y) (h : Hash X) (u : X → T) : Oracle D X Y :=
  Sum.elim f fun x => e.symm (h x,u x)

theorem combine (v : Y) (h : Digest) (t : T) :
    e.symm ((e v).1-h,(e v).2) - e.symm (0,t) = v - e.symm (h,t) := by
  apply e.injective
  rw [map_sub,map_sub, e.apply_symm_apply,e.apply_symm_apply,e.apply_symm_apply]
  exact Prod.ext (sub_zero _) rfl

def parts (D X : Type) : Oracle D X Y ≃ (X → T) × (D → Y) × Hash X where
  toFun u := (fun x => (e (u (.inr x))).2,fun d => u (.inl d),fun x => (e (u (.inr x))).1)
  invFun z := table e z.2.1 z.2.2 z.1
  left_inv u := by
    funext i
    cases i with
    | inl => rfl
    | inr x => exact e.symm_apply_apply (u (.inr x))
  right_inv z := by
    obtain ⟨y,f,h⟩ := z
    simp [table]

variable [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] [Fintype Y] [Fintype T]

theorem uniform (score : Oracle D X Y → ℝ) :
    mean score = mean fun u => mean fun f => mean fun h => score (table e f h u) := by
  rw [HayateRandomTape.reindex (parts e D X),HayateRandomTape.together]
  exact congrArg mean (funext fun _ => HayateRandomTape.together _)

end
end FormalProof4FHE.HasteBoots.HayateWide
