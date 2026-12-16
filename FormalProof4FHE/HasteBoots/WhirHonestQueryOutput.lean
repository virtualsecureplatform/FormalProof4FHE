module
public import FormalProof4FHE.HasteBoots.WhirHonestQueryInputs

@[expose] public section
/-! Compute the honest PBS output before sampling. Only linear row
contents depend on the output, so the original placement suffices. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestQueryOutput
open WhirPbsEmit (Block Wire join batch equate)
open WhirPbsRows (Key State Ciphertext)
open WhirPbsCompiler (Layout compile finish)
open WhirPbsRelation (Claim result)
open WhirPbsHonest (honest)
open WhirHonestQueryInputs (Inputs)
noncomputable section

variable {m n l d : ℕ}

def Same (x y : Block m) := x.mul = y.mul ∧ x.rows.length = y.rows.length

private theorem joined {x y a b : Block m} (first : Same x y) (last : Same a b) :
    Same (join x a) (join y b) := by
  simp only [Same,join,List.length_append,first.1,last.1,first.2,last.2,and_self]

private theorem batched (x y : Fin n → Block m) (ok : ∀ i, Same (x i) (y i)) :
    Same (batch x) (batch y) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have rest := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => ok i.succ)
    simp only [Same,batch,List.ofFn_succ,List.flatMap_cons,List.length_append] at rest ⊢
    exact ⟨congrArg₂ List.append (ok 0).1 rest.1,congrArg₂ Nat.add (ok 0).2 rest.2⟩

private theorem final [NeZero n] (bits : ℕ) (key : Key n l) (shape : d ≤ n)
    (w : State m n) (a b : Ciphertext d) (src : Fin n → Wire m) :
    Same (finish bits key shape w a src) (finish bits key shape w b src) := by
  unfold finish
  refine joined ⟨rfl,rfl⟩ (joined (batched _ _ ?_) ⟨rfl,rfl⟩)
  intro j
  split <;> exact ⟨rfl,rfl⟩

def evaluate (x : Claim) : Claim := {x with output := result x}

theorem preserved (x : Claim) (layout : Layout m x.n) :
    Same (compile (evaluate x) layout) (compile x layout) := by
  let _ := x.nz
  unfold compile evaluate
  exact joined ⟨rfl,rfl⟩ (final _ _ _ _ _ _ _)

variable (i : Inputs)

def computed : Inputs where
  c := i.c
  claim := evaluate i.claim
  aux := i.aux
  wiring := i.wiring
  br := i.br
  ks := i.ks
  designs := i.designs
  room r := by
    change _ + (compile (evaluate i.claim) (honest i.claim i.aux (i.wiring r))).rows.length ≤ _
    rw [(preserved i.claim (honest i.claim i.aux (i.wiring r))).2]
    exact i.room r
  free r := by
    change WhirPbsPlacement.Available (i.designs r).base.job
      (compile (evaluate i.claim) (honest i.claim i.aux (i.wiring r)))
    unfold WhirPbsPlacement.Available
    rw [(preserved i.claim (honest i.claim i.aux (i.wiring r))).1]
    exact i.free r

theorem correct : (computed i).claim.output = result (computed i).claim := rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestQueryOutput
