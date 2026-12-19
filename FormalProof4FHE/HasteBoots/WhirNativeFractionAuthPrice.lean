module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAuthBase

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAuthPrice
open WhirHonestAdaptivePlan (value cost result charge)
open WhirForkExecution (Check next)
open InputIndexedOracle (World)
open WhirProofProgram (ensure)
open OracleProgram (Program)
noncomputable section

structure Charged {A : Type} (w : World) (p : Program A) (out : A) (amount : ℕ) : Prop where
  output : value p w = out
  count : cost p w = amount

variable {A B : Type} {w : World} {a : A} {b : B} {m n : ℕ}

theorem Charged.thenBind {p : Program A} {f : A → Program B}
    (first : Charged w p a m) (tail : Charged w (f a) b n) :
    Charged w (OracleProgram.bind p f) b (m+n) := by
  constructor
  · rw [result,first.output,tail.output]
  · rw [charge,first.output,first.count,tail.count]

theorem Charged.pure (w : World) (a : A) : Charged w (.pure a) a 0 := ⟨rfl,rfl⟩

variable {p : Check A} {f : A → Check B}

theorem Charged.more {v : Option B} (first : Charged w p (some a) m)
    (tail : Charged w (f a) v n) : Charged w (next p f) v (m+n) :=
  thenBind first tail

theorem Charged.stop (first : Charged w p none m) (f : A → Check B) :
    Charged w (next p f) none m :=
  by
    constructor
    · rw [WhirForkExecution.next,result,first.output]; rfl
    · rw [WhirForkExecution.next,charge,first.output,first.count]; rfl

theorem Charged.rejection {h : Prop} [Decidable h] (bad : ¬h) (p : Check A) :
    Charged w (ensure h p) none 0 := by
  rw [ensure,ite_eq_right bad]
  exact Charged.pure w _

def verdict (yes : Bool) : Option Unit := if yes then some () else none

theorem accepted {p : Check Unit} {yes : Bool}
    (out : yes = (value p w).isSome) (calls : m = cost p w) :
    Charged w p (verdict yes) m := by
  refine ⟨?_,calls.symm⟩
  rw [out]
  cases value p w <;> rfl

theorem Charged.verdictEq {p : Check Unit} {yes : Bool}
    (pass : Charged w p (verdict yes) m) :
    yes = (value p w).isSome := by
  rw [pass.output]
  cases yes <;> rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAuthPrice
