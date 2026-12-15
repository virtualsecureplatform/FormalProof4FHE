module
public import FormalProof4FHE.HasteBoots.WhirFixedAssignment

@[expose] public section
/-! Set the four blind coefficients of each multiplicity memory before
committing it. Neither the group sums nor the measured columns depend
on these coefficients. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestMultiplicity
open WhirGoldFour (K basis)
open WhirOtp (Memory pad)
open WhirStageWeights (blind usable)
open WhirMultiplicity (Registration rhs)
open WhirDeltaGroups (constantTerm Separated groupLhs)
open WhirLookupRegistration (Setup)
open NativeRootMessage (Digest)
noncomputable section

def setBlind (j : Fin 4) (m : Memory) (x : K) : Memory := fun i =>
  if h : blind j ≤ i ∧ i < blind j + 4 then basis.equivFun x ⟨i-blind j,by omega⟩ else m i

theorem read (j : Fin 4) (m : Memory) (x : K) :
    pad (setBlind j m x) (blind j) = x := by
  rw [pad,LinearEquiv.symm_apply_eq]
  funext i
  simp only [setBlind,dite_eq_left (show blind j ≤ blind j + i.val ∧
    blind j + i.val < blind j + 4 by omega),Nat.add_sub_cancel_left]

theorem untouched (j : Fin 4) (m : Memory) (x : K) (i : ℕ) (h : i < usable) :
    setBlind j m x i = m i := by
  have le := (WhirStageWeights.layout j).2.1
  rw [setBlind,dite_eq_right (by omega)]

variable (r : Registration) (j : Fin 4) (a m : Memory)

def prepare (off len : ℕ) := setBlind j m (pad a (off+len) - pad m len)

theorem cancelled :
    constantTerm r j a (prepare j a m r.off r.length) = 0 := by
  have cap := r.capacity
  have keep : pad (prepare j a m r.off r.length) r.length = pad m r.length := by
    unfold pad
    apply congrArg
    funext i
    exact untouched j m _ _ (by omega)
  rw [constantTerm,keep,prepare,read,sub_add_cancel,sub_self]

theorem same (x : K) (g : Fin r.count) : rhs r a (setBlind j m x) g = rhs r a m g := by
  have cap := r.capacity
  have rows := (r.groups g).fits
  unfold rhs
  apply Finset.sum_congr rfl
  intro i _
  rw [untouched j m x _ (by omega)]

def Equations := ∀ g, rhs r a m g = groupLhs r a g

theorem separated :
    Separated r j a (prepare j a m r.off r.length) ↔ Equations r a m := by
  simp only [Separated,cancelled,true_and]
  simp only [Equations,prepare,same]

variable {s : Setup} {n k t : ℕ} {chain : WhirGkrLayout.Chain s n k}
    {data : WhirGkrTerminal.Data s} {cfg : WhirStageReader.Spec data.shape.extra t}

theorem measured (b : WhirStageReader.Branch chain data cfg) (pr : Digest) (x : K) :
    WhirStatement.measured b pr a (setBlind j m x) ↔ WhirStatement.measured b pr a m := by
  have eq := funext (same (WhirTopFraction.registration s chain.stage.top chain.stage.draws
    chain.stage.delta) j a m x)
  simp only [WhirStatement.measured,WhirGkrTree.Identity,eq]

open WhirLogSelection (Case)
open WhirAuxFork (Parent)
open WhirHonestStatement (plan Lookups)
open WhirRootRegistration (packets)

def row (s : Setup) := prepare j a m s.off (WhirLookupLayout.length s.keys)

variable (c : Case) (p : Parent) (b d : Memory)

def Checks :=
  let pkg := packets c.reg p
  let l := WhirGkrCircuit.spec (plan c p)
  Equations l.br a b ∧ Equations l.ks a d ∧
    WhirStatement.measured pkg.left c.d a b ∧ WhirStatement.measured pkg.right c.d a d

theorem lookups :
    Lookups c p a (row 1 a b c.br) (row 2 a d c.ks) ↔ Checks a c p b d := by
  let l := WhirGkrCircuit.spec (plan c p)
  have br : Separated l.br 1 a (row 1 a b c.br) ↔ Equations l.br a b :=
    separated l.br 1 a b
  have ks : Separated l.ks 2 a (row 2 a d c.ks) ↔ Equations l.ks a d :=
    separated l.ks 2 a d
  exact and_congr br (and_congr ks (and_congr
    (measured 1 a b _ _ _) (measured 2 a d _ _ _)))

end
end FormalProof4FHE.HasteBoots.WhirHonestMultiplicity
