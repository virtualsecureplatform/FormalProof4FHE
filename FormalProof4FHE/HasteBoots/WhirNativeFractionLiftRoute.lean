module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionLiftDual

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionLiftRoute

open WhirGoldFour (K basis)
open NativeFields (Goldilocks)
open WhirOtp (Memory Terms eval block pad scaled joined eval_scaled eval_block eval_joined)
open WhirStageWeights (eval_append)
open WhirNativeFractionPbsVector (coeff add_eq scale_eq total_eq)
open WhirNativeFractionAuxSplit (term)
open WhirLiftSource (Rep Target Lift Pairs Rows physical merged check equation original entry expand)
open WhirPulled (Lane Vector Source lift base)
open WhirUsedSources (Bank Id source rep)
open WhirGkrTerminal (Data point)
open WhirGkrLayout (Chain)
open WhirLookupRegistration (Setup)
open MatrixFold (Cube foldAll)
open NativeRootMessage (Digest)
noncomputable section

variable {m n p u : ℕ} {s : Setup} (a : Memory) (z : K)

abbrev Route := ℕ → ℕ → Option ℕ

def firstRow (i : ℕ) := if i < 16 then 3*i else 180+3*(i-16)
def rotation : Route := fun i j =>
  if j%4 < 3 then some (firstRow i + j%4) else none
def switching : Route := fun i _ => some i

structure Routed (c : Chain s n m) (d : Data s) (v : Lift c d)
    (low off : ℕ) (f : Route) : Prop where
  depth : v.depth = low
  start : ∀ i, (v.rows i).off = off
  pos : ∀ i b, (v.layout i b).map Fin.val = f i.val.val (FlatMatrixFold.index _ b).val

open WhirNativeFractionLiftCoeff (raw lanes)

def atRow (off : ℕ) : Option ℕ → Vector p
  | none => 0
  | some j => lanes a (off+j*(4+p))

def routeFold (xs : Pairs p) (off : ℕ) (f : Route) (i : ℕ) :=
  foldAll xs (fun b => atRow a off (f i (FlatMatrixFold.index _ b).val))

theorem routed (c : Chain s n m) (d : Data s) (v : Lift c d)
    {low off : ℕ} {f : Route} (h : Routed c d v low off f) (i : Rep d) :
    raw a c d v i = routeFold a ((original c d).toList.drop low) off f i.val.val := by
  rw [← h.depth]
  unfold raw WhirNativeFractionLiftCoeff.folded routeFold
  apply congrArg
  funext b
  rw [← h.pos]
  unfold expand
  cases v.layout i b with
  | none => rfl
  | some j =>
    simp only [Option.map_some,atRow,entry,h.start]

open WhirHonestAddress (move)
theorem moved {j k : ℕ} (e : j = k) (x : Cube j) :
    (FlatMatrixFold.index _ (move e x)).val = (FlatMatrixFold.index _ x).val := by
  subst k
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionLiftRoute
