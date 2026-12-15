module
public import FormalProof4FHE.HasteBoots.WhirHonestShift

@[expose] public section
/-! Encode the four base rows and the quartic mask before eta is drawn.
The auxiliary root condition puts every base evaluation in Goldilocks. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestSource
open NativeFields (Goldilocks)
open WhirGoldFour (K)
open WhirMultiProof (extValue)
open WhirCosetEvaluation (domain value addr)
open WhirGroupSlots (Blocks Row)
open WhirOpeningRows (Flat lanes lift)
open WhirEtaBase (phi lift_fixed down)
open WhirBooleanRows (table join)
open WhirClaimWords (word encode decoded)
noncomputable section

abbrev Rows := Row → ℕ → Goldilocks
abbrev Index := Fin (2^15)

theorem fixed (x : K) (hx : phi x = x) (d i : ℕ) :
    phi (table x d i) = table x d i := by
  induction d generalizing i with
  | zero => simp [table]
  | succ d ih =>
    rw [table,join]
    split <;> simp [map_mul,map_sub,map_pow,hx,ih]

def lifted (a : ℕ → Goldilocks) (j : ℕ) := algebraMap Goldilocks K (a j)

variable (omega : K) (a : Rows) (m : ℕ → K)

def point (i : Index) (j : Fin 4) :=
  domain omega (15+2) (addr (b := 15) (k := 2) i j)

theorem base_fixed (half : omega^(2^16) = -1) (r : Row) (i : Index) (j : Fin 4) :
    phi (value 15 (lifted (a r)) (point omega i j)) =
      value 15 (lifted (a r)) (point omega i j) := by
  have hx : phi (point omega i j) = point omega i j := by
    rw [point,domain,map_pow,WhirEtaBase.generator omega half]
  unfold value WhirSharedSumcheck.dot
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [map_mul,fixed _ hx,lifted,lift_fixed]

def index (i : ℕ) : Index := ⟨i % 2^15,Nat.mod_lt _ (by decide)⟩

theorem at_index (i : Index) : index i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

def blocks (half : omega^(2^16) = -1) : Blocks := fun r i j =>
  word (down _ (base_fixed omega a half r (index i) j)).choose false

theorem cell (half : omega^(2^16) = -1) (r : Row) (i : Index) (j : Fin 4) :
    lift (blocks omega a half r i.val j) = value 15 (lifted (a r)) (point omega i j) := by
  have h := down _ (base_fixed omega a half r (index i.val) j)
  exact (congrArg (algebraMap Goldilocks K) (WhirClaimWords.value h.choose false)).trans
    (h.choose_spec.trans (congrArg (fun l => value 15 (lifted (a r)) (point omega l j))
      (at_index i)))

def mask : Flat := fun i l =>
  encode (value 15 m (point omega (index i) ⟨l.val%4,by omega⟩)) (fun _ => false)
    ⟨l.val/4,by omega⟩

theorem masked (i : Index) (j : Fin 4) :
    extValue (fun r => lanes (mask omega m) i.val r j) = value 15 m (point omega i j) := by
  have eq : (fun r => lanes (mask omega m) i.val r j) =
      encode (value 15 m (point omega i j)) (fun _ => false) := by
    funext r
    have col : (⟨(r.val*4+j.val)%4,by omega⟩ : Fin 4) = j := Fin.ext (by dsimp; omega)
    have row : (⟨(r.val*4+j.val)/4,by omega⟩ : Fin 4) = r := Fin.ext (by dsimp; omega)
    simp only [lanes,mask,at_index,col,row]
  rw [eq,decoded]

end
end FormalProof4FHE.HasteBoots.WhirHonestSource
