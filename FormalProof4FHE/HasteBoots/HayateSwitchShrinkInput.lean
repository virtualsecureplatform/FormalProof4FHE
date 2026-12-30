module
public import FormalProof4FHE.HasteBoots.HayateSwitchShrinkEnd

@[expose] public section
/-! Packing arbitrary typed residuals into the Rust view, including either Cow variant. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Shrink
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Expansion (extend)
variable {p q : Plan K}


def storeTerm (u : Tensor n K) : Term :=
  ⟨u.scale,n,fun i => if h : i < n then u.factors ⟨i,h⟩ else fun _ => 0⟩

def readTerm (m : ℕ) (u : Term) : Tensor m K := ⟨u.scale,fun i => u.get i⟩

def termOf (r : Residual Goldilocks p) (i : ℕ) :=
  r.terms[i]?.getD ⟨0,fun _ _ => 0⟩

def powerOf (r : Residual Goldilocks p) (i : ℕ) :=
  r.powers[i]?.getD ⟨0,0⟩

def memory (r : Residual Goldilocks p) : Heap :=
  ⟨r.powers.length,r.terms.length,fun i => (powerOf r i).scale,
    fun i => storeTerm (termOf r i)⟩

def work (q : Plan K) (r : Residual Goldilocks p) (γ : Fin q.d → K) (own : Bool) : Work :=
  ⟨q.k,q.m,q.d,extend γ,own,extend r.explicit,r.scale,fun i => (powerOf r i).x,memory r⟩

variable (r : Residual Goldilocks p) (γ : Fin q.d → K) (own : Bool)

theorem fits (size : p.k = 2^q.d*q.k) (len : p.m = q.m+q.d)
    (pow : q.k = 2^q.m) (small : p.k < 2^64) (bits : q.d < 64) :
    (work q r γ own).Fits :=
  ⟨pow,show 2^q.d*q.k < 2^64 by rw [← size]; exact small,bits,fun _ _ => len⟩

theorem result_eq (h : p.k = 2^q.d*q.k) :
    (work q r γ own).result = Residual.foldMap (rowMajor p q h) γ r.explicit :=
  Chunk.sum_eq h γ r.explicit

def xAt (v : V) (i : ℕ) : Goldilocks :=
  match ((v.field 3).part i).field 0 with
  | .custom (.base x) => x
  | _ => 0

def readPower (v : V) (h : Heap) (i : ℕ) : Power Goldilocks K := ⟨xAt v i,h.scale i⟩

theorem x_eq (i : Fin r.powers.length) :
    xAt (work q r γ own).updated i = r.powers[i.val].x := by
  let w := work q r γ own
  have eq : (w.updated.field 3).part i.val =
      .pair (base (w.x i)) .empty := by
    change (if i.val < r.powers.length then _ else _) = _
    rw [ite_eq_left i.isLt]
  rw [xAt,eq]
  change (powerOf r i).x = _
  rw [powerOf,List.getElem?_eq_getElem i.isLt]
  rfl

theorem mapped {α β : Type} (l : List α) (g : α → β) (f : Fin l.length → β)
    (eq : ∀ i, f i = g l[i.val]) : List.ofFn f = l.map g := by
  rw [show f = g ∘ l.get from funext eq,← List.map_ofFn,List.ofFn_get]

end Shrink

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
