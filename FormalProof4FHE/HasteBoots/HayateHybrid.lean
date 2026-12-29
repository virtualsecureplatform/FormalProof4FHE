module
public import FormalProof4FHE.HasteBoots.HayateLayer

@[expose] public section
/-!
# Simultaneous comparison of all single-entry replacements

The unprojected difference has root-mean-square norm at most 2j
after j layers. For a rare projection a challenge query adds only
twice the square root of its density. A side call adds the drift
times the size of the unprojected difference. The main point is
to charge that difference instead of an entire state per address.
-/
namespace FormalProof4FHE.HasteBoots.HayateHybrid

open HayateWave (Wave amp cut)
open HayateAverage (mean rms larger triangle scale)
open HayateLayer (Step)
open HayateSelection (port part rare)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

structure Circuit (D Y I : Type) [DecidableEq D] [Fintype I] where
  init : Wave I
  small : amp init ≤ 1
  gate : ℕ → Step D Y I

namespace Circuit

variable {D Y I : Type} [DecidableEq D] [Fintype I] (c : Circuit D Y I) (f : D → Y)

def run : ℕ → Wave I
  | 0 => c.init
  | j+1 => (c.gate j).next f (run j)

theorem size (j : ℕ) : amp (c.run f j) ≤ 1 := by
  induction j with
  | zero => exact c.small
  | succ j ih => exact ((c.gate j).small f _).trans ih

def diff (j : ℕ) (x : D) (y : Y) := c.run (Function.update f x y) j - c.run f j
def dist (j : ℕ) (x : D) (y : Y) := amp (c.diff f j x y)
def marked (p : D → Y → I → Prop) (j : ℕ) (x : D) (y : Y) := amp (cut (p x y) (c.diff f j x y))
def raw (j : ℕ) (x : D) (_ : Y) := amp (port (c.gate j).address (c.run f j) x)
def total (j : ℕ) (x : D) (y : Y) := c.dist f j x y + 2 * c.raw f j x y

variable [Fintype D] [Fintype Y] [Nonempty Y] {δ ε : ℝ}

theorem increments (j : ℕ) :
    rms (c.total f j) ≤ rms (c.dist f j) + 2 := by
  refine (triangle (c.dist f j) (fun x y => 2 * c.raw f j x y)).trans ?_
  rw [scale (c.raw f j) (by norm_num : (0:ℝ) ≤ 2)]
  have same : rms (c.raw f j) = amp (c.run f j) := HayateSelection.total _ _
  rw [same]
  exact add_le_add le_rfl (mul_le_of_le_one_right (by norm_num) (c.size f j))

theorem distance (j : ℕ) : rms (c.dist f j) ≤ 2*j := by
  induction j with
  | zero => simp [rms,dist,diff,run,mean]
  | succ j ih =>
    refine (larger (v := c.total f j) (fun _ _ => HayateWave.pos _)
      (fun x y => (c.gate j).compare f x y _ _)).trans ((c.increments f j).trans ?_)
    push_cast
    linarith

variable (p : D → Y → I → Prop)

theorem step (j : ℕ) (he : 0 ≤ ε) (hd : 0 ≤ δ) (small : ∀ x, rare (p x) ε)
    (side : ∀ x y, (c.gate j).Compatible (p x y) δ) :
    rms (c.marked f p (j+1)) ≤ rms (c.marked f p j) + 2 * √ε + δ * (2*j+2) := by
  let a := part (c.gate j).address p (c.run f j)
  let b := fun x y => c.marked f p j x y + 2 * a x y
  have ha : rms a ≤ √ε := HayateSelection.marked _ _ _ small he (c.size f j)
  have hb : rms b ≤ rms (c.marked f p j) + 2 * √ε := by
    refine (triangle (c.marked f p j) (fun x y => 2 * a x y)).trans ?_
    rw [scale a (by norm_num : (0:ℝ) ≤ 2)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (by norm_num))
  have ht : rms (c.total f j) ≤ 2*j+2 :=
    (c.increments f j).trans (add_le_add (c.distance f j) le_rfl)
  refine (larger (u := c.marked f p (j+1)) (v := fun x y => b x y + δ * c.total f j x y)
    (fun _ _ => HayateWave.pos _) (fun x y => (c.gate j).projected f x y _ _ hd (side x y))).trans
      ((triangle b (fun x y => δ * c.total f j x y)).trans ?_)
  rw [scale (c.total f j) hd]
  exact add_le_add hb (mul_le_mul_of_nonneg_left ht hd)

theorem comparison (q : ℕ) (he : 0 ≤ ε) (hd : 0 ≤ δ) (small : ∀ x, rare (p x) ε)
    (side : ∀ j < q, ∀ x y, (c.gate j).Compatible (p x y) δ) :
    rms (c.marked f p q) ≤ 2*q*√ε + δ*q*(q+1) := by
  induction q with
  | zero =>
    have h (t : I → Prop) : cut t (0 : Wave I) = 0 := by ext; simp [cut]
    simp [rms,marked,diff,run,mean,h]
  | succ q ih =>
    have prev := ih (fun j hj => side j (by omega))
    refine (c.step f p q he hd small (side q (by omega))).trans ?_
    push_cast
    linarith

end Circuit
end
end FormalProof4FHE.HasteBoots.HayateHybrid
