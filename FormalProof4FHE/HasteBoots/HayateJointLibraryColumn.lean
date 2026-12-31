module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryCoefficient

@[expose] public section
/-! Model the base format of Opening::values on arbitrary
group widths. On valid openings, the exact ordered vector of accumulated
coordinates equals the projection of the joint mixed word. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateRustUllbc
open HayateSwitch.Source
open HayateDesign NativeFields
open HayateGoldSix (K)
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Library.JointVM (Inputs Work)
open Model (P Slot Atom stageAt fields digest round elements vector points pair)
set_option maxRecDepth 36000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1024

namespace Library.Release
variable {a : Setup} {j k : Fin 6} {n i d : ℕ} {w : Fin 1024}
    {c : Vectors.Claim w} {u : Vectors.Authentication}
    {h t : Cursor} {api : Backend} {f : Feed} {rest : SetupTail} {role : Bool}

namespace Accumulate
open WhirMultiProof (baseValue)
open Model (elem)
variable {m : ℕ}

def score (o : Sparse) (width : ℕ) (coef : ℕ → Slot a) (pos : ℕ) : K :=
  ∑ k : Fin width, elem (coef k) * algebraMap Goldilocks K
    (baseValue (o.symbols[width * pos + k.val]?.getD 0))

def rows (l : Layout n) (g : Fin l.groups) (p : ℕ) : Slot a :=
  if h : p < l.width g then .word (l.index ⟨g,⟨p,h⟩⟩).val else .empty

def gathered (l : Layout n) (mix : Fin n → K) (g : Fin l.groups) (p : ℕ) : Slot a :=
  get (vec n (widen mix)) (rows l g p)

def term (c : Vectors.Claim w) (u : Vectors.Authentication) (mix : Scales (w.val+1) K)
    (g : Fin c.layout.groups) (pos : ℕ) :=
  ∑ k : Fin (c.layout.width g), mix (c.layout.index ⟨g,k⟩) * algebraMap Goldilocks K
    (baseValue ((Vectors.base c u g).symbols[c.layout.width g * pos + k.val]?.getD 0))

theorem score_eq (a : Setup) (mix : Scales (w.val+1) K) (g : Fin c.layout.groups) :
    score (a := a) (Vectors.base c u g) (c.layout.width g) (gathered c.layout mix g) =
      term c u mix g := by
  funext p
  unfold score term
  refine Finset.sum_congr rfl ?_
  intro k _
  change elem (get (a := a) (vec _ _) (rows _ _ k.val)) * _ = _
  rw [rows,selected]
  rfl

def total (c : Vectors.Claim w) (u : Vectors.Authentication) (mix : Scales (w.val+1) K)
    (count pos : ℕ) := ∑ g : Fin c.layout.groups,
      if g.val < count then term c u mix g pos else 0

theorem empty (mix : Scales (w.val+1) K) : total c u mix 0 = (fun _ => 0) := by
  funext p
  simp [total]

theorem add (mix : Scales (w.val+1) K) (g : Fin c.layout.groups) :
    total c u mix (g.val+1) = (fun p => total c u mix g.val p + term c u mix g p) := by
  funext p
  unfold total
  have delta : term c u mix g p = ∑ d : Fin c.layout.groups, if d = g then term c u mix d p else 0 := by
    simp
  rw [delta]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : i = g
  · subst i; simp
  have ne : i.val ≠ g.val := fun e => h (Fin.ext e)
  simp [h,show (i.val < g.val + 1) ↔ i.val < g.val by omega]

theorem all (mix : Scales (w.val+1) K) (ids : (P a j).Draws) (x : (P a j).Col) :
    total c u mix c.layout.groups ((Wire.positions ids).idxOf x.val) =
      c.layout.observe (i := j) (Vectors.base c u) ids mix x := by
  simp only [total,Fin.isLt,↓reduceIte,term,Layout.observe,Layout.combine,unpack]
  rfl

end Accumulate

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
