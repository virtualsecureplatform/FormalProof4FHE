module
public import FormalProof4FHE.TFHE.PBSBranchGap
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Branch
open Double Triple.Dormant Fiber Slide

variable (s : Setup stock) (t : Twiddles) (a b : Tree) (i j : Bool)
  (reuse : Bool) (d : ℕ) (w : Sample)
local notation "S" => withRing s (Prod.fst w)
local notation "R" => (Prod.fst w)
local notation "r" => (Prod.snd (Prod.snd w))
local notation "W" => (Prod.fst (Prod.snd w))
local notation "B" => second reuse a b
local notation "moves" => Stride.Shiftable (record S t r a B W)
local notation "nearby" => inWindow s t R r a B i j W
local notation "big" => Stride.large S t r a B W
local notation "roots" => FourStep.allowed4 s t R r a b reuse W
local notation "excess" => exceeds s (query S t r a B W) (FourStep.budget stock) r

theorem allow (u v : List Cipher) (h : permits u v) : FourStep.permitted u v := by
  cases v with
  | nil => exact trivial
  | cons c cs => exact Stride.of_free _ h

theorem both (h : allowed s t R r a b reuse W) : roots :=
  ⟨allow _ _ h.1,h.2.imp_right (allow _ _)⟩

theorem reject (h : gap s t a b i j reuse d w) : ¬ FourStep.tests s t a b i j reuse R r W := by
  rintro ⟨hm,hv⟩
  rcases h.2 with hn | hn | ⟨hn,_,_,hl⟩
  · exact hn.2.1 hm
  · exact hn.2.2 hm
  exact hl (hv.resolve_left hn)

theorem reject_old (h : gap s t a b i j reuse d w) : ¬ tested s t R r a b i j W reuse := by
  rintro (⟨hf,ht⟩|⟨ha,hn,hl⟩)
  · exact reject s t a b i j reuse d w h ⟨Stride.of_free _ hf,ht.imp_right (both s t a b reuse w)⟩
  rcases h.2 with he | he | he
  · exact hn he.1
  · have hm := low_mid S t r (query S t r a B W) W hl
    exact he.2.1 (hm.trans (by norm_num))
  exact he.2.2.2 (both s t a b reuse w ha)

end Circuit.Branch
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
