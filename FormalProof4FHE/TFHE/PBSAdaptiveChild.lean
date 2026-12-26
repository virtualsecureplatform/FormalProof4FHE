module
public import FormalProof4FHE.TFHE.PBSAdaptiveSwitch
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

variable (s : Setup stock) (t : Twiddles) (R : RingTape) (c : Child) (p : Prefix)
  (W : SwitchMasks) (r : RowWords)

def child := trial (withRing s R) t r (input (withRing s R) c p) W

theorem extract_child :
    out (withRing s R) c p t r W = extractCipher ((child s t R c p W r).state R stock.n) := by
  rw [out,nand_eq, Native.accumulator_eq _ _ admissible (by decide +kernel) (by decide +kernel),
    ← (t.library stock).accumulator_eq _ admissible (accuracy t) Projected.allowance,
    Numerical.accumulator_eq]
  rfl

theorem state_congr (f g : Trial) (hl : f.lut = g.lut) (hc : cell f = cell g)
    (step : ∀ i old w, f.step i old w = g.step i old w) : f.state R stock.n = g.state R stock.n := by
  suffices ∀ n, n ≤ stock.n → f.state R n = g.state R n from this _ le_rfl
  intro n
  induction n with
  | zero => intro _; rw [Trial.state_zero,Trial.state_zero]; exact start_eq f g hl hc
  | succ n ih =>
    intro hn
    let i : RoundIdx := ⟨n,hn⟩
    refine (f.state_step R i).trans (Eq.trans ?_ (g.state_step R i).symm)
    have hi : f.state R i.val = g.state R i.val := ih (by omega)
    rw [hi]
    exact step i _ _

theorem same_child (u v : RowWords)
    (hc : cell (child s t R c p W (blend r u)) = cell (child s t R c p W (blend r v))) :
    out (withRing s R) c p t (blend r u) W = out (withRing s R) c p t (blend r v) W := by
  rw [extract_child,extract_child]
  apply congrArg extractCipher
  refine state_congr R _ _ rfl hc ?_
  intro i old w
  let a := child s t R c p W (blend r u)
  let b := child s t R c p W (blend r v)
  have hm : a.addr.mask = b.addr.mask := by
    unfold a b child trial Trial.addr
    exact (fixed_mask a.s a.center a.x).trans (fixed_mask b.s b.center b.x).symm
  refine (advance_eq s t (blend r u) a.addr b.addr hm rfl i old w).trans ?_
  rfl

variable (a b : Child) (reuse : Bool) (w : Draw3)
abbrev PairIndex := Fin 2048 × Fin 2048

def cells (u : RowWords) : PairIndex :=
  (cell (child s t R a w.1 w.2.2 (blend r u)),cell (child s t R b w.2.1 w.2.2 (blend r u)))

theorem same_parent (u v : RowWords)
    (h : cells s t R r a b w u = cells s t R r a b w v) :
    parent (withRing s R) t (blend r u) a b reuse w =
    parent (withRing s R) t (blend r v) a b reuse w := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [cells] at h₁ h₂
  have ha := same_child s t R a w.1 w.2.2 r u v h₁
  have hb := same_child s t R b w.2.1 w.2.2 r u v h₂
  simp only [parent,pair,ha,hb]

end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
