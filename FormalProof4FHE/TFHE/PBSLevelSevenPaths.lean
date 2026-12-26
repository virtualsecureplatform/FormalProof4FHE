module
public import FormalProof4FHE.TFHE.PBSOrderBandTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSeven
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Letters (Alphabet)
open ShuffleSum (fibres disp preimage)

abbrev C := Fin 128
abbrev Pos := C × C

def mark (a : C) (i : Alphabet) : Pos :=
  match i.val with
  | 0 => (0,a)
  | 1 => (a,0)
  | 2 => (0,0)
  | _ => (-a,0)

theorem flip (a : C) (i : Alphabet) : mark (-a) i = -mark a i := by
  fin_cases i <;> simp [mark]

def paths : List C → Pos → ℕ
  | [], z => if z = 0 then 1 else 0
  | a::L, z => ∑ i, paths L (z - mark a i)

theorem counts {n : ℕ} (V : Fin n → C) (z : Pos) :
    (preimage (mark ∘ V) z).card = paths (List.ofFn V) z := by
  induction n generalizing z with
  | zero =>
    by_cases h : z = 0
    · simp [h,preimage,disp,paths]
    simp [h,Ne.symm h,preimage,disp,paths]
  | succ n ih =>
    have he : mark ∘ V = Fin.cons (mark (V 0)) (fun i : Fin n => mark (V i.succ)) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [he,ShuffleSum.counts,List.ofFn_succ,paths]
    exact Finset.sum_congr rfl fun i _ => ih (fun j => V j.succ) _

theorem bound {n M : ℕ} (V : Fin n → C) (h : ∀ z, paths (List.ofFn V) z ≤ M) :
    fibres (mark ∘ V) M := fun z => (counts V z).trans_le (h z)

def point (a : C) : Z := ⟨512*a.val,by omega⟩
def odd (a : C) := a.val % 2 = 1

theorem coords (a b : C) : point (a+b) = point a + point b :=
  (by decide +kernel : ∀ a b : C, point (a+b) = point a + point b) a b

theorem inject : Function.Injective point := by
  intro a b h
  have hh : 512*a.val = 512*b.val := congrArg Fin.val h
  exact Fin.ext (by omega)

theorem undo (a : C) (h : odd a) : ∃ b : C, a*b = 1 :=
  (by decide +kernel : ∀ a : C, a.val % 2 = 1 → ∃ b : C, a*b = 1) a h

def lift (a : C) : Pos →+ Letters.WordPair where
  toFun v := (point (a*v.1), point (a*v.2))
  map_zero' := by simp [show point 0 = 0 from rfl]
  map_add' x y := by ext <;> simp [mul_add,coords]

theorem faithful (a : C) (ha : odd a) : Function.Injective (lift a) := by
  obtain ⟨b,hb⟩ := undo a ha
  have hi : Function.Injective (fun i => point (a*i)) := by
    intro x y h
    have he : a*x = a*y := inject h
    rw [←one_mul x,←one_mul y,←hb,mul_comm a b,mul_assoc,mul_assoc,he]
  intro x y h
  exact Prod.ext (hi (congrArg Prod.fst h)) (hi (congrArg Prod.snd h))

theorem turn (a b : C) (i : Alphabet) :
    Letters.letter (point (a*b)) i = lift a (mark b i) :=
  (by decide +kernel :
    ∀ a b : C, ∀ i : Alphabet, Letters.letter (point (a*b)) i = lift a (mark b i)) a b i

def input {r : ℕ} (W : Fin r → C) (a : C) (i : Fin r) : Z := point (a * W i)

theorem transfer {r M : ℕ} (W : Fin r → C) (a : C) (ha : odd a) (hf : fibres (mark ∘ W) M) :
    fibres (Letters.letter ∘ input W a) M := by
  have he (t : Fin r → Alphabet) :
      disp (Letters.letter ∘ input W a) t = lift a (disp (mark ∘ W) t) := by
    simp only [disp,Function.comp_apply,input,turn,map_sum]
  exact ShuffleSum.compress _ _ hf fun x y h =>
    faithful a ha (((he x).symm.trans h).trans (he y))

theorem list_input (a : C) (L : List C) :
    List.ofFn (input L.get a) = L.map (fun b => point (a*b)) := by
  have he := List.map_ofFn (g := fun b => point (a*b)) (f := L.get)
  rw [List.ofFn_get] at he
  exact he.symm
end Circuit.LevelSeven
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
