module
public import FormalProof4FHE.TFHE.PBSHybridRead
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
local notation "ν" => inputLaw rows (n+1)
local notation "μ" => Merge.keys rows

def basic (a : Merge.Key) : Response.Fixed := (a.1,a.2.1,a.2.2.2)

def picked (os : List Op) (i : ℕ) (z : Frame) (a : Merge.Key) (m : Inputs (n+1)) : Cipher :=
  if i < os.length then Merge.result t a z else Circuit.inputs bits a.1 m (i-os.length)

def event (os : List Op) (o : Op) (z y : Frame) (a : Merge.Key) (m : Inputs (n+1)) :=
  localEvent t d (basic a) (required d os o.1) (required d os o.2)
    (logic (source bits) os o.1) (logic (source bits) os o.2)
    (picked t bits os o.1 z a m) (picked t bits os o.2 (second o z y) a m) a.2.2.1

def price (os : List Op) (o : Op) (z y : Frame) :=
  ((μ).prod ν).real {w | event t d bits os o z y w.1 w.2}

def test (os : List Op) (o : Op) (z y : Frame) (x : Base n) :=
  chance t d x.1 bits os o (represent t x.1 (input bits x) os o.1 z)
      (represent t x.1 (input bits x) os o.2 (second o z y))

theorem price_eq (os : List Op) (o : Op) (z y : Frame) :
    mean rows (test t d bits os o z y) = price t d bits rows os o z y := by
  rw [price,←(distribution rows n).measureReal_eq
    (p := fun w => event t d bits os o z y w.1 w.2) ((Set.to_countable _).measurableSet)]
  let f := fun (x : Base n) (W : SwitchMasks) => event t d bits os o z y (attach x.1 W) x.2
  change _ = ((base rows n).prod (uniform SwitchMasks)).real {w | f w.1 w.2}
  rw [Merge.split _ _ f]
  simp only [mean,uniform_mean]
  rfl

def average (os : List Op) (o : Op) :=
  𝔼 z, 𝔼 y, price t d bits rows os o z y

theorem average_eq (os : List Op) (o : Op) :
    mean rows (fun x : Base n => 𝔼 z, 𝔼 y, test t d bits os o z y x) =
      average t d bits rows os o := by
  rw [mean_expect rows (fun z x => 𝔼 y, test t d bits os o z y x)]
  unfold average
  apply Finset.expect_congr rfl
  intro z _
  rw [mean_expect rows (test t d bits os o z)]
  exact Finset.expect_congr rfl fun _ _ => price_eq t d bits rows os o _ _
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
