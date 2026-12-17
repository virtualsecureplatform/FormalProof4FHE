import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackSplit

/-! # Circuit cost of combining two affine models -/

namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Split.Cost
open Prediction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Builds Signals bank)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit renaming combine → gate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => Circuit.wires k
local notation "V" => View k
local notation "Index" => Option (Option (Fin (dimension k)))
local notation "Family" => View k → Map (dimension k)


open Eliminate.Compile (pool seed input work)


variable (p : Plan k) (h u : Guess k) {P U Q : Polynomial ℕ}
  (hh : ∀ i, Builds (Circuit.wires k) {fun v ↦ h v i} (P.eval k))
  (hu : ∀ i, Builds (Circuit.wires k) {fun v ↦ u v i} (U.eval k))
  (D : Finset (Secret k)) (hd : D.card ≤ Q.eval k)

def sumGuess (v : View k) : Secret k := ParitySpace.plus (h v) (u v)

include hh hu in
theorem sumSize (l : Fin N) :
    Builds S {fun v ↦ sumGuess k h u v l} ((P+U+1).eval k) := by
  simp only [sumGuess,ParitySpace.plus,mix,origin,Bool.xor_false,Polynomial.eval_add,
    Polynomial.eval_one]
  exact gate (hh l) (hu l) (· ^^ ·)

noncomputable def price (P U Q : Polynomial ℕ) :=
  let w := Gates.budget U 1
  let l := w + size * (0+(w+w+1)+1+1)
  let v := l + l + 1 + w + 1
  (ParitySpace.Cost.price P Q + 0 + 1) + (v + 0 + 1) + 1

noncomputable def budget (P U Q : Polynomial ℕ) :=
  let t := price P U Q
  size * (size * ((size+1+1) * size * ((t+0+1+(t+0+1)+1+(t+0+1)+1)+(0+0+1)+1+0+1)))

include hh hu hd

theorem error (a z x : Secret k) (R : Family) (d : Index) (l : Fin N) :
    Builds (pool k x R)
      {fun v ↦ err (model (step k p h v) (step k p u v) D a z) l (R v (seed k x d))}
      ((price P U Q).eval k + 0 + 1) := by
  have h₁ := ParitySpace.Cost.error k p h hh D hd x R d a l
  have h₂ := Interpolation.Cost.error k p u hu x z R d l
  have he := gate (gate h₁ h₂ (· ^^ ·)) (input k x R d l) (· ^^ ·)
  simp only [price,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_zero,
    Polynomial.eval_one,size_eq,Gates.eval,one_mul]
  convert he using 2
  funext v
  simp [err,model,join,ParitySpace.plus,mix,origin,Bool.xor_left_comm,Bool.xor_comm]
  rfl

noncomputable def generator (a z : Secret k) : Family :=
  fun v ↦ solve (model (step k p h v) (step k p u v) D a z)

theorem small (a z : Secret k) :
    Sampler.Gates.Small k (generator k p h u D a z) (budget P U Q) := by
  intro x l
  simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_zero,size_eq]
  exact Compile.project k x (fun v ↦ model (step k p h v) (step k p u v) D a z)
    (error k p h u hh hu D hd a z x) l

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Split.Cost
