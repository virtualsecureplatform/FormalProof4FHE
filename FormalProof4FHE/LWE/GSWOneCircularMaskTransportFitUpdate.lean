import FormalProof4FHE.LWE.GSWOneCircularMaskTransportFit

/-! # Computing the fitted update without the hidden bits or extra errors -/

open Matrix
open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Layer.Fit
open Restriction Prediction GSWSelfKey GSWSampling Tangent.Clique

variable {n q d : ℕ} [NeZero q]
  (g : GSWGadget.Parameters q) (p : ℕ) (e : Block.Pool.LayoutAt d n)
  (z : Outside g p d n) (H : Update q d (errorCount g n p)) (w : Fin (d+1))
local notation "M" => errorCount g n p
local notation "A₀" => Masks q d (errorCount g n p)
local notation "V" => (Fin (errorCount g n p) → ZMod q)
local notation "B" => anchor w

def Silent : Prop :=
  ∀ j ∈ H.source, ∀ S, Direct.signal g p (join e Bool (bits S,z.1)) ∅ j = 0

def adjustment (A : A₀) : Raw g p d n :=
  (fun i j ↦ coeff (phaseError g p e z H A j) B i,
    fun j ↦ -intercept (phaseError g p e z H A j) B)

theorem reads (A A' : A₀) (h : ∀ j ∈ H.source, ∀ i, A i j = A' i j) :
    adjustment g p e z H w A = adjustment g p e z H w A' := by
  have he : phaseError g p e z H A = phaseError g p e z H A' := by
    funext j S
    have hs : H.shift (Update.sample (bits S) 0 A) = H.shift (Update.sample (bits S) 0 A') := by
      apply H.reads
      intro k hk
      refine ⟨h k hk, ?_⟩
      simp only [Update.sample, add_zero, vecMul, dotProduct, h k hk]
    simp only [phaseError, Update.signal, hs]
  rw [adjustment, adjustment, he]

theorem silent_error (h : Silent g p e z H) (A : A₀) (j : Fin M) (hj : j ∈ H.source) :
    phaseError g p e z H A j = fun _ ↦ 0 := by
  funext S
  obtain ⟨h1,h2⟩ := H.keeps (Update.sample (bits S) 0 A) j hj
  simp [phaseError, h j hj, Update.signal, vecMul, dotProduct, h1,h2]

def fitted (h : Silent g p e z H) : Update q d M where
  source := H.source
  shift X := H.shift X - adjustment g p e z H w X.1
  reads X Y ha := by
    rw [H.reads X Y ha, reads g p e z H w X.1 Y.1 (fun j hj ↦ (ha j hj).1)]
  keeps X j hj := by
    obtain ⟨h1,h2⟩ := H.keeps X j hj
    constructor
    · intro i
      change (H.shift X).1 i j - coeff (phaseError g p e z H X.1 j) B i = 0
      rw [h1, silent_error g p e z H h X.1 j hj, zero_coeff, sub_zero]
    · change (H.shift X).2 j - -intercept (phaseError g p e z H X.1 j) B = 0
      rw [h2, silent_error g p e z H h X.1 j hj, zero_intercept, neg_zero, sub_zero]

variable (h : Silent g p e z H)
local notation "J" => fitted g p e z H w h

theorem signal (A : A₀) (a : Bits d) (f : V) (j : Fin M) :
    (J).signal a f A j = H.signal a f A j -
      vecMul (binaryEmbed a) (adjustment g p e z H w A).1 j -
      intercept (phaseError g p e z H A j) B := by
  simp only [Update.signal, fitted, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    Update.sample, adjustment]
  have hv := congrFun (Matrix.vecMul_sub (H.shift (Update.sample a f A)).1
    (adjustment g p e z H w A).1 (binaryEmbed a)) j
  simp only [Pi.sub_apply, Update.sample, adjustment] at hv
  rw [hv]
  abel

theorem displacement (A : A₀) (a : Bits d) (f : V) :
    (J).offset a f A = H.offset a f A := by
  funext j
  simp only [Update.offset, Pi.add_apply, Pi.sub_apply, signal]
  abel

theorem small {E K : ℕ} (hs : H.Small E K) : (J).Small E K := by
  intro a f hf A j
  rw [displacement]
  exact hs a f hf A j

theorem degree (hq : DegreeTwo H) : DegreeTwo J := by
  intro A j
  simp only [signal]
  exact ((hq A j).sub (linearMask _ _).quad).sub (const _).quad

theorem error (A : A₀) (j : Fin M) :
    phaseError g p e z J A j = residual (phaseError g p e z H A j) B := by
  funext S
  have he : vecMul (binaryEmbed (bits S)) (adjustment g p e z H w A).1 j =
      ∑ i ∈ S, coeff (phaseError g p e z H A j) B i := by
    simp [vecMul, dotProduct, bits, binaryEmbed, adjustment, ite_mul]
  rw [phaseError, signal, he]
  unfold residual
  change _ = H.signal (bits S) 0 A j - Direct.signal g p (join e Bool (bits S,z.1)) ∅ j -
    _ - _
  abel

theorem pass (hq : DegreeTwo H) (A : A₀) (L : ℕ)
    (hp : ∀ j, Pairs (phaseError g p e z H A j) (L / 12)) :
    Pass g p e z J w L A := by
  intro j
  rw [error]
  have hc := of_pairs _ _ ((hq A j).sub (target g p e z.1 j)) (hp j)
  intro S hs hd
  exact (local_bound _ B _ hc S hs hd).trans (by omega)

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Layer.Fit
