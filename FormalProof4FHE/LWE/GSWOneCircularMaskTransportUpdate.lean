import FormalProof4FHE.LWE.GSWOneCircularMaskTransportFamily

/-! # Body-dependent corrections with an unchanged uniform mask marginal -/

open OracleComp Matrix
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport
open Restriction Prediction GSWSelfKey GSWSampling Tangent Extrapolate

structure Update (q d m : ℕ) [NeZero q] where
  source : Finset (Fin m)
  shift : BatchTranscript (ZMod q) d m → BatchTranscript (ZMod q) d m
  reads : ∀ X Y, (∀ j ∈ source, (∀ i, X.1 i j = Y.1 i j) ∧ X.2 j = Y.2 j) →
    shift X = shift Y
  keeps : ∀ X j, j ∈ source → (∀ i, (shift X).1 i j = 0) ∧ (shift X).2 j = 0

namespace Update

variable {q d m : ℕ} [NeZero q] (H : Update q d m)
local notation "X₀" => BatchTranscript (ZMod q) d m
local notation "A₀" => Masks q d m
local notation "V" => (Fin m → ZMod q)

theorem plus (X Y : X₀) : H.shift (X + H.shift Y) = H.shift X := by
  apply H.reads
  intro j hj
  obtain ⟨h,k⟩ := H.keeps Y j hj
  exact ⟨fun i ↦ by change X.1 i j + _ = _; rw [h, add_zero],
    by change X.2 j + _ = _; rw [k, add_zero]⟩

theorem minus (X Y : X₀) : H.shift (X - H.shift Y) = H.shift X := by
  have h := H.plus (X - H.shift Y) Y
  rw [sub_add_cancel] at h
  exact h.symm

def perm : Equiv.Perm X₀ where
  toFun X := X - H.shift X
  invFun X := X + H.shift X
  left_inv X := by dsimp only; rw [minus, sub_add_cancel]
  right_inv X := by dsimp only; rw [plus, add_sub_cancel_right]

def sample (a : Bits d) (f : V) (A : A₀) : X₀ := (A, vecMul (binaryEmbed a) A + f)

theorem stable (a : Bits d) (f : V) (A : A₀) (Y : X₀) :
    H.shift (sample a f (A + (H.shift Y).1)) = H.shift (sample a f A) := by
  apply H.reads
  intro j hj
  have h := (H.keeps Y j hj).1
  have he (i : Fin d) : (A + (H.shift Y).1) i j = A i j := by
    change A i j + (H.shift Y).1 i j = _
    rw [h, add_zero]
  refine ⟨he, ?_⟩
  simp only [sample, Pi.add_apply, vecMul, dotProduct, he]

def reindex (a : Bits d) (f : V) : Equiv.Perm A₀ where
  toFun A := A + (H.shift (sample a f A)).1
  invFun A := A - (H.shift (sample a f A)).1
  left_inv A := by dsimp only; rw [stable, add_sub_cancel_right]
  right_inv A := by
    dsimp only
    have h := H.stable a f (A - (H.shift (sample a f A)).1) (sample a f A)
    rw [sub_add_cancel] at h
    rw [← h, sub_add_cancel]

def signal (a : Bits d) (f : V) (A : A₀) :=
  let Y := H.shift (sample a f A)
  vecMul (binaryEmbed a) Y.1 - Y.2

theorem transform (a : Bits d) (f : V) (A : A₀) :
    H.perm (sample a f (H.reindex a f A)) =
      (A, vecMul (binaryEmbed a) A + H.signal a f A + f) := by
  change sample a f (A + (H.shift (sample a f A)).1) -
    H.shift (sample a f (A + (H.shift (sample a f A)).1)) = _
  rw [stable]
  apply Prod.ext
  · exact add_sub_cancel_right _ _
  change vecMul (binaryEmbed a) (A + (H.shift (sample a f A)).1) + f -
    (H.shift (sample a f A)).2 = _
  rw [vecMul_add]
  dsimp only [signal]
  rw [add_sub_right_comm, add_sub_assoc]

theorem law {α : Type} (χ : ProbComp (ZMod q)) (a : Bits d) (T : X₀ → ProbComp α) :
    evalDist (Twin.fixed χ m a >>= T ∘ H.perm) =
      evalDist (do
        let f ← ProbComp.sampleIID m χ
        let A ← $ᵗ A₀
        T (A, vecMul (binaryEmbed a) A + H.signal a f A + f)) := by
  simp only [Twin.fixed, bind_assoc, pure_bind, Function.comp_apply]
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun f ↦ ?_
  change evalDist (($ᵗ A₀) >>= fun A ↦ T (H.perm (sample a f A))) = _
  rw [← evalDist_bind_bijective_uniform_cross (H.reindex a f) (H.reindex a f).bijective]
  simp only [transform]

/-- Use a source body in one hidden mask row of another column. -/
def copyBody (i : Fin d) (u v : Fin m) (hu : u ≠ v) : Update q d m where
  source := {u}
  shift X := (fun j k ↦ if j = i ∧ k = v then X.2 u else 0, 0)
  reads X Y h := by rw [(h u (Finset.mem_singleton_self _)).2]
  keeps X j hj := by
    obtain rfl := Finset.mem_singleton.mp hj
    simp [hu]

theorem copy_signal (i : Fin d) (u v : Fin m) (hu : u ≠ v)
    (a : Bits d) (f : V) (A : A₀) (j : Fin m) :
    (copyBody i u v hu).signal a f A j =
      if j = v then binaryEmbed a i * (vecMul (binaryEmbed a) A u + f u) else 0 := by
  by_cases h : j = v <;>
    simp [signal, copyBody, sample, h, vecMul, dotProduct, mul_ite]

end Update

variable {q d n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p) (e : Block.Pool.LayoutAt d n)

def updatePlan (H : Outside g p d n → Update q d (errorCount g n p)) : Plan g p d n :=
  fun z ↦ (H z).perm

theorem update_law (H : Outside g p d n → Update q d (errorCount g n p))
    (z : Outside g p d n) (a : Bits d) :
    evalDist (Twin.fixed χ (errorCount g n p) a >>= move g p D e z (updatePlan g p H z)) =
      evalDist (do
        let f ← ProbComp.sampleIID (errorCount g n p) χ
        let A ← $ᵗ Masks q d (errorCount g n p)
        observe g p D e z (A, vecMul (binaryEmbed a) A + (H z).signal a f A + f)) :=
  (H z).law χ a (observe g p D e z)


end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport
