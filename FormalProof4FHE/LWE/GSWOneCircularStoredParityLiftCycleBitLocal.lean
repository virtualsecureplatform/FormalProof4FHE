import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitParity

/-! # Uniform bounds on all small word tests -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

local notation "μ" => path (direction k) (duration.eval k)
variable (i : Fin (dimension k)) (idx : ∀ j, Fin (dimension j)) (O : ∀ j, ViewObserver j)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)

variable (m : ℕ)
local notation "Arr" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable (r : ℕ)
local notation "X" => Sample k
local notation "Y" => Edges k
local notation "𝒯" => target k
local notation "LeftFn" => Sample k → Edges k → Fin r → ℝ
local notation "RightFn" => Edges k → Fin r → ℝ

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (f : Guess k) (S : Finset (Fin (dimension k)))


variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (P : Polynomial ℕ) (hm : ∀ j, BitFeatures j (P.eval j) (F j)) (d : ℕ)

include hl hf hm in
theorem local_word (sets : ∀ j, Finset (Fin (dimension j))) (hd : ∀ j, (sets j).card ≤ d)
    (u t : ∀ j, ↥(sets j) → Bool) :
    negligible (fun j ↦ ENNReal.ofReal |wordBias j (F j) (sets j) (u j) (t j)|) := by
  let o := fun j ↦ agree j (F j) (sets j) (u j)
  have hs : Small o (size * (B+1+1)) := by
    intro j
    simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,size_eq]
    exact agree_size _ _ _ _ _ (hf j)
  have ha : ∀ j, Shared j (o j) (((P+1)^d + 1 : Polynomial ℕ).eval j) := by
    intro j
    rw [Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one]
    refine widen _ _ (agree_features _ _ _ _ (hm j) _ _ rfl) (Nat.add_le_add_right ?_ _)
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (hd j))
  let g := fun j (y : Batch j) ↦ |Leakage.gap j
    (StoredParity.signal (native j) (publicSamples j)) (fun x ↦ readout j (o j) (x+y))|
  choose w _ hw using fun j ↦ Finset.exists_max_image Finset.univ (g j) Finset.univ_nonempty
  refine negligible_of_le ?_ (shared_gap o hl _ hs _ ha w)
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [wordBias,isolate_word]
  exact bounded _ _ (fun a ↦ hw j (offset j (sets j) (t j) a) (Finset.mem_univ _))

theorem max_words :
    ∃ (a : Finset I) (u t : ↥a → Bool), a.card ≤ d ∧
    ∀ s : Finset I, s.card ≤ d → ∀ v w,
      |wordBias k f s v w| ≤ |wordBias k f a u t| := by
  choose t _ ht using fun (s : Finset I) (v : ↥s → Bool) ↦
    Finset.exists_max_image Finset.univ (fun w ↦ |wordBias k f s v w|) Finset.univ_nonempty
  choose u _ hu using fun s ↦ Finset.exists_max_image Finset.univ
    (fun v ↦ |wordBias k f s v (t s v)|) Finset.univ_nonempty
  let L := Finset.univ.filter (fun s : Finset I ↦ s.card ≤ d)
  obtain ⟨a,ha,he⟩ := Finset.exists_max_image L (fun s ↦ |wordBias k f s (u s) (t s (u s))|)
    (show L.Nonempty from ⟨∅,by simp [L]⟩)
  exact ⟨a,u a,t a (u a),(Finset.mem_filter.mp ha).2, fun s hs v w ↦
    (ht s v w (Finset.mem_univ _)).trans ((hu s v (Finset.mem_univ _)).trans
      (he s (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)))⟩

include hl hf hm in
theorem local_parity :
    ∃ g : ℕ → ℝ, (∀ j, 0 ≤ g j) ∧ negligible (fun j ↦ ENNReal.ofReal (g j)) ∧
      ∀ j (s : Finset (Fin (dimension j))), s.Nonempty → s.card ≤ d →
        |expectation (target j) (errChar j (F j) s)| ≤ g j := by
  choose a u t ha he using fun j ↦ max_words j (F j) d
  have ht := local_word hl B F hf P hm d a ha u t
  let C' : Polynomial ℕ := Polynomial.C (2^d)
  refine ⟨_,?_,scaled C' (scaled C' ht),?_⟩
  · intro j
    positivity
  intro j s hs hd
  simp only [C',Polynomial.eval_C,Nat.cast_pow,Nat.cast_ofNat]
  refine (parity_bound j _ _ hs _ (he j s hd)).trans ?_
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd
  gcongr

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
