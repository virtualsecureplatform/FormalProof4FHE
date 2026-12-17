import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeSpan

/-! # Recovering every power of a response score on a successful draw -/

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


open Affine.Digits
local notation "src" => Correction.source k
local notation "blind" => ($ᵗ Secret k)
variable (plan : Feedback.Plan k)

variable (A : Menu k)

noncomputable def scoreAt (a : Batch k) (t : Secret k) :=
  overlap k (answer k f plan a t) t

def hitModel (x : X) :=
  answer k f plan x.2 x.1 = x.1 ∧ SupportedBy k A (scoreAt k f plan x.2)

theorem capture_menu (l d : ℕ) (ha : ∀ a ∈ A, a.card ≤ l) :
    ∃ (m' : ℕ) (w : Fin m' → Secret k → Secret k → ℝ),
      m' ≤ A.card^d ∧ (∀ i t, LocalSign k (w i t) (d*l)) ∧ Contractive k m' w ∧
      Captures k m' f plan w d (hitModel k f plan A) := by
  let C := iterMenu k A d
  let e : Fin C.card ≃ ↥C := Fintype.equivOfCardEq (by simp)
  let freq := fun i ↦ (e i).val
  have hi : Function.Injective freq := fun _ _ h ↦ e.injective (Subtype.ext h)
  have hu (a : Finset I) (h : a ∈ C) : ∃ i, freq i = a :=
    ⟨e.symm ⟨a,h⟩,by simp [freq]⟩
  refine ⟨C.card,kernelTerm k C.card freq,iter_size _ _ _,
    term_local k _ freq _ (fun i ↦ iter_width k A l ha d _ (e i).property),
    wave_contractive k _ _ hi,?_⟩
  intro x hx
  obtain ⟨h,hs⟩ := hx
  have he : applyProbe k C.card (kernelTerm k C.card freq) (probePower k f plan d x.2) =
      probePower k f plan d x.2 :=
    support_fix k _ C freq hi hu (support_pow _ _ hs d)
  have hm : probePower k f plan d x.2 x.1 = (N:ℝ)^d := by
    simp [probePower,h,overlap,matchSign]
  rw [probeValue,he,hm]
  nlinarith [sq_nonneg ((N:ℝ)^d)]

variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (plans : ∀ j, Feedback.Plan j) (menus : ∀ j, Menu j)

def Admissible : Prop :=
  ∃ P : Polynomial ℕ, ∀ j, ∃ l : ℕ, (menus j).card ≤ P.eval j ∧
    2^l ≤ P.eval j ∧ ∀ a ∈ menus j, a.card ≤ l

theorem menu_filtered (h : Admissible menus) :
    Filtered F plans (fun j ↦ hitModel j (F j) (plans j) (menus j)) := by
  obtain ⟨P,hp⟩ := h
  intro d
  refine ⟨P^d,?_⟩
  intro j
  obtain ⟨l,hm,hl',ha⟩ := hp j
  obtain ⟨m',w,hs,hc,he,hg⟩ := capture_menu j (F j) (plans j) (menus j) l d ha
  rw [Polynomial.eval_pow]
  refine ⟨m',d*l,w,hs.trans (Nat.pow_le_pow_left hm d),?_,hc,he,hg⟩
  rw [mul_comm d l,pow_mul]
  exact Nat.pow_le_pow_left hl' d

include hl hf in
theorem menu_secure (h : Admissible menus) :
    negligible (fun j ↦ ENNReal.ofReal
      (portion j (hitModel j (F j) (plans j) (menus j)))) :=
  filtered_secure hl B F hf plans _ (menu_filtered F plans menus h)

def missedMenu (x : X) :=
  answer k f plan x.2 x.1 = x.1 ∧ ¬SupportedBy k A (scoreAt k f plan x.2)

theorem split_menu :
    wins k f = portion k (hitModel k f plan A) + portion k (missedMenu k f plan A) := by
  let g : ∀ j, Guess j := Function.update (fun _ _ _ ↦ false) k f
  have hu := Feedback.fixed k plan g
  simp only [g,Function.update_self] at hu
  rw [hu,portion,portion,← expectation_add]
  apply congrArg (expectation _)
  funext x
  unfold hitModel missedMenu answer Feedback.center
  split_ifs <;> grind

include hl hf in
theorem missed_iff (h : Admissible menus) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) ↔
    negligible (fun j ↦ ENNReal.ofReal
      (portion j (missedMenu j (F j) (plans j) (menus j)))) := by
  constructor
  · intro hu
    refine negligible_of_le ?_ hu
    intro j
    rw [split_menu j (F j) (plans j) (menus j)]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (portion_pos _ _))
  intro hu
  refine negligible_of_le ?_ (negligible_ofReal_add (menu_secure hl B F hf plans menus h) hu)
  intro j
  rw [split_menu j (F j) (plans j) (menus j)]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
