import FormalProof4FHE.LWE.GSWOneCircularNativeShiftTranslation

/-! # Fresh GSW security with polynomial-size preprocessing of stored words -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeShift
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

section

open BooleanRestriction (Formula gates gateBound gate_eval or_bank bitValue)
variable {n m B d : ℕ} {X : Type} {S T : Signals X}

theorem preserves (x y : X) (h : Builds S T B)
    (he : ∀ s ∈ S, s x = s y) : ∀ f ∈ T, f x = f y := by
  induction h with
  | wires hw => exact fun _ hf ↦ he _ (hw hf)
  | constant => rintro _ rfl; rfl
  | gate ha hb g =>
    rintro _ rfl
    exact congrArg₂ g (he _ ha) (he _ hb)
  | parallel _ _ ih jh =>
    intro f hf
    rcases hf with h|h
    · exact ih he _ h
    · exact jh he _ h
  | series _ _ ih jh => exact jh (ih he)
  | budget _ _ ih => exact ih he

theorem widen (h : Builds S T B) {V : Signals X} (hV : S ⊆ V) :
    Builds V T B := by
  simpa using Builds.series (Builds.wires hV) h

theorem build_formula {f : Bits n → Bool} (h : Formula m d f) (e : X → Bits n)
    (he : ∀ i, Builds S {fun x ↦ e x i} B) (a : Bool → Bool) :
    Builds S {fun x ↦ a (f (e x))} (gates m d * (B+1)) := by
  induction h generalizing a with
  | @input d f hl =>
    have hc := Nat.le_mul_of_pos_left (B+1) (BooleanRestriction.gates_pos m d)
    apply Builds.budget _ hc
    cases hl with
    | const => exact Builds.budget (.constant _ _) (Nat.zero_le _)
    | bit i b =>
      exact Builds.series (he i) (Builds.gate (Set.mem_singleton _)
        (Set.mem_singleton _) (fun x _ ↦ a (b x)))
  | neg _ ih => exact ih (fun b ↦ a (!b))
  | @any d u hu f _ ih =>
    have hb := or_bank (fun i x ↦ f i (e x)) (fun i ↦ ih i id)
    refine Builds.budget (Builds.series hb
      (Builds.gate (Set.mem_singleton _) (Set.mem_singleton _) (fun b _ ↦ a b))) ?_
    rw [gates,add_mul,one_mul,mul_assoc,add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul hu (Nat.add_le_add_left (by omega) _)) (by omega)

theorem build_observer {D : X → ProbComp Bool} (h : BooleanRestriction.Observer T m d D)
    (hf : ∀ f ∈ T, Builds S {f} B) :
    Mixture S D (gates m d * (B+1)) := by
  obtain ⟨I,hI,p,n,e,f,hp,ht,he,hg,ha⟩ := h
  refine ⟨I,hI,p,fun i x ↦ f i (e x),hp,ht,
    fun i ↦ build_formula (hg i) e (fun j ↦ hf _ (he j)) id,?_⟩
  intro x
  rw [ha]
  apply Finset.sum_congr rfl
  intro i _
  cases h : f i (e x) <;> simp [Sketch.accept,bitValue,h]

noncomputable def layers (P Q : Polynomial ℕ) (d : ℕ) := gateBound P d * (Q+1)

theorem layers_eval (P Q : Polynomial ℕ) (d k : ℕ) :
    (layers P Q d).eval k = gates (P.eval k) d * (Q.eval k+1) := by simp [layers,gate_eval]

end

/-! ## Reading every entry outside the other controls' gadget positions -/

section

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "O" => StoredParity.Circuit.View k
local notation "loadView" => unpack (native k) (publicSamples k) (n := N)
local notation "W" => width k

def owner (c : Fin M) : Option (Fin N) :=
  Fin.addCases (motive := fun _ ↦ Option (Fin N)) (m := pub)
    (n := N*((N+1)*(native k).levels)) (fun _ ↦ none)
    (fun l ↦ some (selfKeyPosition N (native k).levels l).1) c

def allowed (i : Fin N) (j : Index N M W) :=
  (owner k j.2.1 = none ∨ owner k j.2.1 = some i) ∨
    (jointLayout g N pub).coordinate j.2.1 ≠ j.1

def entry (j : Index N M W) (X : O) := bit j (loadView X)

def available (i : Fin N) : Signals O :=
  { f | ∃ j, allowed k i j ∧ f = entry k j }

theorem available_subset (i : Fin N) : available k i ⊆ S := by
  rintro _ ⟨j,_,rfl⟩
  exact ⟨_,⟨j,rfl⟩,rfl⟩

theorem owner_message (i : Fin N) (s t : Ks) (h : s i = t i) (c : Fin M)
    (hc : owner k c = none ∨ owner k c = some i) :
    jointMessages g (p := pub) s c = jointMessages g (p := pub) t c := by
  revert hc
  refine Fin.addCases (m := pub) (n := N*((N+1)*(native k).levels)) (fun _ ↦ ?_)
    (fun l ↦ ?_) c
  · simp [jointMessages]
  · intro hc
    simp [owner] at hc
    simp [jointMessages,selfKeyMessages,binaryEmbed,hc,h]

theorem entry_eq (X : Obs) (i : Fin N) (s t : Ks) (h : s i = t i)
    (j : Index N M W) (hj : allowed k i j) :
    entry k j (save (X + stamp g pub s)) = entry k j (save (X + stamp g pub t)) := by
  simp only [entry,unpack,readView_storeTranscript]
  rcases j with ⟨_|r,c,b⟩
  · change ((owner k c = none ∨ owner k c = some i) ∨ (jointLayout g N pub).coordinate c ≠
      none) at hj
    have hh : X.2 c + (stamp g pub s).2 c = X.2 c + (stamp g pub t).2 c := by
      rcases hj with h₁|h₂
      · simp [stamp,bodyShift,owner_message k i s t h c h₁]
      · simp [stamp,bodyShift,h₂]
    exact congrArg (fun y ↦ (word W y).getLsbD b) hh
  · change ((owner k c = none ∨ owner k c = some i) ∨ (jointLayout g N pub).coordinate c ≠
      some r) at hj
    have hh : X.1 r c + (stamp g pub s).1 r c = X.1 r c + (stamp g pub t).1 r c := by
      rcases hj with h₁|h₂
      · simp [stamp,maskShift,owner_message k i s t h c h₁]
      · simp [stamp,maskShift,h₂]
    exact congrArg (fun y ↦ (word W y).getLsbD b) hh

end

/-! ## Fresh GSW security with nonlinear preprocessing of stored entries -/

section

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack)
variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "O" => StoredParity.Circuit.View k

open BooleanRestriction (Literal unary)

/-- Each output bit has a polynomial-size circuit. Its value after the shift
may depend on one control bit, chosen separately for each input batch. -/
def unaryFeatures (Z : Bits N → Obs) (B : ℕ) : Signals O :=
  { f | Builds S {f} B ∧ ∀ X : Obs, Literal (fun s ↦ f (save (X + Z s))) }

theorem feature_original (hl : Hard dimension) (D : ∀ i, ViewObserver i) (d : ℕ)
    (P Q : Polynomial ℕ) (Z : ∀ i, Bits (dimension i) → HelperEntropy.Observation i)
    (hz : ∀ i, Correct i (Z i))
    (h : ∀ i, BooleanRestriction.Observer
      (unaryFeatures i (Z i) (Q.eval i)) (P.eval i) d (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  have hs : Small D (layers P Q d) := by
    intro i
    rw [layers_eval]
    exact build_observer (h i) (fun _ hf ↦ hf.1)
  apply bounded_secure hl _ D hs d P
  refine Eventually.of_forall fun i ↦ ⟨Z i,hz i,fun X ↦ ?_⟩
  exact (h i).average
    (fun s ↦ storeTranscript (native i) (n := dimension i) (p := publicSamples i) (X + Z i s))
    (fun _ hf ↦ hf.2 X)

/-- Each feature may process every public sample, all of one control,
and every word outside the gadget positions of the other controls. -/
def features (B : ℕ) : Signals O :=
  { f | ∃ i : Fin N, Builds (available k i) {f} B }

theorem feature_subset (B : ℕ) :
    features k B ⊆ unaryFeatures k (stamp g pub) B := by
  rintro f ⟨i,hf⟩
  refine ⟨widen hf (available_subset k i),fun X ↦ unary _ i (fun s t he ↦ ?_)⟩
  apply preserves _ _ hf _ f (Set.mem_singleton _)
  rintro _ ⟨j,hj,rfl⟩
  exact entry_eq k X i s t he j hj

def Local (D : ∀ i, ViewObserver i) :=
  ∃ (d : ℕ) (P Q : Polynomial ℕ), ∀ i,
    BooleanRestriction.Observer (features i (Q.eval i)) (P.eval i) d (D i)

theorem local_original (hl : Hard dimension) (D : ∀ i, ViewObserver i) (h : Local D) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨d,P,Q,hP⟩ := h
  apply feature_original hl D d P Q (fun i ↦ stamp (native i) (publicSamples i)) message_correct
  intro i
  obtain ⟨I,hI,p,n,e,f,hp,ht,he,hg,ha⟩ := hP i
  exact ⟨I,hI,p,n,e,f,hp,ht,fun j ↦ feature_subset i (Q.eval i) (he j),hg,ha⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeShift
