import FormalProof4FHE.LWE.GSWOneCircularNativeAdviceSecurity
import FormalProof4FHE.LWE.GSWOneCircularSwitchGates

/-! # A gate bound for arbitrary-depth stored-key observers -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeAdvice
open Prediction NativeMoment
open NativeCube (mean_power)
open NativeBias (sampleAt)

/-! ## Composing individually encoded features -/

section

open BooleanRestriction (bitValue value_abs)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

variable {X Y : Type} {S : Signals Y} {m n b r : ℕ}
local notation "MapX" => X → Bits n → Y

/-- Once a wire's label is fixed, its value for every orientation is fixed. -/
def Encoded (A : MapX) (S : Signals Y) (r : ℕ) :=
  ∀ f ∈ S, ∃ c : X → Bits r, ∀ x y, c x = c y → ∀ s, f (A x s) = f (A y s)

theorem from_label {I : Type} [Fintype I] (L : X → I) (hc : Fintype.card I ≤ 2^b)
    (F : X → Bits n → Bool)
    (h : ∀ x y, L x = L y → ∀ s, F x s = F y s) :
    Menu n b (fun x s ↦ bitValue (F x s)) := by
  let V := fun i s ↦ if hi : ∃ x, L x = i then bitValue (F hi.choose s) else 0
  refine menu_of_summary L V hc (fun i s ↦ ?_) (fun x s ↦ ?_)
  · unfold V
    split
    · exact value_abs _
    · simp
  · have he : ∃ y, L y = L x := ⟨x,rfl⟩
    simp only [V,dite_eq_left he]
    exact congrArg bitValue (h _ _ he.choose_spec s).symm

theorem gate_menu {A : MapX} (h : Encoded A S r) {f : Y → Bool}
    (hf : Builds S {f} m) (hc : r*(m+1) ≤ b) :
    Menu n b (fun x s ↦ bitValue (f (A x s))) := by
  obtain ⟨L,hl,cl,el⟩ :=
    Switch.Slice.Partial.Graph.Gates.inputs_used hf {f} (by simp)
  rw [Finset.card_singleton,add_comm] at cl
  choose c he using fun j : L ↦ h j.1 (hl j.2)
  let Q := fun x (j : L) ↦ c j x
  refine from_label Q ?_ (fun x s ↦ f (A x s)) ?_
  · rw [Fintype.card_fun,show Fintype.card (Bits r) = 2^r by simp [Bits],
      Fintype.card_coe,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ cl).trans hc)
  intro x y hxy s
  refine el _ _ ?_ f (Finset.mem_singleton_self f)
  intro j hj
  exact he ⟨j,hj⟩ x y (congrFun hxy ⟨j,hj⟩) s

open OracleComp
open scoped FormalProof4FHE ENNReal

theorem gate_mixed {A : MapX} (h : Encoded A S r) {d : Y → ProbComp Bool}
    (hd : Mixture S d m) (hc : r*(m+1) ≤ b) :
    Mixed n b (fun x s ↦ Pr[= true | d (A x s)].toReal) := by
  obtain ⟨I,hI,p,f,hp,hs,hf,he⟩ := hd
  refine ⟨I,hI,p,fun i x s ↦ bitValue (f i (A x s)),hp,hs,
    fun i ↦ gate_menu h (hf i) hc,fun x s ↦ ?_⟩
  refine (he (A x s)).trans (Finset.sum_congr rfl (fun i _ ↦ ?_))
  cases ht : f i (A x s) <;> simp [Sketch.accept,bitValue,ht]

end

/-! ## A superlinear gate budget for stored-key observers -/

section

open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSampling Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot square_bound)
open NativeProtocol (undo)
open NativeBias (orbitBits)
open GSWStoredSecurityView GSWMixedStoredView
open BooleanRestriction (bitValue value_abs)

variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k

open NativeOrientation (act by_column)
local notation "S" => StoredParity.Circuit.wires k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

def oriented (X : Obs) (s : Bits N) := save (act k s X)

theorem wire_code : Encoded (oriented k) S 2 := by
  intro f hf
  obtain ⟨z,⟨j,rfl⟩,rfl⟩ := hf
  obtain ⟨i,hi⟩ := by_column k j
  let c := fun (X : Obs) (l : Fin 2) ↦ bit j (act k (fun _ ↦ decide (l = 1)) X)
  refine ⟨c,fun X Y he s ↦ ?_⟩
  simp only [oriented,Function.comp_apply,readView_storeTranscript]
  rw [hi,hi s Y]
  cases hs : s i
  · simpa [c] using congrFun he 0
  · simpa [c] using congrFun he 1

theorem at_orbit (D : ViewObserver k) :
    orbitBits k (undo k D) = fun X s ↦ Pr[= true | D (oriented k X s)].toReal := by
  funext X s
  simp only [orbitBits,NativeProtocol.orbit,undo,Tangent.Clique.Direct.Complement.applyTo,
    Tangent.Clique.Direct.Complement.publicMap,readView_storeTranscript]
  rfl

theorem feature_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (h : ∀ᶠ i in atTop, ∃ (T : Signals (StoredParity.Circuit.View i)) (r m : ℕ),
      Encoded (oriented i) T r ∧ Mixture T (D i) m ∧ r*(m+1) ≤ capacity i) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply original_secure hl P D hd dimension capacity
  filter_upwards [h,capacity_price] with i hi hp
  obtain ⟨T,r,m,hr,hm,hc⟩ := hi
  rw [at_orbit]
  exact ⟨hp,gate_mixed hr hm hc⟩

def gates (i : ℕ) := capacity i / 2 - 1

theorem gate_rate (c : ℕ) : ∀ᶠ i in atTop, c*dimension i ≤ gates i := by
  filter_upwards [order_grows (2*c+3)] with i hi
  have hd : 0 < dimension i := by rw [dim_formula]; positivity
  have h := Nat.mul_le_mul_right (dimension i) (show 2*c+2 ≤ order i-1 by omega)
  rw [add_mul,mul_assoc] at h
  unfold gates capacity
  omega

theorem gate_bound : gates k ≤ 2*(k+1)*N := by
  have hu := order_upper k
  have hs := Nat.sqrt_le_self k
  have he := Nat.lt_two_pow_self (n := order k)
  unfold atRoot at hu
  have h := Nat.mul_le_mul_right N (show order k - 1 ≤ 2*(k+1) by omega)
  unfold gates capacity
  omega

open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-- Arbitrary-depth randomized fan-in two circuits at the stated budget.
The cost bound need only hold eventually. -/
theorem gate_secure (hl : Hard dimension) (D : ∀ i, ViewObserver i)
    (hd : ∀ᶠ i in atTop, Mixture (StoredParity.Circuit.wires i) (D i) (gates i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  let Q := fun i ↦ Mixture (StoredParity.Circuit.wires i) (D i) (gates i)
  let F : ∀ i, ViewObserver i := fun i ↦ if Q i then D i else fun _ ↦ pure false
  have hm (i : ℕ) : Mixture (StoredParity.Circuit.wires i) (F i) (gates i) := by
    dsimp only [F]
    split
    · assumption
    exact ⟨Unit,inferInstance,fun _ ↦ 1,fun _ _ ↦ false,fun _ ↦ zero_le_one,
      by simp,fun _ ↦ (Builds.constant _ false).budget (Nat.zero_le _),by simp⟩
  have hs : Small F (2*(Polynomial.X+1)*size) := by
    intro i
    apply IntervalCover.Circuit.Gates.Decode.budget (hm i)
    simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,
      Polynomial.eval_one,Polynomial.eval_X,size_eq] using gate_bound i
  refine negligible_of_eventuallyLE ?_ (feature_secure hl _ F hs ?_)
  · filter_upwards [hd] with i hi
    simp only [F,ite_eq_left (show Q i from hi),le_refl]
  · filter_upwards [gate_rate 1] with i hi
    refine ⟨_,2,gates i,wire_code i,hm i,?_⟩
    have hn : 0 < dimension i := by rw [dim_formula]; positivity
    rw [one_mul] at hi
    unfold gates at *
    omega

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeAdvice
