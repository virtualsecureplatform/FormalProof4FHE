import FormalProof4FHE.LWE.GSWOneCircularKeyLinearSecurity
import FormalProof4FHE.LWE.GSWOneCircularSubsetBankCircuit
import FormalProof4FHE.LWE.GSWOneCircularStoredParityPublicLWE

/-! # Moving any column change to a fixed public response at linear cost -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LinearSwap
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ConcreteBudget (keyBits)
open StoredParity.Circuit.Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has input)
open NativeShift (shifted shift_ideal)
open NativeHold (mean mean_real filter_mean move split shift_twice)
open NativePad (encode freshAt fresh_eq)
open Extrapolate (score)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "pub" => publicSamples k
local notation "S" => StoredParity.Circuit.wires k
local notation "M" => count k
local notation "Obs" => HelperEntropy.Observation k
local notation "Addr" => Fin (count k)
local notation "offer" => ViewObserver k
local notation "ld" => unpack (native k) (publicSamples k) (n := N)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "target" => stamp (native k) (publicSamples k)
local notation "fr" => StoredParity.Circuit.Correction.Affine.Digits.Swap.first k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => (Fin (count k) → ZMod (modulus k))
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)

/-! ## Charging all translations and exchanges at linear size -/

/-- Sharing the carries within each word pays two gates per input
bit for a fixed translation of the entire stored key. -/
theorem add (z : Obs) :
    Builds S (pull (fun v ↦ save (ld v + z)) S) (2*keyBits k) := by
  let B := batch (modulus k) N M W
  have hq : modulus k = 2^W := by unfold modulus width; rfl
  have h : Builds B (pull (fun X ↦ X + z) B) ((N+1)*(M*(2*W))) := by
    apply SubsetBank.rows
    · intro i
      have hh (j : Addr) : Has B W (fun X ↦ X.1 i j + z.1 i j) (2*W) :=
        ShiftWords.add hq (input.mask i j) (z.1 i j)
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using!
        ShiftWords.gather _ (fun _ ↦ 2*W) hh
    have hh (j : Addr) : Has B W (fun X ↦ X.2 j + z.2 j) (2*W) :=
      ShiftWords.add hq (input.body j) (z.2 j)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using!
      ShiftWords.gather _ (fun _ ↦ 2*W) hh
  have hh := h.subst ld
  rw [show 2*keyBits k = (N+1)*(M*(2*W)) by unfold keyBits; ring]
  change Builds (pull ld B) (pull _ (pull ld B)) _
  simpa only [pull,Set.image_image,Function.comp_def,unpack,readView_storeTranscript] using hh

theorem shifted_gates (d : offer) (z : Obs) {b : ℕ} (hd : Mixture S d b) :
    Mixture S (shifted k d z) (2*keyBits k+b) := by
  obtain ⟨I,hi,p,f,hp,ht,hf,he⟩ := hd
  refine ⟨I,hi,p,fun i v ↦ f i (save (ld v + z)),hp,ht,?_,fun v ↦ he _⟩
  intro i
  have h := (hf i).subst (fun v ↦ save (ld v + z))
  rw [show pull _ {f i} = {f i ∘ (fun v ↦ save (ld v + z))} from Set.image_singleton] at h
  exact (add k z).series h

def exchange (d : offer) (j : Addr) : offer := d ∘ Swap.exchange k j

theorem exchange_gates (d : offer) (j : Addr) {b : ℕ} (hd : Mixture S d b) :
    Mixture S (exchange k d j) b := by
  obtain ⟨I,hi,p,f,hp,ht,hf,he⟩ := hd
  refine ⟨I,hi,p,fun i ↦ f i ∘ Swap.exchange k j,hp,ht,?_,fun v ↦ he _⟩
  intro i
  have h := (Swap.rewire k j).series ((hf i).subst (Swap.exchange k j))
  rw [zero_add,show pull _ {f i} = {f i ∘ Swap.exchange k j} from Set.image_singleton] at h
  exact h

/-! ## The marked column needs one control bit -/

open NativePad (field mark markBatch message mark_stamp)

def permute (j : Addr) (X : Obs) : Obs := (Swap.mat k j X.1,Swap.vec k j X.2)

def delta (j : Addr) (a : R) : Obs := (0,Pi.single j a)

theorem permute_add (j : Addr) (X Y : Obs) :
    permute k j (X+Y) = permute k j X + permute k j Y := rfl

theorem permute_delta (j : Addr) (a : R) :
    permute k j (delta k (fr) a) = delta k j a := by
  refine Prod.ext rfl (funext fun i ↦ ?_)
  have he : Swap.perm k j i = fr ↔ i = j := by
    rw [← (Swap.perm k j).injective.eq_iff]
    simp [Swap.perm]
  simp [permute,delta,Swap.vec,Pi.single_apply,he]

theorem owner (j : Addr) :
    ∃ i : Fin N, ∀ (s t : Ks), s i = t i → ∀ r,
      mark k (message k s) r j = mark k (message k t) r j := by
  let _ := NativeFlip.dim_ne k
  cases h : field k j with
  | none => exact ⟨0,fun _ _ _ _ ↦ by simp [mark,h]⟩
  | some p =>
    obtain ⟨i,v,l⟩ := p
    exact ⟨i,fun s t he r ↦ by simp [mark,h,message,binaryEmbed,he]⟩

/-- Although the phase can involve a product of two bits, in the
stored representation a single bit determines the entire marked
column. This also covers a swap of two public columns. -/
theorem correction (j : Addr) :
    ∃ i : Fin N, ∀ b : Bool, ∃ z : Obs, ∀ s : Ks, s i = b →
      permute k j (target s) + z = target s := by
  obtain ⟨i,hi⟩ := owner k j
  refine ⟨i,fun b ↦ ?_⟩
  let t : Ks := fun _ ↦ b
  refine ⟨target t - permute k j (target t),fun s hs ↦ ?_⟩
  have hp : field k (fr) = none :=
    NativePad.field_public k (⟨0,by unfold publicSamples;omega⟩ : Fin pub)
  have ht := hi s t hs
  have hw (r : Option (Fin N)) (c : Addr) :
      mark k (message k s) r (Swap.perm k j c) +
        (mark k (message k t) r c - mark k (message k t) r (Swap.perm k j c)) =
        mark k (message k s) r c := by
    by_cases h : c = fr
    · subst c
      rw [Swap.perm,Equiv.swap_apply_left,ht]
      simp [mark,hp]
    by_cases h' : c = j
    · subst c
      rw [Swap.perm,Equiv.swap_apply_right,ht]
      simp [mark,hp]
    rw [Swap.perm,Equiv.swap_apply_of_ne_of_ne h h',sub_self,add_zero]
  rw [← mark_stamp,← mark_stamp]
  exact Prod.ext (funext fun r ↦ funext fun c ↦ hw (some r) c) (funext fun c ↦ hw none c)

/-! ## Moving a change in the first public response to a chosen column -/

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe)

def route (d : offer) (j : Addr) (z : Obs) := exchange k (shifted k d z) j

theorem permute_encode (j : Addr) (s : Ks) (A : Mask) (e : Body) :
    permute k j (encode k s A e) = encode k s (Swap.mat k j A) (Swap.vec k j e) := rfl

theorem apply_route (d : offer) (j : Addr) (z : Obs) (a : R) (s : Ks)
    (h : permute k j (target s) + z = target s) (A : Mask) (e : Body) :
    shifted k (route k d j z) (delta k (fr) a) (save (encode k s A e + target s)) =
      shifted k d (delta k j a)
        (save (encode k s (Swap.mat k j A) (Swap.vec k j e) + target s)) := by
  have he (X : Obs) : route k d j z (save X) = d (save (permute k j X + z)) := by
    simp only [route,exchange,Function.comp_apply,Swap.exchange,shifted,unpack,
      readView_storeTranscript,permute]
  simp only [shifted,unpack,readView_storeTranscript,he,permute_add,permute_encode,permute_delta]
  rw [add_right_comm _ (delta k j a),add_assoc _ (permute k j (target s)) z,h]

theorem transport (d : offer) (j : Addr) (z : Obs) (a : R) (s : Ks)
    (h : permute k j (target s) + z = target s) :
    observe k (shifted k (route k d j z) (delta k (fr) a)) s s =
      observe k (shifted k d (delta k j a)) s s := by
  rw [fresh_eq,fresh_eq]
  refine Fintype.expect_equiv (Equiv.ofBijective _ (Swap.mat_inv k j).bijective) _ _ fun A ↦ ?_
  simp only [freshAt,PartialSearch.event,apply_route k d j z a s h,Equiv.ofBijective_apply]
  exact (Swap.noise_inv k j (fun e ↦
    Pr[= true | shifted k d (delta k j a)
      (save (encode k s (Swap.mat k j A) e + target s))].toReal)).symm

/-! ## Averaging out the unknown bit with public translations -/

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe)
open Finset

theorem shift_zero (d : offer) : shifted k d 0 = d := by
  funext v
  simp only [shifted,add_zero,unpack,roundtrip]

theorem zero_delta (j : Addr) : delta k j 0 = 0 := by simp [delta]

noncomputable def diff (d : offer) (j : Addr) (a : R) :=
  score realView (shifted k d (delta k j a)) - score realView d

theorem diff_eq (d : offer) (j : Addr) (a : R) :
    diff k d j a = mean k (shifted k d (delta k j a)) id - mean k d id := by
  rw [mean_real,mean_real,shift_ideal,sub_sub_sub_cancel_right,diff]

theorem commute (d : offer) (i : Fin N) (b : Bool) (A : Mask) (z : Obs) :
    shifted k (move k d i b A) z = move k (shifted k d z) i b A := by
  rw [move,move,shift_twice,shift_twice,add_comm z]

theorem conditional (d : offer) (j : Addr) (a : R) (i : Fin N) (b : Bool) :
    (𝔼 A, diff k (move k d i b A) j a) =
      𝔼 s, if s i = b then
        observe k (shifted k d (delta k j a)) s s - observe k d s s else 0 := by
  simp only [diff_eq,commute,expect_sub_distrib,filter_mean,id_eq]
  rw [← expect_sub_distrib]
  refine expect_congr rfl fun s _ ↦ ?_
  split
  · rw [NativeHold.bias,NativeHold.bias,shift_ideal,sub_sub_sub_cancel_right]
  exact sub_self _

theorem two (d : offer) (j : Addr) (a : R) (i : Fin N) :
    diff k d j a = (𝔼 A, diff k (move k d i false A) j a) +
      𝔼 A, diff k (move k d i true A) j a := by
  rw [diff_eq,NativeHold.split k _ i,NativeHold.split k d i]
  simp only [diff_eq,commute,expect_sub_distrib]
  abel

/-- Average over a public mask after the swap. The wrong value
of the bit contributes zero, with no conditional LWE assumption. -/
theorem corrected (d : offer) (j : Addr) (i : Fin N) (b : Bool) (z : Obs)
    (h : ∀ s : Ks, s i = b → permute k j (target s) + z = target s) (a : R) :
    (𝔼 A, diff k (move k (route k d j z) i b A) (fr) a) =
      𝔼 A, diff k (move k d i b A) j a := by
  rw [conditional,conditional]
  refine expect_congr rfl fun s _ ↦ ?_
  split
  · rename_i hs
    have hz := transport k d j z 0 s (h s hs)
    rw [zero_delta,zero_delta,shift_zero,shift_zero] at hz
    rw [transport k d j z a s (h s hs),hz]
  rfl

/-! ## One fixed public response for every selected column -/

theorem route_gates (d : offer) (j : Addr) (z : Obs) {b : ℕ} (hd : Mixture S d b) :
    Mixture S (route k d j z) (2*keyBits k+b) :=
  exchange_gates k _ j (shifted_gates k d z hd)

theorem route_shift (d : offer) (j : Addr) (z t : Obs) :
    shifted k (route k d j z) t = route k d j (permute k j t + z) := by
  funext v
  have he (X : Obs) : Swap.exchange k j (save X) = save (permute k j X) := by
    simp only [Swap.exchange,unpack,readView_storeTranscript,permute]
  have hx : Swap.exchange k j v = save (permute k j (ld v)) := rfl
  simp only [shifted,route,exchange,Function.comp_apply,hx,he,unpack,
    readView_storeTranscript,permute_add,add_assoc]

/-- All routing is one fixed column permutation and one translation.
The test is fixed before sampling the key. -/
theorem one (d : offer) (j : Addr) (a : R) :
    ∃ z : Obs, |diff k d j a| ≤ 2 * |diff k (route k d j z) (fr) a| := by
  obtain ⟨i,hi⟩ := correction k j
  choose z hz using hi
  let f (b : Bool) (A : Mask) := diff k (move k (route k d j (z b)) i b A) (fr) a
  obtain ⟨b,A,ha⟩ := NativeHold.twice k f
  have eq : ∃ t, move k (route k d j (z b)) i b A = route k d j t :=
    ⟨_,route_shift k d j (z b)
      (Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.delta k i b A)⟩
  obtain ⟨t,ht⟩ := eq
  refine ⟨t,?_⟩
  unfold f at ha
  rw [corrected k d j i false _ (hz false),corrected k d j i true _ (hz true),
    ← two k d j a i,ht,← two_mul] at ha
  exact ha

theorem blind (d : offer) (a : R) :
    ∀ v, evalDist (PublicLWE.blind k (shifted k d (delta k (fr) a)) v) =
      evalDist (PublicLWE.blind k d v) := by
  intro v
  have he (y : R) : shifted k d (delta k (fr) a) (PublicLWE.replace k v y) =
      d (PublicLWE.replace k v (y+a)) := by
    rw [show shifted k d (delta k (fr) a) (PublicLWE.replace k v y) =
        d (PublicLWE.add k a (PublicLWE.replace k v y)) from rfl,PublicLWE.fixed]
    simp only [PublicLWE.replace,unpack,readView_storeTranscript,Function.update_self,
      Function.update_idem]
  unfold PublicLWE.blind
  simp_rw [he]
  exact evalDist_bind_bijective_uniform_cross _ (AddGroup.addRight_bijective a)
    (fun y ↦ d (PublicLWE.replace k v y))

/-! ## From a fixed translation to a uniform first response -/

theorem uniform_bound (d : offer) (a : R) :
    |diff k d (fr) a| ≤
      PublicLWE.gap k (shifted k d (delta k (fr) a)) + PublicLWE.gap k d := by
  let D := shifted k d (delta k (fr) a)
  have he : score realView (PublicLWE.blind k D) = score realView (PublicLWE.blind k d) := by
    unfold score
    rw [probOutput_congr (rfl : true = true)
      (evalDist_bind_congr' realView (blind k d a))]
  change |score realView D - score realView d| ≤
    |score realView D - score realView (PublicLWE.blind k D)| +
    |score realView d - score realView (PublicLWE.blind k d)|
  rw [he,abs_sub_comm (score realView d)]
  exact abs_sub_le _ _ _

/-- A chosen body translation costs at most four times a single
public LWE comparison with one hardwired permutation and offset.
This transformation has no access to the secret bit. -/
theorem comparison (d : offer) (j : Addr) (a : R) :
    ∃ z : Obs, |diff k d j a| ≤ 4 * PublicLWE.gap k (route k d j z) := by
  obtain ⟨z,hz⟩ := one k d j a
  have ht := uniform_bound k (route k d j z) a
  rw [route_shift] at ht
  rcases le_total (PublicLWE.gap k (route k d j z))
    (PublicLWE.gap k (route k d j (permute k j (delta k (fr) a) + z))) with h|h
  · exact ⟨permute k j (delta k (fr) a) + z,by linarith only [hz,ht,h]⟩
  exact ⟨z,by linarith only [hz,ht,h]⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.LinearSwap
