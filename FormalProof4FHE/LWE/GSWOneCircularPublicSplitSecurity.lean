import FormalProof4FHE.LWE.GSWOneCircularPublicSplitBlocks

/-! # From actual public rows to binary overlap counts -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PublicSplit

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)

/-! ## Independent public rows and the actual stored controls -/

section

open GSWPublicKey GSWAccumulator

abbrev Bundle (k : ℕ) := Vector (StoredCiphertext (native k) (dimension k + 1)) (dimension k)
abbrev Rows (k : ℕ) := PublicKey (modulus k) (dimension k) (publicSamples k)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "fix" => observe k
local notation "adj" => observeBody k
local notation "obs" => HelperEntropy.Observation k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)

def sample (s : Ks) (y : Y) : ProbComp (Bundle k) := Prod.snd <$> translated k s (0,y)

def read (D : offer) (v : Bundle k) : offer := fun X ↦ D (X.1,v)

theorem unmarked (y : Y)
    (h : ∀ j : Fin Pub, y (publicColumn (native k) (n := N) (p := Pub) j) = 0) (X : obs) :
    (save (X+(0,y))).1 = (save X).1 := by
  apply public_eq
  apply Prod.ext
  · change (fun i j ↦ X.1 i (publicColumn (native k) j) + 0) = _
    simp only [add_zero]
    rfl
  funext j
  change X.2 (publicColumn (native k) j) + y (publicColumn (native k) j) = _
  rw [h,add_zero]
  rfl

theorem law (s : Ks) (y : Y)
    (h : ∀ j : Fin Pub, y (publicColumn (native k) (n := N) (p := Pub) j) = 0) (D : offer) :
    adj D s y = score (translated k s 0) (JointCompression.view k (sample k s y) (read k D)) := by
  have he := separate (p := Pub) (m := N*((N+1)*(native k).levels)) (fresh k) s
    (fun X : obs ↦ (save X).1) (fun X : obs ↦ (save (X+(0,y))).2) (fun p c ↦ D (p,c))
    (fun _ _ h ↦ public_eq (native k) h) (fun _ _ h ↦ controls (native k) (0,y) h)
  have hx (X : obs) : D ((save X).1,(save (X+(0,y))).2) = D (save (X+(0,y))) :=
    congrArg D (Prod.ext (unmarked k y h X).symm rfl)
  simp only [observeBody,score,translated,JointCompression.view,sample,read,
    map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind,add_zero]
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  refine Eq.trans ?_ he
  exact evalDist_bind_congr' _ fun X ↦ congrArg evalDist (hx X).symm

theorem zero (s : Ks) (D : offer) : fix D s (blank k) = adj D s 0 := by
  rw [StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.observe_blank]
  simp only [observeBody,score,translated,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    LawfulMonad.pure_bind,Prod.mk_zero_zero,add_zero]
  rfl

end

end

/-! ## Fixing the controls preserves the gate count -/

section

theorem substitute {X : Type} {W : Signals X} (f : X → X)
    (h : ∀ b ∈ W, b ∘ f = b ∨ ∃ z, b ∘ f = fun _ ↦ z)
    {D : X → ProbComp Bool} {g : ℕ} (hd : Mixture W D g) :
    Mixture W (D ∘ f) g := by
  have hw : Builds W (pull f W) 0 := by
    have ht : Builds W (W ∪ ({fun _ ↦ true} ∪ {fun _ ↦ false})) 0 :=
      .parallel (.wires (Set.Subset.refl _)) (.parallel (.constant _ true) (.constant _ false))
    refine .series ht (.wires ?_)
    rintro _ ⟨b,hb,rfl⟩
    dsimp only
    rcases h b hb with he|⟨z,he⟩
    · rw [he]
      exact Or.inl hb
    rw [he]
    cases z
    · exact Or.inr (Or.inr rfl)
    exact Or.inr (Or.inl rfl)
  obtain ⟨J,hJ,p,F,hp,hs,hF,he⟩ := hd
  refine ⟨J,hJ,p,fun j ↦ F j ∘ f,hp,hs,fun j ↦ ?_,fun x ↦ he (f x)⟩
  have hh := Builds.series hw ((hF j).subst f)
  simpa only [zero_add,pull,Set.image_singleton] using hh

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Pub" => publicSamples k
local notation "View" => StoredParity.Circuit.View k

def freeze (v : Bundle k) (X : View) : View := (X.1,v)

theorem split_bits (v : Bundle k) (b : View → Bool) (hb : b ∈ wire) :
    b ∘ freeze k v = b ∨ ∃ z, b ∘ freeze k v = fun _ ↦ z := by
  rcases hb with ⟨_,⟨⟨r,j,w⟩,rfl⟩,rfl⟩
  unfold errorCount at j
  induction j using Fin.addCases with
  | left u =>
    left
    funext X
    cases r <;> simp [bit,maskingView,readView,freeze]
  | right u =>
    right
    let j := Fin.natAdd Pub u
    let T : GSWMasking.Table (modulus k) N Pub := 0
    refine ⟨bit (w := width k) (r,j,w) (readView (native k) (T,v)),?_⟩
    funext X
    cases r <;> simp [bit,maskingView,readView,freeze,j]

theorem gates {D : offer} {g : ℕ} (hD : Mixture wire D g) (v : Bundle k) :
    Mixture wire (read k D v) g :=
  substitute (freeze k v) (split_bits k v) hD

end

end

/-! ## Public rows selected by a short vector of counts suffice -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "fix" => observe k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)
local notation "Keys" => (Fintype.card (Bits (dimension k)) : ℝ)
local notation "im" d:arg => BinaryAux.Image k d
local notation "mat" d:arg => Fin d → Bits (dimension k)

def genuine (s : Ks) : ProbComp (Bundle k) := sample k s (sig s)
def dummy (s : Ks) : ProbComp (Bundle k) := sample k s 0

noncomputable def compare (D : offer) {d : ℕ} (C : mat d) (p : im d → Rows k) :=
  𝔼 s, |score (genuine k s) (fun v ↦ D (p (BinaryAux.code C s),v)) -
    score (dummy k s) (fun v ↦ D (p (BinaryAux.code C s),v))|

def Hinted (d : ℕ) (D : offer) (δ : ℝ) := ∀ (C : mat d) (p : im d → Rows k), compare k D C p ≤ δ

theorem weight (f : Ks → ℝ) : (∑ s, (1/Keys) * f s) = 𝔼 s, f s := by
  rw [← Finset.mul_sum,Fintype.expect_eq_sum_div_card,one_div,div_eq_inv_mul]

theorem conditional (D : offer) :
    joint k (fun _ : Ks ↦ 1/Keys) id 0 (genuine k) (dummy k) (read k D) =
      𝔼 s, |fix D s s - fix D s (blank k)| := by
  rw [joint,JointCompression.gap,weight]
  apply Finset.expect_congr rfl
  intro s _
  rw [genuine_body,zero,law k s (sig s) (RelationNoise.public_value k s),
    law k s 0 (fun _ ↦ rfl)]
  rfl

theorem selected {d : ℕ} {D : offer} {δ : ℝ} (h : Hinted k d D δ) :
    privateAt k d (fun _ : Ks ↦ 1/Keys) id (genuine k) (dummy k) (read k D) δ := by
  intro C v
  rw [weight]
  exact h C (fun a ↦ (v a).1)

theorem finite {d g : ℕ} {ε δ : ℝ} (hh : JointCompression.Side k d g ε)
    {D : offer} (hD : Mixture wire D g) (h : Hinted k d D δ) :
    (𝔼 s, |fix D s s - fix D s (blank k)|) ≤ ε + δ := by
  rw [← conditional]
  refine hh _ _ _ _ _ _ _ _ _ (fun _ ↦ by positivity) ?_ (gates k hD) (selected k h)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_div,mul_inv_cancel₀ (by positivity)]

theorem original {d g : ℕ} {ε δ : ℝ} (hh : JointCompression.Side k d g ε)
    {D : offer} (hD : Mixture wire D g) (h : Hinted k d D δ) :
    adv D ≤ ε + δ := by
  rw [advantage_eq]
  exact (Finset.abs_expect_le _ _).trans (finite k hh hD h)

end

theorem security (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (δ : ℕ → ℝ) (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (ht : ∀ᶠ i in atTop, Hinted i (dims (atRoot i)) (D i) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,he,h⟩ := JointCompression.security dims hd hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he hδ)
  filter_upwards [h,ht] with i hi hh
  exact ENNReal.ofReal_le_ofReal (original i hi (hD i) hh)

end FormalProof4FHE.LWE.GSWOneCircular.PublicSplit
