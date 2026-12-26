import FormalProof4FHE.LWE.GSWOneCircularNativeTagProjection

/-! # Conditioning on the normalized responses and revealing additional bits -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeTag
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeHints (observeBody reserve record restore)
open NativeSketch (residual centered deviation total)
open NativeFixedBody (fixed uniform test)
open GSWQuadraticPreimageGSW
open NativeXor (Fits val bit)
open GSWBinaryRandomization (Monomial monomialValue)
open Parity (combine)
open NativeClique (Flat)
open NativePivot (low write)
open NativePad (field field_level field_public)

/-! ## Fixing the exterior for a response-dependent shift -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "Q" => StoredParity.signal (native k) pub

variable (T : Finset (Fin (dimension k)))

local notation "Pos" => Fin (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "Raw" => HelperEntropy.Observation k

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

local notation "Phase" => Bits (dimension k) → Correction.Affine.Body k
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)

open NativeBlock (Price Apart Few)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open NativeSketch (charge collect)
local notation "Cost" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))
local notation "Flow" => Bits (dimension k) → Equiv.Perm (Correction.Affine.Body k)

/-- After fixing a response vector, the affine phase and test are chosen
by the exterior secret bits and at most `m` choices on the remaining block. -/
def Local (d m : ℕ) (f : ViewObserver k) (C : Phase) (B : Flow) (b : Body) :=
  ∃ J : Finset Pos, d ≤ J.card ∧
    ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ m ∧
    ∃ (a : Ks → L) (A : NativeHints.Label k J → L → Mask)
      (v x : NativeHints.Label k J → L → Body), ∀ s,
      let l := record k J s
      C s + b - B s b = binaryEmbed s ᵥ* A l (a s) + v l (a s) ∧
        centered k f (B s b) = centered k f (x l (a s))

/-- A polynomial circuit suffices after fixing the entire response.
The choice of circuit and of its fixed inputs can be arbitrary. -/
def OnMasks (f : ViewObserver k) (r : ℕ) :=
  ∀ x, ∃ (g : ViewObserver k) (y : Body), Mixture S g r ∧ centered k f x = centered k g y

theorem onMasks (f : ViewObserver k) {r : ℕ} (hf : Mixture S f r) : OnMasks k f r :=
  fun x ↦ ⟨f,x,hf,rfl⟩

theorem change_test (p : Pos) (f g : ViewObserver k) (s : Ks) (v b x y : Body)
    (h : centered k f x = centered k g y) :
    NativeSketch.residual k p f s v b x = NativeSketch.residual k p g s v b y := by
  simp only [NativeSketch.residual_eq,h]

theorem per_body (P : Polynomial ℕ) {d m : ℕ} {δ : ℝ}
    (hp : Price k (fresh k) d (Cost P) m δ) (hδ : 0 ≤ δ)
    (p : Pos) (f : ViewObserver k) (hf : OnMasks k f (P.eval k)) (C : Phase) (B : Flow)
    (b : Body) (h : Local k d m f C B b) :
    (𝔼 s, charge k p f C B b s) ≤ δ := by
  obtain ⟨J,hJ,L,_,hm,a,A,v,x,h⟩ := h
  choose g u hgates hu using hf
  let F := fun (l : NativeHints.Label k J) (y : L) ↦
    NativeResize.query k (test k p b (u (x l y)) (g (x l y))) (-A l y,v l y)
  let G := fun s : Ks ↦ F (record k J s) (a s)
  have hg (s : Ks) : Mixture (HelperEntropy.signals k) (G s) (Cost P) :=
    NativeResize.query_gate k _ _ (NativeFixedBody.gates k P _ (hgates _) p b _) _
  have hh (s : Ks) : Few k G J s m := by
    refine ⟨Finset.univ.image (fun y ↦ NativeBlock.row k (F (record k J s) y)),?_,?_⟩
    · exact Finset.card_image_le.trans (by simpa using hm)
    intro t ht
    have he : record k J t = record k J s := by
      funext i
      exact ht i.val (Finset.mem_compl.mp i.property)
    exact Finset.mem_image.mpr ⟨a t,Finset.mem_univ _,by simp only [G,he]⟩
  have hb := NativeBlock.priced k (fresh k) hp hδ G hg (fun _ ↦ J) (fun _ _ _ ↦ rfl) hh
  have hz : NativeBlock.shortfall k d J = 0 := ite_eq_right (not_lt.mpr hJ)
  simp only [hz,Finset.expect_const Finset.univ_nonempty,add_zero] at hb
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) hb
  intro s _
  unfold charge
  rw [(h s).1,change_test k p f _ s _ _ _ _ ((h s).2.trans (hu _))]
  simp only [NativeBlock.loss,G,F,NativeResize.query_fresh,NativeResize.query_fair,
    NativeHints.translate_body,NativeFixedBody.ideal_eq,NativeSketch.residual,fixed]

theorem block {d m a : ℕ} (hU : 2*d ≤ U.card) (hm : 2^a ≤ m)
    (f : ViewObserver k) (hf : Reads k U a f) (b : Body) :
    Local k d m f Q (shift k U) b := by
  obtain ⟨J,hJ,h⟩ := NativeClique.many k U (tags k b)
  obtain ⟨A,v,hA⟩ := affine k J U b h
  obtain ⟨K,hK⟩ := visible k U f hf b
  let a' := fun s ↦ K (shift k U s b)
  let x := fun y ↦ shift k U (Function.invFun a' y) b
  refine ⟨J,by omega,Bits a,inferInstance,by simpa [Bits] using hm,
    a',fun l _ ↦ A l,fun l _ ↦ v l,fun _ ↦ x,?_⟩
  intro s
  exact ⟨hA s,hK _ _ (show a' s = a' (Function.invFun a' (a' s)) from
    Function.apply_invFun_apply.symm)⟩

theorem mean (P : Polynomial ℕ) {d m : ℕ} {δ : ℝ}
    (hp : Price k (fresh k) d (Cost P) m δ) (hδ : 0 ≤ δ)
    (f : ViewObserver k) (hf : OnMasks k f (P.eval k)) (C : Phase) (B : Flow)
    (h : ∀ b, Local k d m f C B b) :
    total k f C ≤ (N:ℝ)*δ := by
  refine (collect k f C B).trans ?_
  have hx (p : Pos) (_ : p ∈ Finset.univ) :
      (𝔼 b, 𝔼 s, charge k p f C B b s) ≤ δ := by
    refine (Finset.expect_le_expect (s := Finset.univ) (fun b _ ↦
      per_body k P hp hδ p f hf C B b (h b))).trans ?_
    rw [Finset.expect_const Finset.univ_nonempty]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum hx

theorem zero_local {d m : ℕ} (f : ViewObserver k) (C : Phase) (B : Flow)
    (h : ∀ b, Local k d m f C B b) (b : Body) :
    Local k d m f (fun _ ↦ 0) (fun _ ↦ Equiv.refl _) b := by
  obtain ⟨J,hJ,L,_,hm,a,_⟩ := h b
  refine ⟨J,hJ,L,inferInstance,hm,a,fun _ _ ↦ 0,fun _ _ ↦ 0,fun _ _ ↦ b,?_⟩
  intro s
  simp

theorem blank_body (f : ViewObserver k) (s : Ks) :
    observe k f s (blank k) = observeBody k f s 0 := by
  rw [observe_blank,observeBody,NativeHints.translated]
  simp only [show ((0,0) : Raw) = 0 from rfl,add_zero,
    score,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind]
  rfl

theorem comparison (f : ViewObserver k) :
    NativeHints.actualGap k f ≤ total k f Q + total k f (fun _ ↦ 0) := by
  rw [NativeHints.actualGap,total,total,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  split
  · rw [NativeHints.genuine_body,blank_body]
    unfold deviation
    rw [abs_sub_comm (observeBody k f s 0) (𝔼 b, uniform k f b)]
    exact abs_sub_le _ _ _
  rename_i hs
  have he : s = blank k := by
    funext p
    exact Bool.eq_false_iff.mpr (fun h ↦ hs ⟨p,h⟩)
  rw [he,sub_self,abs_zero,add_zero]

end

/-! ## Security with a smaller hidden part under binary LWE -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

variable (T : Finset (Fin (dimension k)))

local notation "Pos" => Fin (dimension k)

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)

open NativeBlock (Price Apart Few)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open NativeSketch (charge collect)
local notation "D" => dimension (atRoot k)

theorem original (hl : Hard dimension) (P J : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : ∀ᶠ i in atTop, OnMasks i (f i) (P.eval i))
    (ha : ∀ᶠ i in atTop, ∃ B, ∀ b,
      Local i (dimension (atRoot i)) (J.eval i) (f i)
        (StoredParity.signal (native i) (publicSamples i)) B b) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  obtain ⟨ε,hε,h⟩ := NativeResize.pricing hl (queryPoly (NativeFixedBody.budget P)) J
  have he : negligible (fun i ↦ ENNReal.ofReal ((dimension i:ℝ)*ε i)) := by
    simpa only [size_eq] using scaled size hε
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he he)
  filter_upwards [ha,h,hf] with i hi hi' fi
  obtain ⟨B,hB⟩ := hi
  have hx := mean i P hi'.2 hi'.1 _ fi _ B hB
  have hy := mean i P hi'.2 hi'.1 _ fi _ _ (zero_local i _ _ B hB)
  exact ENNReal.ofReal_le_ofReal ((NativeHints.actual_le _ _).trans
    ((comparison i _).trans (add_le_add hx hy)))

theorem secure (hl : Hard dimension) (P J : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : ∀ᶠ i in atTop, OnMasks i (f i) (P.eval i))
    (ha : ∀ᶠ i in atTop, ∃ (U : Finset (Fin (dimension i))) (a : ℕ),
      2*dimension (atRoot i) ≤ U.card ∧ 2^a ≤ J.eval i ∧ Reads i U a (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply original hl P J f hf
  filter_upwards [ha] with i hi
  obtain ⟨U,a,hU,hm,hr⟩ := hi
  exact ⟨_,block i U hU hm _ hr⟩

def first : Finset Pos :=
  Finset.univ.map (Fin.castLEEmb (Nat.min_le_right (2*D) N))

theorem first_card : ∀ᶠ i in atTop, (first i).card = 2*dimension (atRoot i) := by
  filter_upwards [NativeBand.block_room] with i hi
  have hm : 1 ≤ width (atRoot i) := by change 1 ≤ (atRoot i+1)^2; exact Nat.one_le_pow _ _ (by omega)
  have hb := Nat.le_mul_of_pos_left (dimension (atRoot i)) hm
  unfold NativeHints.reserve at hi
  rw [first,Finset.card_map,Finset.card_univ,Fintype.card_fin,min_eq_left (by omega)]

theorem first_secure (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : ∀ᶠ i in atTop, OnMasks i (f i) (P.eval i))
    (ha : ∀ᶠ i in atTop, ∀ x y, project i (first i) x = project i (first i) y →
      ∀ A, NativeHints.response i (f i) A x = NativeHints.response i (f i) A y) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply secure hl P 1 f hf
  filter_upwards [ha,first_card] with i hi hc
  exact ⟨first i,0,hc.ge,by simp,fun _ _ ↦ false,fun x y h _ ↦ hi x y h⟩

open IntervalCover.Circuit.Gates.Decode (unpack)

/-- Keep the masks and give an observer the projected responses. It may use
an arbitrary table to choose its circuit from this vector. -/
noncomputable def read (g : Body → ViewObserver k) : ViewObserver k := fun Y ↦
  let X := unpack (native k) (publicSamples k) (n := N) Y
  let z := project k U X.2
  g z (save (X.1,z))

theorem read_response (g : Body → ViewObserver k) (A : Mask) (b : Body) :
    NativeHints.response k (read k U g) A b =
      NativeHints.response k (g (project k U b)) A (project k U b) := by
  simp only [NativeHints.response,read,unpack,readView_storeTranscript]

theorem adaptive (hl : Hard dimension) (P : Polynomial ℕ)
    (g : ∀ i, Correction.Affine.Body i → ViewObserver i)
    (hg : ∀ᶠ i in atTop, ∀ b, Mixture (StoredParity.Circuit.wires i) (g i b) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i)
        (read i (first i) (g i)))) := by
  apply first_secure hl P
  · filter_upwards [hg] with i hi
    intro x
    refine ⟨_,project i (first i) x,hi (project i (first i) x),?_⟩
    funext A
    simp only [centered,uniform,read_response]
  filter_upwards with i
  intro x y h A
  rw [read_response,read_response,h]

theorem projected (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i)
        (read i (first i) (fun _ ↦ f i)))) :=
  adaptive hl P (fun i _ ↦ f i) (Eventually.of_forall fun i _ ↦ hf i)

end

/-! ## Exact recovery and partial disclosure of the missing bits -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

variable (T : Finset (Fin (dimension k)))

local notation "Pos" => Fin (dimension k)

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)

def fill (y : ↥U → Bool) : Ks := fun i ↦ if h : i ∈ U then y ⟨i,h⟩ else false

noncomputable def rebuild (z : Body) (y : ↥U → Bool) :=
  z + offset k U (fill k U y)

theorem recover (b : Body) :
    rebuild k U (project k U b) (missing k U b) = b := by
  have ht : offset k U (fill k U (missing k U b)) = offset k U (tags k b) := by
    apply offset_agree
    intro i hi
    simp [fill,missing,hi]
  rw [rebuild,ht,project,sub_add_cancel]

theorem in_fibre (b : Body) (y : ↥U → Bool) :
    project k U (rebuild k U (project k U b) y) = project k U b ∧
      missing k U (rebuild k U (project k U b) y) = y := by
  let s := combine (fill k U y) (tags k b)
  have he (i : Pos) : combine s (tags k b) i = fill k U y i := by
    simp [s,Parity.combine]
  have hx : rebuild k U (project k U b) y = move k U s b := by
    rw [move,funext he]
    rfl
  rw [hx,project_move]
  refine ⟨rfl,?_⟩
  funext i
  exact (tags_move k U s b i i.property).trans
    ((he i).trans (by simp [fill,i.property]))

noncomputable def splitBody :
    Body ≃ Set.range (project k U) × (↥U → Bool) where
  toFun b := (⟨project k U b,⟨b,rfl⟩⟩,missing k U b)
  invFun p := rebuild k U p.1.val p.2
  left_inv b := recover k U b
  right_inv p := by
    rcases p with ⟨⟨_,b,rfl⟩,y⟩
    exact Prod.ext (Subtype.ext (in_fibre k U b y).1) (in_fibre k U b y).2

open IntervalCover.Circuit.Gates.Decode (unpack)

/-- The observer learns an arbitrary function of the entire original body,
in addition to the projected response and all masks. -/
noncomputable def disclose {a : ℕ} (leak : Body → Bits a)
    (g : Body → Bits a → ViewObserver k) : ViewObserver k := fun Y ↦
  let X := unpack (native k) (publicSamples k) (n := N) Y
  let z := project k U X.2
  g z (leak X.2) (save (X.1,z))

theorem disclose_response {a : ℕ} (leak : Body → Bits a)
    (g : Body → Bits a → ViewObserver k) (A : Mask) (b : Body) :
    NativeHints.response k (disclose k U leak g) A b =
      NativeHints.response k (g (project k U b) (leak b)) A (project k U b) := by
  simp only [NativeHints.response,disclose,unpack,readView_storeTranscript]

theorem extra (hl : Hard dimension) (P J : Polynomial ℕ) (a : ℕ → ℕ)
    (ha : ∀ᶠ i in atTop, 2^(a i) ≤ J.eval i)
    (leak : ∀ i, Correction.Affine.Body i → Bits (a i))
    (g : ∀ i, Correction.Affine.Body i → Bits (a i) → ViewObserver i)
    (hg : ∀ᶠ i in atTop, ∀ b t, Mixture (StoredParity.Circuit.wires i) (g i b t) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i)
        (disclose i (first i) (leak i) (g i)))) := by
  apply secure hl P J
  · filter_upwards [hg] with i hi
    intro x
    let z := project i (first i) x
    refine ⟨_,z,hi z (leak i x),?_⟩
    funext A
    simp only [centered,uniform,disclose_response,z]
  filter_upwards [ha,first_card] with i hi he
  refine ⟨first i,a i,he.ge,hi,leak i,?_⟩
  intro x y h h' A
  rw [disclose_response,disclose_response,h,h']

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeTag
