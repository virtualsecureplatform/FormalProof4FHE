import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountPrefix

/-! # Adaptive joint linear measurements of the signed SIS view -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (i : Fin (Fragile.prime k ^ 2)) (s : Secret k)



open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

open Correction.Affine.Digits
open Fragile (transport eraseMap leg signedPrefix possible plantedMass)
local notation "read" => unpack (native k) (publicSamples k)
local notation "j₀" => Swap.first k


variable {L : Type} (p : View k → L) (m : ℕ)

variable {A : Type} [AddCommGroup A]

/-- The observations can depend on the path. Only invariance on that path is needed. -/
def readsSketch (t : L) (R : Batch k →+ A) : Prop :=
  ∀ Z, quiet k Z → R Z = 0 → ∀ v, p v = t → f v = s →
    p (moveView k Z v) = t ∧ f (moveView k Z v) = s

def smallSketch (R : Batch k →+ A) : Prop :=
  ∃ U : lineGroup k i → Batch k,
    (∀ x, quiet k (U x)) ∧
    (∀ x, (U x).2 - binaryEmbed s ᵥ* (U x).1 = (x : Body k)) ∧
    (Finset.univ.image (fun x ↦ R (U x))).card ≤ m

theorem pick_image {X Y : Type} [Fintype X] (g : X → Y)
    (h : (Finset.univ.image g).card ≤ m) :
    ∃ C : Finset X, C.card ≤ m ∧ ∀ x, ∃ y ∈ C, g x = g y := by
  let T := Finset.univ.image g
  have pick (a : T) : ∃ x, g x = a.val := by
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp a.property
    exact ⟨x,hx⟩
  choose u hu using pick
  refine ⟨Finset.univ.image u,Finset.card_image_le.trans ?_,?_⟩
  · rw [Finset.card_univ,Fintype.card_coe]
    exact h
  intro x
  let a : T := ⟨g x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
  exact ⟨u a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,(hu a).symm⟩

theorem sub_phase (U V : Batch k) (x y : Body k)
    (hx : U.2 - binaryEmbed s ᵥ* U.1 = x) (hy : V.2 - binaryEmbed s ᵥ* V.1 = y) :
    (U-V).2 - binaryEmbed s ᵥ* (U-V).1 = x-y := by
  rw [← hx,← hy,Prod.snd_sub,Prod.fst_sub,vecMul_sub]
  abel

theorem sketch_short (t : L) (R : Batch k →+ A) (hr : readsSketch k f s p t R)
    (hu : smallSketch k i s m R) : shortLine k f i s p m t := by
  obtain ⟨U,hq,hp,hc⟩ := hu
  obtain ⟨C,hc',he⟩ := pick_image m (fun x ↦ R (U x)) hc
  refine ⟨C,hc',fun x ↦ ?_⟩
  obtain ⟨y,hy,hxy⟩ := he x
  have h : R (U x - U y) = 0 := (map_sub R _ _).trans (sub_eq_zero.mpr hxy)
  have hz := quiet_sub k _ _ (hq x) (hq y)
  exact ⟨y,hy,U x - U y,hz,sub_phase k s _ _ _ _ (hp x) (hp y),hr _ hz h⟩

theorem line_zero (j : Fin M)
    (h : Avoid.touches (grid k i) (native k) (publicSamples k) j = false)
    (x : lineGroup k i) : (x : Body k) j = 0 := by
  let K : AddSubgroup (Body k) :=
    { carrier := {b | b j = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by
        change a j = 0 at ha
        change b j = 0 at hb
        change (a+b) j = 0
        simp [ha,hb]
      neg_mem' := fun {a} ha ↦ by
        change a j = 0 at ha
        change (-a) j = 0
        simp [ha] }
  suffices lineGroup k i ≤ K from this x.property
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨t,rfl⟩
  exact Fragile.untouched k _ t j h

theorem pure_quiet (x : lineGroup k i) : quiet k (0,x.val) := by
  refine ⟨fun _ ↦ rfl,line_zero k i j₀ ?_ x,fun j ↦ ⟨fun _ ↦ rfl,line_zero k i _ ?_ x⟩⟩
  · simp only [Avoid.touches,Swap.first,Fin.addCases_left]
  simp [Avoid.touches,TopBit.row]

theorem pure_sketch (R : Batch k →+ A)
    (h : (Finset.univ.image (fun x : lineGroup k i ↦ R (0,x.val))).card ≤ m) :
    smallSketch k i s m R :=
  ⟨fun x ↦ (0,x.val),pure_quiet k i,fun x ↦ by simp,h⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
