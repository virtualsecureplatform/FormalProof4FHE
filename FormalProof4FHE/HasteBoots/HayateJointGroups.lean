module
public import FormalProof4FHE.HasteBoots.HayateJointDirectory
public import FormalProof4FHE.HasteBoots.HayateSwitchFullTree

@[expose] public section
/-! The first sparse openings are independent Merkle multiproofs over a
shared set of sampled positions. Reassemble the column in physical row
order before using its coefficient. Each group can have its own width. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay NativeFields HayateDesign
open NativeRootMessage (Digest)
open WhirMultiProof (Cache baseValue)
set_option maxHeartbeats 800000

namespace Layout
variable {n : ℕ} (l : Layout n)

abbrev Openings := Fin l.groups → Sparse
abbrev Block := ∀ g : Fin l.groups, Column (l.width g)

def assemble (v : l.Block) : Scales n Goldilocks := fun r =>
  let p := l.index.symm r
  baseValue (v p.1 p.2)

theorem at_index (v : l.Block) (g : Fin l.groups) (j : Fin (l.width g)) :
    l.assemble v (l.index ⟨g,j⟩) = baseValue (v g j) := by
  exact congrArg (fun p : Σ g, Fin (l.width g) => baseValue (v p.1 p.2))
    (l.index.symm_apply_apply ⟨g,j⟩)

def combine (v : l.Block) (mix : Scales n Ext) :=
  ∑ g : Fin l.groups, ∑ j : Fin (l.width g),
    mix (l.index ⟨g,j⟩) * algebraMap Goldilocks Ext (baseValue (v g j))

theorem combine_eq (v : l.Block) (mix : Scales n Ext) :
    l.combine v mix = dot mix (fun j => algebraMap Goldilocks Ext (l.assemble v j)) := by
  rw [dot,← l.index.sum_comp,Fintype.sum_sigma]
  simp only [at_index,combine]

theorem total : ∑ g, l.width g = n := by
  simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr l.index

theorem count_le : l.groups ≤ n := by
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,l.total] using
    sum_le_sum (s := univ) (f := fun _ => 1) (g := l.width) (fun g _ => l.positive g)

def source (i : Fin 6) (cache : Cache) : Word i n := fun j =>
  l.assemble fun g => Backend.frozen (l.width g) cache (l.root g) (stage i).N.log2 j.val

variable {i : Fin 6} {t : ℕ} (api : Backend) (ops : l.Openings) (ids : Fin t → Col i)

def inspect (g : Fin l.groups) :=
  api.authenticate (l.width g) (l.root g) (stage i).N.log2 (Wire.positions ids)
    (ops g).symbols (ops g).siblings

def authenticate : Option (List Bytes) :=
  let traces := l.inspect api ops ids
  if ∀ g, (traces g).isSome then
    some (List.ofFn (fun g => (traces g).getD [])).flatten
  else none

def observe (mix : Scales n Ext) (j : Col i) :=
  l.combine (fun g => unpack (l.width g) (Wire.positions ids) (ops g).symbols j.val) mix

variable {l api ops ids} {b : Registry} {keys : List Bytes}

theorem recorded (auth : l.authenticate api ops ids = some keys) (g : Fin l.groups) :
    ∃ trace, l.inspect api ops ids g = some trace ∧ ∀ x ∈ trace, x ∈ keys := by
  unfold authenticate at auth
  dsimp only at auth
  split at auth
  · rename_i good
    obtain ⟨trace,eq⟩ := Option.isSome_iff_exists.mp (good g)
    refine ⟨trace,eq,?_⟩
    intro x hx
    rw [← Option.some.inj auth]
    exact List.mem_flatten.mpr ⟨trace,List.mem_ofFn.mpr ⟨g,by rw [eq]; rfl⟩,hx⟩
  contradiction

theorem observed (auth : l.authenticate api ops ids = some keys)
    (seen : ∀ x ∈ keys, b.has x ∧ b.hash x = api.hash x)
    (mix : Scales n Ext) (j : Col i) (hj : j ∈ picks ids) :
    l.observe ops ids mix j = dot mix (includeBase (l.source i b.cache) j) := by
  have same (g : Fin l.groups) :
      unpack (l.width g) (Wire.positions ids) (ops g).symbols j.val =
        Backend.frozen (l.width g) b.cache (l.root g) (stage i).N.log2 j.val := by
    obtain ⟨trace,check,sub⟩ := recorded auth g
    have logged : api.Seen b.cache trace := by
      intro x hx
      obtain ⟨h,eq⟩ := seen x (sub x hx)
      rw [← eq]
      exact h
    exact (api.flat_reads check logged (safe_self b _ _)).2 j.val ((mem_positions ids j).mpr hj)
  rw [observe,funext same,combine_eq]
  rfl

theorem committed {g : Fin l.groups} {H : Hash} {v : ℕ → Column (l.width g)}
    (log : Honest.Stored b H (Honest.tree H v (stage i).N.log2))
    (root : l.root g = Honest.root H v (stage i).N.log2)
    (j : Col i) (k : Fin (l.width g)) :
    l.source i b.cache j (l.index ⟨g,k⟩) = baseValue (v j.val k) := by
  have lt : j.val < 2^(stage i).N.log2 := by
    have eq := (powers i).1
    exact j.isLt.trans_eq (by rw [eq,Nat.log2_two_pow])
  rw [source,at_index,root,Honest.read log lt]

end Layout

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
