module
public import FormalProof4FHE.HasteBoots.HayateRustEntrypoint

@[expose] public section
/-!
# Unique PC and switch destinations throughout the extracted method table
-/
namespace FormalProof4FHE.HasteBoots.HayateRustAddresses

open HayateRustMir HayateRustLeave HayateRustSource
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

set_option maxHeartbeats 18000000
def distinct : Terminator → Bool
  | .switchInt _ table _ => decide (table.map Prod.fst).Nodup
  | _ => true

/-- Block numbers can have gaps after unreachable unwind blocks have
been discarded. The source order still uniquely determines each block. -/
def ordered : Nat → List Block → Bool
  | _,[] => true
  | n,b :: rest => n ≤ b.number && distinct b.endOp && ordered (b.number+1) rest

theorem valid (i : Nat) : ordered 0 (methods i).blocks = true :=
  match i with
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | 4 => by decide +kernel
  | 5 => by decide +kernel
  | 6 => by decide +kernel
  | 7 => by decide +kernel
  | 8 => by decide +kernel
  | 9 => by decide +kernel
  | 10 => by decide +kernel
  | 11 => by decide +kernel
  | 12 => by decide +kernel
  | 13 => by decide +kernel
  | 14 => by decide +kernel
  | 15 => by decide +kernel
  | 16 => by decide +kernel
  | 17 => by decide +kernel
  | 18 => by decide +kernel
  | 19 => by decide +kernel
  | 20 => by decide +kernel
  | 21 => by decide +kernel
  | 22 => by decide +kernel
  | 23 => by decide +kernel
  | 24 => by decide +kernel
  | 25 => by decide +kernel
  | 26 => by decide +kernel
  | 27 => by decide +kernel
  | 28 => by decide +kernel
  | 29 => by decide +kernel
  | 30 => by decide +kernel
  | 31 => by decide +kernel
  | 32 => by decide +kernel
  | 33 => by decide +kernel
  | 34 => by decide +kernel
  | 35 => by decide +kernel
  | 36 => by decide +kernel
  | 37 => by decide +kernel
  | 38 => by decide +kernel
  | 39 => by decide +kernel
  | 40 => by decide +kernel
  | 41 => by decide +kernel
  | 42 => by decide +kernel
  | 43 => by decide +kernel
  | 44 => by decide +kernel
  | 45 => by decide +kernel
  | 46 => by decide +kernel
  | 47 => by decide +kernel
  | 48 => by decide +kernel
  | 49 => by decide +kernel
  | 50 => by decide +kernel
  | 51 => by decide +kernel
  | 52 => by decide +kernel
  | 53 => by decide +kernel
  | 54 => by decide +kernel
  | 55 => by decide +kernel
  | 56 => by decide +kernel
  | 57 => by decide +kernel
  | 58 => by decide +kernel
  | 59 => by decide +kernel
  | 60 => by decide +kernel
  | 61 => by decide +kernel
  | 62 => by decide +kernel
  | 63 => by decide +kernel
  | 64 => by decide +kernel
  | 65 => by decide +kernel
  | 66 => by decide +kernel
  | 67 => by decide +kernel
  | 68 => by decide +kernel
  | 69 => by decide +kernel
  | 70 => by decide +kernel
  | 71 => by decide +kernel
  | 72 => by decide +kernel
  | 73 => by decide +kernel
  | 74 => by decide +kernel
  | 75 => by decide +kernel
  | 76 => by decide +kernel
  | 77 => by decide +kernel
  | 78 => by decide +kernel
  | 79 => by decide +kernel
  | 80 => by decide +kernel
  | 81 => by decide +kernel
  | 82 => by decide +kernel
  | 83 => by decide +kernel
  | 84 => by decide +kernel
  | 85 => by decide +kernel
  | 86 => by decide +kernel
  | 87 => by decide +kernel
  | 88 => by decide +kernel
  | 89 => by decide +kernel
  | 90 => by decide +kernel
  | 91 => by decide +kernel
  | 92 => by decide +kernel
  | 93 => by decide +kernel
  | 94 => by decide +kernel
  | 95 => by decide +kernel
  | 96 => by decide +kernel
  | 97 => by decide +kernel
  | 98 => by decide +kernel
  | 99 => by decide +kernel
  | 100 => by decide +kernel
  | 101 => by decide +kernel
  | 102 => by decide +kernel
  | 103 => by decide +kernel
  | 104 => by decide +kernel
  | 105 => by decide +kernel
  | 106 => by decide +kernel
  | 107 => by decide +kernel
  | 108 => by decide +kernel
  | 109 => by decide +kernel
  | 110 => by decide +kernel
  | 111 => by decide +kernel
  | 112 => by decide +kernel
  | 113 => by decide +kernel
  | 114 => by decide +kernel
  | 115 => by decide +kernel
  | 116 => by decide +kernel
  | 117 => by decide +kernel
  | 118 => by decide +kernel
  | 119 => by decide +kernel
  | 120 => by decide +kernel
  | 121 => by decide +kernel
  | 122 => by decide +kernel
  | 123 => by decide +kernel
  | 124 => by decide +kernel
  | 125 => by decide +kernel
  | 126 => by decide +kernel
  | 127 => by decide +kernel
  | 128 => by decide +kernel
  | 129 => by decide +kernel
  | 130 => by decide +kernel
  | 131 => by decide +kernel
  | 132 => by decide +kernel
  | 133 => by decide +kernel
  | 134 => by decide +kernel
  | 135 => by decide +kernel
  | 136 => by decide +kernel
  | 137 => by decide +kernel
  | 138 => by decide +kernel
  | 139 => by decide +kernel
  | 140 => by decide +kernel
  | 141 => by decide +kernel
  | 142 => by decide +kernel
  | 143 => by decide +kernel
  | 144 => by decide +kernel
  | 145 => by decide +kernel
  | 146 => by decide +kernel
  | 147 => by decide +kernel
  | 148 => by decide +kernel
  | 149 => by decide +kernel
  | 150 => by decide +kernel
  | 151 => by decide +kernel
  | 152 => by decide +kernel
  | 153 => by decide +kernel
  | 154 => by decide +kernel
  | 155 => by decide +kernel
  | 156 => by decide +kernel
  | 157 => by decide +kernel
  | 158 => by decide +kernel
  | 159 => by decide +kernel
  | 160 => by decide +kernel
  | 161 => by decide +kernel
  | 162 => by decide +kernel
  | 163 => by decide +kernel
  | 164 => by decide +kernel
  | 165 => by decide +kernel
  | 166 => by decide +kernel
  | 167 => by decide +kernel
  | 168 => by decide +kernel
  | 169 => by decide +kernel
  | 170 => by decide +kernel
  | 171 => by decide +kernel
  | 172 => by decide +kernel
  | 173 => by decide +kernel
  | 174 => by decide +kernel
  | 175 => by decide +kernel
  | 176 => by decide +kernel
  | 177 => by decide +kernel
  | 178 => by decide +kernel
  | 179 => by decide +kernel
  | 180 => by decide +kernel
  | 181 => by decide +kernel
  | 182 => by decide +kernel
  | _+183 => by change ordered 0 v16.blocks.blocks = true; decide +kernel

theorem block {bb : Block} {n : Nat} {bs : List Block}
    (h : ordered n bs = true) (mem : bb ∈ bs) :
    n ≤ bb.number ∧ distinct bb.endOp = true ∧
      bs.find? (fun b => b.number+1 == bb.number+1) = some bb := by
  induction bs generalizing n with
  | nil => cases mem
  | cons b bs ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨h.1.1,h.1.2,by simp⟩
    · obtain ⟨later,ok,eq⟩ := ih h.2 mem
      refine ⟨Nat.le_trans h.1.1 (Nat.le_of_succ_le later),ok,?_⟩
      have different : b.number ≠ bb.number := by omega
      simpa [different] using eq

variable {table : List (Nat × Nat)} {n dst : Nat}

theorem lookup (h : (table.map Prod.fst).Nodup) (hit : (n,dst) ∈ table) :
    select n table = some dst := by
  induction table with
  | nil => cases hit
  | cons p t ih =>
    obtain ⟨k,d⟩ := p
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hit with eq|mem
    · cases eq
      simp [select]
    · have ne : n ≠ k := fun eq =>
        fresh (List.mem_map.mpr ⟨_,mem,eq⟩)
      simpa [select,ne] using ih tail mem

theorem missing (h : n ∉ table.map Prod.fst) : select n table = none := by
  have ok := selected n table
  cases e : select n table with
  | none => rfl
  | some i =>
    rw [e] at ok
    exact (h (List.mem_map.mpr ⟨_,ok,rfl⟩)).elim
end
end FormalProof4FHE.HasteBoots.HayateRustAddresses
