module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesAssist6
public import FormalProof4FHE.HasteBoots.HayateRustSnapshots

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace internalNode
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x2
  | 8 => 0x2
  | 9 => 0x2
  | 10 => 0x2
  | 11 => 0x2
  | 12 => 0x6
  | 13 => 0x6
  | 14 => 0xe
  | 15 => 0xe
  | 16 => 0x1e
  | 17 => 0x3e
  | 18 => 0x3e
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end internalNode

namespace helper97
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x2
  | 8 => 0x2
  | 9 => 0x2
  | 10 => 0x2
  | 11 => 0x2
  | 13 => 0x2
  | 14 => 0x2
  | 16 => 0x6
  | 17 => 0x2
  | 18 => 0x6
  | 19 => 0x2
  | 20 => 0x16
  | 22 => 0x2
  | 23 => 0x1e
  | 25 => 0x12
  | 26 => 0x12
  | 27 => 0x1e
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper97

namespace helper98
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper98

namespace helper99
def seen : Nat → Nat
  | 5 => 0x2
  | 10 => 0x2
  | 28 => 0x2
  | 30 => 0x2
  | 31 => 0x2
  | 34 => 0x2
  | 35 => 0x2
  | 37 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper99

namespace helper100
def seen : Nat → Nat
  | 30 => 0x4
  | 66 => 0x4
  | 69 => 0x4
  | 70 => 0x4
  | 73 => 0x4
  | 74 => 0x4
  | 76 => 0x4
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper100

namespace helper101
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper101

namespace helper102
def seen : Nat → Nat
  | 6 => 0x2
  | 8 => 0x6
  | 9 => 0x6
  | 10 => 0x6
  | 11 => 0x6
  | 12 => 0x6
  | 13 => 0x7dfde
  | 14 => 0x6
  | 15 => 0x7dfde
  | 17 => 0x6
  | 19 => 0x6
  | 20 => 0x6
  | 22 => 0x6
  | 23 => 0xe
  | 25 => 0x6
  | 26 => 0x8e
  | 27 => 0x6
  | 28 => 0x9e
  | 29 => 0x6
  | 30 => 0x9e
  | 31 => 0x6
  | 32 => 0x9e
  | 33 => 0x9e
  | 34 => 0x7dfde
  | 35 => 0x6
  | 36 => 0x9e
  | 37 => 0x9e
  | 38 => 0x6
  | 39 => 0x6
  | 40 => 0x9e
  | 41 => 0x7dfde
  | 42 => 0x6
  | 43 => 0x6
  | 44 => 0x9e
  | 45 => 0x7dfde
  | 46 => 0x6
  | 47 => 0x6
  | 48 => 0x9e
  | 49 => 0x7dfde
  | 50 => 0x6
  | 51 => 0xde
  | 52 => 0x86
  | 54 => 0x1de
  | 56 => 0x1de
  | 57 => 0x1de
  | 58 => 0x1de
  | 59 => 0x1de
  | 61 => 0x1de
  | 62 => 0x1de
  | 65 => 0x1de
  | 66 => 0x1de
  | 67 => 0x1de
  | 69 => 0xd7de
  | 70 => 0x1de
  | 71 => 0x3de
  | 72 => 0x7dfde
  | 73 => 0x5de
  | 74 => 0x3de
  | 75 => 0x7dfde
  | 76 => 0x5de
  | 77 => 0x3de
  | 78 => 0x3de
  | 79 => 0x7dfde
  | 80 => 0x5de
  | 81 => 0x5de
  | 82 => 0xd7de
  | 83 => 0x3de
  | 84 => 0x7dfde
  | 85 => 0x5de
  | 86 => 0x5de
  | 87 => 0xd7de
  | 88 => 0x5de
  | 89 => 0xd7de
  | 90 => 0x5de
  | 91 => 0x1d7de
  | 92 => 0x5de
  | 93 => 0x5de
  | 95 => 0x1d7de
  | 96 => 0xd5de
  | 97 => 0x5de
  | 99 => 0x1d7de
  | 100 => 0x5de
  | 101 => 0x1d7de
  | 103 => 0x5de
  | 104 => 0x1d7de
  | 106 => 0x5de
  | 107 => 0x1d7de
  | 108 => 0x5de
  | 109 => 0x3d7de
  | 110 => 0x5de
  | 112 => 0x3d7de
  | 113 => 0x5de
  | 115 => 0x3d7de
  | 116 => 0x5de
  | 118 => 0x3d7de
  | 119 => 0x5de
  | 120 => 0x5de
  | 121 => 0x3d7de
  | 122 => 0x5de
  | 123 => 0x5de
  | 124 => 0x3dfde
  | 125 => 0x5de
  | 126 => 0x5de
  | 127 => 0x5de
  | 128 => 0x3dfde
  | 129 => 0x15de
  | 130 => 0xd5de
  | 131 => 0x5de
  | 132 => 0x3dfde
  | 133 => 0x3dfde
  | 134 => 0x15de
  | 135 => 0x15de
  | 136 => 0xd5de
  | 137 => 0x5de
  | 138 => 0x3dfde
  | 140 => 0x3dfde
  | 141 => 0x15de
  | 142 => 0x5de
  | 144 => 0x7dfde
  | 145 => 0x3dfde
  | 146 => 0x15de
  | 148 => 0x7dfde
  | 149 => 0x7dfde
  | 150 => 0x7dfde
  | 152 => 0x15de
  | 155 => 0x7dfde
  | 156 => 0x7dfde
  | 157 => 0x7dfde
  | 159 => 0x15de
  | 161 => 0x7dfde
  | 162 => 0x7dfde
  | 163 => 0x7dfde
  | 164 => 0x7dfde
  | 165 => 0x15de
  | 166 => 0x7dfde
  | 167 => 0x7dfde
  | 168 => 0x15de
  | 169 => 0x15de
  | 170 => 0x7dfde
  | 171 => 0x7dfde
  | 172 => 0x55de
  | 173 => 0x15de
  | 174 => 0x7dfde
  | 175 => 0x7dfde
  | 176 => 0xd5de
  | 177 => 0x15de
  | 178 => 0x7dfde
  | 179 => 0x7dfde
  | 180 => 0x7dfde
  | 181 => 0xd5de
  | 182 => 0x15de
  | 183 => 0x7dfde
  | 184 => 0x7dfde
  | 185 => 0xd5de
  | 186 => 0x15de
  | 187 => 0x15de
  | 188 => 0x7dfde
  | 189 => 0x7dfde
  | 190 => 0xd5de
  | 191 => 0x15de
  | 192 => 0x7dfde
  | 193 => 0xd5de
  | 194 => 0x15de
  | 195 => 0x7dfde
  | 196 => 0x7dfde
  | 197 => 0xd5de
  | 198 => 0x15de
  | 199 => 0x7dfde
  | 200 => 0xd5de
  | 201 => 0xd5de
  | 202 => 0xd5de
  | 203 => 0xd5de
  | 204 => 0xd5de
  | 205 => 0xd5de
  | 206 => 0xd5de
  | 207 => 0x7dfde
  | 208 => 0x7dfde
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper102

namespace helper103
def seen : Nat → Nat
  | 30 => 0x4
  | 66 => 0x4
  | 69 => 0x4
  | 70 => 0x4
  | 73 => 0x4
  | 74 => 0x4
  | 76 => 0x4
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper103

namespace helper104
def seen : Nat → Nat
  | 11 => 0x2
  | 45 => 0x4
  | 49 => 0x4
  | 52 => 0x8
  | 55 => 0x8
  | 58 => 0x18
  | 59 => 0x38
  | 60 => 0x38
  | 61 => 0x38
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper104

namespace helper105
def seen : Nat → Nat
  | 12 => 0x2
  | 13 => 0x4
  | 16 => 0x6
  | 17 => 0x6
  | 18 => 0x6
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper105

namespace helper106
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x2
  | 8 => 0x2
  | 9 => 0x2
  | 10 => 0x2
  | 11 => 0x2
  | 13 => 0x2
  | 14 => 0x2
  | 16 => 0x6
  | 17 => 0x2
  | 18 => 0x6
  | 19 => 0x2
  | 20 => 0x16
  | 22 => 0x2
  | 23 => 0x1e
  | 25 => 0x12
  | 26 => 0x12
  | 27 => 0x1e
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper106

namespace extensionFixed
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x2
  | 8 => 0x2
  | 9 => 0x2
  | 10 => 0x2
  | 11 => 0x2
  | 13 => 0x2
  | 14 => 0x2
  | 16 => 0x6
  | 17 => 0x2
  | 18 => 0x6
  | 19 => 0x2
  | 20 => 0x16
  | 22 => 0x2
  | 23 => 0x1e
  | 25 => 0x12
  | 26 => 0x12
  | 27 => 0x1e
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end extensionFixed

namespace tableCallback
def seen : Nat → Nat
  | 3 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end tableCallback

namespace helper109
def seen : Nat → Nat
  | 5 => 0x2
  | 10 => 0x2
  | 28 => 0x2
  | 30 => 0x2
  | 31 => 0x2
  | 34 => 0x2
  | 35 => 0x2
  | 37 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper109

namespace helper110
def seen : Nat → Nat
  | 6 => 0x2
  | 8 => 0x6
  | 9 => 0x6
  | 10 => 0x6
  | 11 => 0x6
  | 12 => 0x6
  | 13 => 0xffde
  | 14 => 0x6
  | 15 => 0xffde
  | 17 => 0x6
  | 19 => 0x6
  | 20 => 0x6
  | 22 => 0x6
  | 23 => 0xe
  | 25 => 0x6
  | 26 => 0x8e
  | 27 => 0x6
  | 28 => 0x9e
  | 29 => 0x6
  | 30 => 0x9e
  | 31 => 0x6
  | 32 => 0x9e
  | 33 => 0x9e
  | 34 => 0xffde
  | 35 => 0x6
  | 36 => 0x9e
  | 37 => 0x9e
  | 38 => 0x6
  | 39 => 0x6
  | 40 => 0x9e
  | 41 => 0xffde
  | 42 => 0x6
  | 43 => 0x6
  | 44 => 0x9e
  | 45 => 0xffde
  | 46 => 0x6
  | 47 => 0x6
  | 48 => 0x9e
  | 49 => 0xffde
  | 50 => 0x6
  | 51 => 0xde
  | 52 => 0x86
  | 54 => 0x1de
  | 56 => 0x1de
  | 57 => 0x1de
  | 58 => 0x1de
  | 59 => 0x1de
  | 61 => 0x1de
  | 62 => 0x1de
  | 65 => 0x1de
  | 66 => 0x1de
  | 67 => 0x1de
  | 69 => 0xfde
  | 70 => 0x1de
  | 71 => 0x3de
  | 72 => 0xffde
  | 73 => 0x5de
  | 74 => 0x3de
  | 75 => 0xffde
  | 76 => 0x5de
  | 77 => 0x3de
  | 78 => 0x3de
  | 79 => 0xffde
  | 80 => 0x5de
  | 81 => 0x5de
  | 82 => 0xfde
  | 83 => 0x3de
  | 84 => 0xffde
  | 85 => 0x5de
  | 86 => 0x5de
  | 87 => 0xfde
  | 88 => 0x5de
  | 89 => 0x5de
  | 90 => 0xfde
  | 91 => 0x5de
  | 92 => 0xdde
  | 93 => 0x2fde
  | 94 => 0xdde
  | 96 => 0x2fde
  | 97 => 0xdde
  | 99 => 0x2fde
  | 100 => 0xdde
  | 101 => 0xdde
  | 102 => 0x2fde
  | 103 => 0xdde
  | 104 => 0x2fde
  | 105 => 0x2fde
  | 106 => 0x6fde
  | 108 => 0x6fde
  | 110 => 0x6fde
  | 112 => 0x6fde
  | 113 => 0x6fde
  | 114 => 0x7fde
  | 115 => 0x7fde
  | 116 => 0x7fde
  | 117 => 0x7fde
  | 118 => 0x7fde
  | 120 => 0x7fde
  | 122 => 0xffde
  | 123 => 0x7fde
  | 125 => 0xffde
  | 126 => 0xffde
  | 127 => 0xffde
  | 130 => 0xffde
  | 131 => 0xffde
  | 132 => 0xffde
  | 134 => 0xffde
  | 135 => 0xffde
  | 136 => 0xffde
  | 137 => 0xffde
  | 138 => 0xffde
  | 139 => 0xffde
  | 140 => 0xffde
  | 141 => 0xffde
  | 142 => 0xffde
  | 143 => 0xffde
  | 144 => 0xffde
  | 145 => 0xffde
  | 146 => 0xffde
  | 147 => 0xffde
  | 148 => 0xffde
  | 149 => 0xffde
  | 150 => 0xffde
  | 151 => 0xffde
  | 152 => 0xffde
  | 153 => 0xffde
  | 154 => 0xffde
  | 155 => 0xffde
  | 156 => 0xffde
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper110

namespace helper111
def seen : Nat → Nat
  | 3 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper111


end FormalProof4FHE.HasteBoots.HayateRustSource
