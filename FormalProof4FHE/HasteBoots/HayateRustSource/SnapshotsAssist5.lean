module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesAssist5
public import FormalProof4FHE.HasteBoots.HayateRustSnapshots

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace drawRows
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end drawRows

namespace helper81
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper81

namespace multiPath
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end multiPath

namespace helper83
def seen : Nat → Nat
  | 3 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper83

namespace stackedBind
def seen : Nat → Nat
  | 20 => 0x6
  | 37 => 0x6
  | 46 => 0x6
  | 59 => 0x6
  | 93 => 0x2
  | 94 => 0x2
  | 95 => 0x2
  | 96 => 0x2
  | 97 => 0x2
  | 98 => 0x2
  | 100 => 0x2
  | 102 => 0x6
  | 103 => 0x2
  | 105 => 0x6
  | 106 => 0x6
  | 108 => 0x6
  | 109 => 0x6
  | 110 => 0x6
  | 112 => 0xe
  | 114 => 0x6
  | 116 => 0xe
  | 117 => 0x6
  | 118 => 0xe
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end stackedBind

namespace helper85
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper85

namespace helper86
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper86

namespace plainDigest
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x2
  | 8 => 0x2
  | 9 => 0x2
  | 10 => 0x2
  | 12 => 0x2
  | 13 => 0x2
  | 15 => 0x6
  | 16 => 0x2
  | 17 => 0x6
  | 18 => 0x2
  | 19 => 0x16
  | 20 => 0x2
  | 21 => 0x1e
  | 23 => 0x2
  | 25 => 0x12
  | 26 => 0x12
  | 27 => 0x1e
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end plainDigest

namespace helper88
def seen : Nat → Nat
  | 11 => 0x7fffe
  | 14 => 0x7fffe
  | 15 => 0x2
  | 16 => 0x2
  | 17 => 0x2
  | 18 => 0x2
  | 19 => 0x2
  | 20 => 0x7fffe
  | 21 => 0x2
  | 22 => 0x2
  | 23 => 0x2
  | 24 => 0x7fffe
  | 25 => 0x2
  | 26 => 0x2
  | 27 => 0x2
  | 28 => 0x2
  | 29 => 0x2
  | 30 => 0x2
  | 31 => 0x2
  | 32 => 0x2
  | 33 => 0x2
  | 34 => 0x2
  | 35 => 0x2
  | 36 => 0x2
  | 37 => 0x2
  | 38 => 0x2
  | 39 => 0x2
  | 40 => 0x2
  | 41 => 0x2
  | 42 => 0x2
  | 43 => 0x2
  | 44 => 0x2
  | 45 => 0x3fffe
  | 46 => 0x2
  | 48 => 0x2
  | 50 => 0x2
  | 51 => 0x2
  | 53 => 0x2
  | 54 => 0x7fffe
  | 55 => 0x2
  | 56 => 0x2
  | 57 => 0x7fffe
  | 58 => 0x2
  | 59 => 0x2
  | 60 => 0x2
  | 61 => 0x6
  | 62 => 0x6
  | 63 => 0x6
  | 64 => 0x6
  | 65 => 0x6
  | 67 => 0x6
  | 69 => 0xe
  | 70 => 0x6
  | 72 => 0xe
  | 73 => 0xe
  | 74 => 0x7fffe
  | 75 => 0xe
  | 76 => 0xe
  | 77 => 0xe
  | 78 => 0xe
  | 79 => 0xe
  | 80 => 0xe
  | 81 => 0xe
  | 82 => 0x2e
  | 83 => 0xe
  | 84 => 0xe
  | 85 => 0x7fffe
  | 86 => 0x3e
  | 87 => 0x2e
  | 88 => 0xe
  | 89 => 0x803e
  | 90 => 0x803e
  | 92 => 0x807e
  | 93 => 0x807e
  | 95 => 0x807e
  | 96 => 0x807e
  | 97 => 0x80fe
  | 98 => 0x80fe
  | 99 => 0x80fe
  | 100 => 0x80fe
  | 101 => 0x80fe
  | 103 => 0x80fe
  | 105 => 0x180fe
  | 106 => 0x80fe
  | 109 => 0x180fe
  | 110 => 0x7fffe
  | 113 => 0x180fe
  | 114 => 0x7fffe
  | 116 => 0x180fe
  | 117 => 0x180fe
  | 118 => 0x180fe
  | 119 => 0x180fe
  | 120 => 0x181fe
  | 121 => 0x181fe
  | 122 => 0x181fe
  | 123 => 0x181fe
  | 124 => 0x181fe
  | 126 => 0x181fe
  | 128 => 0x183fe
  | 129 => 0x181fe
  | 131 => 0x187fe
  | 132 => 0x7fffe
  | 133 => 0x187fe
  | 134 => 0x187fe
  | 135 => 0x187fe
  | 136 => 0x187fe
  | 137 => 0x187fe
  | 138 => 0x187fe
  | 139 => 0x7fffe
  | 140 => 0x187fe
  | 141 => 0x187fe
  | 142 => 0x187fe
  | 143 => 0x18ffe
  | 145 => 0x18ffe
  | 147 => 0x18ffe
  | 148 => 0x18ffe
  | 150 => 0x18ffe
  | 151 => 0x18ffe
  | 153 => 0x18ffe
  | 154 => 0x18ffe
  | 155 => 0x18ffe
  | 156 => 0x18ffe
  | 157 => 0x18ffe
  | 158 => 0x3fffe
  | 159 => 0x18ffe
  | 160 => 0x19ffe
  | 161 => 0x7fffe
  | 162 => 0x1affe
  | 163 => 0x19ffe
  | 164 => 0x7fffe
  | 165 => 0x1affe
  | 166 => 0x19ffe
  | 167 => 0x19ffe
  | 168 => 0x7fffe
  | 169 => 0x1affe
  | 170 => 0x1affe
  | 171 => 0x19ffe
  | 172 => 0x19ffe
  | 173 => 0x1affe
  | 174 => 0x1affe
  | 175 => 0x19ffe
  | 176 => 0x39ffe
  | 177 => 0x1effe
  | 178 => 0x19ffe
  | 179 => 0x1effe
  | 180 => 0x19ffe
  | 181 => 0x1effe
  | 182 => 0x1effe
  | 183 => 0x39ffe
  | 184 => 0x1effe
  | 185 => 0x1effe
  | 186 => 0x39ffe
  | 187 => 0x39ffe
  | 188 => 0x1effe
  | 189 => 0x3fffe
  | 190 => 0x1effe
  | 192 => 0x3fffe
  | 193 => 0x1effe
  | 195 => 0x3fffe
  | 196 => 0x1effe
  | 198 => 0x3fffe
  | 199 => 0x1effe
  | 200 => 0x3fffe
  | 201 => 0x3fffe
  | 202 => 0x1effe
  | 203 => 0x1effe
  | 204 => 0x3fffe
  | 206 => 0x3fffe
  | 207 => 0x1effe
  | 209 => 0x3fffe
  | 210 => 0x3fffe
  | 211 => 0x1effe
  | 213 => 0x3fffe
  | 214 => 0x7fffe
  | 215 => 0x1effe
  | 216 => 0x3fffe
  | 217 => 0x3fffe
  | 218 => 0x1effe
  | 219 => 0x7fffe
  | 220 => 0x3fffe
  | 221 => 0x1effe
  | 222 => 0x1effe
  | 223 => 0x3fffe
  | 224 => 0x1effe
  | 225 => 0x1effe
  | 226 => 0x7fffe
  | 227 => 0x1effe
  | 228 => 0x1effe
  | 229 => 0x1effe
  | 230 => 0x7fffe
  | 231 => 0x7fffe
  | 232 => 0x1effe
  | 233 => 0x1effe
  | 234 => 0x1effe
  | 235 => 0x7fffe
  | 236 => 0x1effe
  | 237 => 0x1effe
  | 238 => 0x1effe
  | 239 => 0x7fffe
  | 240 => 0x1effe
  | 241 => 0x1effe
  | 242 => 0x1effe
  | 243 => 0x7fffe
  | 244 => 0x1effe
  | 245 => 0x1effe
  | 246 => 0x1effe
  | 247 => 0x7fffe
  | 248 => 0x1effe
  | 249 => 0x1effe
  | 250 => 0x1effe
  | 251 => 0x1effe
  | 252 => 0x7fffe
  | 253 => 0x1effe
  | 254 => 0x1effe
  | 255 => 0x1effe
  | 256 => 0x1effe
  | 257 => 0x7fffe
  | 258 => 0x1effe
  | 259 => 0x1effe
  | 260 => 0x1effe
  | 261 => 0x1effe
  | 262 => 0x7fffe
  | 263 => 0x1effe
  | 264 => 0x1effe
  | 265 => 0x1effe
  | 266 => 0x1effe
  | 267 => 0x7fffe
  | 268 => 0x7fffe
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper88

namespace helper89
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper89

namespace helper90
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

end helper90

namespace helper91
def seen : Nat → Nat
  | 3 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper91

namespace helper92
def seen : Nat → Nat
  | 10 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper92

namespace extensionHash
def seen : Nat → Nat
  | 3 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end extensionHash

namespace helper94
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

end helper94

namespace liftDigest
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

end liftDigest


end FormalProof4FHE.HasteBoots.HayateRustSource
