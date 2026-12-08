import KazaziFourWords

namespace Kazazi.FourSwitch

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
def archiveRow : Nat → Row
| 0 => ⟨0,0,[0,2,4,6],.smaller⟩
| 1 => ⟨1,0,[0,3,4,6],.smaller⟩
| 2 => ⟨2,0,[0,2,5,6],.smaller⟩
| 3 => ⟨3,0,[0,3,5,6],.smaller⟩
| 4 => ⟨4,0,[0,2,4,7],.smaller⟩
| 5 => ⟨5,0,[0,3,4,7],.intermediate⟩
| 6 => ⟨6,0,[0,2,5,7],.smaller⟩
| 7 => ⟨7,0,[0,3,5,7],.direct⟩
| 8 => ⟨8,0,[0,2,6,4],.smaller⟩
| 9 => ⟨9,0,[0,3,6,4],.direct⟩
| 10 => ⟨10,0,[0,2,7,4],.smaller⟩
| 11 => ⟨11,0,[0,3,7,4],.direct⟩
| 12 => ⟨12,0,[0,2,6,5],.smaller⟩
| 13 => ⟨13,0,[0,3,6,5],.direct⟩
| 14 => ⟨14,0,[0,2,7,5],.smaller⟩
| 15 => ⟨15,0,[0,3,7,5],.smaller⟩
| 16 => ⟨16,0,[0,4,2,6],.smaller⟩
| 17 => ⟨17,0,[0,5,2,6],.smaller⟩
| 18 => ⟨18,0,[0,4,3,6],.smaller⟩
| 19 => ⟨19,0,[0,5,3,6],.smaller⟩
| 20 => ⟨20,0,[0,4,2,7],.direct⟩
| 21 => ⟨21,0,[0,5,2,7],.direct⟩
| 22 => ⟨22,0,[0,4,3,7],.direct⟩
| 23 => ⟨23,0,[0,5,3,7],.smaller⟩
| 24 => ⟨24,0,[0,4,6,2],.smaller⟩
| 25 => ⟨25,0,[0,5,6,2],.direct⟩
| 26 => ⟨26,0,[0,4,7,2],.direct⟩
| 27 => ⟨27,0,[0,5,7,2],.intermediate⟩
| 28 => ⟨28,0,[0,4,6,3],.smaller⟩
| 29 => ⟨29,0,[0,5,6,3],.direct⟩
| 30 => ⟨30,0,[0,4,7,3],.direct⟩
| 31 => ⟨31,0,[0,5,7,3],.direct⟩
| 32 => ⟨32,0,[0,6,2,4],.smaller⟩
| 33 => ⟨33,0,[0,7,2,4],.smaller⟩
| 34 => ⟨34,0,[0,6,3,4],.direct⟩
| 35 => ⟨35,0,[0,7,3,4],.direct⟩
| 36 => ⟨36,0,[0,6,2,5],.direct⟩
| 37 => ⟨37,0,[0,7,2,5],.direct⟩
| 38 => ⟨38,0,[0,6,3,5],.intermediate⟩
| 39 => ⟨39,0,[0,7,3,5],.direct⟩
| 40 => ⟨40,0,[0,6,4,2],.squares⟩
| 41 => ⟨41,0,[0,7,4,2],.direct⟩
| 42 => ⟨42,0,[0,6,5,2],.direct⟩
| 43 => ⟨43,0,[0,7,5,2],.smaller⟩
| 44 => ⟨44,0,[0,6,4,3],.direct⟩
| 45 => ⟨45,0,[0,7,4,3],.intermediate⟩
| 46 => ⟨46,0,[0,6,5,3],.smaller⟩
| 47 => ⟨47,0,[0,7,5,3],.smaller⟩
| 48 => ⟨48,1,[0,2,4,6],.smaller⟩
| 49 => ⟨49,1,[0,3,4,6],.smaller⟩
| 50 => ⟨50,1,[0,2,5,6],.smaller⟩
| 51 => ⟨51,1,[0,3,5,6],.smaller⟩
| 52 => ⟨52,1,[0,2,4,7],.smaller⟩
| 53 => ⟨53,1,[0,3,4,7],.direct⟩
| 54 => ⟨54,1,[0,2,5,7],.smaller⟩
| 55 => ⟨55,1,[0,3,5,7],.direct⟩
| 56 => ⟨56,1,[0,2,6,4],.smaller⟩
| 57 => ⟨57,1,[0,3,6,4],.direct⟩
| 58 => ⟨58,1,[0,2,7,4],.smaller⟩
| 59 => ⟨59,1,[0,3,7,4],.direct⟩
| 60 => ⟨60,1,[0,2,6,5],.smaller⟩
| 61 => ⟨61,1,[0,3,6,5],.direct⟩
| 62 => ⟨62,1,[0,2,7,5],.smaller⟩
| 63 => ⟨63,1,[0,3,7,5],.smaller⟩
| 64 => ⟨64,1,[0,4,2,6],.smaller⟩
| 65 => ⟨65,1,[0,5,2,6],.smaller⟩
| 66 => ⟨66,1,[0,4,3,6],.smaller⟩
| 67 => ⟨67,1,[0,5,3,6],.smaller⟩
| 68 => ⟨68,1,[0,4,2,7],.direct⟩
| 69 => ⟨69,1,[0,5,2,7],.direct⟩
| 70 => ⟨70,1,[0,4,3,7],.direct⟩
| 71 => ⟨71,1,[0,5,3,7],.smaller⟩
| 72 => ⟨72,2,[0,2,4,6],.smaller⟩
| 73 => ⟨73,2,[0,2,5,6],.smaller⟩
| 74 => ⟨74,2,[0,2,4,7],.smaller⟩
| 75 => ⟨75,2,[0,2,5,7],.smaller⟩
| 76 => ⟨76,2,[0,2,6,4],.smaller⟩
| 77 => ⟨77,2,[0,2,7,4],.smaller⟩
| 78 => ⟨78,2,[0,2,6,5],.smaller⟩
| 79 => ⟨79,2,[0,2,7,5],.smaller⟩
| 80 => ⟨80,2,[0,4,2,6],.smaller⟩
| 81 => ⟨81,2,[0,5,2,6],.smaller⟩
| 82 => ⟨82,2,[0,4,2,7],.direct⟩
| 83 => ⟨83,2,[0,5,2,7],.smaller⟩
| 84 => ⟨84,2,[0,4,6,2],.smaller⟩
| 85 => ⟨85,2,[0,5,6,2],.direct⟩
| 86 => ⟨86,2,[0,4,7,2],.direct⟩
| 87 => ⟨87,2,[0,5,7,2],.direct⟩
| 88 => ⟨88,2,[0,6,2,4],.smaller⟩
| 89 => ⟨89,2,[0,7,2,4],.smaller⟩
| 90 => ⟨90,2,[0,6,2,5],.direct⟩
| 91 => ⟨91,2,[0,7,2,5],.direct⟩
| 92 => ⟨92,2,[0,6,4,2],.direct⟩
| 93 => ⟨93,2,[0,7,4,2],.direct⟩
| 94 => ⟨94,2,[0,6,5,2],.smaller⟩
| 95 => ⟨95,2,[0,7,5,2],.smaller⟩
| 96 => ⟨96,3,[0,2,4,6],.smaller⟩
| 97 => ⟨97,3,[0,2,5,6],.smaller⟩
| 98 => ⟨98,3,[0,2,4,7],.smaller⟩
| 99 => ⟨99,3,[0,2,5,7],.smaller⟩
| 100 => ⟨100,3,[0,2,6,4],.smaller⟩
| 101 => ⟨101,3,[0,2,7,4],.smaller⟩
| 102 => ⟨102,3,[0,2,6,5],.smaller⟩
| 103 => ⟨103,3,[0,2,7,5],.smaller⟩
| 104 => ⟨104,3,[0,4,2,6],.smaller⟩
| 105 => ⟨105,3,[0,5,2,6],.smaller⟩
| 106 => ⟨106,3,[0,4,2,7],.direct⟩
| 107 => ⟨107,3,[0,5,2,7],.smaller⟩
| 108 => ⟨108,4,[0,2,4,6],.smaller⟩
| 109 => ⟨109,4,[0,3,4,6],.smaller⟩
| 110 => ⟨110,4,[0,2,4,7],.smaller⟩
| 111 => ⟨111,4,[0,3,4,7],.direct⟩
| 112 => ⟨112,4,[0,2,6,4],.smaller⟩
| 113 => ⟨113,4,[0,3,6,4],.direct⟩
| 114 => ⟨114,4,[0,2,7,4],.smaller⟩
| 115 => ⟨115,4,[0,3,7,4],.smaller⟩
| 116 => ⟨116,4,[0,4,2,6],.smaller⟩
| 117 => ⟨117,4,[0,4,3,6],.smaller⟩
| 118 => ⟨118,4,[0,4,2,7],.direct⟩
| 119 => ⟨119,4,[0,4,3,7],.smaller⟩
| 120 => ⟨120,4,[0,4,6,2],.smaller⟩
| 121 => ⟨121,4,[0,4,7,2],.direct⟩
| 122 => ⟨122,4,[0,4,6,3],.smaller⟩
| 123 => ⟨123,4,[0,4,7,3],.direct⟩
| 124 => ⟨124,4,[0,6,2,4],.smaller⟩
| 125 => ⟨125,4,[0,7,2,4],.smaller⟩
| 126 => ⟨126,4,[0,6,3,4],.direct⟩
| 127 => ⟨127,4,[0,7,3,4],.direct⟩
| 128 => ⟨128,4,[0,6,4,2],.direct⟩
| 129 => ⟨129,4,[0,7,4,2],.smaller⟩
| 130 => ⟨130,4,[0,6,4,3],.smaller⟩
| 131 => ⟨131,4,[0,7,4,3],.smaller⟩
| 132 => ⟨132,5,[0,2,4,6],.smaller⟩
| 133 => ⟨133,5,[0,3,4,6],.smaller⟩
| 134 => ⟨134,5,[0,2,4,7],.smaller⟩
| 135 => ⟨135,5,[0,3,4,7],.direct⟩
| 136 => ⟨136,5,[0,2,6,4],.smaller⟩
| 137 => ⟨137,5,[0,3,6,4],.direct⟩
| 138 => ⟨138,5,[0,2,7,4],.smaller⟩
| 139 => ⟨139,5,[0,3,7,4],.smaller⟩
| 140 => ⟨140,5,[0,4,2,6],.smaller⟩
| 141 => ⟨141,5,[0,4,3,6],.smaller⟩
| 142 => ⟨142,5,[0,4,2,7],.direct⟩
| 143 => ⟨143,5,[0,4,3,7],.smaller⟩
| 144 => ⟨144,6,[0,2,4,6],.smaller⟩
| 145 => ⟨145,6,[0,2,4,7],.smaller⟩
| 146 => ⟨146,6,[0,2,6,4],.smaller⟩
| 147 => ⟨147,6,[0,2,7,4],.smaller⟩
| 148 => ⟨148,6,[0,4,2,6],.smaller⟩
| 149 => ⟨149,6,[0,4,2,7],.smaller⟩
| 150 => ⟨150,6,[0,4,6,2],.smaller⟩
| 151 => ⟨151,6,[0,4,7,2],.direct⟩
| 152 => ⟨152,6,[0,6,2,4],.smaller⟩
| 153 => ⟨153,6,[0,7,2,4],.smaller⟩
| 154 => ⟨154,6,[0,6,4,2],.smaller⟩
| 155 => ⟨155,6,[0,7,4,2],.smaller⟩
| 156 => ⟨156,7,[0,2,4,6],.smaller⟩
| 157 => ⟨157,7,[0,2,4,7],.smaller⟩
| 158 => ⟨158,7,[0,2,6,4],.smaller⟩
| 159 => ⟨159,7,[0,2,7,4],.smaller⟩
| 160 => ⟨160,7,[0,4,2,6],.smaller⟩
| 161 => ⟨161,7,[0,4,2,7],.smaller⟩
| 162 => ⟨162,8,[0,2,4,6],.smaller⟩
| 163 => ⟨163,8,[0,3,4,6],.smaller⟩
| 164 => ⟨164,8,[0,2,5,6],.smaller⟩
| 165 => ⟨165,8,[0,3,5,6],.smaller⟩
| 166 => ⟨166,8,[0,2,6,4],.smaller⟩
| 167 => ⟨167,8,[0,3,6,4],.direct⟩
| 168 => ⟨168,8,[0,2,6,5],.smaller⟩
| 169 => ⟨169,8,[0,3,6,5],.smaller⟩
| 170 => ⟨170,8,[0,4,2,6],.smaller⟩
| 171 => ⟨171,8,[0,5,2,6],.smaller⟩
| 172 => ⟨172,8,[0,4,3,6],.smaller⟩
| 173 => ⟨173,8,[0,5,3,6],.smaller⟩
| 174 => ⟨174,8,[0,4,6,2],.smaller⟩
| 175 => ⟨175,8,[0,5,6,2],.direct⟩
| 176 => ⟨176,8,[0,4,6,3],.smaller⟩
| 177 => ⟨177,8,[0,5,6,3],.direct⟩
| 178 => ⟨178,8,[0,6,2,4],.smaller⟩
| 179 => ⟨179,8,[0,6,3,4],.direct⟩
| 180 => ⟨180,8,[0,6,2,5],.direct⟩
| 181 => ⟨181,8,[0,6,3,5],.direct⟩
| 182 => ⟨182,8,[0,6,4,2],.direct⟩
| 183 => ⟨183,8,[0,6,5,2],.smaller⟩
| 184 => ⟨184,8,[0,6,4,3],.direct⟩
| 185 => ⟨185,8,[0,6,5,3],.smaller⟩
| 186 => ⟨186,9,[0,2,4,6],.smaller⟩
| 187 => ⟨187,9,[0,3,4,6],.smaller⟩
| 188 => ⟨188,9,[0,2,5,6],.smaller⟩
| 189 => ⟨189,9,[0,3,5,6],.smaller⟩
| 190 => ⟨190,9,[0,2,6,4],.smaller⟩
| 191 => ⟨191,9,[0,3,6,4],.direct⟩
| 192 => ⟨192,9,[0,2,6,5],.smaller⟩
| 193 => ⟨193,9,[0,3,6,5],.smaller⟩
| 194 => ⟨194,9,[0,4,2,6],.smaller⟩
| 195 => ⟨195,9,[0,5,2,6],.smaller⟩
| 196 => ⟨196,9,[0,4,3,6],.smaller⟩
| 197 => ⟨197,9,[0,5,3,6],.smaller⟩
| 198 => ⟨198,10,[0,2,4,6],.smaller⟩
| 199 => ⟨199,10,[0,2,5,6],.smaller⟩
| 200 => ⟨200,10,[0,2,6,4],.smaller⟩
| 201 => ⟨201,10,[0,2,6,5],.smaller⟩
| 202 => ⟨202,10,[0,4,2,6],.smaller⟩
| 203 => ⟨203,10,[0,5,2,6],.smaller⟩
| 204 => ⟨204,10,[0,4,6,2],.smaller⟩
| 205 => ⟨205,10,[0,5,6,2],.direct⟩
| 206 => ⟨206,10,[0,6,2,4],.smaller⟩
| 207 => ⟨207,10,[0,6,2,5],.direct⟩
| 208 => ⟨208,10,[0,6,4,2],.direct⟩
| 209 => ⟨209,10,[0,6,5,2],.smaller⟩
| 210 => ⟨210,11,[0,2,4,6],.smaller⟩
| 211 => ⟨211,11,[0,2,5,6],.smaller⟩
| 212 => ⟨212,11,[0,2,6,4],.smaller⟩
| 213 => ⟨213,11,[0,2,6,5],.smaller⟩
| 214 => ⟨214,11,[0,4,2,6],.smaller⟩
| 215 => ⟨215,11,[0,5,2,6],.smaller⟩
| 216 => ⟨216,12,[0,2,4,6],.smaller⟩
| 217 => ⟨217,12,[0,3,4,6],.smaller⟩
| 218 => ⟨218,12,[0,2,6,4],.smaller⟩
| 219 => ⟨219,12,[0,3,6,4],.smaller⟩
| 220 => ⟨220,12,[0,4,2,6],.smaller⟩
| 221 => ⟨221,12,[0,4,3,6],.smaller⟩
| 222 => ⟨222,12,[0,4,6,2],.smaller⟩
| 223 => ⟨223,12,[0,4,6,3],.smaller⟩
| 224 => ⟨224,12,[0,6,2,4],.smaller⟩
| 225 => ⟨225,12,[0,6,3,4],.direct⟩
| 226 => ⟨226,12,[0,6,4,2],.smaller⟩
| 227 => ⟨227,12,[0,6,4,3],.smaller⟩
| 228 => ⟨228,13,[0,2,4,6],.smaller⟩
| 229 => ⟨229,13,[0,3,4,6],.smaller⟩
| 230 => ⟨230,13,[0,2,6,4],.smaller⟩
| 231 => ⟨231,13,[0,3,6,4],.smaller⟩
| 232 => ⟨232,13,[0,4,2,6],.smaller⟩
| 233 => ⟨233,13,[0,4,3,6],.smaller⟩
| 234 => ⟨234,14,[0,2,4,6],.smaller⟩
| 235 => ⟨235,14,[0,2,6,4],.smaller⟩
| 236 => ⟨236,14,[0,4,2,6],.smaller⟩
| 237 => ⟨237,14,[0,4,6,2],.smaller⟩
| 238 => ⟨238,14,[0,6,2,4],.smaller⟩
| 239 => ⟨239,14,[0,6,4,2],.smaller⟩
| 240 => ⟨240,15,[0,2,4,6],.smaller⟩
| 241 => ⟨241,15,[0,2,6,4],.smaller⟩
| 242 => ⟨242,15,[0,4,2,6],.smaller⟩
| _ => default
def archiveHint : Nat → Option Hint
| 5 => some ⟨(0,6),(5,7),⟨0,false,3,none⟩⟩
| 7 => some ⟨(0,6),(4,7),⟨0,false,3,(some (true,3))⟩⟩
| 9 => some ⟨(2,6),(0,5),⟨1,false,2,(some (false,3))⟩⟩
| 11 => some ⟨(1,3),(2,7),⟨1,true,3,(some (true,2))⟩⟩
| 13 => some ⟨(0,4),(1,3),⟨0,false,2,(some (false,1))⟩⟩
| 20 => some ⟨(3,7),(1,4),⟨0,true,2,(some (false,3))⟩⟩
| 21 => some ⟨(0,6),(1,5),⟨0,false,3,(some (false,2))⟩⟩
| 22 => some ⟨(0,6),(3,5),⟨0,false,3,(some (false,1))⟩⟩
| 25 => some ⟨(1,5),(2,7),⟨1,true,2,(some (true,3))⟩⟩
| 26 => some ⟨(2,6),(1,4),⟨1,false,2,(some (true,3))⟩⟩
| 27 => some ⟨(1,5),(2,6),⟨1,true,2,none⟩⟩
| 29 => some ⟨(0,2),(3,7),⟨0,false,1,(some (true,2))⟩⟩
| 30 => some ⟨(0,2),(1,4),⟨0,false,1,(some (false,2))⟩⟩
| 31 => some ⟨(1,5),(3,6),⟨1,true,2,(some (false,3))⟩⟩
| 34 => some ⟨(3,7),(0,5),⟨0,true,2,(some (true,3))⟩⟩
| 35 => some ⟨(1,7),(0,5),⟨0,true,3,(some (true,2))⟩⟩
| 36 => some ⟨(0,4),(2,7),⟨0,false,2,(some (true,3))⟩⟩
| 37 => some ⟨(1,7),(2,6),⟨0,true,3,(some (false,2))⟩⟩
| 38 => some ⟨(0,4),(3,7),⟨0,false,2,none⟩⟩
| 39 => some ⟨(0,4),(3,6),⟨0,false,2,(some (false,3))⟩⟩
| 41 => some ⟨(1,7),(0,3),⟨0,true,3,(some (true,3))⟩⟩
| 42 => some ⟨(5,7),(1,6),⟨0,true,1,(some (false,3))⟩⟩
| 44 => some ⟨(0,2),(1,6),⟨0,false,1,(some (false,3))⟩⟩
| 45 => some ⟨(0,2),(1,7),⟨0,false,1,none⟩⟩
| 53 => some ⟨(5,7),(0,6),⟨0,true,1,(some (false,3))⟩⟩
| 55 => some ⟨(0,6),(4,7),⟨0,false,3,(some (true,3))⟩⟩
| 57 => some ⟨(2,6),(0,5),⟨1,false,2,(some (false,3))⟩⟩
| 59 => some ⟨(0,5),(2,7),⟨1,true,2,(some (true,3))⟩⟩
| 61 => some ⟨(0,4),(0,3),⟨0,false,2,(some (false,1))⟩⟩
| 68 => some ⟨(3,7),(0,4),⟨0,true,2,(some (false,3))⟩⟩
| 69 => some ⟨(0,6),(0,5),⟨0,false,3,(some (false,2))⟩⟩
| 70 => some ⟨(0,4),(2,7),⟨0,false,2,(some (true,3))⟩⟩
| 82 => some ⟨(0,6),(2,5),⟨0,false,3,(some (false,1))⟩⟩
| 85 => some ⟨(0,2),(2,7),⟨0,false,1,(some (true,2))⟩⟩
| 86 => some ⟨(0,2),(1,4),⟨0,false,1,(some (false,2))⟩⟩
| 87 => some ⟨(1,5),(2,6),⟨1,true,2,(some (false,3))⟩⟩
| 90 => some ⟨(0,4),(2,7),⟨0,false,2,(some (true,3))⟩⟩
| 91 => some ⟨(0,4),(2,6),⟨0,false,2,(some (false,3))⟩⟩
| 92 => some ⟨(0,2),(1,6),⟨0,false,1,(some (false,3))⟩⟩
| 93 => some ⟨(1,7),(0,2),⟨0,true,3,(some (true,3))⟩⟩
| 106 => some ⟨(0,4),(2,7),⟨0,false,2,(some (true,3))⟩⟩
| 111 => some ⟨(0,6),(4,7),⟨0,false,3,(some (true,3))⟩⟩
| 113 => some ⟨(0,4),(1,3),⟨0,false,2,(some (false,1))⟩⟩
| 118 => some ⟨(0,6),(1,4),⟨0,false,3,(some (false,2))⟩⟩
| 121 => some ⟨(2,6),(1,4),⟨1,false,2,(some (true,3))⟩⟩
| 123 => some ⟨(0,2),(1,4),⟨0,false,1,(some (false,2))⟩⟩
| 126 => some ⟨(3,7),(0,4),⟨0,true,2,(some (true,3))⟩⟩
| 127 => some ⟨(0,4),(3,6),⟨0,false,2,(some (false,3))⟩⟩
| 128 => some ⟨(4,7),(1,6),⟨0,true,1,(some (false,3))⟩⟩
| 135 => some ⟨(0,6),(4,7),⟨0,false,3,(some (true,3))⟩⟩
| 137 => some ⟨(0,4),(0,3),⟨0,false,2,(some (false,1))⟩⟩
| 142 => some ⟨(0,6),(0,4),⟨0,false,3,(some (false,2))⟩⟩
| 151 => some ⟨(0,2),(1,4),⟨0,false,1,(some (false,2))⟩⟩
| 167 => some ⟨(1,3),(2,6),⟨1,true,3,(some (true,2))⟩⟩
| 175 => some ⟨(1,5),(2,6),⟨1,true,2,(some (true,3))⟩⟩
| 177 => some ⟨(0,2),(3,6),⟨0,false,1,(some (true,2))⟩⟩
| 179 => some ⟨(1,6),(0,5),⟨0,true,3,(some (true,2))⟩⟩
| 180 => some ⟨(0,4),(2,6),⟨0,false,2,(some (true,3))⟩⟩
| 181 => some ⟨(0,4),(3,6),⟨0,false,2,(some (false,3))⟩⟩
| 182 => some ⟨(1,6),(0,3),⟨0,true,3,(some (true,3))⟩⟩
| 184 => some ⟨(0,2),(1,6),⟨0,false,1,(some (false,3))⟩⟩
| 191 => some ⟨(0,5),(2,6),⟨1,true,2,(some (true,3))⟩⟩
| 205 => some ⟨(0,2),(2,6),⟨0,false,1,(some (true,2))⟩⟩
| 207 => some ⟨(0,4),(2,6),⟨0,false,2,(some (false,3))⟩⟩
| 208 => some ⟨(0,2),(1,6),⟨0,false,1,(some (false,3))⟩⟩
| 225 => some ⟨(0,4),(3,6),⟨0,false,2,(some (false,3))⟩⟩
| _ => none
def archiveLayout (m : Nat) : List (Nat × Nat) := match m with
| 0 => [(0,0),(1,2),(2,2),(3,3),(4,2),(5,4),(6,3),(7,4),(8,3),(9,4),(10,3),(11,4),(12,3),(13,4),(14,2),(15,3),(16,3),(17,3),(18,3),(19,2),(20,4),(21,4),(22,4),(23,3),(24,3),(25,4),(26,4),(27,4),(28,3),(29,4),(30,4),(31,4),(32,3),(33,3),(34,4),(35,4),(36,4),(37,4),(38,4),(39,4),(40,4),(41,4),(42,4),(43,3),(44,4),(45,4),(46,3),(47,2)]
| 1 => [(48,0),(49,2),(50,2),(51,3),(52,2),(53,4),(54,3),(55,4),(56,3),(57,4),(58,3),(59,4),(60,3),(61,4),(62,2),(63,3),(64,3),(65,3),(66,3),(67,2),(68,4),(69,4),(70,4),(71,3),(63,3),(59,4),(61,4),(57,4),(62,2),(58,3),(60,3),(56,3),(71,3),(67,2),(69,4),(65,3),(70,4),(66,3),(68,4),(64,3),(55,4),(51,3),(53,4),(49,2),(54,3),(50,2),(52,2),(48,0)]
| 2 => [(72,0),(72,0),(73,2),(73,2),(74,2),(74,2),(75,3),(75,3),(76,3),(76,3),(77,3),(77,3),(78,3),(78,3),(79,2),(79,2),(80,3),(81,2),(80,3),(81,2),(82,4),(83,3),(82,4),(83,3),(84,3),(85,4),(86,4),(87,4),(84,3),(85,4),(86,4),(87,4),(88,3),(89,3),(88,3),(89,3),(90,4),(91,4),(90,4),(91,4),(92,4),(93,4),(94,3),(95,2),(92,4),(93,4),(94,3),(95,2)]
| 3 => [(96,0),(96,0),(97,2),(97,2),(98,2),(98,2),(99,3),(99,3),(100,3),(100,3),(101,3),(101,3),(102,3),(102,3),(103,2),(103,2),(104,3),(105,2),(104,3),(105,2),(106,4),(107,3),(106,4),(107,3),(103,2),(101,3),(102,3),(100,3),(103,2),(101,3),(102,3),(100,3),(107,3),(105,2),(107,3),(105,2),(106,4),(104,3),(106,4),(104,3),(99,3),(97,2),(98,2),(96,0),(99,3),(97,2),(98,2),(96,0)]
| 4 => [(108,0),(109,2),(108,0),(109,2),(110,2),(111,4),(110,2),(111,4),(112,3),(113,4),(114,2),(115,3),(112,3),(113,4),(114,2),(115,3),(116,3),(116,3),(117,2),(117,2),(118,4),(118,4),(119,3),(119,3),(120,3),(120,3),(121,4),(121,4),(122,3),(122,3),(123,4),(123,4),(124,3),(125,3),(126,4),(127,4),(124,3),(125,3),(126,4),(127,4),(128,4),(129,3),(128,4),(129,3),(130,3),(131,2),(130,3),(131,2)]
| 5 => [(132,0),(133,2),(132,0),(133,2),(134,2),(135,4),(134,2),(135,4),(136,3),(137,4),(138,2),(139,3),(136,3),(137,4),(138,2),(139,3),(140,3),(140,3),(141,2),(141,2),(142,4),(142,4),(143,3),(143,3),(139,3),(139,3),(137,4),(137,4),(138,2),(138,2),(136,3),(136,3),(143,3),(141,2),(142,4),(140,3),(143,3),(141,2),(142,4),(140,3),(135,4),(133,2),(135,4),(133,2),(134,2),(132,0),(134,2),(132,0)]
| 6 => [(144,0),(144,0),(144,0),(144,0),(145,2),(145,2),(145,2),(145,2),(146,3),(146,3),(147,2),(147,2),(146,3),(146,3),(147,2),(147,2),(148,2),(148,2),(148,2),(148,2),(149,3),(149,3),(149,3),(149,3),(150,3),(150,3),(151,4),(151,4),(150,3),(150,3),(151,4),(151,4),(152,3),(153,3),(152,3),(153,3),(152,3),(153,3),(152,3),(153,3),(154,3),(155,2),(154,3),(155,2),(154,3),(155,2),(154,3),(155,2)]
| 7 => [(156,0),(156,0),(156,0),(156,0),(157,2),(157,2),(157,2),(157,2),(158,3),(158,3),(159,2),(159,2),(158,3),(158,3),(159,2),(159,2),(160,2),(160,2),(160,2),(160,2),(161,3),(161,3),(161,3),(161,3),(159,2),(159,2),(158,3),(158,3),(159,2),(159,2),(158,3),(158,3),(161,3),(160,2),(161,3),(160,2),(161,3),(160,2),(161,3),(160,2),(157,2),(156,0),(157,2),(156,0),(157,2),(156,0),(157,2),(156,0)]
| 8 => [(162,0),(163,2),(164,2),(165,3),(162,0),(163,2),(164,2),(165,3),(166,3),(167,4),(166,3),(167,4),(168,2),(169,3),(168,2),(169,3),(170,3),(171,3),(172,3),(173,2),(170,3),(171,3),(172,3),(173,2),(174,3),(175,4),(174,3),(175,4),(176,3),(177,4),(176,3),(177,4),(178,3),(178,3),(179,4),(179,4),(180,4),(180,4),(181,4),(181,4),(182,4),(182,4),(183,3),(183,3),(184,4),(184,4),(185,2),(185,2)]
| 9 => [(186,0),(187,2),(188,2),(189,3),(186,0),(187,2),(188,2),(189,3),(190,3),(191,4),(190,3),(191,4),(192,2),(193,3),(192,2),(193,3),(194,3),(195,3),(196,3),(197,2),(194,3),(195,3),(196,3),(197,2),(193,3),(191,4),(193,3),(191,4),(192,2),(190,3),(192,2),(190,3),(197,2),(197,2),(195,3),(195,3),(196,3),(196,3),(194,3),(194,3),(189,3),(189,3),(187,2),(187,2),(188,2),(188,2),(186,0),(186,0)]
| 10 => [(198,0),(198,0),(199,2),(199,2),(198,0),(198,0),(199,2),(199,2),(200,3),(200,3),(200,3),(200,3),(201,2),(201,2),(201,2),(201,2),(202,3),(203,2),(202,3),(203,2),(202,3),(203,2),(202,3),(203,2),(204,3),(205,4),(204,3),(205,4),(204,3),(205,4),(204,3),(205,4),(206,3),(206,3),(206,3),(206,3),(207,4),(207,4),(207,4),(207,4),(208,4),(208,4),(209,2),(209,2),(208,4),(208,4),(209,2),(209,2)]
| 11 => [(210,0),(210,0),(211,2),(211,2),(210,0),(210,0),(211,2),(211,2),(212,3),(212,3),(212,3),(212,3),(213,2),(213,2),(213,2),(213,2),(214,3),(215,2),(214,3),(215,2),(214,3),(215,2),(214,3),(215,2),(213,2),(212,3),(213,2),(212,3),(213,2),(212,3),(213,2),(212,3),(215,2),(215,2),(215,2),(215,2),(214,3),(214,3),(214,3),(214,3),(211,2),(211,2),(210,0),(210,0),(211,2),(211,2),(210,0),(210,0)]
| 12 => [(216,0),(217,2),(216,0),(217,2),(216,0),(217,2),(216,0),(217,2),(218,2),(219,3),(218,2),(219,3),(218,2),(219,3),(218,2),(219,3),(220,3),(220,3),(221,2),(221,2),(220,3),(220,3),(221,2),(221,2),(222,3),(222,3),(222,3),(222,3),(223,3),(223,3),(223,3),(223,3),(224,3),(224,3),(225,4),(225,4),(224,3),(224,3),(225,4),(225,4),(226,3),(226,3),(226,3),(226,3),(227,2),(227,2),(227,2),(227,2)]
| 13 => [(228,0),(229,2),(228,0),(229,2),(228,0),(229,2),(228,0),(229,2),(230,2),(231,3),(230,2),(231,3),(230,2),(231,3),(230,2),(231,3),(232,3),(232,3),(233,2),(233,2),(232,3),(232,3),(233,2),(233,2),(231,3),(231,3),(231,3),(231,3),(230,2),(230,2),(230,2),(230,2),(233,2),(233,2),(232,3),(232,3),(233,2),(233,2),(232,3),(232,3),(229,2),(229,2),(229,2),(229,2),(228,0),(228,0),(228,0),(228,0)]
| 14 => [(234,0),(234,0),(234,0),(234,0),(234,0),(234,0),(234,0),(234,0),(235,2),(235,2),(235,2),(235,2),(235,2),(235,2),(235,2),(235,2),(236,2),(236,2),(236,2),(236,2),(236,2),(236,2),(236,2),(236,2),(237,3),(237,3),(237,3),(237,3),(237,3),(237,3),(237,3),(237,3),(238,3),(238,3),(238,3),(238,3),(238,3),(238,3),(238,3),(238,3),(239,2),(239,2),(239,2),(239,2),(239,2),(239,2),(239,2),(239,2)]
| 15 => [(240,0),(240,0),(240,0),(240,0),(240,0),(240,0),(240,0),(240,0),(241,2),(241,2),(241,2),(241,2),(241,2),(241,2),(241,2),(241,2),(242,2),(242,2),(242,2),(242,2),(242,2),(242,2),(242,2),(242,2),(241,2),(241,2),(241,2),(241,2),(241,2),(241,2),(241,2),(241,2),(242,2),(242,2),(242,2),(242,2),(242,2),(242,2),(242,2),(242,2),(240,0),(240,0),(240,0),(240,0),(240,0),(240,0),(240,0),(240,0)]
| _ => []
def archiveTransfers : List (Nat × Nat × Nat × Nat × Bool) := [(1,0,5,53,false),(1,0,7,55,true),(1,1,1,57,true),(1,1,3,59,true),(1,1,5,61,true),(1,2,4,68,true),(1,2,5,69,true),(1,2,6,70,true),(1,3,1,59,true),(1,3,2,61,true),(1,3,3,57,false),(1,4,2,69,true),(1,4,4,70,true),(1,4,6,68,false),(1,5,0,55,false),(1,5,2,53,true),(2,2,4,82,true),(2,2,6,82,true),(2,3,1,85,true),(2,3,2,86,true),(2,3,3,87,false),(2,3,5,85,true),(2,3,6,86,true),(2,3,7,87,true),(2,4,4,90,true),(2,4,5,91,true),(2,4,6,90,false),(2,4,7,91,true),(2,5,0,92,false),(2,5,1,93,true),(2,5,4,92,true),(2,5,5,93,false),(3,2,4,106,true),(3,2,6,106,true),(3,4,4,106,true),(3,4,6,106,false),(4,0,5,111,false),(4,0,7,111,true),(4,1,1,113,true),(4,1,5,113,true),(4,2,4,118,true),(4,2,5,118,true),(4,3,2,121,true),(4,3,3,121,false),(4,3,6,123,true),(4,3,7,123,true),(4,4,2,126,true),(4,4,3,127,true),(4,4,6,126,false),(4,4,7,127,true),(4,5,0,128,false),(4,5,2,128,true),(5,0,5,135,false),(5,0,7,135,true),(5,1,1,137,true),(5,1,5,137,true),(5,2,4,142,true),(5,2,5,142,true),(5,3,2,137,true),(5,3,3,137,false),(5,4,2,142,true),(5,4,6,142,false),(5,5,0,135,false),(5,5,2,135,true),(6,3,2,151,true),(6,3,3,151,false),(6,3,6,151,true),(6,3,7,151,true),(8,1,1,167,true),(8,1,3,167,true),(8,3,1,175,true),(8,3,3,175,false),(8,3,5,177,true),(8,3,7,177,true),(8,4,2,179,true),(8,4,3,179,true),(8,4,4,180,true),(8,4,5,180,true),(8,4,6,181,false),(8,4,7,181,true),(8,5,0,182,false),(8,5,1,182,true),(8,5,4,184,true),(8,5,5,184,false),(9,1,1,191,true),(9,1,3,191,true),(9,3,1,191,true),(9,3,3,191,false),(10,3,1,205,true),(10,3,3,205,false),(10,3,5,205,true),(10,3,7,205,true),(10,4,4,207,true),(10,4,5,207,true),(10,4,6,207,false),(10,4,7,207,true),(10,5,0,208,false),(10,5,1,208,true),(10,5,4,208,true),(10,5,5,208,false),(12,4,2,225,true),(12,4,3,225,true),(12,4,6,225,false),(12,4,7,225,true)]
def base5 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,3,2,4,5,7,6],[],.route false,[0,1,2,3,4,5,6,7],[[5,4,3,2,1,0,6,7]],[.pivot 6 false false]⟩
theorem base5_checked : base5.check 4 = true := by rfl
def base7 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,3,2,5,4,7,6],[],.route false,[0,1,2,3,4,5,6,7],[[5,4,3,2,1,0,6,7],[3,2,1,0,6,7,4,5],[2,3,1,0,6,7,4,5]],[.pivot 6 false false,.pivot 6 true false,.pivot 2 false false]⟩
theorem base7_checked : base7.check 4 = true := by rfl
def base9 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,3,2,6,7,4,5],[],.route false,[1,0,7,6,5,4,3,2],[[1,0,7,6,2,3,4,5],[1,0,5,4,3,2,6,7],[4,5,0,1,3,2,6,7]],[.pivot 4 true true,.pivot 6 true true,.pivot 4 false false]⟩
theorem base9_checked : base9.check 4 = true := by rfl
def base11 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,3,2,7,6,4,5],[],.route false,[1,0,7,6,5,4,3,2],[[2,3,1,0,7,6,5,4],[0,1,3,2,7,6,5,4],[4,5,0,1,3,2,7,6]],[.pivot 6 false true,.pivot 4 false false,.pivot 6 false true]⟩
theorem base11_checked : base11.check 4 = true := by rfl
def base13 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,3,2,6,7,5,4],[],.route false,[0,1,2,3,4,5,6,7],[[3,2,1,0,4,5,6,7],[2,3,1,0,4,5,6,7],[5,4,0,1,3,2,6,7]],[.pivot 4 false false,.pivot 2 false false,.pivot 6 false false]⟩
theorem base13_checked : base13.check 4 = true := by rfl
def base20 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,4,5,2,3,7,6],[],.route false,[0,1,2,3,4,5,6,7],[[0,1,2,3,7,6,5,4],[0,1,4,5,6,7,3,2],[2,3,7,6,0,1,4,5]],[.pivot 4 true true,.pivot 6 true true,.pivot 4 false true]⟩
theorem base20_checked : base20.check 4 = true := by rfl
def base21 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,5,4,2,3,7,6],[],.route false,[0,1,2,3,4,5,6,7],[[5,4,3,2,1,0,6,7],[2,3,4,5,1,0,6,7],[3,2,4,5,1,0,6,7]],[.pivot 6 false false,.pivot 4 false false,.pivot 2 false false]⟩
theorem base21_checked : base21.check 4 = true := by rfl
def base22 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,4,5,3,2,7,6],[],.route false,[0,1,2,3,4,5,6,7],[[5,4,3,2,1,0,6,7],[4,5,3,2,1,0,6,7],[2,3,5,4,1,0,6,7]],[.pivot 6 false false,.pivot 2 false false,.pivot 4 false false]⟩
theorem base22_checked : base22.check 4 = true := by rfl
def base25 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,5,4,6,7,2,3],[],.route false,[1,0,7,6,5,4,3,2],[[2,3,4,5,1,0,7,6],[0,1,5,4,3,2,7,6],[4,5,1,0,3,2,7,6]],[.pivot 4 false true,.pivot 6 false false,.pivot 4 false false]⟩
theorem base25_checked : base25.check 4 = true := by rfl
def base26 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,4,5,7,6,2,3],[],.route false,[1,0,7,6,5,4,3,2],[[1,0,7,6,2,3,4,5],[3,2,6,7,0,1,4,5],[5,4,1,0,3,2,6,7]],[.pivot 4 true true,.pivot 6 false false,.pivot 4 false true]⟩
theorem base26_checked : base26.check 4 = true := by rfl
def base27 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,5,4,7,6,2,3],[],.route false,[1,0,7,6,5,4,3,2],[[2,3,4,5,1,0,7,6]],[.pivot 4 false true]⟩
theorem base27_checked : base27.check 4 = true := by rfl
def base29 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,5,4,6,7,3,2],[],.route false,[0,1,2,3,4,5,6,7],[[1,0,2,3,4,5,6,7],[1,0,2,3,7,6,5,4],[4,5,1,0,2,3,7,6]],[.pivot 2 false false,.pivot 4 true true,.pivot 6 false true]⟩
theorem base29_checked : base29.check 4 = true := by rfl
def base30 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,4,5,7,6,3,2],[],.route false,[0,1,2,3,4,5,6,7],[[1,0,2,3,4,5,6,7],[3,2,0,1,4,5,6,7],[5,4,1,0,2,3,6,7]],[.pivot 2 false false,.pivot 4 false false,.pivot 6 false false]⟩
theorem base30_checked : base30.check 4 = true := by rfl
def base31 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,5,4,7,6,3,2],[],.route false,[1,0,7,6,5,4,3,2],[[2,3,4,5,1,0,7,6],[2,3,6,7,0,1,5,4],[4,5,1,0,2,3,6,7]],[.pivot 4 false true,.pivot 6 true true,.pivot 4 false true]⟩
theorem base31_checked : base31.check 4 = true := by rfl
def base34 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,6,7,3,2,4,5],[],.route false,[0,1,2,3,4,5,6,7],[[0,1,2,3,7,6,5,4],[4,5,0,1,2,3,7,6],[1,0,5,4,2,3,7,6]],[.pivot 4 true true,.pivot 6 false true,.pivot 4 false false]⟩
theorem base34_checked : base34.check 4 = true := by rfl
def base35 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,7,6,3,2,4,5],[],.route false,[0,1,2,3,4,5,6,7],[[0,1,7,6,5,4,3,2],[2,3,4,5,0,1,7,6],[3,2,4,5,0,1,7,6]],[.pivot 6 true true,.pivot 4 false true,.pivot 2 false false]⟩
theorem base35_checked : base35.check 4 = true := by rfl
def base36 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,6,7,2,3,5,4],[],.route false,[0,1,2,3,4,5,6,7],[[3,2,1,0,4,5,6,7],[1,0,4,5,6,7,2,3],[3,2,7,6,1,0,4,5]],[.pivot 4 false false,.pivot 6 true false,.pivot 4 false true]⟩
theorem base36_checked : base36.check 4 = true := by rfl
def base37 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,7,6,2,3,5,4],[],.route false,[0,1,2,3,4,5,6,7],[[0,1,7,6,5,4,3,2],[0,1,7,6,2,3,4,5],[3,2,6,7,1,0,4,5]],[.pivot 6 true true,.pivot 4 true true,.pivot 6 false false]⟩
theorem base37_checked : base37.check 4 = true := by rfl
def base38 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,6,7,3,2,5,4],[],.route false,[0,1,2,3,4,5,6,7],[[3,2,1,0,4,5,6,7]],[.pivot 4 false false]⟩
theorem base38_checked : base38.check 4 = true := by rfl
def base39 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,7,6,3,2,5,4],[],.route false,[0,1,2,3,4,5,6,7],[[3,2,1,0,4,5,6,7],[5,4,0,1,2,3,6,7],[1,0,4,5,2,3,6,7]],[.pivot 4 false false,.pivot 6 false false,.pivot 4 false false]⟩
theorem base39_checked : base39.check 4 = true := by rfl
def base40 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,6,7,4,5,2,3],[],.route false,[0,1,2,3,4,5,6,7],[[2,1,0,3,4,5,6,7],[4,3,0,1,2,5,6,7],[3,0,1,2,5,6,7,4],[1,0,3,2,5,6,7,4],[4,7,6,1,0,3,2,5]],[.pivot 3 false false,.pivot 5 false false,.pivot 7 true false,.pivot 3 false false,.pivot 5 false true]⟩
theorem base40_checked : base40.check 4 = true := by rfl
def base41 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,7,6,4,5,2,3],[],.route false,[0,1,2,3,4,5,6,7],[[0,1,7,6,5,4,3,2],[2,3,0,1,7,6,5,4],[4,5,2,3,0,1,7,6]],[.pivot 6 true true,.pivot 6 false true,.pivot 6 false true]⟩
theorem base41_checked : base41.check 4 = true := by rfl
def base42 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,6,7,5,4,2,3],[],.route false,[0,1,2,3,4,5,6,7],[[0,1,2,3,4,5,7,6],[0,1,6,7,5,4,3,2],[2,3,0,1,6,7,5,4]],[.pivot 2 true true,.pivot 6 true true,.pivot 6 false true]⟩
theorem base42_checked : base42.check 4 = true := by rfl
def base44 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,6,7,4,5,3,2],[],.route false,[0,1,2,3,4,5,6,7],[[1,0,2,3,4,5,6,7],[5,4,3,2,0,1,6,7],[4,5,3,2,0,1,6,7]],[.pivot 2 false false,.pivot 6 false false,.pivot 2 false false]⟩
theorem base44_checked : base44.check 4 = true := by rfl
def base45 : TwoStarPayload 8 := ⟨[0,1,2,3,4,5,6,7],[0,1,7,6,4,5,3,2],[],.route false,[0,1,2,3,4,5,6,7],[[1,0,2,3,4,5,6,7]],[.pivot 2 false false]⟩
theorem base45_checked : base45.check 4 = true := by rfl
def base53 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,2,1,3,4,6,5],[],.route false,[0,1,2,3,4,5,6],[[0,1,2,3,4,6,5],[0,5,6,4,3,2,1],[1,2,0,5,6,4,3]],[.pivot 2 true true,.pivot 6 true true,.pivot 5 false true]⟩
theorem base53_checked : base53.check 4 = true := by rfl
def base55 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[],.route false,[0,1,2,3,4,5,6],[[4,3,2,1,0,5,6],[2,1,0,5,6,3,4],[1,2,0,5,6,3,4]],[.pivot 5 false false,.pivot 5 true false,.pivot 2 false false]⟩
theorem base55_checked : base55.check 4 = true := by rfl
def base57 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,2,1,5,6,3,4],[],.route false,[0,6,5,4,3,2,1],[[0,6,5,1,2,3,4],[0,4,3,2,1,5,6],[3,4,0,2,1,5,6]],[.pivot 4 true true,.pivot 6 true true,.pivot 3 false false]⟩
theorem base57_checked : base57.check 4 = true := by rfl
def base59 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,2,1,6,5,3,4],[],.route false,[0,6,5,4,3,2,1],[[1,2,3,4,0,6,5],[0,4,3,2,1,6,5],[3,4,0,2,1,6,5]],[.pivot 3 false true,.pivot 5 false false,.pivot 3 false false]⟩
theorem base59_checked : base59.check 4 = true := by rfl
def base61 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,2,1,5,6,4,3],[],.route false,[0,1,2,3,4,5,6],[[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[4,3,0,2,1,5,6]],[.pivot 3 false false,.pivot 2 false false,.pivot 5 false false]⟩
theorem base61_checked : base61.check 4 = true := by rfl
def base68 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,3,4,1,2,6,5],[],.route false,[0,1,2,3,4,5,6],[[0,1,2,6,5,4,3],[0,3,4,5,6,2,1],[1,2,6,5,0,3,4]],[.pivot 4 true true,.pivot 6 true true,.pivot 3 false true]⟩
theorem base68_checked : base68.check 4 = true := by rfl
def base69 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,4,3,1,2,6,5],[],.route false,[0,1,2,3,4,5,6],[[4,3,2,1,0,5,6],[1,2,3,4,0,5,6],[2,1,3,4,0,5,6]],[.pivot 5 false false,.pivot 4 false false,.pivot 2 false false]⟩
theorem base69_checked : base69.check 4 = true := by rfl
def base70 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,3,4,2,1,6,5],[],.route false,[0,1,2,3,4,5,6],[[2,1,0,3,4,5,6],[0,3,4,5,6,1,2],[2,1,6,5,0,3,4]],[.pivot 3 false false,.pivot 5 true false,.pivot 3 false true]⟩
theorem base70_checked : base70.check 4 = true := by rfl
def base82 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,3,4,2,6,5],[],.route false,[0,1,2,3,4,5,6],[[4,3,2,1,0,5,6],[3,4,2,1,0,5,6],[2,4,3,1,0,5,6]],[.pivot 5 false false,.pivot 2 false false,.pivot 3 false false]⟩
theorem base82_checked : base82.check 4 = true := by rfl
def base85 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,4,3,5,6,2],[],.route false,[0,1,2,3,4,5,6],[[1,0,2,3,4,5,6],[1,0,2,6,5,4,3],[3,4,1,0,2,6,5]],[.pivot 2 false false,.pivot 4 true true,.pivot 5 false true]⟩
theorem base85_checked : base85.check 4 = true := by rfl
def base86 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,3,4,6,5,2],[],.route false,[0,1,2,3,4,5,6],[[1,0,2,3,4,5,6],[2,0,1,3,4,5,6],[4,3,1,0,2,5,6]],[.pivot 2 false false,.pivot 3 false false,.pivot 5 false false]⟩
theorem base86_checked : base86.check 4 = true := by rfl
def base87 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,4,3,6,5,2],[],.route false,[1,0,6,5,4,3,2],[[2,3,4,1,0,6,5],[2,5,6,0,1,4,3],[3,4,1,0,2,5,6]],[.pivot 4 false true,.pivot 6 true true,.pivot 3 false true]⟩
theorem base87_checked : base87.check 4 = true := by rfl
def base90 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,5,6,2,4,3],[],.route false,[0,1,2,3,4,5,6],[[2,1,0,3,4,5,6],[1,0,3,4,5,6,2],[2,6,5,1,0,3,4]],[.pivot 3 false false,.pivot 6 true false,.pivot 4 false true]⟩
theorem base90_checked : base90.check 4 = true := by rfl
def base91 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,6,5,2,4,3],[],.route false,[0,1,2,3,4,5,6],[[2,1,0,3,4,5,6],[4,3,0,1,2,5,6],[1,0,3,4,2,5,6]],[.pivot 3 false false,.pivot 5 false false,.pivot 4 false false]⟩
theorem base91_checked : base91.check 4 = true := by rfl
def base92 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,5,6,3,4,2],[],.route false,[0,1,2,3,4,5,6],[[1,0,2,3,4,5,6],[4,3,2,0,1,5,6],[3,4,2,0,1,5,6]],[.pivot 2 false false,.pivot 5 false false,.pivot 2 false false]⟩
theorem base92_checked : base92.check 4 = true := by rfl
def base93 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,6,5,3,4,2],[],.route false,[0,1,2,3,4,5,6],[[0,1,6,5,4,3,2],[2,0,1,6,5,4,3],[3,4,2,0,1,6,5]],[.pivot 5 true true,.pivot 6 false true,.pivot 5 false true]⟩
theorem base93_checked : base93.check 4 = true := by rfl
def base106 : TwoStarPayload 6 := ⟨[0,1,2,3,4,5],[0,2,3,1,5,4],[],.route false,[0,1,2,3,4,5],[[1,0,2,3,4,5],[0,2,3,4,5,1],[1,5,4,0,2,3]],[.pivot 2 false false,.pivot 5 true false,.pivot 3 false true]⟩
theorem base106_checked : base106.check 4 = true := by rfl
def base111 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,3,2,4,6,5],[],.route false,[0,1,2,3,4,5,6],[[4,3,2,1,0,5,6],[3,2,1,0,5,6,4],[2,3,1,0,5,6,4]],[.pivot 5 false false,.pivot 6 true false,.pivot 2 false false]⟩
theorem base111_checked : base111.check 4 = true := by rfl
def base113 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,3,2,5,6,4],[],.route false,[0,1,2,3,4,5,6],[[3,2,1,0,4,5,6],[2,3,1,0,4,5,6],[4,0,1,3,2,5,6]],[.pivot 4 false false,.pivot 2 false false,.pivot 5 false false]⟩
theorem base113_checked : base113.check 4 = true := by rfl
def base118 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,4,2,3,6,5],[],.route false,[0,1,2,3,4,5,6],[[4,3,2,1,0,5,6],[2,3,4,1,0,5,6],[3,2,4,1,0,5,6]],[.pivot 5 false false,.pivot 3 false false,.pivot 2 false false]⟩
theorem base118_checked : base118.check 4 = true := by rfl
def base121 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,4,6,5,2,3],[],.route false,[1,0,6,5,4,3,2],[[1,0,6,5,2,3,4],[3,2,5,6,0,1,4],[4,1,0,3,2,5,6]],[.pivot 3 true true,.pivot 6 false false,.pivot 4 false true]⟩
theorem base121_checked : base121.check 4 = true := by rfl
def base123 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,4,6,5,3,2],[],.route false,[0,1,2,3,4,5,6],[[1,0,2,3,4,5,6],[3,2,0,1,4,5,6],[4,1,0,2,3,5,6]],[.pivot 2 false false,.pivot 4 false false,.pivot 5 false false]⟩
theorem base123_checked : base123.check 4 = true := by rfl
def base126 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,5,6,3,2,4],[],.route false,[0,1,2,3,4,5,6],[[0,1,2,3,6,5,4],[4,0,1,2,3,6,5],[1,0,4,2,3,6,5]],[.pivot 3 true true,.pivot 6 false true,.pivot 3 false false]⟩
theorem base126_checked : base126.check 4 = true := by rfl
def base127 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,6,5,3,2,4],[],.route false,[0,1,2,3,4,5,6],[[3,2,1,0,4,5,6],[4,0,1,2,3,5,6],[1,0,4,2,3,5,6]],[.pivot 4 false false,.pivot 5 false false,.pivot 3 false false]⟩
theorem base127_checked : base127.check 4 = true := by rfl
def base128 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,5,6,4,2,3],[],.route false,[0,1,2,3,4,5,6],[[0,1,2,3,4,6,5],[0,1,5,6,4,3,2],[2,3,0,1,5,6,4]],[.pivot 2 true true,.pivot 5 true true,.pivot 5 false true]⟩
theorem base128_checked : base128.check 4 = true := by rfl
def base135 : TwoStarPayload 6 := ⟨[0,1,2,3,4,5],[0,2,1,3,5,4],[],.route false,[0,1,2,3,4,5],[[3,2,1,0,4,5],[2,1,0,4,5,3],[1,2,0,4,5,3]],[.pivot 4 false false,.pivot 5 true false,.pivot 2 false false]⟩
theorem base135_checked : base135.check 4 = true := by rfl
def base137 : TwoStarPayload 6 := ⟨[0,1,2,3,4,5],[0,2,1,4,5,3],[],.route false,[0,1,2,3,4,5],[[2,1,0,3,4,5],[1,2,0,3,4,5],[3,0,2,1,4,5]],[.pivot 3 false false,.pivot 2 false false,.pivot 4 false false]⟩
theorem base137_checked : base137.check 4 = true := by rfl
def base142 : TwoStarPayload 6 := ⟨[0,1,2,3,4,5],[0,3,1,2,5,4],[],.route false,[0,1,2,3,4,5],[[3,2,1,0,4,5],[1,2,3,0,4,5],[2,1,3,0,4,5]],[.pivot 4 false false,.pivot 3 false false,.pivot 2 false false]⟩
theorem base142_checked : base142.check 4 = true := by rfl
def base151 : TwoStarPayload 6 := ⟨[0,1,2,3,4,5],[0,1,3,5,4,2],[],.route false,[0,1,2,3,4,5],[[1,0,2,3,4,5],[2,0,1,3,4,5],[3,1,0,2,4,5]],[.pivot 2 false false,.pivot 3 false false,.pivot 4 false false]⟩
theorem base151_checked : base151.check 4 = true := by rfl
def base167 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,3,2,6,4,5],[],.route false,[1,0,6,5,4,3,2],[[2,3,1,0,6,5,4],[0,1,3,2,6,5,4],[4,5,0,1,3,2,6]],[.pivot 5 false true,.pivot 4 false false,.pivot 5 false true]⟩
theorem base167_checked : base167.check 4 = true := by rfl
def base175 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,5,4,6,2,3],[],.route false,[1,0,6,5,4,3,2],[[2,3,4,5,1,0,6],[0,1,5,4,3,2,6],[4,5,1,0,3,2,6]],[.pivot 3 false true,.pivot 6 false false,.pivot 4 false false]⟩
theorem base175_checked : base175.check 4 = true := by rfl
def base177 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,5,4,6,3,2],[],.route false,[0,1,2,3,4,5,6],[[1,0,2,3,4,5,6],[1,0,2,3,6,5,4],[4,5,1,0,2,3,6]],[.pivot 2 false false,.pivot 3 true true,.pivot 5 false true]⟩
theorem base177_checked : base177.check 4 = true := by rfl
def base179 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,6,3,2,4,5],[],.route false,[0,1,2,3,4,5,6],[[0,1,6,5,4,3,2],[2,3,4,5,0,1,6],[3,2,4,5,0,1,6]],[.pivot 5 true true,.pivot 3 false true,.pivot 2 false false]⟩
theorem base179_checked : base179.check 4 = true := by rfl
def base180 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,6,2,3,5,4],[],.route false,[0,1,2,3,4,5,6],[[3,2,1,0,4,5,6],[1,0,4,5,6,2,3],[3,2,6,1,0,4,5]],[.pivot 4 false false,.pivot 5 true false,.pivot 4 false true]⟩
theorem base180_checked : base180.check 4 = true := by rfl
def base181 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,6,3,2,5,4],[],.route false,[0,1,2,3,4,5,6],[[3,2,1,0,4,5,6],[5,4,0,1,2,3,6],[1,0,4,5,2,3,6]],[.pivot 4 false false,.pivot 6 false false,.pivot 4 false false]⟩
theorem base181_checked : base181.check 4 = true := by rfl
def base182 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,6,4,5,2,3],[],.route false,[0,1,2,3,4,5,6],[[0,1,6,5,4,3,2],[2,3,0,1,6,5,4],[4,5,2,3,0,1,6]],[.pivot 5 true true,.pivot 5 false true,.pivot 5 false true]⟩
theorem base182_checked : base182.check 4 = true := by rfl
def base184 : TwoStarPayload 7 := ⟨[0,1,2,3,4,5,6],[0,1,6,4,5,3,2],[],.route false,[0,1,2,3,4,5,6],[[1,0,2,3,4,5,6],[5,4,3,2,0,1,6],[4,5,3,2,0,1,6]],[.pivot 2 false false,.pivot 6 false false,.pivot 2 false false]⟩
theorem base184_checked : base184.check 4 = true := by rfl
def base191 : TwoStarPayload 6 := ⟨[0,1,2,3,4,5],[0,2,1,5,3,4],[],.route false,[0,5,4,3,2,1],[[1,2,3,4,0,5],[0,4,3,2,1,5],[3,4,0,2,1,5]],[.pivot 2 false true,.pivot 5 false false,.pivot 3 false false]⟩
theorem base191_checked : base191.check 4 = true := by rfl
def base205 : TwoStarPayload 6 := ⟨[0,1,2,3,4,5],[0,1,4,3,5,2],[],.route false,[0,1,2,3,4,5],[[1,0,2,3,4,5],[1,0,2,5,4,3],[3,4,1,0,2,5]],[.pivot 2 false false,.pivot 3 true true,.pivot 4 false true]⟩
theorem base205_checked : base205.check 4 = true := by rfl
def base207 : TwoStarPayload 6 := ⟨[0,1,2,3,4,5],[0,1,5,2,4,3],[],.route false,[0,1,2,3,4,5],[[2,1,0,3,4,5],[4,3,0,1,2,5],[1,0,3,4,2,5]],[.pivot 3 false false,.pivot 5 false false,.pivot 4 false false]⟩
theorem base207_checked : base207.check 4 = true := by rfl
def base208 : TwoStarPayload 6 := ⟨[0,1,2,3,4,5],[0,1,5,3,4,2],[],.route false,[0,1,2,3,4,5],[[1,0,2,3,4,5],[4,3,2,0,1,5],[3,4,2,0,1,5]],[.pivot 2 false false,.pivot 5 false false,.pivot 2 false false]⟩
theorem base208_checked : base208.check 4 = true := by rfl
def base225 : TwoStarPayload 6 := ⟨[0,1,2,3,4,5],[0,1,5,3,2,4],[],.route false,[0,1,2,3,4,5],[[3,2,1,0,4,5],[4,0,1,2,3,5],[1,0,4,2,3,5]],[.pivot 4 false false,.pivot 5 false false,.pivot 3 false false]⟩
theorem base225_checked : base225.check 4 = true := by rfl
def archiveBase : Nat → Option ((n : Nat) × TwoStarPayload n)
| 5 => some ⟨_,base5⟩
| 7 => some ⟨_,base7⟩
| 9 => some ⟨_,base9⟩
| 11 => some ⟨_,base11⟩
| 13 => some ⟨_,base13⟩
| 20 => some ⟨_,base20⟩
| 21 => some ⟨_,base21⟩
| 22 => some ⟨_,base22⟩
| 25 => some ⟨_,base25⟩
| 26 => some ⟨_,base26⟩
| 27 => some ⟨_,base27⟩
| 29 => some ⟨_,base29⟩
| 30 => some ⟨_,base30⟩
| 31 => some ⟨_,base31⟩
| 34 => some ⟨_,base34⟩
| 35 => some ⟨_,base35⟩
| 36 => some ⟨_,base36⟩
| 37 => some ⟨_,base37⟩
| 38 => some ⟨_,base38⟩
| 39 => some ⟨_,base39⟩
| 40 => some ⟨_,base40⟩
| 41 => some ⟨_,base41⟩
| 42 => some ⟨_,base42⟩
| 44 => some ⟨_,base44⟩
| 45 => some ⟨_,base45⟩
| 53 => some ⟨_,base53⟩
| 55 => some ⟨_,base55⟩
| 57 => some ⟨_,base57⟩
| 59 => some ⟨_,base59⟩
| 61 => some ⟨_,base61⟩
| 68 => some ⟨_,base68⟩
| 69 => some ⟨_,base69⟩
| 70 => some ⟨_,base70⟩
| 82 => some ⟨_,base82⟩
| 85 => some ⟨_,base85⟩
| 86 => some ⟨_,base86⟩
| 87 => some ⟨_,base87⟩
| 90 => some ⟨_,base90⟩
| 91 => some ⟨_,base91⟩
| 92 => some ⟨_,base92⟩
| 93 => some ⟨_,base93⟩
| 106 => some ⟨_,base106⟩
| 111 => some ⟨_,base111⟩
| 113 => some ⟨_,base113⟩
| 118 => some ⟨_,base118⟩
| 121 => some ⟨_,base121⟩
| 123 => some ⟨_,base123⟩
| 126 => some ⟨_,base126⟩
| 127 => some ⟨_,base127⟩
| 128 => some ⟨_,base128⟩
| 135 => some ⟨_,base135⟩
| 137 => some ⟨_,base137⟩
| 142 => some ⟨_,base142⟩
| 151 => some ⟨_,base151⟩
| 167 => some ⟨_,base167⟩
| 175 => some ⟨_,base175⟩
| 177 => some ⟨_,base177⟩
| 179 => some ⟨_,base179⟩
| 180 => some ⟨_,base180⟩
| 181 => some ⟨_,base181⟩
| 182 => some ⟨_,base182⟩
| 184 => some ⟨_,base184⟩
| 191 => some ⟨_,base191⟩
| 205 => some ⟨_,base205⟩
| 207 => some ⟨_,base207⟩
| 208 => some ⟨_,base208⟩
| 225 => some ⟨_,base225⟩
| _ => none
theorem archiveBase_checked {id n} {p : TwoStarPayload n} (h : archiveBase id = some ⟨n,p⟩) : p.check 4 = true := by
  unfold archiveBase at h
  split at h <;> cases h
  · exact base5_checked
  · exact base7_checked
  · exact base9_checked
  · exact base11_checked
  · exact base13_checked
  · exact base20_checked
  · exact base21_checked
  · exact base22_checked
  · exact base25_checked
  · exact base26_checked
  · exact base27_checked
  · exact base29_checked
  · exact base30_checked
  · exact base31_checked
  · exact base34_checked
  · exact base35_checked
  · exact base36_checked
  · exact base37_checked
  · exact base38_checked
  · exact base39_checked
  · exact base40_checked
  · exact base41_checked
  · exact base42_checked
  · exact base44_checked
  · exact base45_checked
  · exact base53_checked
  · exact base55_checked
  · exact base57_checked
  · exact base59_checked
  · exact base61_checked
  · exact base68_checked
  · exact base69_checked
  · exact base70_checked
  · exact base82_checked
  · exact base85_checked
  · exact base86_checked
  · exact base87_checked
  · exact base90_checked
  · exact base91_checked
  · exact base92_checked
  · exact base93_checked
  · exact base106_checked
  · exact base111_checked
  · exact base113_checked
  · exact base118_checked
  · exact base121_checked
  · exact base123_checked
  · exact base126_checked
  · exact base127_checked
  · exact base128_checked
  · exact base135_checked
  · exact base137_checked
  · exact base142_checked
  · exact base151_checked
  · exact base167_checked
  · exact base175_checked
  · exact base177_checked
  · exact base179_checked
  · exact base180_checked
  · exact base181_checked
  · exact base182_checked
  · exact base184_checked
  · exact base191_checked
  · exact base205_checked
  · exact base207_checked
  · exact base208_checked
  · exact base225_checked
end Kazazi.FourSwitch
