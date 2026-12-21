import QProof.Tail

/-! Exhaustive exact rational tail certificate for widths 7 through 300.
Each leaf is a closed Boolean expression reduced by the trusted kernel.
The split into short segments keeps per-declaration memory bounded. -/

namespace QProof.Tail

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem seg7to10 : segment 7 4 = true := by decide +kernel
private theorem seg11to15 : segment 11 5 = true := by decide +kernel
private theorem seg7to15 : segment 7 9 = true := join 7 4 5 seg7to10 seg11to15
private theorem seg16to19 : segment 16 4 = true := by decide +kernel
private theorem seg20to24 : segment 20 5 = true := by decide +kernel
private theorem seg16to24 : segment 16 9 = true := join 16 4 5 seg16to19 seg20to24
private theorem seg7to24 : segment 7 18 = true := join 7 9 9 seg7to15 seg16to24
private theorem seg25to28 : segment 25 4 = true := by decide +kernel
private theorem seg29to33 : segment 29 5 = true := by decide +kernel
private theorem seg25to33 : segment 25 9 = true := join 25 4 5 seg25to28 seg29to33
private theorem seg34to37 : segment 34 4 = true := by decide +kernel
private theorem seg38to42 : segment 38 5 = true := by decide +kernel
private theorem seg34to42 : segment 34 9 = true := join 34 4 5 seg34to37 seg38to42
private theorem seg25to42 : segment 25 18 = true := join 25 9 9 seg25to33 seg34to42
private theorem seg7to42 : segment 7 36 = true := join 7 18 18 seg7to24 seg25to42
private theorem seg43to46 : segment 43 4 = true := by decide +kernel
private theorem seg47to51 : segment 47 5 = true := by decide +kernel
private theorem seg43to51 : segment 43 9 = true := join 43 4 5 seg43to46 seg47to51
private theorem seg52to55 : segment 52 4 = true := by decide +kernel
private theorem seg56to60 : segment 56 5 = true := by decide +kernel
private theorem seg52to60 : segment 52 9 = true := join 52 4 5 seg52to55 seg56to60
private theorem seg43to60 : segment 43 18 = true := join 43 9 9 seg43to51 seg52to60
private theorem seg61to64 : segment 61 4 = true := by decide +kernel
private theorem seg65to69 : segment 65 5 = true := by decide +kernel
private theorem seg61to69 : segment 61 9 = true := join 61 4 5 seg61to64 seg65to69
private theorem seg70to74 : segment 70 5 = true := by decide +kernel
private theorem seg75to79 : segment 75 5 = true := by decide +kernel
private theorem seg70to79 : segment 70 10 = true := join 70 5 5 seg70to74 seg75to79
private theorem seg61to79 : segment 61 19 = true := join 61 9 10 seg61to69 seg70to79
private theorem seg43to79 : segment 43 37 = true := join 43 18 19 seg43to60 seg61to79
private theorem seg7to79 : segment 7 73 = true := join 7 36 37 seg7to42 seg43to79
private theorem seg80to83 : segment 80 4 = true := by decide +kernel
private theorem seg84to88 : segment 84 5 = true := by decide +kernel
private theorem seg80to88 : segment 80 9 = true := join 80 4 5 seg80to83 seg84to88
private theorem seg89to92 : segment 89 4 = true := by decide +kernel
private theorem seg93to97 : segment 93 5 = true := by decide +kernel
private theorem seg89to97 : segment 89 9 = true := join 89 4 5 seg89to92 seg93to97
private theorem seg80to97 : segment 80 18 = true := join 80 9 9 seg80to88 seg89to97
private theorem seg98to101 : segment 98 4 = true := by decide +kernel
private theorem seg102to106 : segment 102 5 = true := by decide +kernel
private theorem seg98to106 : segment 98 9 = true := join 98 4 5 seg98to101 seg102to106
private theorem seg107to111 : segment 107 5 = true := by decide +kernel
private theorem seg112to116 : segment 112 5 = true := by decide +kernel
private theorem seg107to116 : segment 107 10 = true := join 107 5 5 seg107to111 seg112to116
private theorem seg98to116 : segment 98 19 = true := join 98 9 10 seg98to106 seg107to116
private theorem seg80to116 : segment 80 37 = true := join 80 18 19 seg80to97 seg98to116
private theorem seg117to120 : segment 117 4 = true := by decide +kernel
private theorem seg121to125 : segment 121 5 = true := by decide +kernel
private theorem seg117to125 : segment 117 9 = true := join 117 4 5 seg117to120 seg121to125
private theorem seg126to129 : segment 126 4 = true := by decide +kernel
private theorem seg130to134 : segment 130 5 = true := by decide +kernel
private theorem seg126to134 : segment 126 9 = true := join 126 4 5 seg126to129 seg130to134
private theorem seg117to134 : segment 117 18 = true := join 117 9 9 seg117to125 seg126to134
private theorem seg135to138 : segment 135 4 = true := by decide +kernel
private theorem seg139to143 : segment 139 5 = true := by decide +kernel
private theorem seg135to143 : segment 135 9 = true := join 135 4 5 seg135to138 seg139to143
private theorem seg144to148 : segment 144 5 = true := by decide +kernel
private theorem seg149to153 : segment 149 5 = true := by decide +kernel
private theorem seg144to153 : segment 144 10 = true := join 144 5 5 seg144to148 seg149to153
private theorem seg135to153 : segment 135 19 = true := join 135 9 10 seg135to143 seg144to153
private theorem seg117to153 : segment 117 37 = true := join 117 18 19 seg117to134 seg135to153
private theorem seg80to153 : segment 80 74 = true := join 80 37 37 seg80to116 seg117to153
private theorem seg7to153 : segment 7 147 = true := join 7 73 74 seg7to79 seg80to153
private theorem seg154to157 : segment 154 4 = true := by decide +kernel
private theorem seg158to162 : segment 158 5 = true := by decide +kernel
private theorem seg154to162 : segment 154 9 = true := join 154 4 5 seg154to157 seg158to162
private theorem seg163to166 : segment 163 4 = true := by decide +kernel
private theorem seg167to171 : segment 167 5 = true := by decide +kernel
private theorem seg163to171 : segment 163 9 = true := join 163 4 5 seg163to166 seg167to171
private theorem seg154to171 : segment 154 18 = true := join 154 9 9 seg154to162 seg163to171
private theorem seg172to175 : segment 172 4 = true := by decide +kernel
private theorem seg176to180 : segment 176 5 = true := by decide +kernel
private theorem seg172to180 : segment 172 9 = true := join 172 4 5 seg172to175 seg176to180
private theorem seg181to184 : segment 181 4 = true := by decide +kernel
private theorem seg185to189 : segment 185 5 = true := by decide +kernel
private theorem seg181to189 : segment 181 9 = true := join 181 4 5 seg181to184 seg185to189
private theorem seg172to189 : segment 172 18 = true := join 172 9 9 seg172to180 seg181to189
private theorem seg154to189 : segment 154 36 = true := join 154 18 18 seg154to171 seg172to189
private theorem seg190to193 : segment 190 4 = true := by decide +kernel
private theorem seg194to198 : segment 194 5 = true := by decide +kernel
private theorem seg190to198 : segment 190 9 = true := join 190 4 5 seg190to193 seg194to198
private theorem seg199to202 : segment 199 4 = true := by decide +kernel
private theorem seg203to207 : segment 203 5 = true := by decide +kernel
private theorem seg199to207 : segment 199 9 = true := join 199 4 5 seg199to202 seg203to207
private theorem seg190to207 : segment 190 18 = true := join 190 9 9 seg190to198 seg199to207
private theorem seg208to211 : segment 208 4 = true := by decide +kernel
private theorem seg212to216 : segment 212 5 = true := by decide +kernel
private theorem seg208to216 : segment 208 9 = true := join 208 4 5 seg208to211 seg212to216
private theorem seg217to221 : segment 217 5 = true := by decide +kernel
private theorem seg222to226 : segment 222 5 = true := by decide +kernel
private theorem seg217to226 : segment 217 10 = true := join 217 5 5 seg217to221 seg222to226
private theorem seg208to226 : segment 208 19 = true := join 208 9 10 seg208to216 seg217to226
private theorem seg190to226 : segment 190 37 = true := join 190 18 19 seg190to207 seg208to226
private theorem seg154to226 : segment 154 73 = true := join 154 36 37 seg154to189 seg190to226
private theorem seg227to230 : segment 227 4 = true := by decide +kernel
private theorem seg231to235 : segment 231 5 = true := by decide +kernel
private theorem seg227to235 : segment 227 9 = true := join 227 4 5 seg227to230 seg231to235
private theorem seg236to239 : segment 236 4 = true := by decide +kernel
private theorem seg240to244 : segment 240 5 = true := by decide +kernel
private theorem seg236to244 : segment 236 9 = true := join 236 4 5 seg236to239 seg240to244
private theorem seg227to244 : segment 227 18 = true := join 227 9 9 seg227to235 seg236to244
private theorem seg245to248 : segment 245 4 = true := by decide +kernel
private theorem seg249to253 : segment 249 5 = true := by decide +kernel
private theorem seg245to253 : segment 245 9 = true := join 245 4 5 seg245to248 seg249to253
private theorem seg254to258 : segment 254 5 = true := by decide +kernel
private theorem seg259to263 : segment 259 5 = true := by decide +kernel
private theorem seg254to263 : segment 254 10 = true := join 254 5 5 seg254to258 seg259to263
private theorem seg245to263 : segment 245 19 = true := join 245 9 10 seg245to253 seg254to263
private theorem seg227to263 : segment 227 37 = true := join 227 18 19 seg227to244 seg245to263
private theorem seg264to267 : segment 264 4 = true := by decide +kernel
private theorem seg268to272 : segment 268 5 = true := by decide +kernel
private theorem seg264to272 : segment 264 9 = true := join 264 4 5 seg264to267 seg268to272
private theorem seg273to276 : segment 273 4 = true := by decide +kernel
private theorem seg277to281 : segment 277 5 = true := by decide +kernel
private theorem seg273to281 : segment 273 9 = true := join 273 4 5 seg273to276 seg277to281
private theorem seg264to281 : segment 264 18 = true := join 264 9 9 seg264to272 seg273to281
private theorem seg282to285 : segment 282 4 = true := by decide +kernel
private theorem seg286to290 : segment 286 5 = true := by decide +kernel
private theorem seg282to290 : segment 282 9 = true := join 282 4 5 seg282to285 seg286to290
private theorem seg291to295 : segment 291 5 = true := by decide +kernel
private theorem seg296to300 : segment 296 5 = true := by decide +kernel
private theorem seg291to300 : segment 291 10 = true := join 291 5 5 seg291to295 seg296to300
private theorem seg282to300 : segment 282 19 = true := join 282 9 10 seg282to290 seg291to300
private theorem seg264to300 : segment 264 37 = true := join 264 18 19 seg264to281 seg282to300
private theorem seg227to300 : segment 227 74 = true := join 227 37 37 seg227to263 seg264to300
private theorem seg154to300 : segment 154 147 = true := join 154 73 74 seg154to226 seg227to300
private theorem seg7to300 : segment 7 294 = true := join 7 147 147 seg7to153 seg154to300

theorem scaled_tail_bound (m : Nat) (hm : 7 ≤ m) (hu : m ≤ 300) :
    bound m (n₀ m) :=
  segment_bound 7 294 seg7to300 m hm (Nat.lt_succ_of_le hu)

end QProof.Tail
