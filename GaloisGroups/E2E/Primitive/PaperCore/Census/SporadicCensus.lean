/-
The order--degree census for the sporadic groups and the Tits group.

This file formalizes part (1) of `thm:census` in `sec_reduction.tex`: for each of
the 26 sporadic simple groups and the Tits group `²F₄(2)'`, with ATLAS order
`|T|`, outer automorphism order `|Out T|` and minimal degree `m_min(T)` (the
least index of a maximal subgroup), the inequality
`|Aut T| = |T| · |Out T| < m_min(T)^7`
holds.  The accompanying reduction `census_reduction` is
`eq:rd-census-reduction`: it turns such a bound into `|X| < N^c` for every
primitive almost simple group `X` of degree `N` with socle `T`.

The numerical data are those tabulated in `M8_Primitive_FP_Closure.md`
(ATLAS; GAP `ctbllib`; Norton--Wilson 2013 and Dietrich--Lee--Popiel 2023 for
`[M : 2.B]`).  Every inequality is a closed arithmetic statement discharged by
`norm_num`; the file declares no axioms and uses no native decision procedure.
-/

import Mathlib.Tactic.NormNum
import Mathlib.Data.List.Basic

namespace GaloisGroups.E2E.Primitive.PaperCore.Census

/-! ### The order--degree reduction -/

/-- `eq:rd-census-reduction`: if `|Aut T| < m ^ c` and `m ≤ N`, then any group
`X` with `|X| ≤ |Aut T|` satisfies `|X| < N ^ c`.  Applied with `m = m_min(T)`
and `N` the degree of a primitive almost simple group with socle `T`. -/
theorem census_reduction {autOrder m N X c : ℕ} (hX : X ≤ autOrder) (hmN : m ≤ N)
    (hc : autOrder < m ^ c) : X < N ^ c :=
  lt_of_le_of_lt hX (lt_of_lt_of_le hc (pow_le_pow_left' hmN c))

/-- From `a < m ^ 7` and `1 ≤ m` we also get `a < m ^ 8`. -/
theorem lt_pow_eight_of_lt_pow_seven {a m : ℕ} (hm : 1 ≤ m) (h : a < m ^ 7) :
    a < m ^ 8 :=
  lt_of_lt_of_le h (pow_le_pow_right' hm (by norm_num))

/-! ### The 27 groups -/

/-- The 26 sporadic simple groups together with the Tits group `²F₄(2)'`. -/
inductive Sporadic where
  | M11 | M12 | M22 | M23 | M24
  | J1 | J2 | J3 | J4
  | Co1 | Co2 | Co3
  | Fi22 | Fi23 | Fi24
  | HS | McL | He | Ru | Suz | ON | HN | Ly | Th
  | Baby | Monster
  | Tits
  deriving DecidableEq, Repr

namespace Sporadic

/-- ATLAS name of the group (`Fi24` is `Fi₂₄'`, `Tits` is `²F₄(2)'`). -/
def name : Sporadic → String
  | M11 => "M11" | M12 => "M12" | M22 => "M22" | M23 => "M23" | M24 => "M24"
  | J1 => "J1" | J2 => "J2" | J3 => "J3" | J4 => "J4"
  | Co1 => "Co1" | Co2 => "Co2" | Co3 => "Co3"
  | Fi22 => "Fi22" | Fi23 => "Fi23" | Fi24 => "Fi24'"
  | HS => "HS" | McL => "McL" | He => "He" | Ru => "Ru" | Suz => "Suz"
  | ON => "O'N" | HN => "HN" | Ly => "Ly" | Th => "Th"
  | Baby => "B" | Monster => "M" | Tits => "2F4(2)'"

/-- The order `|T|` of the simple group. -/
def order : Sporadic → ℕ
  | M11 => 7920
  | M12 => 95040
  | M22 => 443520
  | M23 => 10200960
  | M24 => 244823040
  | J1 => 175560
  | J2 => 604800
  | J3 => 50232960
  | J4 => 86775571046077562880
  | Co1 => 4157776806543360000
  | Co2 => 42305421312000
  | Co3 => 495766656000
  | Fi22 => 64561751654400
  | Fi23 => 4089470473293004800
  | Fi24 => 1255205709190661721292800
  | HS => 44352000
  | McL => 898128000
  | He => 4030387200
  | Ru => 145926144000
  | Suz => 448345497600
  | ON => 460815505920
  | HN => 273030912000000
  | Ly => 51765179004000000
  | Th => 90745943887872000
  | Baby => 4154781481226426191177580544000000
  | Monster => 808017424794512875886459904961710757005754368000000000
  | Tits => 17971200

/-- The outer automorphism order `|Out T|`. -/
def outOrder : Sporadic → ℕ
  | M11 => 1 | M12 => 2 | M22 => 2 | M23 => 1 | M24 => 1
  | J1 => 1 | J2 => 2 | J3 => 2 | J4 => 1
  | Co1 => 1 | Co2 => 1 | Co3 => 1
  | Fi22 => 2 | Fi23 => 1 | Fi24 => 2
  | HS => 2 | McL => 2 | He => 2 | Ru => 1 | Suz => 2
  | ON => 2 | HN => 2 | Ly => 1 | Th => 1
  | Baby => 1 | Monster => 1 | Tits => 2

/-- The minimal degree `m_min(T)`: the least index of a maximal subgroup. -/
def minDegree : Sporadic → ℕ
  | M11 => 11
  | M12 => 12
  | M22 => 22
  | M23 => 23
  | M24 => 24
  | J1 => 266
  | J2 => 100
  | J3 => 6156
  | J4 => 173067389
  | Co1 => 98280
  | Co2 => 2300
  | Co3 => 276
  | Fi22 => 3510
  | Fi23 => 31671
  | Fi24 => 306936
  | HS => 100
  | McL => 275
  | He => 2058
  | Ru => 4060
  | Suz => 1782
  | ON => 122760
  | HN => 1140000
  | Ly => 8835156
  | Th => 143127000
  | Baby => 13571955000
  | Monster => 97239461142009186000
  | Tits => 1600

/-- The automorphism group order `|Aut T| = |T| · |Out T|`. -/
def autOrder (g : Sporadic) : ℕ := g.order * g.outOrder

/-- The list of all 27 groups. -/
def all : List Sporadic :=
  [M11, M12, M22, M23, M24,
   J1, J2, J3, J4,
   Co1, Co2, Co3,
   Fi22, Fi23, Fi24,
   HS, McL, He, Ru, Suz, ON, HN, Ly, Th,
   Baby, Monster, Tits]

/-- The table has exactly 27 rows. -/
theorem all_length : all.length = 27 := by decide

/-- No group occurs twice. -/
theorem all_nodup : all.Nodup := by decide

/-- Every minimal degree is at least `1`. -/
theorem one_le_minDegree (g : Sporadic) : 1 ≤ g.minDegree := by
  cases g <;> norm_num [minDegree]

/-- Every minimal degree exceeds `1`. -/
theorem one_lt_minDegree (g : Sporadic) : 1 < g.minDegree := by
  cases g <;> norm_num [minDegree]

/-- The list enumerates every group. -/
theorem all_complete (g : Sporadic) : g ∈ all := by cases g <;> decide

/-- `thm:census`(1): for each of the 27 groups `|Aut T| < m_min(T)^7`.
This is the complete finite case check; each case is a closed arithmetic
inequality. -/
theorem autOrder_lt_minDegree_pow_seven (g : Sporadic) : g.autOrder < g.minDegree ^ 7 := by
  cases g <;>
    norm_num [autOrder, order, outOrder, minDegree]

/-- The intermediate step `m_min(T)^7 < m_min(T)^8` of the paper's
`|Aut T| < m_min^7 < m_min^8`. -/
theorem minDegree_pow_seven_lt_pow_eight (g : Sporadic) :
    g.minDegree ^ 7 < g.minDegree ^ 8 := by
  have hpos : 0 < g.minDegree ^ 7 :=
    pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_minDegree g)) 7
  have h := Nat.mul_lt_mul_of_pos_left (one_lt_minDegree g) hpos
  simpa [pow_succ] using h

/-- Consequently `|Aut T| < m_min(T)^8` as well. -/
theorem autOrder_lt_minDegree_pow_eight (g : Sporadic) : g.autOrder < g.minDegree ^ 8 :=
  lt_pow_eight_of_lt_pow_seven (one_le_minDegree g) (autOrder_lt_minDegree_pow_seven g)

/-- For any of the 27 groups `T`, a primitive almost simple group `X` with socle
`T`, `|X| ≤ |Aut T|` and degree `N ≥ m_min(T)` satisfies `|X| < N^7`. -/
theorem group_census_reduction (g : Sporadic) {X N : ℕ} (hX : X ≤ g.autOrder)
    (hN : g.minDegree ≤ N) : X < N ^ 7 :=
  census_reduction hX hN (autOrder_lt_minDegree_pow_seven g)

/-! ### Per-group corollaries -/

section Corollaries

theorem M11_census : M11.autOrder < M11.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem M12_census : M12.autOrder < M12.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem M22_census : M22.autOrder < M22.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem M23_census : M23.autOrder < M23.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem M24_census : M24.autOrder < M24.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem J1_census : J1.autOrder < J1.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem J2_census : J2.autOrder < J2.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem J3_census : J3.autOrder < J3.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem J4_census : J4.autOrder < J4.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem Co1_census : Co1.autOrder < Co1.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem Co2_census : Co2.autOrder < Co2.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem Co3_census : Co3.autOrder < Co3.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem Fi22_census : Fi22.autOrder < Fi22.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem Fi23_census : Fi23.autOrder < Fi23.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem Fi24_census : Fi24.autOrder < Fi24.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem HS_census : HS.autOrder < HS.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem McL_census : McL.autOrder < McL.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem He_census : He.autOrder < He.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem Ru_census : Ru.autOrder < Ru.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem Suz_census : Suz.autOrder < Suz.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem ON_census : ON.autOrder < ON.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem HN_census : HN.autOrder < HN.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem Ly_census : Ly.autOrder < Ly.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem Th_census : Th.autOrder < Th.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem Baby_census : Baby.autOrder < Baby.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _
theorem Monster_census : Monster.autOrder < Monster.minDegree ^ 7 :=
  autOrder_lt_minDegree_pow_seven _
theorem Tits_census : Tits.autOrder < Tits.minDegree ^ 7 := autOrder_lt_minDegree_pow_seven _

end Corollaries

end Sporadic

end GaloisGroups.E2E.Primitive.PaperCore.Census
