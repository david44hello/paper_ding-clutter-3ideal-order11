/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Ding.Certificates
@[expose] public section

namespace Ding.Table2
open Finset

/-- Row masks, in printed order. Bit zero denotes paper vertex 1. -/
def rowMasks : Kind → List ℕ
  | .circulant => [7, 14, 28, 56, 112, 224, 448, 896, 1792, 1537, 1027]
  | .modified1 => [21, 14, 28, 42, 112, 224, 448, 896, 1792, 1537, 1027]
  | .modified2 => [259, 14, 28, 304, 112, 224, 196, 896, 1544, 1537, 1027]
  | .modified3 => [259, 14, 28, 56, 112, 196, 448, 896, 1568, 1537, 1027]

/-- Mate masks, indexed by the core row met twice. -/
def mateMasks : Kind → List ℕ
  | .circulant => [293, 586, 1172, 297, 594, 1188, 329, 658, 1316, 585, 1170]
  | .modified1 => [293, 582, 1176, 297, 594, 1188, 329, 658, 1316, 585, 1170]
  | .modified2 => [329, 550, 153, 1316, 594, 169, 1348, 658, 1352, 549, 1170]
  | .modified3 => [293, 586, 1300, 169, 594, 165, 1352, 658, 1316, 585, 1170]

def mate (k : Kind) (i : Fin 11) : Finset (Fin 11) :=
  Mask.decode 11 ((mateMasks k).getD i.val 0)

def mates (k : Kind) : Fam 11 := univ.image (mate k)

theorem core_eq_family (k : Kind) : core k = Mask.family 11 (rowMasks k) := by
  cases k <;> decide +kernel

theorem mates_eq_family (k : Kind) : mates k = Mask.family 11 (mateMasks k) := by
  cases k <;> decide +kernel

theorem rowMasks_lt (k : Kind) : ∀ a ∈ rowMasks k, a < 2^11 := by
  cases k <;> decide +kernel

theorem mateMasks_lt (k : Kind) : ∀ a ∈ mateMasks k, a < 2^11 := by
  cases k <;> decide +kernel

/-- Counts a dot product of indicator rows by intersection cardinality. -/
theorem incidence (k : Kind) : ∀ i j : Fin 11,
    ((row k i) ∩ (mate k j)).card = 1 + (if i = j then 1 else 0) := by
  cases k <;> decide +kernel

theorem row_card (k : Kind) : ∀ i, (row k i).card = 3 := by
  cases k <;> decide +kernel

theorem mate_card (k : Kind) : ∀ i, (mate k i).card = 4 := by
  cases k <;> decide +kernel

theorem cubic (k : Kind) : ∀ v : Fin 11, ((core k).filter (v ∈ ·)).card = 3 := by
  cases k <;> decide +kernel

theorem core_card (k : Kind) : (core k).card = 11 := by cases k <;> decide +kernel

theorem mates_card (k : Kind) : (mates k).card = 11 := by cases k <;> decide +kernel

/-- Explicit masks passing the size, mate-hitting and core-triple avoidance tests,
grouped into intervals of width 64 for short independent kernel reductions. -/
def extraBlocks : Kind → List (List ℕ)
  | .circulant => [
    [51],
    [85, 102],
    [163, 170, 171, 179],
    [197, 204, 205, 213],
    [307],
    [326, 340, 341, 342, 358],
    [387, 394, 395, 403, 408, 409, 410, 411, 419, 426, 427, 435],
    [],
    [533, 561, 563, 565],
    [597, 614],
    [645, 652, 653, 661, 673, 675, 677, 680, 681, 682, 683, 684, 685, 689, 691, 693],
    [709, 716, 717, 725],
    [774, 788, 789, 790, 806, 816, 817, 818, 819, 820, 821, 822],
    [838, 852, 853, 854, 870],
    [],
    [],
    [1049, 1066],
    [1105, 1109, 1113, 1122, 1126, 1130],
    [1177, 1194],
    [1217, 1221, 1225, 1228, 1229, 1233, 1237, 1241],
    [1290, 1304, 1305, 1306, 1322],
    [1346, 1350, 1354, 1360, 1361, 1362, 1364, 1365, 1366, 1368, 1369, 1370, 1378, 1382, 1386],
    [1418, 1432, 1433, 1434, 1450],
    [],
    [1548, 1576, 1578, 1580],
    [1612, 1632, 1634, 1636, 1638, 1640, 1642, 1644],
    [1676, 1704, 1706, 1708],
    [1740],
    [],
    [],
    [],
    []]
  | .modified1 => [
    [51],
    [],
    [135, 163, 167, 179],
    [197, 199, 204, 205],
    [307],
    [340, 342],
    [387, 391, 394, 395, 403, 410, 411, 419, 423, 435],
    [],
    [561, 563, 568, 569],
    [],
    [645, 647, 652, 653, 673, 675, 677, 679, 680, 681, 684, 685, 689, 691, 696, 697],
    [709, 711, 716, 717],
    [788, 790, 816, 817, 818, 819, 820, 822, 824, 825],
    [852, 854],
    [],
    [],
    [],
    [1105, 1113, 1122, 1126],
    [],
    [1217, 1221, 1225, 1228, 1229, 1233, 1241],
    [1290, 1306],
    [1346, 1350, 1354, 1360, 1361, 1362, 1364, 1366, 1368, 1369, 1370, 1378, 1382],
    [1418, 1434],
    [],
    [1548, 1576, 1580, 1592],
    [1612, 1632, 1634, 1636, 1638, 1640, 1644],
    [1676, 1704, 1708, 1720],
    [1740],
    [],
    [],
    [],
    []]
  | .modified2 => [
    [],
    [71, 85, 87, 99, 103, 106, 107],
    [],
    [],
    [277, 298],
    [341, 362],
    [390, 404, 405, 406, 418, 422, 426],
    [],
    [],
    [583, 597, 599, 611, 615, 618, 619],
    [652, 653, 684, 685],
    [],
    [778, 785, 789, 792, 793, 794, 810],
    [842, 849, 853, 856, 857, 858, 874],
    [],
    [],
    [1045, 1066, 1073, 1077, 1080, 1081, 1082],
    [1109, 1130],
    [1173, 1194, 1201, 1205, 1208, 1209, 1210],
    [],
    [1301, 1322],
    [1365, 1386],
    [1414, 1428, 1429, 1430, 1442, 1446, 1450],
    [],
    [],
    [],
    [],
    [1728, 1730, 1744, 1746],
    [],
    [],
    [],
    []]
  | .modified3 => [
    [],
    [71, 85, 87, 102, 103],
    [],
    [],
    [281, 298],
    [337, 341, 345, 354, 358, 362],
    [394, 408, 409, 410, 426],
    [],
    [],
    [583, 597, 599, 614, 615],
    [652, 653, 684, 685],
    [],
    [785, 789, 793, 802, 806, 810, 816, 817, 818, 820, 821, 822],
    [849, 853, 857, 866, 870, 874],
    [],
    [],
    [1049, 1066],
    [1105, 1109, 1113, 1122, 1126, 1130],
    [1177, 1194],
    [1217, 1225, 1233, 1241, 1248, 1249, 1250, 1256, 1257, 1258],
    [1305, 1322],
    [1361, 1365, 1369, 1378, 1382, 1386],
    [1418, 1432, 1433, 1434, 1450],
    [],
    [1548],
    [1612],
    [1668, 1670, 1676, 1684, 1686],
    [],
    [1804],
    [1868],
    [],
    []]

def extraBlock (k : Kind) (j : Fin 32) : List ℕ := (extraBlocks k).getD j.val []
def extraMasks (k : Kind) : List ℕ := (List.finRange 32).flatMap (extraBlock k)
def extraEdges (k : Kind) : Fam 11 := Mask.family 11 (extraMasks k)

/-- Fast predicates used only for reflection into the finite-set statements. -/
def hitsAll (l : List ℕ) (m : ℕ) : Bool := l.all (fun a => a &&& m != 0)

def extraTest (k : Kind) (m : ℕ) : Bool :=
  (rowMasks k).all (fun a => a &&& m != a) && hitsAll (mateMasks k) m &&
    decide (4 ≤ Mask.weight 11 m ∧ Mask.weight 11 m ≤ 6)

def interval (j : Fin 32) : List ℕ := List.range' (64 * j.val) 64

def smallCheck (k : Kind) (j : Fin 32) : Bool :=
  (interval j).all fun m => !hitsAll (rowMasks k) m || decide (4 < Mask.weight 11 m) ||
    (mateMasks k).contains m

def BlockCorrect (k : Kind) (j : Fin 32) : Prop :=
  smallCheck k j = true ∧ (interval j).filter (extraTest k) = extraBlock k j

instance (k : Kind) (j : Fin 32) : Decidable (BlockCorrect k j) := by
  unfold BlockCorrect
  infer_instance

end Ding.Table2
