module

public import GenusSixExistence.Existence
public import Utilities.Gluing.GenusFiveVertexCut

@[expose] public section

/-!
# Beyond genus six

A quintic pencil theorem in genus eight would give full existence through
genus eight. A digon supplies the genus-seven case. Unconditionally, the
known pencils already suffice for a graph with a one-vertex cut whose
factors both have genus at most six, up to total genus eight.
-/

namespace GenusSixExistence

open Utilities

private theorem pencil_through_six (G : CFGraph.{0}) (hG : graph_connected G)
    (hg : genus G ≤ 6) : BNExists G 1 ((genus G + 3) / 2) := by
  obtain ⟨D, hr, hd⟩ := brillNoetherExistenceThroughSix G hG hg 1 ((genus G + 3) / 2)
    (by omega)
  exact ⟨D, hd, hr⟩

/-- A degree-five pencil on every connected genus-eight graph suffices for
all admissible ranks and degrees through genus eight. -/
theorem brillNoetherExistenceThroughEight_of_genusEightPencil
    (eight : ∀ H : CFGraph.{0}, graph_connected H → genus H = 8 → BNExists H 1 5)
    (G : CFGraph.{0}) (hG : graph_connected G) (hg : genus G ≤ 8) (r d : ℤ) :
    brill_noether_conjecture hG r d := by
  by_cases low : genus G ≤ 6
  · exact brillNoetherExistenceThroughSix G hG low r d
  refine brillNoetherConjecture_of_bnExists hG ?_ r d
  intro r d hr hρ
  refine bnExists_of_genus_le_eight_of_pencil hG hg ?_ hr hρ
  have hd : (genus G + 3) / 2 = 5 := by omega
  rw [hd]
  by_cases h8 : genus G = 8
  · exact eight G hG h8
  · obtain ⟨D, hd, hr, _⟩ := pencil_with_double_chip_of_next_genus G hG
      (Classical.arbitrary G.V) 5 fun H hH hgen ↦ eight H hH (by omega)
    exact ⟨D, hd, hr⟩

/-- When both pencils can place two chips at the gluing vertex, two chips
can be removed from the sum on the wedge. To reach a vertex in either
factor, leave the two-chip subtraction on the opposite factor. -/
private theorem glue_double_chips (G H : CFGraph.{0}) (x : G.V) (y : H.V) {d e : ℤ}
    (left : ∃ D : CFDiv G, deg D = d ∧ rank G D ≥ 1 ∧ winnable G (D - (2 : ℤ) • one_chip x))
    (right : ∃ E : CFDiv H, deg E = e ∧ rank H E ≥ 1 ∧ winnable H (E - (2 : ℤ) • one_chip y)) :
    BNExists (vertexWedge G H x y) 1 (d + e - 2) := by
  obtain ⟨D, hd, hr, hw⟩ := left
  obtain ⟨E, he, hs, hv⟩ := right
  refine ⟨wedgeAddDivisor G H x y D (E - (2 : ℤ) • one_chip y), ?_, ?_⟩
  · rw [deg_wedgeAddDivisor, deg.map_sub, map_zsmul, deg_one_chip, hd, he]
    ring
  apply vertexWedge_rank_ge_of_staggered_profile_split_cover
  intro a b ha hb hab
  rcases (show a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨-1, ?_⟩
    simpa only [neg_add_cancel, zero_smul, sub_zero, add_zero] using
      And.intro hr ((rank_geq_iff _ _ 0).mp ((rank_nonneg_iff_winnable _ _).mpr hv))
  · refine ⟨1, ?_⟩
    simpa only [show (1 : ℤ) + 1 = 2 by decide, sub_add_cancel] using
      And.intro ((rank_geq_iff _ _ 0).mp ((rank_nonneg_iff_winnable _ _).mpr hw)) hs

/-- Full existence through genus eight on a one-vertex cut with both factors
of genus at most six. In genus seven this covers all positive-genus splits.
In genus eight it covers the splits 2+6, 3+5 and 4+4. -/
theorem brillNoetherConjecture_of_lowGenus_cut
    (G : CFGraph.{0}) (hG : graph_connected G) (hg : genus G ≤ 8) (cut : OneVertexCut G)
    (hl : genus cut.leftGraph ≤ 6) (hr : genus cut.rightGraph ≤ 6)
    (r d : ℤ) : brill_noether_conjecture hG r d := by
  refine brillNoetherConjecture_of_bnExists hG ?_ r d
  intro r d hRank hρ
  refine bnExists_of_genus_le_eight_of_pencil hG hg ?_ hRank hρ
  apply (cut.BNExists_iff _ _).mpr
  obtain ⟨hL, hR⟩ := cut.graph_connected_factors hG
  have hsum := cut.genus_eq
  let l := (genus cut.leftGraph + 3) / 2
  let m := (genus cut.rightGraph + 3) / 2
  by_cases fits : l + m - 1 ≤ (genus G + 3) / 2
  · exact BNExists_mono_degree fits
      (BNExists_vertexWedge_rank_one_bridge_corrected _ _ _ _
        (pencil_through_six _ hL hl) (pencil_through_six _ hR hr))
  · dsimp [l, m] at fits
    apply BNExists_mono_degree (show l + m - 2 ≤ (genus G + 3) / 2 by dsimp [l, m]; omega)
    apply glue_double_chips
    · apply pencil_with_double_chip_of_next_genus _ hL
      intro H hH hnext
      exact BNExists_mono_degree (by dsimp [l]; omega) (pencil_through_six H hH (by omega))
    · apply pencil_with_double_chip_of_next_genus _ hR
      intro H hH hnext
      exact BNExists_mono_degree (by dsimp [m]; omega) (pencil_through_six H hH (by omega))

end GenusSixExistence
