module

public import Utilities.Foundations.ElementaryExistence
public import Utilities.Foundations.RankInvariance

@[expose] public section

namespace Utilities

/-- Through genus eight, a pencil of degree `⌈g/2⌉ + 1` implies Brill--Noether
existence for every admissible pair. A non-elementary rectangle has both
sides at least two. Its area is at most eight, so one side is exactly two.
Duality transposes the rectangle when that side is its width. -/
theorem bnExists_of_genus_le_eight_of_pencil
    {G : CFGraph} (hG : graph_connected G) (hg : genus G ≤ 8)
    (pencil : BNExists G 1 ((genus G + 3) / 2))
    {r d : ℤ} (hr : 0 ≤ r) (hρ : 0 ≤ bnNumber G r d) : BNExists G r d := by
  by_cases easy : r = 0 ∨ rectangleWidth G r d ≤ 1
  · exact BNExists_elementary hG hr hρ easy
  have hq : 2 ≤ rectangleWidth G r d := by omega
  have area : (r + 1) * rectangleWidth G r d ≤ genus G := by
    unfold bnNumber at hρ
    omega
  by_cases h : r = 1
  · subst r
    unfold rectangleWidth at area
    exact BNExists_mono_degree (by omega) pencil
  have hr₂ : 2 ≤ r := by omega
  have width : rectangleWidth G r d = 2 := by
    by_contra hne
    have : 3 ≤ rectangleWidth G r d := by omega
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ r + 1 by omega)]
  apply (BNExists_dual_iff hG r d).mpr
  rw [dualRank, width]
  rw [width] at area
  unfold rectangleWidth at width
  exact BNExists_mono_degree (by unfold dualDegree; omega) pencil

/-- Express existence for nonnegative ranks in the all-integer formulation
of the conjecture. Every divisor has rank at least `-1`. -/
theorem brillNoetherConjecture_of_bnExists {G : CFGraph} (hG : graph_connected G)
    (h : ∀ r d, 0 ≤ r → 0 ≤ bnNumber G r d → BNExists G r d)
    (r d : ℤ) : brill_noether_conjecture hG r d := by
  intro hρ
  by_cases hr : 0 ≤ r
  · obtain ⟨D, hd, hRank⟩ := h r d hr hρ
    exact ⟨D, hRank, hd⟩
  · let D : CFDiv G := d • one_chip (Classical.arbitrary G.V)
    refine ⟨D, by have := rank_geq_neg_one G D; omega, ?_⟩
    dsimp only [D]
    rw [map_zsmul, deg_one_chip]
    ring

end Utilities
