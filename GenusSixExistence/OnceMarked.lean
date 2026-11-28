module

public import GenusSixExistence.Existence
public import GenusSixExistence.OnceMarked.OnceMarkedGenusFive

@[expose] public section

/-!
# Once-marked Brill--Noether existence through genus five, from genus six

For a connected genus-five graph `G`, once-marked Brill--Noether existence at a mark `u` is
equivalent to one diagonal problem: a degree-four divisor of rank at least one containing `2u`
(`MarkedGraphs.onceMarkedBNExistence_iff_markedRankOneCompletion_genus_five`). This is the Young
diagram `(3,2)`, the one case that the partition catalogue does not supply.

It follows from genus six. Attach a cycle at `u`. The wedge is connected of genus six, so
`GenusSixExistence.bnExists` gives it a degree-four pencil, and
`Utilities.bnExists_vertexWedge_one_iff` collapses the cycle to a degree-four pencil on `G`
containing `2u`. This is the tropical elliptic-tail argument. The cycle is the two-edge digon
`TwoPathCycle.spec (fun _ => 1)`, which is pointed rigid of genus one at either vertex
(`TwoPathCycle.pointedGenusOneRigid`).

Headlines:

* `markedRankOneCompletion_diagonal_genus_five`: the `(3,2)` case, at every mark of every
  connected genus-five graph;
* `onceMarkedBNExistence_genus_five`: the full once-marked statement in genus five;
* `onceMarkedBNExistenceThroughFive`: through genus five, with genus at most four from the
  partition catalogue and Atanasov--Ranganathan existence (`BNExists G 1 3` in genus four).
-/

namespace GenusSixExistence

open Utilities MarkedGraphs

universe u

/-- **The `(3,2)` case in genus five.** Every mark `x` of a connected genus-five
graph lies twice on a degree-four rank-one divisor. -/
theorem markedRankOneCompletion_diagonal_genus_five (G : CFGraph.{u})
    (hG : graph_connected G) (hGenus : genus G = 5) (x : G.V) :
    MarkedRankOneCompletion G x x := by
  obtain ⟨D, hDeg, hRank, hTwo⟩ :=
    pencil_with_double_chip_of_next_genus G hG x 4 fun H hH hg ↦
      criticalPencil H hH (by omega)
  obtain ⟨E, hEEffective, hEquiv⟩ := hTwo
  refine ⟨E, hEEffective, ?_, ?_⟩
  · rw [← linear_equiv_preserves_deg G _ E hEquiv, deg.map_sub, map_zsmul, deg_one_chip,
      hDeg]
    norm_num
  · have hEquiv' : linear_equiv G D (one_chip x + one_chip x + E) := by
      unfold linear_equiv at hEquiv ⊢
      convert hEquiv using 1
      rw [two_smul]
      abel
    rw [← rank_eq_of_linear_equiv G hEquiv']
    exact hRank

/-- **Once-marked Brill--Noether existence in genus five**, at every mark of
every connected genus-five graph. -/
theorem onceMarkedBNExistence_genus_five (G : CFGraph.{u}) (hG : graph_connected G)
    (hGenus : genus G = 5) (x : G.V) : OnceMarkedBNExistence G x :=
  (onceMarkedBNExistence_iff_markedRankOneCompletion_genus_five G hG hGenus x).mpr
    (markedRankOneCompletion_diagonal_genus_five G hG hGenus x)

/-- **Once-marked Brill--Noether existence through genus five.** Every Young
diagram of size at most the genus occurs in the divisor census of every mark of
every connected graph of genus at most five. -/
theorem onceMarkedBNExistenceThroughFive :
    ∀ (G : CFGraph.{0}), graph_connected G → genus G ≤ 5 →
      ∀ x : G.V, OnceMarkedBNExistence G x := by
  intro G hG hGenus x
  rcases lt_or_ge (genus G) 5 with hLow | hFive
  · apply onceMarkedBNExistence_of_genus_le_four_of_critical G hG x (by omega)
    exact AtanasovRanganathan.GenusFourRowsClosed.genusFourRankOneExistence G hG
  · exact onceMarkedBNExistence_genus_five G hG (by omega) x

end GenusSixExistence
