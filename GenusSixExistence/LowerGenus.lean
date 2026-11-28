module

public import LowGenus.GenusFourRowsClosed
public import Utilities.Gluing.CycleRigidity
public import Utilities.Gluing.VertexWedgeGenusOneCollapse

@[expose] public section

/-!
# Restricting a pencil after attaching a cycle

A degree bound in genus `g + 1` gives the same degree in genus `g`, with
two chips at any prescribed vertex. In particular one genus-six pencil
theorem supplies the genus-five input of the low-genus existence reduction.
-/

namespace GenusSixExistence

open Utilities

universe u

/-- The attached cycle: two parallel unit edges. -/
abbrev digonSpec : Certificate.SubdivisionGraph.Spec 2 2 :=
  TwoPathCycle.spec (fun _ => 1) (fun _ => Nat.one_pos)

/-- The marked vertex of the attached cycle. -/
abbrev digonMark : digonSpec.graph.V := digonSpec.coreVertex (0 : Fin 2)

/-- Attach a digon at `x` and collapse a pencil on the wedge back onto `G`. -/
theorem pencil_with_double_chip_of_next_genus (G : CFGraph.{u}) (hG : graph_connected G)
    (x : G.V) (d : ℤ)
    (nextGenus : ∀ H : CFGraph.{u}, graph_connected H → genus H = genus G + 1 → BNExists H 1 d) :
    ∃ D : CFDiv G, deg D = d ∧ rank G D ≥ 1 ∧ winnable G (D - (2 : ℤ) • one_chip x) := by
  apply (bnExists_vertexWedge_one_iff G digonSpec.graph x digonMark
    (TwoPathCycle.pointedGenusOneRigid _ _ digonMark) d).mp
  exact nextGenus _ (graph_connected_vertexWedge G _ x _ hG (TwoPathCycle.connected _ _))
    (by rw [genus_vertexWedge, TwoPathCycle.genus_one])

/-- Attaching a cycle at `x` to a connected genus-five graph gives a connected
genus-six graph. -/
theorem wedgeDigon_connected_genus_six (G : CFGraph.{u}) (hG : graph_connected G)
    (hGenus : genus G = 5) (x : G.V) :
    graph_connected (vertexWedge G digonSpec.graph x digonMark) ∧
      genus (vertexWedge G digonSpec.graph x digonMark) = 6 := by
  refine ⟨graph_connected_vertexWedge G _ x _ hG (TwoPathCycle.connected _ _), ?_⟩
  rw [genus_vertexWedge, hGenus, TwoPathCycle.genus_one]
  norm_num

/-- The genus-four cubic rows and a genus-six quartic pencil suffice through genus five. -/
theorem throughFive_of_genusSixPencil
    (six : ∀ G : CFGraph.{0}, graph_connected G → genus G = 6 → BNExists G 1 4) :
    BrillNoetherExistenceThroughFive := by
  apply criticalPencils_imply_brillNoetherExistenceThroughFive
  refine ⟨AtanasovRanganathan.GenusFourRowsClosed.genusFourRankOneExistence, ?_⟩
  intro G hG hg
  obtain ⟨D, hd, hr, _⟩ := pencil_with_double_chip_of_next_genus G hG
    (Classical.arbitrary G.V) 4 fun H hH hgen ↦ six H hH (by omega)
  exact ⟨D, hd, hr⟩

end GenusSixExistence
