module

public import Utilities.Gonality.CoreBridgeless
public import GenusSixOddDescent.Chain
public import GenusSixOddDescent.Cost
public import GenusSixOddDescent.HubSystem
public import Utilities.Subdivision.SpecBridge
public import GenusSixOddDescent.Reduction
public import GenusSixOddDescent.Statement

@[expose] public section

/-!
# Odd subdivision descent and conditional genus-six existence

`not_notSelected_odd` rules out nonselection by constructing a hub system and
applying the confinement obstruction. `selection_odd` then chooses four fine
chips with total slot cost less than `N`, and `descent_odd` applies the generic
rounding engine. These results require a bridgeless core and odd `N ≥ 3`.

The rank-three flat in a hub system leaves total genus `g - 3` in its
components. Separation forces those components to be single vertices.
This excludes a hub system in every genus at least four. Contracting bridge
slots at both scales then gives `quartic_descent_odd` on any connected graph.
In genus six the odd-subdivision witness therefore supplies the critical pencil.

The witness `GenusSixOddSubdivisionWitness` is a hypothesis of the final
theorem, not an axiom and not an admitted theorem.  It is proved separately, by
the Draisma--Vargas count, in the library `DraismaVargasCount`.  It is the
combinatorial form of a prediction of K. Christ and Q. Ma (*Bounding the number
of graph refinements for Brill--Noether existence*, arXiv:2304.07405), obtained
from Baker's specialization of linear systems from curves to graphs; see
`GenusSixOddDescent.Statement`.  The descent implication itself is
unconditional.
-/

namespace GenusSixOddDescent

open Utilities Utilities.Gonality Utilities.Certificate Utilities.Certificate.SubdivisionGraph

/-! ## The selection property (S) at odd `N` -/

private theorem not_notSelected_of_genus_ge_four {n p : ℕ} (spec : Spec n p)
    (N : ℕ) (hN : 0 < N) (hodd : Odd N) (h3N : 3 ≤ N)
    (hunit : spec.IsUnit) (hconn : spec.core.Connected) (hg : (n : ℤ) + 2 < p)
    (hbridge : spec.core.Bridgeless) {A : CFDiv (spec.scale N hN).graph}
    (hd : deg A = 4) (hr : rank (spec.scale N hN).graph A ≥ 1) :
    ¬ spec.NotSelected N hN A := by
  intro hNS
  have hn : 2 ≤ n := by
    let e : Fin p := ⟨0, by omega⟩
    have := spec.core_loopless e
    have ht := (spec.core.tail e).isLt
    have hh := (spec.core.head e).isLt
    contrapose! this
    exact Fin.ext (by omega)
  obtain ⟨hs⟩ := spec.hub_system N hN hunit hconn hbridge hodd h3N hNS hd hr hn
  exact (spec.no_hub_system_of_genus_ge_four N hN hunit hg).false hs

/-- **(S) at odd `N ≥ 3`.**  For a connected genus-six graph whose core is
bridgeless, a degree-four class of rank at least one on `G^{(N)}` cannot satisfy
(¬S): some effective representative has total slot cost less than `N`.

This is where the two halves of the argument meet: `Spec.hub_system` turns (¬S)
into a hub system on `G`, and `Spec.no_hub_system` (the confinement theorem of
`GenusSixOddDescent/HubSystem.lean`) says none exists in genus six.

The hypotheses `hodd` and `h3N` are those of `Spec.hub_system`.  No transport is
needed between `regularSubdivision G N hN` and
`((UnitSubdivisionPresentation.spec G).scale N hN).graph`: the former is by
definition the latter (`Utilities/Gonality/GonalityTransport.lean`). -/
theorem not_notSelected_odd (G : CFGraph) (N : ℕ) (hN : 0 < N) (hodd : Odd N)
    (h3N : 3 ≤ N) (hconn : graph_connected G) (hgenus : genus G = 6)
    (hbridge : (UnitSubdivisionPresentation.spec G).core.Bridgeless)
    {A : CFDiv (regularSubdivision G N hN)} (hdeg : deg A = 4)
    (hrank : rank (regularSubdivision G N hN) A ≥ 1) :
    ¬ (UnitSubdivisionPresentation.spec G).NotSelected N hN A :=
  not_notSelected_of_genus_ge_four _ N hN hodd h3N (isUnit_unitSpec G)
    (coreConnected_unitSpec G hconn) (by have := genus_unitSpec G; omega) hbridge hdeg hrank

private theorem four_chips_of_selection {n p : ℕ} (spec : Spec n p) (N : ℕ) (hN : 0 < N)
    {A : CFDiv (spec.scale N hN).graph} (hd : deg A = 4) (hs : ¬ spec.NotSelected N hN A) :
    ∃ ys : Fin 4 → (spec.scale N hN).graph.V,
      linear_equiv _ A (∑ i, one_chip (ys i)) ∧ spec.Delta N hN (∑ i, one_chip (ys i)) < N := by
  classical
  unfold Spec.NotSelected at hs
  push Not at hs
  obtain ⟨D, heff, hlin, hcost⟩ := hs
  obtain ⟨E, F, hE, hF, he, hf, hsplit⟩ :=
    effective_divisor_decomposition _ D 2 2 heff
      (by rw [← linear_equiv_preserves_deg _ A D hlin, hd]; norm_num)
  obtain ⟨a, b, hab⟩ := exists_chip_pair_of_effective_deg_two _ E hE (by omega)
  obtain ⟨c, d, hcd⟩ := exists_chip_pair_of_effective_deg_two _ F hF (by omega)
  refine ⟨![a, b, c, d], ?_⟩
  simpa [Fin.sum_univ_four, hsplit, hab, hcd, add_assoc] using And.intro hlin hcost

/-- **(S), in the form the descent consumes.**  A degree-four class of rank at
least one on `G^{(N)}`, `N` odd and at least three, has an effective
representative presented by four fine chips of total slot cost less than `N`.

The cost is the `Delta` weight of `GenusSixOddDescent/Cost.lean`; at `N = 3` the
bound `Delta < 3` says that at most two slots are bad (`Delta_three`), the
hypothesis of `Utilities.Gonality.bnExists_one_four_of_badEdges_le_two`.  The
proof unfolds `Spec.NotSelected`, takes the cheap effective representative it
denies, and splits it into four chips with `effective_divisor_decomposition` and
`exists_chip_pair_of_effective_deg_two`. -/
theorem selection_odd (G : CFGraph) (N : ℕ) (hN : 0 < N) (hodd : Odd N)
    (h3N : 3 ≤ N) (hconn : graph_connected G) (hgenus : genus G = 6)
    (hbridge : (UnitSubdivisionPresentation.spec G).core.Bridgeless)
    (A : CFDiv (regularSubdivision G N hN)) (hdeg : deg A = 4)
    (hrank : rank (regularSubdivision G N hN) A ≥ 1) :
    ∃ ys : Fin 4 → (regularSubdivision G N hN).V,
      linear_equiv (regularSubdivision G N hN) A (∑ i, one_chip (ys i)) ∧
        (UnitSubdivisionPresentation.spec G).Delta N hN (∑ i, one_chip (ys i)) < N :=
  four_chips_of_selection _ N hN hdeg
    (not_notSelected_odd G N hN hodd h3N hconn hgenus hbridge hdeg hrank)

/-! ## Odd-subdivision descent at odd `N ≥ 3` -/

/-- **Odd-subdivision descent.**  For a connected genus-six graph whose core is
bridgeless and every odd `N ≥ 3`, Brill--Noether existence for `w¹₄` on the
`N`-fold regular subdivision descends to `G` itself.

The proof is the assembly the whole chain exists to make: (S) supplies four fine
chips spanning the class of total slot cost less than `N`, and
`bnExists_one_four_of_Delta_lt` — `EdgeSumDescent.rank_ge_of_edge_sum` read
through `Delta_eq_edgeSumCost` of `GenusSixOddDescent/Cost.lean` — rounds them
to `G`. -/
theorem descent_odd (G : CFGraph) (N : ℕ) (hN : 0 < N) (hodd : Odd N)
    (h3N : 3 ≤ N) (hconn : graph_connected G) (hgenus : genus G = 6)
    (hbridge : (UnitSubdivisionPresentation.spec G).core.Bridgeless) :
    BNExists (regularSubdivision G N hN) 1 4 → BNExists G 1 4 := by
  intro hFine
  obtain ⟨A, hdeg, hrank⟩ := hFine
  obtain ⟨ys, hlin, hcost⟩ :=
    selection_odd G N hN hodd h3N hconn hgenus hbridge A hdeg hrank
  refine bnExists_one_four_of_Delta_lt G N hN ys hcost ?_
  rw [← Utilities.rank_eq_of_linear_equiv (regularSubdivision G N hN) hlin]
  exact hrank

end GenusSixOddDescent

namespace GenusSixOddDescent

open Utilities Utilities.Gonality Utilities.Certificate
open Utilities.Certificate.SubdivisionGraph

universe u

/-- `descent_odd`, packaged as the `DescendsAt` predicate of
`GenusSixOddDescent/Statement.lean`. -/
theorem descendsAt_odd (G : CFGraph) (N : ℕ) (hN : 0 < N) (hodd : Odd N)
    (h3N : 3 ≤ N) (hconn : graph_connected G) (hgenus : genus G = 6)
    (hbridge : (UnitSubdivisionPresentation.spec G).core.Bridgeless) :
    DescendsAt G N hN :=
  descent_odd G N hN hodd h3N hconn hgenus hbridge

/-! ## Scale one -/

/-- **Descent at `N = 1` is a relabeling.**  `σ₁ G` is `G` up to the scale-one
relabeling of the unit subdivision presentation, so `BNExists` transports both
ways.  This is the `N = 1` rung of `DescendsAt`, and it needs no hypothesis at
all — in particular no `3 ≤ N`, which `Odd N` alone does not give. -/
theorem descent_one (H : CFGraph) (h1 : 0 < 1) :
    BNExists (Gonality.regularSubdivision H 1 h1) 1 4 → BNExists H 1 4 := by
  intro hFine
  have hscale :
      BNExists ((UnitSubdivisionPresentation.spec H).scale 1 h1).graph 1 4 := hFine
  have hspec : BNExists (UnitSubdivisionPresentation.spec H).graph 1 4 :=
    ((Spec.laplacianEquiv _ _
      (UnitSubdivisionPresentation.spec H).scaleOneRelabeling).bnExists_iff 1 4).mp
      hscale
  exact ((UnitSubdivisionPresentation.laplacianEquiv H).bnExists_iff 1 4).mpr hspec

/-- `descent_one`, packaged as `DescendsAt`. -/
theorem descendsAt_one (H : CFGraph) (h1 : 0 < 1) : DescendsAt H 1 h1 :=
  descent_one H h1

/-! ## All positive odd scales -/

/-- Uniform odd-scale descent on connected genus-six graphs with bridgeless
core. Split off scale one; every other positive odd scale is at least three. -/
theorem hdesc_of_descent_odd :
    ∀ H : CFGraph.{u}, graph_connected H → genus H = 6 →
      (UnitSubdivisionPresentation.spec H).core.Bridgeless →
      ∀ (N : ℕ) (hN : 0 < N), Odd N → DescendsAt H N hN := by
  intro H hconn hgenus hbridge N hN hodd
  by_cases h1 : N = 1
  · subst h1
    exact descendsAt_one H hN
  · have h3N : 3 ≤ N := by
      have := Nat.odd_iff.mp hodd
      omega
    exact descendsAt_odd H N hN hodd h3N hconn hgenus hbridge

open DraismaVargas.LocalCases.SpecBridge

/-- A bridge in the complement-of-slots description gives an oriented cut
suitable for contraction. Choose the side containing its tail. -/
private theorem exists_bridge_cut {n p : ℕ} (spec : Spec n p) (h : ¬ spec.core.Bridgeless) :
    ∃ c : MarkedGraphs.Certificate.CoreBridgeCut.Data spec.core, c.Valid := by
  unfold ExplicitPotential.Core.Bridgeless at h
  push Not at h
  obtain ⟨e, he⟩ := h
  obtain ⟨W, hW, _, _, _, hcross⟩ := spec.core.exists_isNearSide he (spec.core.tail e)
  have hc := spec.core.mem_cut.mp hcross
  refine ⟨⟨W, e⟩, hW.1, ?_, ?_⟩
  · rcases hc with ht | hh
    · exact ht.2
    · exact (hh.2 hW.1).elim
  · intro f hfe
    have hf := hW.2.2 f (by simpa using hfe)
    unfold ExplicitPotential.Core.Crosses at hf
    tauto

private theorem quartic_descent_unit {n p : ℕ} (spec : Spec n p) (hunit : spec.IsUnit)
    (hconn : spec.core.Connected) (hg : (n : ℤ) + 2 < p)
    (N : ℕ) (hN : 0 < N) (hodd : Odd N) (h3N : 3 ≤ N)
    (fine : BNExists (spec.scale N hN).graph 1 4) : BNExists spec.graph 1 4 := by
  induction p generalizing n with
  | zero => omega
  | succ p ih =>
    by_cases hb : spec.core.Bridgeless
    · obtain ⟨A, hd, hr⟩ := fine
      obtain ⟨ys, hlin, hcost⟩ := four_chips_of_selection spec N hN hd
        (not_notSelected_of_genus_ge_four spec N hN hodd h3N hunit hconn hg hb hd hr)
      exact spec.bnExists_one_four_of_Delta_lt N hN hunit ys hcost
        (by rwa [← Utilities.rank_eq_of_linear_equiv _ hlin])
    · obtain ⟨c, hc⟩ := exists_bridge_cut spec hb
      cases n with
      | zero => exact (Nat.lt_irrefl _ spec.core_nonempty).elim
      | succ n =>
        apply bnExists_of_contractBridge spec c hc
        exact ih (contractBridge spec c hc) (fun i ↦ hunit (c.bridge.succAbove i))
          (contractBridge_connected spec c hc hconn) (by omega)
          ((bnExists_contractBridge_scale_iff spec c hc N hN 1 4).mpr fine)

/-- A degree-four pencil on an odd regular subdivision descends to every
connected graph. For genus at most three the coarse pencil follows from
Riemann--Roch. In higher genus contract bridges and use quartic selection. -/
theorem quartic_descent_odd (G : CFGraph) (hconn : graph_connected G)
    (N : ℕ) (hN : 0 < N) (hodd : Odd N) : DescendsAt G N hN := by
  intro fine
  by_cases low : genus G ≤ 3
  · exact BNExists_of_width_nonpos hconn (by unfold rectangleWidth; omega)
  by_cases one : N = 1
  · subst N
    exact descent_one G hN fine
  apply ((UnitSubdivisionPresentation.laplacianEquiv G).bnExists_iff 1 4).mpr
  exact quartic_descent_unit _ (isUnit_unitSpec G) (coreConnected_unitSpec G hconn)
    (by have := genus_unitSpec G; omega) N hN hodd
    (by have := Nat.odd_iff.mp hodd; omega) fine

/-! ## The headline -/

/-- **Conditional Brill--Noether existence in genus six.**  Given the
odd-subdivision witness, *every* connected genus-six graph satisfies
Brill--Noether existence at every admissible `(r, d)`.  There is no
bridge hypothesis: `quartic_descent_odd` transports the given pencil across
bridge contractions at both scales.

The witness is proved separately, by the Draisma--Vargas count, in the library
`DraismaVargasCount`. -/
theorem bnExists_genus_six_of_oddWitness (hwit : GenusSixOddSubdivisionWitness.{u})
    (G : CFGraph.{u}) (hconn : graph_connected G) (hgenus : genus G = 6)
    {r d : ℤ} (hR : 0 ≤ r) (hRho : 0 ≤ bnNumber G r d) :
    BNExists G r d := by
  obtain ⟨N, hN, hodd, fine⟩ := hwit G hconn hgenus
  exact bnExists_genus_six_of_rankOneDegreeFour hconn hgenus
    (quartic_descent_odd G hconn N hN hodd fine) hR hRho

end GenusSixOddDescent
