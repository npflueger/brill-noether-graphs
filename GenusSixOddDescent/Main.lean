module

public import Utilities.Gonality.CoreBridgeless
public import GenusSixOddDescent.Density
public import GenusSixOddDescent.Reduction
public import GenusSixOddDescent.Statement

@[expose] public section

/-!
# Odd subdivision descent and conditional genus-six existence

In genus at least four, `selection_odd_of_genus_ge_four` uses a representative
with two of the four chips at original vertices. The remaining two cost less than
the scale in total, by oddness. Rounding gives `quartic_descent_odd`
without any restriction on bridges. For genus at most three the
coarse graph already has a quartic by Riemann–Roch.

In genus six the odd-subdivision witness supplies the critical pencil.
`DraismaVargasCount` proves this witness separately. See
`GenusSixOddDescent.Statement` for the connection with Christ and Ma.
-/

namespace GenusSixOddDescent

open Utilities Utilities.Gonality Utilities.Certificate Utilities.Certificate.SubdivisionGraph

universe u

/-! ## Choosing and rounding four chips -/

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

/-- Express a cheap representative as four fine chips. Original vertices
may have any valence, and the graph may have bridges. -/
theorem selection_odd_of_genus_ge_four (G : CFGraph) (N : ℕ) (hN : 0 < N) (hodd : Odd N)
    (h3N : 3 ≤ N) (hconn : graph_connected G) (hgenus : 4 ≤ genus G)
    (A : CFDiv (regularSubdivision G N hN)) (hdeg : deg A = 4)
    (hrank : rank (regularSubdivision G N hN) A ≥ 1) :
    ∃ ys : Fin 4 → (regularSubdivision G N hN).V,
      linear_equiv (regularSubdivision G N hN) A (∑ i, one_chip (ys i)) ∧
        (UnitSubdivisionPresentation.spec G).Delta N hN (∑ i, one_chip (ys i)) < N :=
  four_chips_of_selection _ N hN hdeg
    (not_notSelected_of_genus_ge_four _ N hN hodd h3N (isUnit_unitSpec G)
      (coreConnected_unitSpec G hconn) (by have := genus_unitSpec G; omega) hdeg hrank)

/-! ## Scale one -/

/-- **Descent at `N = 1` is a relabeling.**  `σ₁ G` is `G` up to the scale-one
relabeling of the unit subdivision presentation, so `BNExists` transports both
ways.  This is the `N = 1` case of `DescendsAt`. -/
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

/-- A degree-four pencil on an odd regular subdivision descends to every
connected graph. For genus at most three use Riemann–Roch. For larger
genus select a cheap member and round it on the original graph. -/
theorem quartic_descent_odd (G : CFGraph) (hconn : graph_connected G)
    (N : ℕ) (hN : 0 < N) (hodd : Odd N) : DescendsAt G N hN := by
  intro fine
  by_cases low : genus G ≤ 3
  · exact BNExists_of_width_nonpos hconn (by unfold rectangleWidth; omega)
  by_cases one : N = 1
  · subst N
    exact descent_one G hN fine
  have h3N : 3 ≤ N := by
    have := Nat.odd_iff.mp hodd
    omega
  obtain ⟨A, hd, hr⟩ := fine
  obtain ⟨ys, hlin, hcost⟩ :=
    selection_odd_of_genus_ge_four G N hN hodd h3N hconn (by omega) A hd hr
  exact bnExists_one_four_of_Delta_lt G N hN ys hcost
    (by rwa [← Utilities.rank_eq_of_linear_equiv _ hlin])

/-! ## Specializations for bridgeless genus-six graphs

These retain the original signatures for users of the genus-six statements.
The general proof above has no bridgelessness hypothesis.
-/

/-- Nonselection is impossible in genus six at odd scales of at least three. -/
theorem not_notSelected_odd (G : CFGraph) (N : ℕ) (hN : 0 < N) (hodd : Odd N)
    (h3N : 3 ≤ N) (hconn : graph_connected G) (hgenus : genus G = 6)
    (hbridge : (UnitSubdivisionPresentation.spec G).core.Bridgeless)
    {A : CFDiv (regularSubdivision G N hN)} (hdeg : deg A = 4)
    (hrank : rank (regularSubdivision G N hN) A ≥ 1) :
    ¬ (UnitSubdivisionPresentation.spec G).NotSelected N hN A := by
  have _ := hbridge  -- Preserve the named argument for existing callers.
  exact not_notSelected_of_genus_ge_four _ N hN hodd h3N (isUnit_unitSpec G)
    (coreConnected_unitSpec G hconn) (by have := genus_unitSpec G; omega) hdeg hrank

/-- The genus-six selection statement for four fine chips. -/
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

/-- The genus-six descent statement for odd scales of at least three. -/
theorem descent_odd (G : CFGraph) (N : ℕ) (hN : 0 < N) (hodd : Odd N)
    (h3N : 3 ≤ N) (hconn : graph_connected G) (hgenus : genus G = 6)
    (hbridge : (UnitSubdivisionPresentation.spec G).core.Bridgeless) :
    BNExists (regularSubdivision G N hN) 1 4 → BNExists G 1 4 := by
  rintro ⟨A, hd, hr⟩
  obtain ⟨ys, hlin, hcost⟩ := selection_odd G N hN hodd h3N hconn hgenus hbridge A hd hr
  exact bnExists_one_four_of_Delta_lt G N hN ys hcost
    (by rwa [← Utilities.rank_eq_of_linear_equiv _ hlin])

/-- `descent_odd`, packaged as the `DescendsAt` predicate of
`GenusSixOddDescent/Statement.lean`. -/
theorem descendsAt_odd (G : CFGraph) (N : ℕ) (hN : 0 < N) (hodd : Odd N)
    (h3N : 3 ≤ N) (hconn : graph_connected G) (hgenus : genus G = 6)
    (hbridge : (UnitSubdivisionPresentation.spec G).core.Bridgeless) :
    DescendsAt G N hN :=
  descent_odd G N hN hodd h3N hconn hgenus hbridge

/-- Uniform odd-scale descent for the bridgeless genus-six case. -/
theorem hdesc_of_descent_odd :
    ∀ H : CFGraph.{u}, graph_connected H → genus H = 6 →
      (UnitSubdivisionPresentation.spec H).core.Bridgeless →
      ∀ (N : ℕ) (hN : 0 < N), Odd N → DescendsAt H N hN := by
  intro H hconn _ _ N hN hodd
  exact quartic_descent_odd H hconn N hN hodd

/-! ## The headline -/

/-- **Conditional Brill--Noether existence in genus six.**  Given the
odd-subdivision witness, *every* connected genus-six graph satisfies
Brill--Noether existence at every admissible `(r, d)`.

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
