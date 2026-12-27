module

public import GenusSixOddDescent.Cost
public import Utilities.Gonality.TwoCoreChips

@[expose] public section

/-!
# Two original chips force quartic selection

A fine pencil of degree at most the genus has a representative with
at least two chips at original vertices. The scale can be even here.
For a quartic at an odd scale N, the other two chips cost at most
2 ⌊N/2⌋ < N in total. This argument also works across bridges.
-/

namespace GenusSixOddDescent

open Finset Utilities Utilities.Certificate.SubdivisionGraph
open Utilities.Gonality.TwoCoreChips

namespace Density

variable {n p : ℕ} (s : Spec n p)

/-- On a regular subdivision at any scale of at least two, move two
chips to original vertices when the degree is at most the genus. -/
theorem two_core_on_scale (hunit : s.IsUnit) (hconn : s.core.Connected)
    (N : ℕ) (hN : 0 < N) (h2 : 2 ≤ N) {P : CFDiv (s.scale N hN).graph}
    (hp : effective P) (hr : rank (s.scale N hN).graph P ≥ 1)
    (hg : deg P ≤ (p : ℤ) - n + 1) :
    ∃ E, effective E ∧ linear_equiv (s.scale N hN).graph P E ∧
      2 ≤ s.coreChipCount N hN E := by
  let t := s.scale N hN
  have hf := fine_of_lengths t fun e => by
    change 2 ≤ (s.scale N hN).length e
    rw [s.length_scale N hN hunit e]
    exact h2
  have hne : t.coreVertices.Nonempty := by
    let v : Fin n := ⟨0,t.core_nonempty⟩
    exact ⟨_,(t.mem_coreVertices _).mpr ⟨v,rfl⟩⟩
  obtain ⟨E,he,hl,hm⟩ := hf.two_core_chips hne (t.graph_connected_of_coreConnected hconn)
    hp hr (by rw [t.genus_graph]; exact hg)
  refine ⟨E,he,hl,?_⟩
  unfold Spec.coreVertices at hm
  have hi : Function.Injective t.coreVertex := fun _ _ h => Sum.inl.inj h
  rw [sum_image hi.injOn] at hm
  exact hm

end Density

/-- At genus at least four, some effective member of a quartic pencil
on an odd subdivision has slot cost strictly below the scale. -/
theorem not_notSelected_of_genus_ge_four {n p : ℕ} (spec : Spec n p)
    (N : ℕ) (hN : 0 < N) (hodd : Odd N) (h3N : 3 ≤ N)
    (hunit : spec.IsUnit) (hconn : spec.core.Connected) (hg : (n : ℤ) + 2 < p)
    {A : CFDiv (spec.scale N hN).graph}
    (hd : deg A = 4) (hr : rank (spec.scale N hN).graph A ≥ 1) :
    ¬ spec.NotSelected N hN A := by
  intro bad
  have hw := (rank_nonneg_iff_winnable _ A).mp ((rank_geq_iff _ A 0).mpr (by omega))
  obtain ⟨P,hp,hap⟩ := (winnable_iff_exists_effective _ _).mp hw
  rw [linear_equiv_preserves_deg _ _ _ hap] at hd
  rw [Utilities.rank_eq_of_linear_equiv _ hap] at hr
  obtain ⟨D,he,hpd,hcore⟩ := Density.two_core_on_scale spec hunit hconn N hN
    (by omega) hp hr (by omega)
  rw [linear_equiv_preserves_deg _ _ _ hpd] at hd
  have := spec.coreChipCount_le_one_of_notSelected N hN hodd h3N bad he hd (hap.trans hpd)
  omega

end GenusSixOddDescent
