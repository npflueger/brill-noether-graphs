module

public import Utilities.Gonality.LegalFiringChain

@[expose] public section

/-!
# Freezing an empty region of a graph

Fix a set of vertices C, called the core. A block has at least two
distinct ordered pairs across each proper cut. Each non-core vertex in
the block has all of its neighbours in the block.

If every effective member of a divisor class has at most one chip
on C, a block initially empty away from C stays that way. A legal
firing cannot cut the block while it contains at most one chip.
By following a legal firing chain, this holds for the whole linear
system. An empty non-core vertex then contradicts positive rank.
-/

namespace Utilities.Gonality.TwoCoreChips

open Finset

variable {G : CFGraph}

/-- The oriented edges leaving a set. -/
def cut (A : Finset (G.V × G.V)) (S : Finset G.V) :=
  A.filter fun e => e.1 ∈ S ∧ e.2 ∉ S

/-- A region with no one-edge cut and no exits except at core vertices. -/
structure Block (G : CFGraph) (C : Finset G.V) where
  verts : Finset G.V
  arcs : Finset (G.V × G.V)
  valid : ∀ e ∈ arcs, e.1 ∈ verts ∧ e.2 ∈ verts ∧ 0 < num_edges G e.1 e.2
  closed : ∀ v ∈ verts, v ∉ C → ∀ w, 0 < num_edges G v w → w ∈ verts
  two : ∀ S : Finset G.V, ∀ x ∈ verts, x ∈ S → ∀ y ∈ verts, y ∉ S →
    2 ≤ (cut arcs S).card

/-- The budget applies to the whole linear system. -/
def Cap (C : Finset G.V) (D : CFDiv G) (b : ℤ) : Prop :=
  ∀ E, effective E → linear_equiv G D E → ∑ v ∈ C, E v ≤ b

variable {C : Finset G.V}

namespace Block

variable (K : Block G C) {D E : CFDiv G} {S : Finset G.V}

/-- The block has no chips at its non-core vertices. -/
def Bare (D : CFDiv G) : Prop := ∀ v ∈ K.verts, v ∉ C → D v = 0

theorem mass_le (h : K.Bare D) (hd : effective D) :
    ∑ v ∈ K.verts, D v ≤ ∑ v ∈ C, D v := by
  calc
    _ = ∑ v ∈ K.verts ∩ C, D v := by
      refine (sum_subset inter_subset_left ?_).symm
      exact fun v hv hn => h v hv fun hc => hn (mem_inter.mpr ⟨hv, hc⟩)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right fun v _ _ => hd v

/-- Count outgoing arcs by their tails. -/
def load (S : Finset G.V) (v : G.V) : ℤ :=
  ((cut K.arcs S).filter fun e => e.1 = v).card

theorem sum_load (S : Finset G.V) :
    ∑ v ∈ K.verts, K.load S v = ((cut K.arcs S).card : ℤ) := by
  simpa [load] using sum_fiberwise_of_maps_to (s := cut K.arcs S)
    (t := K.verts) (g := Prod.fst)
    (fun e he => (K.valid e (mem_filter.mp he).1).1) (fun _ => (1 : ℤ))

theorem load_le (hd : effective D) (hs : legal_set G D S) (v : G.V) :
    K.load S v ≤ D v := by
  let F := (cut K.arcs S).filter fun e => e.1 = v
  change (F.card : ℤ) ≤ _
  rcases F.eq_empty_or_nonempty with h | ⟨e, he⟩
  · simpa [h] using hd v
  have hv : v ∈ S := (mem_filter.mp he).2 ▸
    (mem_filter.mp (mem_filter.mp he).1).2.1
  apply le_trans _ (hs v hv)
  rw [show (F.card : ℤ) = ∑ _ ∈ F, (1 : ℤ) by simp]
  refine sum_le_sum_of_injOn Prod.snd ?_ ?_ ?_ (fun _ _ _ => Int.natCast_nonneg _)
  · intro a ha b hb hab
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
  · intro w hw
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp ha).1).2.2⟩
  · intro a ha
    have ha' := mem_filter.mp ha
    have hp := (K.valid a (mem_filter.mp ha'.1).1).2.2
    rw [ha'.2] at hp
    exact_mod_cast hp

theorem unchanged {v : G.V} (hv : v ∈ K.verts) (hc : v ∉ C)
    (h : ∀ w ∈ K.verts, w ∈ S ↔ v ∈ S) :
    set_firing G D S v = D v := by
  have zero : ∀ T : Finset G.V, (∀ w ∈ K.verts, w ∈ T) → outdeg_S G T v = 0 := by
    intro T ht
    refine sum_eq_zero fun w hw => ?_
    have hn : ¬ 0 < num_edges G v w :=
      fun hp => (mem_sdiff.mp hw).2 (ht w (K.closed v hv hc w hp))
    simp [Nat.eq_zero_of_not_pos hn]
  by_cases hs : v ∈ S
  · rw [set_firing_apply_of_mem G D hs, zero S (fun w hw => (h w hw).mpr hs), sub_zero]
  · rw [set_firing_apply_of_not_mem G D hs,
      zero Sᶜ (fun w hw => mem_compl.mpr ((h w hw).not.mpr hs)), add_zero]

/-- With at most one core chip in every member, a bare block stays bare. -/
theorem freeze (hd : effective D) (he : effective E) (hl : linear_equiv G D E)
    (hb : K.Bare D) (hc : Cap C D 1) : K.Bare E := by
  obtain ⟨k, U, hs, rfl⟩ := exists_legal_fireChain hd he hl
  suffices ∀ i, i ≤ k → K.Bare (fireChain G D U i) from this k le_rfl
  intro i
  induction i with
  | zero => exact fun _ => hb
  | succ i ih =>
    intro hi
    have hi' : i ≤ k := by omega
    have hdi := fireChain_effective hd hs i hi'
    have hm := (K.mass_le (ih hi') hdi).trans (hc _ hdi (fireChain_linear_equiv D U i))
    have hcut : ((cut K.arcs (U i)).card : ℤ) ≤ 1 := by
      rw [← K.sum_load]
      exact (sum_le_sum fun v _ => K.load_le hdi (hs i hi) v).trans hm
    intro v hv hn
    rw [fireChain_succ, K.unchanged hv hn, ih hi' v hv hn]
    intro w hw
    constructor
    · intro hw'
      by_contra hv'
      have := K.two _ w hw hw' v hv hv'
      omega
    · intro hv'
      by_contra hw'
      have := K.two _ v hv hv' w hw hw'
      omega

/-- A single empty block with an interior point forces a member
with at least two core chips in any rank-one system. -/
theorem exists_two (hconn : graph_connected G) (hd : effective D)
    (hr : rank G D ≥ 1) (hb : K.Bare D) {q : G.V} (hq : q ∈ K.verts) (hn : q ∉ C) :
    ∃ E, effective E ∧ linear_equiv G D E ∧ 2 ≤ ∑ v ∈ C, E v := by
  by_contra! h
  have hc : Cap C D 1 := fun E he hl => by have := h E he hl; omega
  obtain ⟨k, U, -, -, -, hs, hred⟩ := exists_nested_legal_chain hconn q hd
  have hl := fireChain_linear_equiv D U k
  have hzero := K.freeze hd (fireChain_effective hd hs k le_rfl) hl hb hc q hq hn
  rw [Utilities.rank_eq_of_linear_equiv G hl] at hr
  have := one_le_apply_of_q_reduced_of_rank_geq_one hred hr
  omega

end Block
end Utilities.Gonality.TwoCoreChips
