module

public import Utilities.Gonality.BareBlock
public import Utilities.Gluing.CycleRigidity
public import Utilities.Foundations.RankDeterminingSet

@[expose] public section

/-!
# Two chips at original vertices of a subdivision

On a connected subdivision with every edge subdivided at least once,
a positive-rank effective divisor of degree at most the genus can move
two chips onto the original vertices. First reduce at an original vertex.
This leaves strictly fewer interior chips than the genus.

Delete the occupied interior vertices. Each costs at most two edges
and saves one vertex. In what remains, take a minimal nonempty induced
subgraph with at least as many edges as vertices. Both shores of any
proper cut have fewer edges than vertices, so the cut has size at least
two. Each interior vertex then retains both neighbours. The resulting
bare block forces a second core chip by `Block.exists_two`.
-/

namespace Utilities.Gonality.TwoCoreChips

open Finset

variable {G : CFGraph} {C : Finset G.V}

/-- On a subdivision of scale at least two, the only vertices outside
the independent set of original vertices are simple bivalent vertices. -/
structure Fine (G : CFGraph) (C : Finset G.V) : Prop where
  sep : ∀ x ∈ C, ∀ y, 0 < num_edges G x y → y ∉ C
  simple : ∀ x y, num_edges G x y ≤ 1
  two : ∀ x, x ∉ C → vertex_degree G x = 2

namespace Fine

private def mass (X Y : Finset G.V) : ℤ :=
  ∑ x ∈ X, ∑ y ∈ Y, (num_edges G x y : ℤ)

private theorem swap (X Y : Finset G.V) : mass X Y = mass Y X := by
  unfold mass
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [num_edges_symmetric]

private theorem split_mass (X S Y : Finset G.V) :
    mass X Y = mass (X ∩ S) Y + mass (X \ S) Y :=
  (sum_inter_add_sum_sdiff X S _).symm

private theorem split_square (X S : Finset G.V) :
    mass X X = mass (X ∩ S) (X ∩ S) + mass (X \ S) (X \ S) +
      2 * mass (X ∩ S) (X \ S) := by
  rw [split_mass X S X, swap (X ∩ S) X, swap (X \ S) X,
    split_mass X S (X ∩ S), split_mass X S (X \ S), swap (X \ S) (X ∩ S)]
  ring

private def Dense (X : Finset G.V) : Prop :=
  X.Nonempty ∧ 2 * (X.card : ℤ) ≤ mass X X

private theorem small {X : Finset G.V} (h : ∀ Y, Y ⊂ X → ¬ Dense Y)
    {Y : Finset G.V} (hs : Y ⊂ X) (hne : Y.Nonempty) :
    mass Y Y ≤ 2 * (Y.card : ℤ) - 2 := by
  have hl : ¬ 2 * (Y.card : ℤ) ≤ mass Y Y := fun he => h Y hs ⟨hne,he⟩
  obtain ⟨a, ha⟩ : Even (mass Y Y) := internalMultiplicity_even G Y
  omega

private theorem split_bound {X : Finset G.V} (hx : Dense X)
    (h : ∀ Y, Y ⊂ X → ¬ Dense Y) (S : Finset G.V)
    {x y : G.V} (hxv : x ∈ X) (hxs : x ∈ S) (hyv : y ∈ X) (hys : y ∉ S) :
    2 ≤ mass (X ∩ S) (X \ S) := by
  have ha := small h (Y := X ∩ S)
    ⟨inter_subset_left, fun he => hys (mem_inter.mp (he hyv)).2⟩
    ⟨x,mem_inter.mpr ⟨hxv,hxs⟩⟩
  have hb := small h (Y := X \ S)
    ⟨sdiff_subset, fun he => (mem_sdiff.mp (he hxv)).2 hxs⟩
    ⟨y,mem_sdiff.mpr ⟨hyv,hys⟩⟩
  have hm := hx.2
  rw [split_square X S] at hm
  have := card_inter_add_card_sdiff X S
  omega

private def arcs (X : Finset G.V) : Finset (G.V × G.V) :=
  (X ×ˢ X).filter fun e => 0 < num_edges G e.1 e.2

private theorem cut_count (f : Fine G C) (X S : Finset G.V) :
    ((cut (arcs X) S).card : ℤ) = mass (X ∩ S) (X \ S) := by
  have hset : cut (arcs X) S =
      ((X ∩ S) ×ˢ (X \ S)).filter fun e => 0 < num_edges G e.1 e.2 := by
    ext ⟨x,y⟩
    simp [cut,arcs]
    tauto
  rw [hset, ← sum_boole, sum_product]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change (if 0 < num_edges G x y then (1 : ℤ) else 0) = _
  have := f.simple x y
  split <;> omega

private theorem block_of_dense (f : Fine G C) {R : Finset G.V} (hr : Dense R) :
    ∃ K : Block G C, K.verts ⊆ R ∧ ∃ q ∈ K.verts, q ∉ C := by
  classical
  let A := R.powerset.filter Dense
  have hn : R ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hr⟩
  obtain ⟨X,hx,hmin⟩ := exists_min_image A card ⟨R,hn⟩
  obtain ⟨hxr,hd⟩ := mem_filter.mp hx
  have hsub := mem_powerset.mp hxr
  have hm : ∀ Y, Y ⊂ X → ¬ Dense Y := by
    intro Y hy hy'
    exact (card_lt_card hy).not_ge (hmin Y (mem_filter.mpr
      ⟨mem_powerset.mpr (hy.1.trans hsub),hy'⟩))
  have hpos : 0 < mass X X := by
    have := card_pos.mpr hd.1
    have := hd.2
    omega
  have other : ∀ v ∈ X, ∃ y ∈ X, y ≠ v := by
    intro v hv
    by_contra! h
    have eq : X = {v} := by
      ext x
      exact ⟨fun hx => mem_singleton.mpr (h x hx), fun hx => (mem_singleton.mp hx).symm ▸ hv⟩
    simp [eq,mass,num_edges_self_zero] at hpos
  refine ⟨⟨X,arcs X,?_,?_,?_⟩,hsub,?_⟩
  · intro e he
    obtain ⟨he',hp⟩ := mem_filter.mp he
    exact ⟨(mem_product.mp he').1,(mem_product.mp he').2,hp⟩
  · intro v hv hn w hp
    change v ∈ X at hv
    obtain ⟨y,hy,hyv⟩ := other v hv
    have hl := split_bound hd hm {v} hv (mem_singleton_self v) hy
      (fun h => hyv (mem_singleton.mp h))
    rw [inter_eq_right.mpr (singleton_subset_iff.mpr hv)] at hl
    simp only [mass,sum_singleton] at hl
    by_contra hw
    have hle : ∑ u ∈ insert w (X \ {v}), (num_edges G v u : ℤ) ≤ vertex_degree G v :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Int.natCast_nonneg _)
    rw [sum_insert (by simp [hw]), f.two v hn] at hle
    omega
  · intro S x hx' hxs y hy' hys
    have h := split_bound hd hm S hx' hxs hy' hys
    rw [← cut_count f] at h
    exact_mod_cast h
  · change ∃ q ∈ X, q ∉ C
    by_contra! h
    have hz : mass X X = 0 := by
      refine sum_eq_zero fun x hx' => sum_eq_zero fun y hy' => ?_
      have he : ¬ 0 < num_edges G x y := fun hp => f.sep x (h x hx') y hp (h y hy')
      simp [Nat.eq_zero_of_not_pos he]
    omega

private theorem after_deletion (f : Fine G C) {B : Finset G.V}
    (hb : ∀ v ∈ B, v ∉ C) (hcard : (B.card : ℤ) < genus G)
    {z : G.V} (hz : z ∈ C) : Dense (univ \ B) := by
  refine ⟨⟨z,mem_sdiff.mpr ⟨mem_univ _,fun h => hb _ h hz⟩⟩,?_⟩
  have ht : mass (univ : Finset G.V) univ = 2 * (G.edges.card : ℤ) :=
    sum_vertex_degree_eq_twice_card_edges G
  have hd : mass B univ = 2 * (B.card : ℤ) := by
    change ∑ v ∈ B, vertex_degree G v = _
    rw [sum_congr rfl (fun v hv => f.two v (hb v hv))]
    simp [mul_comm]
  have he : mass B (univ \ B) ≤ mass B univ :=
    sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => Int.natCast_nonneg _)
  rw [split_mass univ B univ, univ_inter, swap (univ \ B) univ,
    split_mass univ B (univ \ B), univ_inter] at ht
  have hs := card_inter_add_card_sdiff univ B
  rw [univ_inter, card_univ] at hs
  unfold genus at hcard
  omega

/-- Fewer interior chips than the genus leave a bare block with an interior vertex. -/
theorem exists_bare (f : Fine G C) (hne : C.Nonempty)
    {D : CFDiv G} (hd : effective D) (hg : deg D - ∑ v ∈ C, D v < genus G) :
    ∃ K : Block G C, K.Bare D ∧ ∃ q ∈ K.verts, q ∉ C := by
  obtain ⟨z,hz⟩ := hne
  let B := (univ \ C).filter fun v => 0 < D v
  have hb : ∀ v ∈ B, v ∉ C := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).2
  have hcard : (B.card : ℤ) ≤ ∑ v ∈ univ \ C, D v := by
    calc
      _ = ∑ _ ∈ B, (1 : ℤ) := by simp
      _ ≤ ∑ v ∈ B, D v := sum_le_sum fun v hv => (mem_filter.mp hv).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ => hd v)
  have hs := sum_sdiff (f := D) (subset_univ C)
  change ∑ v ∈ univ \ C, D v + ∑ v ∈ C, D v = deg D at hs
  obtain ⟨K,hk,hq⟩ := block_of_dense f (after_deletion f hb (by omega) hz)
  refine ⟨K,?_,hq⟩
  intro v hv hn
  have hn' : ¬ 0 < D v := fun hp => (mem_sdiff.mp (hk hv)).2
    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,hp⟩)
  exact le_antisymm (le_of_not_gt hn') (hd v)

/-- The two-core-chip theorem for proper subdivisions in every genus.
Core bivalencies, separating edges and an even scale are allowed. -/
theorem two_core_chips (f : Fine G C) (hne : C.Nonempty) (hconn : graph_connected G)
    {P : CFDiv G} (hp : effective P) (hr : rank G P ≥ 1) (hg : deg P ≤ genus G) :
    ∃ E, effective E ∧ linear_equiv G P E ∧ 2 ≤ ∑ v ∈ C, E v := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨D,hl,hred⟩ := exists_q_reduced_representative hconn z P
  have hd := effective_of_winnable_and_q_reduced G z D ⟨P,hp,hl.symm⟩ hred
  rw [rank_eq_of_linear_equiv G hl] at hr
  rw [linear_equiv_preserves_deg G P D hl] at hg
  have hcore : 1 ≤ ∑ v ∈ C, D v :=
    (one_le_apply_of_q_reduced_of_rank_geq_one hred hr).trans
      (single_le_sum (f := D) (fun v _ => hd v) hz)
  obtain ⟨K,hb,q,hq,hn⟩ := f.exists_bare ⟨z,hz⟩ hd (by omega)
  obtain ⟨E,he,hde,hm⟩ := K.exists_two hconn hd hr hb hq hn
  exact ⟨E,he,hl.trans hde,hm⟩

end Fine

open Utilities.Certificate.SubdivisionGraph

variable {n p : ℕ} (s : Spec n p)

/-- This applies to nonuniform subdivisions as well. -/
theorem fine_of_lengths (hl : ∀ e, 2 ≤ s.length e) : Fine s.graph s.coreVertices := by
  have sep : ∀ x ∈ s.coreVertices, ∀ y, 0 < num_edges s.graph x y → y ∉ s.coreVertices := by
    intro x hx y hp hy
    obtain ⟨u,rfl⟩ := (s.mem_coreVertices _).mp hx
    obtain ⟨v,rfl⟩ := (s.mem_coreVertices _).mp hy
    obtain ⟨⟨e,i⟩,hi⟩ := (s.num_edges_pos_iff _ _).mp hp
    specialize hl e
    simp only [Spec.unitEdge, Prod.mk.injEq, Spec.stepLeft, Spec.stepRight] at hi
    split_ifs at hi <;> simp [Spec.interiorVertex, Spec.coreVertex] at hi
    omega
  refine ⟨sep,?_,?_⟩
  · intro x y
    rcases x with x | ⟨e,i⟩
    · rcases y with y | ⟨e,i⟩
      · have h : ¬ 0 < num_edges s.graph (s.coreVertex x) (s.coreVertex y) :=
          fun h => sep _ ((s.mem_coreVertices _).mpr ⟨_,rfl⟩) _ h
            ((s.mem_coreVertices _).mpr ⟨_,rfl⟩)
        exact le_trans (le_of_not_gt h) (by decide)
      · rw [num_edges_symmetric]
        exact s.num_edges_interior_le_one e i _
    · exact s.num_edges_interior_le_one e i _
  · rintro (x | ⟨e,i⟩) hn
    · exact False.elim (hn ((s.mem_coreVertices _).mpr ⟨x,rfl⟩))
    · exact s.vertex_degree_interiorVertex_eq_two e i

end Utilities.Gonality.TwoCoreChips
