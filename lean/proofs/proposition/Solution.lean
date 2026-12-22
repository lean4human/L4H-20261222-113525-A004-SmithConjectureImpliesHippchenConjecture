import Target
import Mathlib

open SimpleGraph Finset

def ZhanProof.cone {V : Type} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj a b := match a,b with
    | some x,some y => G.Adj x y
    | none,none => False
    | _,_ => True
  symm := ⟨by
    intro a b h
    cases a <;> cases b <;> simp_all [G.adj_comm]⟩
  loopless := ⟨by
    intro a
    cases a <;> simp⟩

abbrev ZhanProof.oldHom {V : Type} (G : SimpleGraph V) : G →g ZhanProof.cone G where
  toFun := some
  map_rel' := fun h => h

theorem ZhanProof.oldHom_injective {V : Type} (G : SimpleGraph V) :
    Function.Injective (ZhanProof.oldHom G) := Option.some_injective V

theorem ZhanProof.cone_adj_none {V : Type} {G : SimpleGraph V} (v : V) :
    (ZhanProof.cone G).Adj none (some v) := by trivial

theorem ZhanProof.cone_kconnected {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (h : ZhanLongest.IsKConnected G k) (hk : 1 ≤ k) :
    ZhanLongest.IsKConnected (ZhanProof.cone G) (k+1) := by
  classical
  refine ⟨by simpa using h.1,?_⟩
  intro S hcard
  by_cases hs : none ∈ S
  · let D := S.preimage (Option.some : V → Option V) (Option.some_injective V).injOn
    have hd : D.card < k := by
      have hmap : D.map ⟨Option.some,Option.some_injective V⟩ = S.erase none := by
        ext x
        cases x <;> simp [D]
      rw [← Finset.card_map ⟨Option.some,Option.some_injective V⟩,hmap,Finset.card_erase_of_mem hs]
      omega
    have hcon := h.2 D hd
    have hsome (x : ((↑S : Set (Option V))ᶜ : Set (Option V))) : x.val.isSome := by
      have hx : x.val ∉ S := x.property
      cases he : x.val with
      | none => exact False.elim (hx (he ▸ hs))
      | some v => simp
    let f : (G.induce ((↑D : Set V)ᶜ)) ≃g
        (ZhanProof.cone G).induce ((↑S : Set (Option V))ᶜ) :=
      { toFun := fun x => ⟨some x.1,by simpa [D] using x.2⟩
        invFun := fun x => ⟨x.1.get (hsome x),by
          have hx : x.1 ∉ S := x.2
          have he := Option.some_get (hsome x)
          change x.1.get (hsome x) ∉ D
          simpa [D,he] using hx⟩
        left_inv := by intro x; apply Subtype.ext; simp
        right_inv := by
          intro x
          apply Subtype.ext
          exact Option.some_get _
        map_rel_iff' := by intro a b; rfl }
    exact (SimpleGraph.Iso.connected_iff f).mp hcon
  · let hub : {v : Option V // v ∉ S} := ⟨none,hs⟩
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨hub,fun v => ?_⟩
    by_cases hv : v.1 = none
    · have he : v = hub := Subtype.ext hv
      rw [he]
    · apply SimpleGraph.Adj.reachable
      change (ZhanProof.cone G).Adj none v.1
      cases he : v.1 with
      | none => contradiction
      | some x => exact ZhanProof.cone_adj_none x

def ZhanProof.closed {V : Type} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    (ZhanProof.cone G).Walk none none :=
  ((p.map (ZhanProof.oldHom G)).concat (ZhanProof.cone_adj_none b).symm).cons
    (ZhanProof.cone_adj_none a)

theorem ZhanProof.closed_length {V : Type} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    (ZhanProof.closed p).length = p.length+2 := by
  unfold ZhanProof.closed
  rw [Walk.length_cons,Walk.length_concat,Walk.length_map]

theorem ZhanProof.closed_support {V : Type} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    (ZhanProof.closed p).support = none :: (p.support.map some ++ [none]) := by
  rw [ZhanProof.closed,Walk.support_cons,Walk.support_concat,Walk.support_map]
  rfl

theorem ZhanProof.closed_isCycle {V : Type} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (hp : p.IsPath) (hlen : 1 ≤ p.length) : (ZhanProof.closed p).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length,ZhanProof.closed_length]
  refine ⟨?_,by omega⟩
  let q := ((p.map (ZhanProof.oldHom G)).concat (ZhanProof.cone_adj_none b).symm)
  have hq : q.IsPath := by
    dsimp [q]
    rw [Walk.isPath_concat]
    refine ⟨hp.map (ZhanProof.oldHom_injective G),?_⟩
    rw [Walk.support_map]
    simp
  change (Walk.cons (ZhanProof.cone_adj_none (G := G) a) q).tail.IsPath
  unfold Walk.tail Walk.drop
  simpa using hq

theorem ZhanProof.strip_path {V : Type} {G : SimpleGraph V}
    {a b : V} (p : (ZhanProof.cone G).Walk (some a) (some b))
    (h : none ∉ p.support) : ∃ q : G.Walk a b, q.length=p.length ∧ q.IsPath = p.IsPath := by
  let s : Set (Option V) := {x | x ≠ none}
  have hs : ∀ x ∈ p.support, x ∈ s := by intro x hx hn; exact h (hn ▸ hx)
  let f : (ZhanProof.cone G).induce s ≃g G :=
    { toFun := fun x => x.1.get (Option.ne_none_iff_isSome.mp x.2)
      invFun := fun x => ⟨some x,by simp [s]⟩
      left_inv := by intro x; apply Subtype.ext; exact Option.some_get _
      right_inv := by intro x; rfl
      map_rel_iff' := by
        intro x y
        obtain ⟨x,hx⟩ := x
        obtain ⟨y,hy⟩ := y
        change x ≠ none at hx
        change y ≠ none at hy
        cases x <;> cases y <;> first | contradiction | rfl }
  let q := (p.induce s hs).map f.toHom
  refine ⟨q,?_,?_⟩
  · rw [Walk.length_map]
    have he := congrArg Walk.length (Walk.map_induce p hs)
    rw [Walk.length_map] at he
    exact he
  · apply propext
    rw [Walk.isPath_map_iff_of_injective f.injective]
    have hp := Walk.isPath_map_iff_of_injective (f := (SimpleGraph.Embedding.induce s).toHom)
      (SimpleGraph.Embedding.induce (G := ZhanProof.cone G) s).injective (p := p.induce s hs)
    simpa using hp.symm


theorem ZhanProof.detour_nontrivial {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hg : ZhanLongest.IsKConnected G k) (hk : 2 ≤ k)
    {a b : V} (p : G.Walk a b) (hp : ZhanLongest.IsDetour p) : 1 ≤ p.length := by
  have hcon := hg.2 ∅ (by simp; omega)
  have he : ((↑(∅ : Finset V) : Set V)ᶜ) = Set.univ := by simp
  rw [he] at hcon
  have hc := (SimpleGraph.Iso.connected_iff (SimpleGraph.induceUnivIso G)).mp hcon
  have hcard : 1 < Fintype.card V := by have := hg.1; omega
  have hn : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  let := hn
  obtain ⟨v,hv⟩ := exists_ne a
  obtain ⟨w⟩ := hc a v
  have hw : 1 ≤ w.bypass.length := by
    by_contra! hn
    have hlen : w.bypass.length = 0 := by omega
    exact hv (Walk.eq_of_length_eq_zero hlen).symm
  exact hw.trans (hp.2 _ _ w.bypass w.bypass_isPath)

theorem ZhanProof.path_bound_in_cone {V : Type} [DecidableEq V]
    {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (hp : ZhanLongest.IsDetour p)
    {u : Option V} (c : (ZhanProof.cone G).Walk u u) (hc : c.IsCycle) :
    c.length ≤ p.length+2 := by
  classical
  have hlen := hc.three_le_length
  by_cases hnone : none ∈ c.support
  · let w := c.rotate none hnone
    have hw : w.IsCycle := hc.rotate hnone
    have hwl : w.length = c.length := Walk.length_rotate _ _ _
    let r := w.tail
    have hr : r.IsPath := hw.isPath_tail
    have hrl : r.length = c.length-1 := by simp [r,hwl,Walk.length_tail]
    let s := r.dropLast
    have hs : s.IsPath := hr.dropLast
    have hsl : s.length = c.length-2 := by rw [show s.length = r.dropLast.length from rfl, Walk.length_dropLast,hrl]; omega
    have hsn : none ∉ s.support := by
      have hrn : ¬ r.Nil := by
        intro hn
        have hzero := Walk.length_eq_zero_iff.mpr hn
        omega
      have hsup := Walk.support_dropLast_concat hrn
      have hn := hr.support_nodup
      rw [← hsup,List.nodup_append] at hn
      have dis := hn.2.2
      exact fun hmem => dis none hmem none (by simp) rfl
    have hstart : w.snd ≠ none := fun he => hsn ((congrArg (fun x : Option V => x ∈ s.support) he).mp s.start_mem_support)
    have hend : r.penultimate ≠ none := fun he => hsn ((congrArg (fun x : Option V => x ∈ s.support) he).mp s.end_mem_support)
    obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp hstart
    obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp hend
    let sr := s.copy hx hy
    obtain ⟨t,ht,htp⟩ := ZhanProof.strip_path sr (by simpa [sr] using hsn)
    have htpath : t.IsPath := by rw [htp]; simpa [sr] using hs
    have hbound := hp.2 _ _ t htpath
    have htl : t.length = s.length := by simpa [sr] using ht
    omega
  · let s := c.dropLast
    have hs := hc.isPath_dropLast
    have hsl : s.length = c.length-1 := Walk.length_dropLast _
    have hsn : none ∉ s.support := by
      intro h
      apply hnone
      rw [← Walk.support_dropLast_concat hc.not_nil]
      exact List.mem_append_left _ h
    have hstart : u ≠ none := fun he => hsn ((congrArg (fun x : Option V => x ∈ s.support) he).mp s.start_mem_support)
    have hend : c.penultimate ≠ none := fun he => hsn ((congrArg (fun x : Option V => x ∈ s.support) he).mp s.end_mem_support)
    obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp hstart
    obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp hend
    let sr := s.copy hx hy
    obtain ⟨t,ht,htp⟩ := ZhanProof.strip_path sr (by simpa [sr] using hsn)
    have htpath : t.IsPath := by rw [htp]; simpa [sr] using hs
    have hbound := hp.2 _ _ t htpath
    have htl : t.length = s.length := by simpa [sr] using ht
    omega

theorem ZhanProof.closed_isCummerbund {V : Type} [DecidableEq V]
    {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (hp : ZhanLongest.IsDetour p)
    (hlen : 1 ≤ p.length) : ZhanLongest.IsCummerbund (ZhanProof.closed p) := by
  refine ⟨ZhanProof.closed_isCycle p hp.1 hlen,?_⟩
  intro z c hc
  rw [ZhanProof.closed_length]
  exact ZhanProof.path_bound_in_cone p hp c hc

theorem ZhanProof.closed_intersection_card {V : Type} [DecidableEq V]
    {G : SimpleGraph V} {a b c d : V} (p : G.Walk a b) (q : G.Walk c d) :
    ((ZhanProof.closed p).support.toFinset ∩ (ZhanProof.closed q).support.toFinset).card =
      (p.support.toFinset ∩ q.support.toFinset).card+1 := by
  let f : V ↪ Option V := ⟨some,Option.some_injective V⟩
  have hs {a b : V} (w : G.Walk a b) :
      (ZhanProof.closed w).support.toFinset = insert none (w.support.toFinset.map f) := by
    ext x
    cases x <;> simp [ZhanProof.closed_support,f]
  rw [hs p,hs q]
  have he : insert (none : Option V) (p.support.toFinset.map f) ∩
      insert none (q.support.toFinset.map f) =
      insert none ((p.support.toFinset ∩ q.support.toFinset).map f) := by
    rw [Finset.map_inter]
    ext x
    cases x <;> simp [f]
  rw [he,Finset.card_insert_of_notMem (by simp [f]),Finset.card_map]

theorem wishpool_solution : wishpool_target_prop := by
  intro h V _ _ G k hk hg a b c d p q hp hq
  have hbound := h (Option V) (ZhanProof.cone G) (k+1) (by omega)
    (ZhanProof.cone_kconnected hg (by omega)) none none
    (ZhanProof.closed p) (ZhanProof.closed q)
    (ZhanProof.closed_isCummerbund p hp (ZhanProof.detour_nontrivial hg hk p hp))
    (ZhanProof.closed_isCummerbund q hq (ZhanProof.detour_nontrivial hg hk q hq))
  rw [ZhanProof.closed_intersection_card] at hbound
  omega
