module

public import FourWayDisjoint.Defs
public import FourWayDisjoint.Data
public import FourWayDisjoint.SlaterDP
public import FourWayDisjoint.CopelandBanks

public section

/-!
# Modular Slater Collapse & Uniqueness of Slater Winner `{0}` for `T177`

Proves:
1. `upsets_ord0`: `upsets T177 ord0 = 37` (with `ord0.pos 0 = 0`).
2. `upsets_ge_37`: every `ord : LinearOrder 177` has `37 ≤ upsets T177 ord`.
3. `upsets_ge_38_of_top_ne_zero`: every `ord : LinearOrder 177` whose first vertex is `v ≠ 0`
   has `38 ≤ upsets T177 ord`.
4. `slater_unique`: `InSlater T177 (by decide) v ↔ v = 0`.
-/

namespace FourWayDisjoint

/-! ## Part 1: Equivalence of `upsets` and `upsetsSLO` -/

def sumFin177 (f : Fin 177 → Nat) : Nat :=
  ((List.finRange 177).map f).sum

def upsetsSLO (ord : SLO 177) : Nat :=
  sumFin177 fun u =>
    sumFin177 fun v =>
      if ord.lt u v && T177.beats v u then 1 else 0

def sloOfLinearOrder (ord : LinearOrder 177) : SLO 177 where
  lt u v := decide (ord.pos u < ord.pos v)
  irrefl x := by simp
  trans x y z hxy hyz := by
    simp only [decide_eq_true_eq] at hxy hyz ⊢
    exact Nat.lt_trans hxy hyz
  total x y hne := by
    have hpos : ord.pos x ≠ ord.pos y := fun h => hne (ord.inj x y h)
    have hval : (ord.pos x).val ≠ (ord.pos y).val := fun h => hpos (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hval with h | h
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (decide_eq_true h)

private theorem length_filter_eq_sum_ite {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map fun x => if p x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p hd <;> simp [ih, Nat.add_comm]

private theorem length_flatMap_eq_sum_map {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map fun x => (f x).length).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

theorem upsets_eq_upsetsSLO (ord : LinearOrder 177) :
    upsets T177 ord = upsetsSLO (sloOfLinearOrder ord) := by
  simp only [upsets, upsetsSLO, sumFin177, sloOfLinearOrder, length_flatMap_eq_sum_map]
  exact congrArg List.sum (List.map_congr_left fun u _ => length_filter_eq_sum_ite (List.finRange 177) _)

/-! ## Part 2: Basic Summation Helpers on `Fin 177` -/

private theorem sumFin177_add (f g : Fin 177 → Nat) :
    sumFin177 (fun x => f x + g x) = sumFin177 f + sumFin177 g := by
  unfold sumFin177
  generalize List.finRange 177 = l
  induction l with
  | nil => rfl
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sumFin177_congr {f g : Fin 177 → Nat} (h : ∀ x : Fin 177, f x = g x) :
    sumFin177 f = sumFin177 g := by
  simp only [sumFin177, funext h]

private theorem sumList_le_sumList {α : Type} (l : List α) {f g : α → Nat}
    (h : ∀ x : α, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h hd) ih

private theorem sumList_zero177 {α : Type} (l : List α) :
    (l.map fun _ => (0 : Nat)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ tl ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add, ih]

private theorem sumFin177_zero : sumFin177 (fun _ => 0) = 0 :=
  sumList_zero177 (List.finRange 177)

private theorem sumFin177_le_sumFin177 {f g : Fin 177 → Nat} (h : ∀ x : Fin 177, f x ≤ g x) :
    sumFin177 f ≤ sumFin177 g :=
  sumList_le_sumList (List.finRange 177) h

private theorem sumFin177_lt_of_le_and_lt {f g : Fin 177 → Nat}
    (hle : ∀ x : Fin 177, f x ≤ g x) (v : Fin 177) (hlt : f v < g v) :
    sumFin177 f + 1 ≤ sumFin177 g := by
  have hmem : v ∈ List.finRange 177 := List.mem_finRange v
  unfold sumFin177
  generalize List.finRange 177 = l at hmem ⊢
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · have htl := sumList_le_sumList tl hle
      omega
    · have hih := ih htail
      have hhd := hle hd
      omega

private theorem sumFin177_swap (f : Fin 177 → Fin 177 → Nat) :
    (sumFin177 fun u => sumFin177 fun v => f u v) =
    (sumFin177 fun v => sumFin177 fun u => f u v) := by
  unfold sumFin177
  have hgen : ∀ (l1 l2 : List (Fin 177)),
      (l1.map fun u => (l2.map fun v => f u v).sum).sum =
      (l2.map fun v => (l1.map fun u => f u v).sum).sum := by
    intro l1
    induction l1 with
    | nil =>
      intro l2
      simp only [List.map_nil, List.sum_nil]
      exact (sumList_zero177 l2).symm
    | cons h t ih =>
      intro l2
      simp only [List.map_cons, List.sum_cons, ih l2]
      induction l2 with
      | nil => rfl
      | cons a b ihb =>
        simp only [List.map_cons, List.sum_cons]
        omega
  exact hgen (List.finRange 177) (List.finRange 177)

private theorem sumFin177_ite_comm (f : Fin 177 → Fin 177 → Nat) (p : Fin 177 → Bool) :
    (sumFin177 fun u => sumFin177 fun v => f u v) =
    (sumFin177 fun u => if p u then sumFin177 fun v => f u v else 0) +
    (sumFin177 fun u => if !p u then sumFin177 fun v => f u v else 0) := by
  rw [← sumFin177_add]
  apply sumFin177_congr
  intro u
  cases p u <;> simp

private theorem blockOf_repOf_slater : ∀ i : Fin 11, blockOf (repOf i) = i := by
  decide

/-! ## Part 3: Modular Collapse Lemma -/

/-- Collapse module `i` to the position of pivot vertex `p` (`blockOf p = i`), preserving
    internal relative order of module `i` and external relative order of all vertices outside `i`. -/
def collapseLT (ord : SLO 177) (i : Fin 11) (p : Fin 177) (u v : Fin 177) : Bool :=
  if blockOf u = i then
    if blockOf v = i then ord.lt u v else ord.lt p v
  else
    if blockOf v = i then ord.lt u p else ord.lt u v

def collapseSLO (ord : SLO 177) (i : Fin 11) (p : Fin 177) (hp : blockOf p = i) : SLO 177 where
  lt := collapseLT ord i p
  irrefl x := by
    unfold collapseLT
    by_cases hx : blockOf x = i <;> simp [hx, ord.irrefl]
  trans x y z hxy hyz := by
    unfold collapseLT at hxy hyz ⊢
    by_cases hx : blockOf x = i <;> by_cases hy : blockOf y = i <;> by_cases hz : blockOf z = i
    · simp only [hx, hy, hz, ite_true] at hxy hyz ⊢; exact ord.trans x y z hxy hyz
    · simp only [hx, hy, hz, ite_true, ite_false] at hxy hyz ⊢; exact hyz
    · simp only [hx, hy, hz, ite_true, ite_false] at hxy hyz ⊢
      have := ord.trans p y p hxy hyz
      rw [ord.irrefl] at this; exact absurd this (by decide)
    · simp only [hx, hy, hz, ite_true, ite_false] at hxy hyz ⊢; exact ord.trans p y z hxy hyz
    · simp only [hx, hy, hz, ite_true, ite_false] at hxy hyz ⊢; exact hxy
    · simp only [hx, hy, hz, ite_true, ite_false] at hxy hyz ⊢; exact ord.trans x p z hxy hyz
    · simp only [hx, hy, hz, ite_true, ite_false] at hxy hyz ⊢; exact ord.trans x y p hxy hyz
    · simp only [hx, hy, hz, ite_false] at hxy hyz ⊢; exact ord.trans x y z hxy hyz
  total x y hne := by
    unfold collapseLT
    by_cases hx : blockOf x = i <;> by_cases hy : blockOf y = i
    · simp only [hx, hy, ite_true]; exact ord.total x y hne
    · simp only [hx, hy, ite_true, ite_false]
      have hpy : p ≠ y := fun h => hy (h ▸ hp)
      exact ord.total p y hpy
    · simp only [hx, hy, ite_true, ite_false]
      have hxp : x ≠ p := fun h => hx (h.symm ▸ hp)
      exact ord.total x p hxp
    · simp only [hx, hy, ite_false]; exact ord.total x y hne

/-- External upset cost of vertex `u` against all vertices outside module `i`. -/
def extCost (ord : SLO 177) (i : Fin 11) (u : Fin 177) : Nat :=
  sumFin177 fun v =>
    if blockOf v ≠ i then
      (if ord.lt u v && T177.beats v u then 1 else 0) +
      (if ord.lt v u && T177.beats u v then 1 else 0)
    else 0

/-- Decomposition of `upsetsSLO ord` into (pairs inside/outside `i`) + (external upsets of `i`). -/
private theorem upsetsSLO_split_module (ord : SLO 177) (i : Fin 11) :
    upsetsSLO ord =
      (sumFin177 fun u => sumFin177 fun v =>
        if (blockOf u = i ∧ blockOf v = i) ∨ (blockOf u ≠ i ∧ blockOf v ≠ i) then
          if ord.lt u v && T177.beats v u then 1 else 0
        else 0) +
      (sumFin177 fun u => if blockOf u = i then extCost ord i u else 0) := by
  -- Split upsetsSLO into 4 quadrants: (in,in), (out,out), (in,out), (out,in)
  have hq : upsetsSLO ord =
      (sumFin177 fun u => sumFin177 fun v =>
        if (blockOf u = i ∧ blockOf v = i) ∨ (blockOf u ≠ i ∧ blockOf v ≠ i) then
          if ord.lt u v && T177.beats v u then 1 else 0
        else 0) +
      (sumFin177 fun u => sumFin177 fun v =>
        if blockOf u = i ∧ blockOf v ≠ i then
          if ord.lt u v && T177.beats v u then 1 else 0
        else 0) +
      (sumFin177 fun u => sumFin177 fun v =>
        if blockOf u ≠ i ∧ blockOf v = i then
          if ord.lt u v && T177.beats v u then 1 else 0
        else 0) := by
    unfold upsetsSLO
    rw [← sumFin177_add, ← sumFin177_add]
    apply sumFin177_congr; intro u
    rw [← sumFin177_add, ← sumFin177_add]
    apply sumFin177_congr; intro v
    by_cases hu : blockOf u = i <;> by_cases hv : blockOf v = i <;> simp [hu, hv]
  have hswap :
      (sumFin177 fun u => sumFin177 fun v =>
        if blockOf u = i ∧ blockOf v ≠ i then if ord.lt u v && T177.beats v u then 1 else 0 else 0) +
      (sumFin177 fun u => sumFin177 fun v =>
        if blockOf u ≠ i ∧ blockOf v = i then if ord.lt u v && T177.beats v u then 1 else 0 else 0) =
      (sumFin177 fun u => if blockOf u = i then extCost ord i u else 0) := by
    rw [sumFin177_swap (fun u v => if blockOf u ≠ i ∧ blockOf v = i then if ord.lt u v && T177.beats v u then 1 else 0 else 0)]
    rw [← sumFin177_add]
    apply sumFin177_congr; intro u
    by_cases hu : blockOf u = i
    · simp only [hu, ite_true, extCost]
      rw [← sumFin177_add]
      apply sumFin177_congr; intro v
      by_cases hv : blockOf v = i <;> simp [hv]
    · simp only [hu, ite_false, false_and, and_false, sumFin177_zero]
  rw [hq, Nat.add_assoc, hswap]

/-- External cost of every `u ∈ M_i` in `collapseSLO ord i p` equals `extCost ord i p`. -/
private theorem extCost_collapseSLO (ord : SLO 177) (i : Fin 11) (p : Fin 177) (hp : blockOf p = i)
    (u : Fin 177) (hu : blockOf u = i) :
    extCost (collapseSLO ord i p hp) i u = extCost ord i p := by
  unfold extCost
  apply sumFin177_congr; intro v
  by_cases hv : blockOf v = i
  · simp [hv]
  · simp only [hv, ne_eq, not_false_eq_true, ite_true]
    have hlt1 : (collapseSLO ord i p hp).lt u v = ord.lt p v := by
      simp [collapseSLO, collapseLT, hu, hv]
    have hlt2 : (collapseSLO ord i p hp).lt v u = ord.lt v p := by
      simp [collapseSLO, collapseLT, hu, hv]
    have hb1 : T177.beats v u = T177.beats v p := by
      rw [T177_modular v u (by rw [hu]; exact hv),
          T177_modular v p (by rw [hp]; exact hv), hu, hp]
    have hb2 : T177.beats u v = T177.beats p v := by
      rw [T177_modular u v (by rw [hu]; exact Ne.symm hv),
          T177_modular p v (by rw [hp]; exact Ne.symm hv), hu, hp]
    rw [hlt1, hlt2, hb1, hb2]

private theorem collapseSLO_same_part (ord : SLO 177) (i : Fin 11) (p : Fin 177) (hp : blockOf p = i) :
    (sumFin177 fun u => sumFin177 fun v =>
      if (blockOf u = i ∧ blockOf v = i) ∨ (blockOf u ≠ i ∧ blockOf v ≠ i) then
        if (collapseSLO ord i p hp).lt u v && T177.beats v u then 1 else 0
      else 0) =
    (sumFin177 fun u => sumFin177 fun v =>
      if (blockOf u = i ∧ blockOf v = i) ∨ (blockOf u ≠ i ∧ blockOf v ≠ i) then
        if ord.lt u v && T177.beats v u then 1 else 0
      else 0) := by
  apply sumFin177_congr; intro u
  apply sumFin177_congr; intro v
  by_cases hu : blockOf u = i <;> by_cases hv : blockOf v = i <;>
    simp [collapseSLO, collapseLT, hu, hv]

theorem collapseSLO_le (ord : SLO 177) (i : Fin 11) (p : Fin 177) (hp : blockOf p = i)
    (hmin : ∀ u : Fin 177, blockOf u = i → extCost ord i p ≤ extCost ord i u) :
    upsetsSLO (collapseSLO ord i p hp) ≤ upsetsSLO ord := by
  rw [upsetsSLO_split_module (collapseSLO ord i p hp) i,
      upsetsSLO_split_module ord i,
      collapseSLO_same_part ord i p hp]
  apply Nat.add_le_add_left
  apply sumFin177_le_sumFin177
  intro u
  by_cases hu : blockOf u = i
  · simp only [hu, ite_true, extCost_collapseSLO ord i p hp u hu]
    exact hmin u hu
  · simp [hu]

theorem collapseSLO_lt (ord : SLO 177) (i : Fin 11) (p : Fin 177) (hp : blockOf p = i)
    (hmin : ∀ u : Fin 177, blockOf u = i → extCost ord i p ≤ extCost ord i u)
    (v : Fin 177) (hv : blockOf v = i) (hlt : extCost ord i p < extCost ord i v) :
    upsetsSLO (collapseSLO ord i p hp) + 1 ≤ upsetsSLO ord := by
  rw [upsetsSLO_split_module (collapseSLO ord i p hp) i,
      upsetsSLO_split_module ord i,
      collapseSLO_same_part ord i p hp, Nat.add_assoc]
  apply Nat.add_le_add_left
  apply sumFin177_lt_of_le_and_lt _ v
  · simp only [hv, ite_true, extCost_collapseSLO ord i p hp v hv]
    exact hlt
  · intro u
    by_cases hu : blockOf u = i
    · simp only [hu, ite_true, extCost_collapseSLO ord i p hp u hu]
      exact hmin u hu
    · simp [hu]

/-! ## Part 4: Contiguity, Front-Block Preservation, and Iterative Collapse -/

def IsContiguous (ord : SLO 177) (j : Fin 11) : Prop :=
  ∀ a b y : Fin 177, blockOf a = j → blockOf b = j → blockOf y ≠ j →
    ord.lt a y = ord.lt b y ∧ ord.lt y a = ord.lt y b

def IsFrontBlock (ord : SLO 177) (k : Fin 11) : Prop :=
  ∀ a y : Fin 177, blockOf a = k → blockOf y ≠ k → ord.lt a y = true

private theorem collapseSLO_contiguous_self (ord : SLO 177) (i : Fin 11) (p : Fin 177) (hp : blockOf p = i) :
    IsContiguous (collapseSLO ord i p hp) i := by
  intro a b y ha hb hy
  simp [collapseSLO, collapseLT, ha, hb, hy]

private theorem collapseSLO_preserves_contiguous (ord : SLO 177) (i : Fin 11) (p : Fin 177) (hp : blockOf p = i)
    (j : Fin 11) (hji : j ≠ i) (hc : IsContiguous ord j) :
    IsContiguous (collapseSLO ord i p hp) j := by
  intro a b y ha hb hy
  have hai : blockOf a ≠ i := by rw [ha]; exact hji
  have hbi : blockOf b ≠ i := by rw [hb]; exact hji
  by_cases hyi : blockOf y = i
  · simp only [collapseSLO, collapseLT, hai, hbi, hyi, ite_false, ite_true]
    have hpj : blockOf p ≠ j := by rw [hp]; exact Ne.symm hji
    exact hc a b p ha hb hpj
  · simp only [collapseSLO, collapseLT, hai, hbi, hyi, ite_false]
    exact hc a b y ha hb hy

private theorem collapseSLO_preserves_front (ord : SLO 177) (i : Fin 11) (p : Fin 177) (hp : blockOf p = i)
    (k : Fin 11) (hki : k ≠ i) (hf : IsFrontBlock ord k) :
    IsFrontBlock (collapseSLO ord i p hp) k := by
  intro a y ha hy
  have hai : blockOf a ≠ i := by rw [ha]; exact hki
  by_cases hyi : blockOf y = i
  · simp only [collapseSLO, collapseLT, hai, hyi, ite_false, ite_true]
    exact hf a p ha (by rw [hp]; exact Ne.symm hki)
  · simp only [collapseSLO, collapseLT, hai, hyi, ite_false]
    exact hf a y ha hy

private theorem exists_min_in_module (ord : SLO 177) (i : Fin 11) :
    ∃ p : Fin 177, blockOf p = i ∧ ∀ u : Fin 177, blockOf u = i → extCost ord i p ≤ extCost ord i u := by
  let members := (List.finRange 177).filter (fun u => decide (blockOf u = i))
  have hne : members ≠ [] := by
    intro h
    have hmem : repOf i ∈ members := List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (blockOf_repOf_slater i)⟩
    rw [h] at hmem; cases hmem
  have hmin_list : ∀ (l : List (Fin 177)), l ≠ [] →
      ∃ p : Fin 177, p ∈ l ∧ ∀ u : Fin 177, u ∈ l → extCost ord i p ≤ extCost ord i u := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons hd tl ih =>
      intro _
      cases tl with
      | nil =>
        refine ⟨hd, List.mem_cons_self, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hmem
        · exact Nat.le_refl _
        · cases hmem
      | cons hd2 tl2 =>
        obtain ⟨m, hm_mem, hm_le⟩ := ih (by simp)
        by_cases hle : extCost ord i hd ≤ extCost ord i m
        · refine ⟨hd, List.mem_cons_self, fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | htail
          · exact Nat.le_refl _
          · exact Nat.le_trans hle (hm_le u htail)
        · refine ⟨m, List.mem_cons_of_mem hd hm_mem, fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | htail
          · omega
          · exact hm_le u htail
  obtain ⟨p, hp_mem, hp_le⟩ := hmin_list members hne
  have hp_blk : blockOf p = i := of_decide_eq_true (List.mem_filter.mp hp_mem).2
  refine ⟨p, hp_blk, fun u hu => hp_le u (List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true hu⟩)⟩

private theorem collapse_list (ls : List (Fin 11)) :
    ∀ (ord : SLO 177),
      ∃ ord' : SLO 177,
        upsetsSLO ord' ≤ upsetsSLO ord ∧
        (∀ j : Fin 11, IsContiguous ord j → IsContiguous ord' j) ∧
        (∀ i : Fin 11, i ∈ ls → IsContiguous ord' i) ∧
        (∀ k : Fin 11, k ∉ ls → IsFrontBlock ord k → IsFrontBlock ord' k) := by
  induction ls with
  | nil =>
    intro ord
    exact ⟨ord, Nat.le_refl _, fun _ h => h, fun _ h => absurd h (by simp), fun _ _ h => h⟩
  | cons i rest ih =>
    intro ord
    obtain ⟨p, hp, hmin⟩ := exists_min_in_module ord i
    let ord1 := collapseSLO ord i p hp
    have hle1 : upsetsSLO ord1 ≤ upsetsSLO ord := collapseSLO_le ord i p hp hmin
    obtain ⟨ord', hle2, hpres, hmem, hfront⟩ := ih ord1
    refine ⟨ord', Nat.le_trans hle2 hle1, ?_, ?_, ?_⟩
    · intro j hj
      apply hpres j
      by_cases hji : j = i
      · subst hji; exact collapseSLO_contiguous_self ord j p hp
      · exact collapseSLO_preserves_contiguous ord i p hp j hji hj
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · exact hpres x (collapseSLO_contiguous_self ord x p hp)
      · exact hmem x htail
    · intro k hk hfk
      have hki : k ≠ i := fun h => hk (h ▸ List.mem_cons_self)
      have hkrest : k ∉ rest := fun h => hk (List.mem_cons_of_mem i h)
      exact hfront k hkrest (collapseSLO_preserves_front ord i p hp k hki hfk)

/-! ## Part 5: Decomposition of Fully Contiguous `SLO 177` into Quotient + Intra-Block Upsets -/

def quotientSLO (ord : SLO 177) : SLO 11 where
  lt i j := ord.lt (repOf i) (repOf j)
  irrefl i := ord.irrefl (repOf i)
  trans i j k := ord.trans (repOf i) (repOf j) (repOf k)
  total i j hne := by
    have hrep : repOf i ≠ repOf j := fun h => hne (by rw [← blockOf_repOf_slater i, ← blockOf_repOf_slater j, h])
    exact ord.total (repOf i) (repOf j) hrep

private theorem contiguous_lt_eq_quotient (ord : SLO 177)
    (hall : ∀ j : Fin 11, IsContiguous ord j)
    (u v : Fin 177) (hne : blockOf u ≠ blockOf v) :
    ord.lt u v = (quotientSLO ord).lt (blockOf u) (blockOf v) := by
  have h1 := (hall (blockOf u) u (repOf (blockOf u)) v rfl (blockOf_repOf_slater _) (Ne.symm hne)).1
  have h2 := (hall (blockOf v) v (repOf (blockOf v)) (repOf (blockOf u)) rfl (blockOf_repOf_slater _)
    (by rw [blockOf_repOf_slater]; exact hne)).2
  exact h1.trans h2


private theorem sum_flatMap_nat {α β : Type} (l : List α) (f : α → List β) (g : β → Nat) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem sum_const_nat {α : Type} (l : List α) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.succ_mul, Nat.add_comm]

private theorem sumFin177_group_by_block (g : Fin 11 → Nat) :
    sumFin177 (fun u => g (blockOf u)) = sumFin11 (fun i => w11 i * g i) := by
  unfold sumFin177 sumFin11
  rw [finRange177_eq_allBlocksFlat, allBlocksFlat, sum_flatMap_nat]
  congr 1; apply List.map_congr_left; intro i _
  have hcongr : ((blockElems i).map fun u => g (blockOf u)) = ((blockElems i).map fun _ => g i) := by
    apply List.map_congr_left; intro u hu; rw [blockOf_blockElems i u hu]
  rw [hcongr, sum_const_nat]
  simp [blockElems]

private theorem inter_upsets_eq_weighted (ord : SLO 177) (hall : ∀ j : Fin 11, IsContiguous ord j) :
    (sumFin177 fun u => sumFin177 fun v =>
      if blockOf u ≠ blockOf v then
        if ord.lt u v && T177.beats v u then 1 else 0
      else 0) = weightedUpsets (quotientSLO ord) := by
  have hinner : ∀ u : Fin 177,
      (sumFin177 fun v =>
        if blockOf u ≠ blockOf v then
          if ord.lt u v && T177.beats v u then 1 else 0
        else 0) =
      sumFin11 fun j =>
        if (quotientSLO ord).lt (blockOf u) j && Q11.beats j (blockOf u) then w11 j else 0 := by
    intro u
    have h1 : ∀ v : Fin 177,
        (if blockOf u ≠ blockOf v then
          if ord.lt u v && T177.beats v u then 1 else 0
        else 0) =
        (if (quotientSLO ord).lt (blockOf u) (blockOf v) && Q11.beats (blockOf v) (blockOf u) then 1 else 0) := by
      intro v
      by_cases hne : blockOf u = blockOf v
      · simp [hne, (quotientSLO ord).irrefl]
      · simp only [hne, ne_eq, not_false_eq_true, ite_true]
        rw [contiguous_lt_eq_quotient ord hall u v hne,
            T177_modular v u (Ne.symm hne)]
    rw [sumFin177_congr h1]
    rw [sumFin177_group_by_block (fun j => if (quotientSLO ord).lt (blockOf u) j && Q11.beats j (blockOf u) then 1 else 0)]
    unfold sumFin11
    congr 1; apply List.map_congr_left; intro j _
    cases ((quotientSLO ord).lt (blockOf u) j && Q11.beats j (blockOf u)) <;> simp
  rw [sumFin177_congr hinner]
  rw [sumFin177_group_by_block (fun i => sumFin11 fun j => if (quotientSLO ord).lt i j && Q11.beats j i then w11 j else 0)]
  unfold weightedUpsets subWeightedUpsets
  have hbit : ∀ i : Fin 11, bitIn 2047 i = true := by decide
  unfold sumFin11
  congr 1; apply List.map_congr_left; intro i _
  simp only [hbit i, ite_true]
  have hmul_sum : ∀ (l : List (Fin 11)) (a : Nat) (f : Fin 11 → Nat),
      a * (l.map f).sum = (l.map fun x => a * f x).sum := by
    intro l a f
    induction l with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]
  rw [hmul_sum]
  congr 1; apply List.map_congr_left; intro j _
  simp only [hbit j, Bool.true_and]
  cases ((quotientSLO ord).lt i j && Q11.beats j i) <;> simp

/-! ## Part 6: Exact Intra-Block Minimum via Classical.choice (Cancels Out!) -/

private def blockIntraUpsets (ord : SLO 177) (k : Fin 11) : Nat :=
  sumFin177 fun u => sumFin177 fun v =>
    if blockOf u = k ∧ blockOf v = k then
      if ord.lt u v && T177.beats v u then 1 else 0
    else 0

private def idSLO177 : SLO 177 where
  lt u v := decide (u.val < v.val)
  irrefl x := by simp
  trans x y z hxy hyz := by simp only [decide_eq_true_eq] at hxy hyz ⊢; omega
  total x y hne := by
    have hv : x.val ≠ y.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hv with h | h
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (decide_eq_true h)

private theorem nat_exists_min (P : Nat → Prop) :
    ∀ n : Nat, P n → ∃ m : Nat, P m ∧ ∀ k : Nat, P k → m ≤ k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hlt : ∃ k : Nat, k < n ∧ P k
    · rcases hlt with ⟨k, hkn, hpk⟩
      exact ih k hkn hpk
    · refine ⟨n, hn, fun k hpk => ?_⟩
      by_cases hkn : k < n
      · exact absurd ⟨k, hkn, hpk⟩ hlt
      · omega

private theorem exists_min_intra (k : Fin 11) :
    ∃ (m : Nat) (ord : SLO 177), blockIntraUpsets ord k = m ∧ ∀ ord' : SLO 177, m ≤ blockIntraUpsets ord' k := by
  have hex : ∃ m : Nat, (∃ ord : SLO 177, blockIntraUpsets ord k = m) ∧
      ∀ n : Nat, (∃ ord : SLO 177, blockIntraUpsets ord k = n) → m ≤ n :=
    nat_exists_min (fun n => ∃ ord : SLO 177, blockIntraUpsets ord k = n) (blockIntraUpsets idSLO177 k) ⟨idSLO177, rfl⟩
  rcases hex with ⟨m, ⟨ord, hord⟩, hmin⟩
  exact ⟨m, ord, hord, fun ord' => hmin (blockIntraUpsets ord' k) ⟨ord', rfl⟩⟩

private noncomputable def minIntra (k : Fin 11) : Nat :=
  (Classical.choose (exists_min_intra k))

private noncomputable def optIntraSLO (k : Fin 11) : SLO 177 :=
  Classical.choose (Classical.choose_spec (exists_min_intra k))

private theorem optIntraSLO_eq (k : Fin 11) : blockIntraUpsets (optIntraSLO k) k = minIntra k :=
  (Classical.choose_spec (Classical.choose_spec (exists_min_intra k))).1

private theorem minIntra_le (k : Fin 11) (ord : SLO 177) : minIntra k ≤ blockIntraUpsets ord k :=
  (Classical.choose_spec (Classical.choose_spec (exists_min_intra k))).2 ord

private noncomputable def totalMinIntra : Nat := sumFin11 minIntra

private theorem intra_upsets_eq_sum_blocks (ord : SLO 177) :
    (sumFin177 fun u => sumFin177 fun v =>
      if blockOf u = blockOf v then
        if ord.lt u v && T177.beats v u then 1 else 0
      else 0) = sumFin11 (blockIntraUpsets ord) := by
  unfold blockIntraUpsets sumFin11
  have hswap : ∀ (l : List (Fin 11)) (f : Fin 11 → Fin 177 → Fin 177 → Nat),
      (l.map fun k => sumFin177 fun u => sumFin177 fun v => f k u v).sum =
      sumFin177 fun u => sumFin177 fun v => (l.map fun k => f k u v).sum := by
    intro l f
    induction l with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      have hz : (sumFin177 fun _ => sumFin177 fun _ => 0) = 0 := by
        rw [sumFin177_congr (fun _ => sumFin177_zero)]; exact sumFin177_zero
      exact hz.symm
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [← sumFin177_add]
      apply sumFin177_congr; intro u
      rw [← sumFin177_add]
  rw [hswap]
  apply sumFin177_congr; intro u
  apply sumFin177_congr; intro v
  by_cases huv : blockOf u = blockOf v
  · simp only [huv, ite_true]
    have hpt : ∀ (b : Fin 11) (c : Nat),
        ((List.finRange 11).map fun k => if b = k ∧ b = k then c else 0).sum = c := by
      intro b c
      have hfr : List.finRange 11 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
        ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
        ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩] := by decide
      rw [hfr]
      rcases b with ⟨bv, hbv⟩
      match bv, hbv with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ =>
        simp [List.map_cons, List.sum_cons]
    exact (hpt (blockOf v) _).symm
  · simp only [huv, ite_false]
    have hz : ∀ (l : List (Fin 11)), (l.map fun k =>
        if blockOf u = k ∧ blockOf v = k then
          if ord.lt u v && T177.beats v u then 1 else 0
        else 0).sum = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        have hfalse : ¬ (blockOf u = hd ∧ blockOf v = hd) := fun ⟨h1, h2⟩ => huv (h1.trans h2.symm)
        simp only [List.map_cons, List.sum_cons, hfalse, ite_false, Nat.zero_add, ih]
    exact (hz (List.finRange 11)).symm

private theorem intra_upsets_ge_totalMin (ord : SLO 177) :
    totalMinIntra ≤
      sumFin177 fun u => sumFin177 fun v =>
        if blockOf u = blockOf v then
          if ord.lt u v && T177.beats v u then 1 else 0
        else 0 := by
  rw [intra_upsets_eq_sum_blocks]
  unfold totalMinIntra sumFin11
  exact sumList_le_sumList (List.finRange 11) (fun k => minIntra_le k ord)

private theorem contiguous_upsets_decomp (ord : SLO 177) (hall : ∀ j : Fin 11, IsContiguous ord j) :
    weightedUpsets (quotientSLO ord) + totalMinIntra ≤ upsetsSLO ord := by
  have hsplit : upsetsSLO ord =
      (sumFin177 fun u => sumFin177 fun v =>
        if blockOf u ≠ blockOf v then if ord.lt u v && T177.beats v u then 1 else 0 else 0) +
      (sumFin177 fun u => sumFin177 fun v =>
        if blockOf u = blockOf v then if ord.lt u v && T177.beats v u then 1 else 0 else 0) := by
    unfold upsetsSLO
    rw [← sumFin177_add]
    apply sumFin177_congr; intro u
    rw [← sumFin177_add]
    apply sumFin177_congr; intro v
    by_cases h : blockOf u = blockOf v <;> simp [h]
  rw [hsplit, inter_upsets_eq_weighted ord hall]
  exact Nat.add_le_add_left (intra_upsets_ge_totalMin ord) _

/-! ## Part 7: Constructing an Optimal LinearOrder Achieving `3416 + totalMinIntra` with Top `0` -/

private noncomputable def optSLO : SLO 177 where
  lt u v :=
    if blockOf u ≠ blockOf v then decide (qPos0 (blockOf u) < qPos0 (blockOf v))
    else (optIntraSLO (blockOf u)).lt u v
  irrefl x := by simp [(optIntraSLO (blockOf x)).irrefl]
  trans x y z hxy hyz := by
    by_cases hxyb : blockOf x = blockOf y
    · by_cases hyzb : blockOf y = blockOf z
      · have hxzb : blockOf x = blockOf z := hxyb.trans hyzb
        have hy_eq : blockOf y = blockOf x := hxyb.symm
        simp only [hxyb, hyzb, ne_eq, not_true_eq_false, ↓reduceIte] at hxy hyz ⊢
        rw [← hyzb, hy_eq] at hyz
        rw [← hxzb] at hxy ⊢
        exact (optIntraSLO (blockOf x)).trans x y z hxy hyz
      · have hxzb : blockOf x ≠ blockOf z := by rw [hxyb]; exact hyzb
        simp only [hxyb, hyzb, ne_eq, not_false_eq_true, ↓reduceIte] at hyz ⊢
        exact hyz
    · by_cases hyzb : blockOf y = blockOf z
      · have hxzb : blockOf x ≠ blockOf z := by rw [← hyzb]; exact hxyb
        simp only [hyzb, hxzb, ne_eq, not_false_eq_true, ↓reduceIte] at hxy ⊢
        exact hxy
      · simp only [hxyb, hyzb, ne_eq, not_false_eq_true, ↓reduceIte, decide_eq_true_eq] at hxy hyz
        have hlt : qPos0 (blockOf x) < qPos0 (blockOf z) := Nat.lt_trans hxy hyz
        have hxzb : blockOf x ≠ blockOf z := fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt
        simp only [hxzb, ne_eq, not_false_eq_true, ↓reduceIte, decide_eq_true_eq]
        exact hlt
  total x y hne := by
    by_cases hxyb : blockOf x = blockOf y
    · simp only [hxyb, ne_eq, not_true_eq_false, ↓reduceIte]
      exact (optIntraSLO (blockOf y)).total x y hne
    · have hyxb : blockOf y ≠ blockOf x := Ne.symm hxyb
      simp only [hxyb, hyxb, ne_eq, not_false_eq_true, ↓reduceIte, decide_eq_true_eq]
      have hqinj : ∀ a b : Fin 11, qPos0 a = qPos0 b → a = b := by decide
      have hpne : (qPos0 (blockOf x)).val ≠ (qPos0 (blockOf y)).val := fun h => hxyb (hqinj _ _ (Fin.ext h))
      exact Nat.lt_or_gt_of_ne hpne

private theorem optSLO_contiguous (j : Fin 11) : IsContiguous optSLO j := by
  intro a b y ha hb hy
  have h1 : j ≠ blockOf y := Ne.symm hy
  dsimp only [optSLO]
  rw [ha, hb]
  simp only [h1, hy, ne_eq, not_false_eq_true, ↓reduceIte]
  exact ⟨trivial, trivial⟩

private def qSLO0 : SLO 11 where
  lt i j := decide (qPos0 i < qPos0 j)
  irrefl i := by simp
  trans i j k h1 h2 := by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact Nat.lt_trans h1 h2
  total i j hne := by
    have hqinj : ∀ a b : Fin 11, qPos0 a = qPos0 b → a = b := by decide
    have hpne : (qPos0 i).val ≠ (qPos0 j).val := fun h => hne (hqinj _ _ (Fin.ext h))
    rcases Nat.lt_or_gt_of_ne hpne with h | h
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (decide_eq_true h)

private theorem weightedUpsets_qSLO0 : weightedUpsets qSLO0 = 3416 := by decide

private theorem quotientSLO_optSLO_eq : weightedUpsets (quotientSLO optSLO) = 3416 := by
  have heq : ∀ i j : Fin 11, (quotientSLO optSLO).lt i j = qSLO0.lt i j := by
    intro i j
    unfold quotientSLO optSLO qSLO0
    by_cases hij : i = j
    · subst hij; simp [(optIntraSLO (blockOf (repOf i))).irrefl]
    · simp only [blockOf_repOf_slater, hij, ne_eq, not_false_eq_true, ↓reduceIte]
  unfold weightedUpsets subWeightedUpsets
  rw [← weightedUpsets_qSLO0]
  unfold weightedUpsets subWeightedUpsets
  unfold sumFin11
  congr 1; apply List.map_congr_left; intro u _
  split
  · congr 1; apply List.map_congr_left; intro v _; rw [heq u v]
  · rfl

private theorem upsetsSLO_optSLO : upsetsSLO optSLO = 3416 + totalMinIntra := by
  have hsplit : upsetsSLO optSLO =
      (sumFin177 fun u => sumFin177 fun v =>
        if blockOf u ≠ blockOf v then if optSLO.lt u v && T177.beats v u then 1 else 0 else 0) +
      (sumFin177 fun u => sumFin177 fun v =>
        if blockOf u = blockOf v then if optSLO.lt u v && T177.beats v u then 1 else 0 else 0) := by
    unfold upsetsSLO
    rw [← sumFin177_add]
    apply sumFin177_congr; intro u
    rw [← sumFin177_add]
    apply sumFin177_congr; intro v
    by_cases h : blockOf u = blockOf v <;> simp [h]
  rw [hsplit]
  rw [inter_upsets_eq_weighted optSLO optSLO_contiguous]
  rw [quotientSLO_optSLO_eq]
  rw [intra_upsets_eq_sum_blocks optSLO]
  apply congrArg (3416 + ·)
  unfold totalMinIntra sumFin11
  apply congrArg List.sum; apply List.map_congr_left; intro k _
  rw [← optIntraSLO_eq k]
  unfold blockIntraUpsets
  apply sumFin177_congr; intro u
  apply sumFin177_congr; intro v
  by_cases h : blockOf u = k ∧ blockOf v = k
  · rcases h with ⟨h1, h2⟩
    have hbuv : blockOf u = blockOf v := h1.trans h2.symm
    have hlt_eq : optSLO.lt u v = (optIntraSLO k).lt u v := by
      dsimp only [optSLO]
      simp only [hbuv, ne_eq, not_true_eq_false, ↓reduceIte, h2]
    simp only [h1, h2, and_self, ↓reduceIte, hlt_eq]
  · simp only [h, ↓reduceIte]

private def rankOfSLO {n : Nat} (ord : SLO n) (u : Fin n) : Nat :=
  ((List.finRange n).filter fun x => ord.lt x u).length

private theorem rankOfSLO_lt {n : Nat} (ord : SLO n) (u : Fin n) : rankOfSLO ord u < n := by
  unfold rankOfSLO
  have hmem : u ∈ List.finRange n := List.mem_finRange u
  have hfalse : ord.lt u u = false := ord.irrefl u
  have hlt : ∀ (l : List (Fin n)), u ∈ l → (l.filter fun x => ord.lt x u).length < l.length := by
    intro l hm
    induction l with
    | nil => cases hm
    | cons hd tl ih =>
      simp only [List.filter_cons, List.length_cons]
      rcases List.mem_cons.mp hm with rfl | htail
      · rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
        have := List.length_filter_le (fun x => ord.lt x u) tl; omega
      · have hih := ih htail
        cases ord.lt hd u with
        | true => simp only [↓reduceIte, List.length_cons]; exact Nat.succ_lt_succ hih
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.lt_succ_of_lt hih
  have h1 := hlt (List.finRange n) hmem
  rw [List.length_finRange] at h1
  exact h1

private theorem rankOfSLO_mono {n : Nat} (ord : SLO n) {u v : Fin n} (huv : ord.lt u v = true) :
    rankOfSLO ord u < rankOfSLO ord v := by
  unfold rankOfSLO
  have hsub : ∀ x : Fin n, ord.lt x u = true → ord.lt x v = true := fun x hx => ord.trans x u v hx huv
  have hmem : u ∈ List.finRange n := List.mem_finRange u
  have hu0 : ord.lt u u = false := ord.irrefl u
  generalize List.finRange n = l at hmem
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · rw [hu0, huv]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hle : ∀ (l' : List (Fin n)), (l'.filter fun x => ord.lt x u).length ≤ (l'.filter fun x => ord.lt x v).length := by
        intro l'; induction l' with
        | nil => exact Nat.le_refl 0
        | cons a t ih' =>
          simp only [List.filter_cons]
          cases ha : ord.lt a u with
          | false => cases ord.lt a v <;> simp <;> omega
          | true => rw [hsub a ha]; simp; omega
      have := hle tl; omega
    · have hih := ih htail
      cases hhd : ord.lt hd u with
      | false => cases ord.lt hd v <;> simp <;> omega
      | true => rw [hsub hd hhd]; simp; omega

private noncomputable def linearOrderOfSLO {n : Nat} (ord : SLO n) : LinearOrder n where
  pos u := ⟨rankOfSLO ord u, rankOfSLO_lt ord u⟩
  inj u v h := by
    by_cases huv : u = v
    · exact huv
    · have hval : rankOfSLO ord u = rankOfSLO ord v := congrArg Fin.val h
      rcases ord.total u v huv with h1 | h2
      · have := rankOfSLO_mono ord h1; omega
      · have := rankOfSLO_mono ord h2; omega

private theorem sloOfLinearOrder_linearOrderOfSLO (ord : SLO 177) (u v : Fin 177) :
    (sloOfLinearOrder (linearOrderOfSLO ord)).lt u v = ord.lt u v := by
  simp only [sloOfLinearOrder, linearOrderOfSLO]
  by_cases huv : u = v
  · subst huv; simp [ord.irrefl]
  · rcases ord.total u v huv with h1 | h2
    · have hlt := rankOfSLO_mono ord h1
      simp [h1, hlt]
    · have hgt := rankOfSLO_mono ord h2
      have hf := ord.asym h2
      have hnot : ¬ (rankOfSLO ord u < rankOfSLO ord v) := by omega
      simp [hf, hnot]

private noncomputable def optOrd : LinearOrder 177 := linearOrderOfSLO optSLO

private theorem blockOf_eq_zero_iff (v : Fin 177) : blockOf v = ⟨0, by decide⟩ ↔ v = ⟨0, by decide⟩ := by
  constructor
  · intro h
    have hlt := localIdx_lt v
    have hge := offsetOf_le v
    simp only [localIdx, h] at hlt hge
    have hw0 : w11 ⟨0, by decide⟩ = 1 := rfl
    have ho0 : offsetOf ⟨0, by decide⟩ = 0 := rfl
    rw [hw0] at hlt; rw [ho0] at hlt hge
    exact Fin.ext (by dsimp only; omega)
  · intro h; subst h; rfl

private theorem optOrd_pos_zero : optOrd.pos ⟨0, by decide⟩ = ⟨0, Nat.zero_lt_succ 176⟩ := by
  apply Fin.ext
  show rankOfSLO optSLO ⟨0, by decide⟩ = 0
  unfold rankOfSLO
  have hnil : (List.finRange 177).filter (fun x => optSLO.lt x ⟨0, by decide⟩) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x _
    by_cases hx0 : x = ⟨0, by decide⟩
    · subst hx0; rw [optSLO.irrefl]; decide
    · have hbx : blockOf x ≠ ⟨0, by decide⟩ := fun h => hx0 ((blockOf_eq_zero_iff x).mp h)
      have hb0 : blockOf ⟨0, by decide⟩ = ⟨0, by decide⟩ := rfl
      have hne : blockOf x ≠ blockOf ⟨0, by decide⟩ := by rw [hb0]; exact hbx
      dsimp only [optSLO]
      rw [ite_eq_left hne, hb0]
      have hq0 : qPos0 ⟨0, by decide⟩ = ⟨0, by decide⟩ := rfl
      rw [hq0]; simp
  rw [hnil]; rfl

private theorem upsets_optOrd : upsets T177 optOrd = 3416 + totalMinIntra := by
  rw [upsets_eq_upsetsSLO]
  have heq : upsetsSLO (sloOfLinearOrder optOrd) = upsetsSLO optSLO := by
    unfold upsetsSLO
    apply sumFin177_congr; intro u
    apply sumFin177_congr; intro v
    unfold optOrd
    rw [sloOfLinearOrder_linearOrderOfSLO optSLO u v]
  rw [heq, upsetsSLO_optSLO]

/-! ## Part 8: Final Slater Uniqueness Theorem for `T177` -/

private theorem upsets_ge_opt (ord : LinearOrder 177) : 3416 + totalMinIntra ≤ upsets T177 ord := by
  rw [upsets_eq_upsetsSLO]
  obtain ⟨ord', hle, _, hall_mem, _⟩ := collapse_list (List.finRange 11) (sloOfLinearOrder ord)
  have hall : ∀ j : Fin 11, IsContiguous ord' j := fun j => hall_mem j (List.mem_finRange j)
  have hdecomp := contiguous_upsets_decomp ord' hall
  have hq := weightedUpsets_ge_3416 (quotientSLO ord')
  omega

private theorem upsets_gt_opt_of_top_ne_zero (ord : LinearOrder 177) (v : Fin 177)
    (hv0 : ord.pos v = ⟨0, Nat.zero_lt_succ 176⟩) (hne : v ≠ ⟨0, by decide⟩) :
    3416 + totalMinIntra + 1 ≤ upsets T177 ord := by
  rw [upsets_eq_upsetsSLO]
  let slo := sloOfLinearOrder ord
  show 3416 + totalMinIntra + 1 ≤ upsetsSLO slo
  let k := blockOf v
  have hk0 : k ≠ ⟨0, by decide⟩ := fun h => hne ((blockOf_eq_zero_iff v).mp h)
  obtain ⟨p, hp_blk, hp_min⟩ := exists_min_in_module slo k
  by_cases hstrict : extCost slo k p < extCost slo k v
  · let slo1 := collapseSLO slo k p hp_blk
    have hdrop : upsetsSLO slo1 + 1 ≤ upsetsSLO slo :=
      collapseSLO_lt slo k p hp_blk hp_min v rfl hstrict
    obtain ⟨slo', hle', _, hall_mem, _⟩ := collapse_list (List.finRange 11) slo1
    have hall : ∀ j : Fin 11, IsContiguous slo' j := fun j => hall_mem j (List.mem_finRange j)
    have hdecomp := contiguous_upsets_decomp slo' hall
    have hq := weightedUpsets_ge_3416 (quotientSLO slo')
    omega
  · have hv_min : ∀ u : Fin 177, blockOf u = k → extCost slo k v ≤ extCost slo k u := by
      intro u hu; have := hp_min u hu; omega
    let slo1 := collapseSLO slo k v rfl
    have hle1 : upsetsSLO slo1 ≤ upsetsSLO slo := collapseSLO_le slo k v rfl hv_min
    have hcont_k : IsContiguous slo1 k := collapseSLO_contiguous_self slo k v rfl
    have hfront_k : IsFrontBlock slo1 k := by
      intro a y ha hy
      simp only [slo1, collapseSLO, collapseLT, ha, hy, ite_true, ite_false]
      have hyv : y ≠ v := fun h => hy (h ▸ rfl)
      have hpos_ne : ord.pos y ≠ ord.pos v := fun h => hyv (ord.inj y v h)
      have hv_val : (ord.pos v).val = 0 := congrArg Fin.val hv0
      have hne_val : (ord.pos y).val ≠ 0 := fun h => hpos_ne (Fin.ext (by omega))
      simp only [slo, sloOfLinearOrder, decide_eq_true_eq]
      show (ord.pos v).val < (ord.pos y).val
      omega
    let others := (List.finRange 11).filter (fun i => decide (i ≠ k))
    obtain ⟨slo', hle2, hpres, hmem_others, hfront_pres⟩ := collapse_list others slo1
    have hall : ∀ j : Fin 11, IsContiguous slo' j := by
      intro j
      by_cases hjk : j = k
      · rw [hjk]; exact hpres k hcont_k
      · exact hmem_others j (List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hjk⟩)
    have hk_notin : k ∉ others := by
      intro hm; exact (of_decide_eq_true (List.mem_filter.mp hm).2) rfl
    have hfront' : IsFrontBlock slo' k := hfront_pres k hk_notin hfront_k
    have hq_first : ∀ j : Fin 11, j ≠ k → (quotientSLO slo').lt k j = true := by
      intro j hjk
      exact hfront' (repOf k) (repOf j) (blockOf_repOf_slater k) (by rw [blockOf_repOf_slater]; exact hjk)
    have hdecomp := contiguous_upsets_decomp slo' hall
    have hq3419 := weightedUpsets_ge_3419_of_first_ne_zero (quotientSLO slo') k hk0 hq_first
    omega

/-- Exact characterization of the Slater set: `SL(T177) = {0}`. -/
theorem slater_unique (v : Fin 177) :
    InSlater T177 (Nat.zero_lt_succ 176) v ↔ v = ⟨0, by decide⟩ := by
  constructor
  · intro ⟨ord, hpos0, hmin⟩
    by_cases hv : v = ⟨0, by decide⟩
    · exact hv
    · have hgt := upsets_gt_opt_of_top_ne_zero ord v hpos0 hv
      have hle := hmin optOrd
      rw [upsets_optOrd] at hle
      omega
  · intro hv; subst hv
    exact ⟨optOrd, optOrd_pos_zero, fun ord' => by rw [upsets_optOrd]; exact upsets_ge_opt ord'⟩

theorem slater_nonempty : ∃ v : Fin 177, InSlater T177 (Nat.zero_lt_succ 176) v :=
  ⟨⟨0, by decide⟩, (slater_unique ⟨0, by decide⟩).mpr rfl⟩

end FourWayDisjoint
