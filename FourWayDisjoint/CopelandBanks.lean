module

public import FourWayDisjoint.Defs
public import FourWayDisjoint.Data
public import FourWayDisjoint.Bipartisan

@[expose] public section

/-!
# Copeland & Banks Set Proofs for `T177`

Proves:
1. `copeland_unique`: `InCopeland T177 v ↔ v = ⟨1, by decide⟩`.
2. `not_banks_zero`, `not_banks_one`: `0, 1 ∉ BA(T177)` via modular projection to `Q11`.
3. `not_banks_of_bipartisan`: `InBipartisan T177 v → ¬ InBanks T177 v` via `BG36` projection
   and a kernel-verified pruned `(cand, doms)` DFS certificate on `BG36`.
4. `banks_nonempty`: `∃ v : Fin 177, InBanks T177 v` via generic finite maximality.
-/

namespace FourWayDisjoint

/-! ## Part 1: Exact Copeland Set `CO(T177) = {1}` -/

/-- Exact out-degree decomposition by blocks: `outDegree T177 u` equals inter-block wins + intra-block wins. -/
private theorem offsetOf_add_w11_le (i : Fin 11) : offsetOf i + w11 i ≤ 177 := by
  revert i; decide

def blockElems (i : Fin 11) : List (Fin 177) :=
  (List.finRange (w11 i)).map fun k =>
    ⟨offsetOf i + k.val, by have := offsetOf_add_w11_le i; have := k.isLt; omega⟩

def allBlocksFlat : List (Fin 177) :=
  (List.finRange 11).flatMap blockElems

theorem finRange177_eq_allBlocksFlat : List.finRange 177 = allBlocksFlat := by
  have hEq : (List.finRange 177).map Fin.val = allBlocksFlat.map Fin.val := by decide
  have hInj : ∀ {l1 l2 : List (Fin 177)}, l1.map Fin.val = l2.map Fin.val → l1 = l2 := by
    intro l1
    induction l1 with
    | nil => intro l2 h; cases l2 with | nil => rfl | cons _ _ => simp at h
    | cons a t1 ih =>
      intro l2 h; cases l2 with
      | nil => simp at h
      | cons b t2 =>
        simp only [List.map_cons, List.cons.injEq] at h
        rw [Fin.ext h.1, ih h.2]
  exact hInj hEq

private theorem blockOf_eq_of_bounds (i : Fin 11) (v : Fin 177)
    (h1 : offsetOf i ≤ v.val) (h2 : v.val < offsetOf i + w11 i) : blockOf v = i := by
  rcases i with ⟨iv, hiv⟩
  rcases v with ⟨vv, hvv⟩
  dsimp only at h1 h2
  match iv, hiv with
  | 0, _ => simp only [offsetOf, w11] at h1 h2; unfold blockOf; dsimp only; simp [show vv < 1 by omega]
  | 1, _ => simp only [offsetOf, w11] at h1 h2; unfold blockOf; dsimp only; simp [show ¬(vv < 1) by omega, show vv < 2 by omega]
  | 2, _ => simp only [offsetOf, w11] at h1 h2; unfold blockOf; dsimp only; simp [show ¬(vv < 1) by omega, show ¬(vv < 2) by omega, show vv < 38 by omega]
  | 3, _ => simp only [offsetOf, w11] at h1 h2; unfold blockOf; dsimp only; simp [show ¬(vv < 1) by omega, show ¬(vv < 2) by omega, show ¬(vv < 38) by omega, show vv < 74 by omega]
  | 4, _ => simp only [offsetOf, w11] at h1 h2; unfold blockOf; dsimp only; simp [show ¬(vv < 1) by omega, show ¬(vv < 2) by omega, show ¬(vv < 38) by omega, show ¬(vv < 74) by omega, show vv < 110 by omega]
  | 5, _ => simp only [offsetOf, w11] at h1 h2; unfold blockOf; dsimp only; simp [show ¬(vv < 1) by omega, show ¬(vv < 2) by omega, show ¬(vv < 38) by omega, show ¬(vv < 74) by omega, show ¬(vv < 110) by omega, show vv < 133 by omega]
  | 6, _ => simp only [offsetOf, w11] at h1 h2; unfold blockOf; dsimp only; simp [show ¬(vv < 1) by omega, show ¬(vv < 2) by omega, show ¬(vv < 38) by omega, show ¬(vv < 74) by omega, show ¬(vv < 110) by omega, show ¬(vv < 133) by omega, show vv < 154 by omega]
  | 7, _ => simp only [offsetOf, w11] at h1 h2; unfold blockOf; dsimp only; simp [show ¬(vv < 1) by omega, show ¬(vv < 2) by omega, show ¬(vv < 38) by omega, show ¬(vv < 74) by omega, show ¬(vv < 110) by omega, show ¬(vv < 133) by omega, show ¬(vv < 154) by omega, show vv < 155 by omega]
  | 8, _ => simp only [offsetOf, w11] at h1 h2; unfold blockOf; dsimp only; simp [show ¬(vv < 1) by omega, show ¬(vv < 2) by omega, show ¬(vv < 38) by omega, show ¬(vv < 74) by omega, show ¬(vv < 110) by omega, show ¬(vv < 133) by omega, show ¬(vv < 154) by omega, show ¬(vv < 155) by omega, show vv < 158 by omega]
  | 9, _ => simp only [offsetOf, w11] at h1 h2; unfold blockOf; dsimp only; simp [show ¬(vv < 1) by omega, show ¬(vv < 2) by omega, show ¬(vv < 38) by omega, show ¬(vv < 74) by omega, show ¬(vv < 110) by omega, show ¬(vv < 133) by omega, show ¬(vv < 154) by omega, show ¬(vv < 155) by omega, show ¬(vv < 158) by omega, show vv < 176 by omega]
  | 10, _ => simp only [offsetOf, w11] at h1 h2; unfold blockOf; dsimp only; simp [show ¬(vv < 1) by omega, show ¬(vv < 2) by omega, show ¬(vv < 38) by omega, show ¬(vv < 74) by omega, show ¬(vv < 110) by omega, show ¬(vv < 133) by omega, show ¬(vv < 154) by omega, show ¬(vv < 155) by omega, show ¬(vv < 158) by omega, show ¬(vv < 176) by omega]

theorem blockOf_blockElems (i : Fin 11) (v : Fin 177) (hv : v ∈ blockElems i) :
    blockOf v = i := by
  unfold blockElems at hv
  rcases List.mem_map.mp hv with ⟨k, _, rfl⟩
  exact blockOf_eq_of_bounds i _ (by dsimp only; omega) (by dsimp only; have := k.isLt; omega)

private theorem length_filter_flatMap {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    ((l.flatMap f).filter p).length = (l.map fun x => ((f x).filter p).length).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons, ih]

/-- Internal out-degree of local vertex `a < w11 i` inside module `i`. -/
private def modOutDeg (i : Fin 11) (a : Nat) : Nat :=
  ((List.finRange (w11 i)).filter fun k => modBeats i a k.val).length

private def maxModOutDeg (i : Fin 11) : Nat :=
  if i.val == 2 || i.val == 3 || i.val == 4 then 19 else w11 i / 2

private theorem bg36_outDeg_le_19 (a : Fin 36) :
    ((List.finRange 36).filter fun k => bgBeats a k).length ≤ 19 := by
  revert a; decide

private theorem nearReg_outDeg_le (m : Nat) (hm : m = 1 ∨ m = 3 ∨ m = 18 ∨ m = 21 ∨ m = 23) (a : Fin m) :
    ((List.finRange m).filter fun k => nearRegBeats m a.val k.val).length ≤ m / 2 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> (revert a; decide)

private theorem modOutDeg_le_max (i : Fin 11) (a : Nat) (ha : a < w11 i) :
    modOutDeg i a ≤ maxModOutDeg i := by
  rcases i with ⟨iv, hiv⟩
  match iv, hiv with
  | 2, _ | 3, _ | 4, _ =>
    have ha36 : a < 36 := ha
    show ((List.finRange 36).filter fun k =>
      if h1 : a < 36 then if h2 : k.val < 36 then bgBeats ⟨a, h1⟩ ⟨k.val, h2⟩ else false else false).length ≤ 19
    have hcongr : ((List.finRange 36).filter fun k =>
        if h1 : a < 36 then if h2 : k.val < 36 then bgBeats ⟨a, h1⟩ ⟨k.val, h2⟩ else false else false) =
        ((List.finRange 36).filter fun k => bgBeats ⟨a, ha36⟩ k) := by
      congr 1; funext k; simp [ha36, k.isLt]
    rw [hcongr]; exact bg36_outDeg_le_19 ⟨a, ha36⟩
  | 0, _ => exact nearReg_outDeg_le 1 (Or.inl rfl) ⟨a, ha⟩
  | 1, _ => exact nearReg_outDeg_le 1 (Or.inl rfl) ⟨a, ha⟩
  | 5, _ => exact nearReg_outDeg_le 23 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) ⟨a, ha⟩
  | 6, _ => exact nearReg_outDeg_le 21 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ⟨a, ha⟩
  | 7, _ => exact nearReg_outDeg_le 1 (Or.inl rfl) ⟨a, ha⟩
  | 8, _ => exact nearReg_outDeg_le 3 (Or.inr (Or.inl rfl)) ⟨a, ha⟩
  | 9, _ => exact nearReg_outDeg_le 18 (Or.inr (Or.inr (Or.inl rfl))) ⟨a, ha⟩
  | 10, _ => exact nearReg_outDeg_le 1 (Or.inl rfl) ⟨a, ha⟩

private def qOutWeight (i : Fin 11) : Nat :=
  ((List.finRange 11).map fun j => if Q11.beats i j then w11 j else 0).sum

private theorem block_filter_len_ne (u : Fin 177) (j : Fin 11) (hne : blockOf u ≠ j) :
    ((blockElems j).filter fun v => T177.beats u v).length = if Q11.beats (blockOf u) j then w11 j else 0 := by
  have hall : ∀ v ∈ blockElems j, T177.beats u v = Q11.beats (blockOf u) j := by
    intro v hv
    have hbv := blockOf_blockElems j v hv
    rw [T177_modular u v (by rw [hbv]; exact hne), hbv]
  cases hq : Q11.beats (blockOf u) j with
  | true =>
    have hfilt : (blockElems j).filter (fun v => T177.beats u v) = blockElems j := by
      apply List.filter_eq_self.mpr
      intro v hv; rw [hall v hv, hq]
    rw [hfilt]; simp [blockElems]
  | false =>
    have hfilt : (blockElems j).filter (fun v => T177.beats u v) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v hv; rw [hall v hv, hq]; decide
    rw [hfilt]; rfl

private theorem block_filter_len_same (u : Fin 177) :
    ((blockElems (blockOf u)).filter fun v => T177.beats u v).length = modOutDeg (blockOf u) (localIdx u) := by
  unfold blockElems modOutDeg
  rw [List.filter_map, List.length_map]
  congr 1; apply List.filter_congr
  intro k _
  have hlt_u : offsetOf (blockOf u) + k.val < 177 := by
    have := offsetOf_add_w11_le (blockOf u); have := k.isLt; omega
  have hmem : (⟨offsetOf (blockOf u) + k.val, hlt_u⟩ : Fin 177) ∈ blockElems (blockOf u) :=
    List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
  have hbk := blockOf_blockElems (blockOf u) _ hmem
  have hlk : localIdx ⟨offsetOf (blockOf u) + k.val, hlt_u⟩ = k.val := by
    unfold localIdx; rw [hbk]; dsimp only; omega
  simp only [Function.comp_apply, T177, t177Beats, hbk, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hlk]

private theorem outDegree_T177_eq (u : Fin 177) :
    outDegree T177 u = qOutWeight (blockOf u) + modOutDeg (blockOf u) (localIdx u) := by
  unfold outDegree qOutWeight
  rw [finRange177_eq_allBlocksFlat, allBlocksFlat, length_filter_flatMap]
  have hterm : ∀ j : Fin 11,
      ((blockElems j).filter fun v => T177.beats u v).length =
      (if Q11.beats (blockOf u) j then w11 j else 0) +
      (if j = blockOf u then modOutDeg (blockOf u) (localIdx u) else 0) := by
    intro j
    by_cases hj : j = blockOf u
    · subst hj
      rw [block_filter_len_same u, Q11.irrefl]
      simp
    · rw [block_filter_len_ne u j (Ne.symm hj)]
      simp [hj]
  have hsum_add : ∀ (l : List (Fin 11)) (f g : Fin 11 → Nat),
      (l.map fun j => f j + g j).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g; induction l with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  have hcongr : ((List.finRange 11).map fun j => ((blockElems j).filter fun v => T177.beats u v).length) =
                ((List.finRange 11).map fun j =>
                  (if Q11.beats (blockOf u) j then w11 j else 0) +
                  (if j = blockOf u then modOutDeg (blockOf u) (localIdx u) else 0)) :=
    List.map_congr_left fun j _ => hterm j
  rw [hcongr, hsum_add]
  congr 1
  -- Sum of single-point indicator over finRange 11 equals the value
  have hpt : ∀ (b : Fin 11) (c : Nat), ((List.finRange 11).map fun j => if j = b then c else 0).sum = c := by
    intro b c
    have hfr : List.finRange 11 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
      ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
      ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩] := by decide
    rw [hfr]
    rcases b with ⟨bv, hbv⟩
    match bv, hbv with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ =>
      simp [List.map_cons, List.sum_cons]
  exact hpt (blockOf u) (modOutDeg (blockOf u) (localIdx u))

private theorem qOutWeight_plus_max_le_101 (i : Fin 11) (hi : i ≠ ⟨1, by decide⟩) :
    qOutWeight i + maxModOutDeg i ≤ 101 := by
  revert i hi; decide

theorem outDegree_one_eq_102 : outDegree T177 ⟨1, by decide⟩ = 102 := by
  rw [outDegree_T177_eq]
  decide

theorem outDegree_le_101_of_ne_one (u : Fin 177) (hu : u ≠ ⟨1, by decide⟩) :
    outDegree T177 u ≤ 101 := by
  have hb : blockOf u ≠ ⟨1, by decide⟩ := by
    intro h
    have hlt := localIdx_lt u
    have hge := offsetOf_le u
    simp only [localIdx, h] at hlt hge
    have hw1 : w11 ⟨1, by decide⟩ = 1 := rfl
    have ho1 : offsetOf ⟨1, by decide⟩ = 1 := rfl
    rw [hw1] at hlt
    rw [ho1] at hlt hge
    exact hu (Fin.ext (by dsimp only; omega))
  rw [outDegree_T177_eq u]
  have h1 := modOutDeg_le_max (blockOf u) (localIdx u) (localIdx_lt u)
  have h2 := qOutWeight_plus_max_le_101 (blockOf u) hb
  omega

/-- Exact characterization of the Copeland set: `CO(T177) = {1}`. -/
theorem copeland_unique (v : Fin 177) : InCopeland T177 v ↔ v = ⟨1, by decide⟩ := by
  constructor
  · intro hv
    by_cases h1 : v = ⟨1, by decide⟩
    · exact h1
    · have hle := hv ⟨1, by decide⟩
      have h102 := outDegree_one_eq_102
      have h101 := outDegree_le_101_of_ne_one v h1
      omega
  · intro hv; subst hv
    intro u
    by_cases h1 : u = ⟨1, by decide⟩
    · subst h1; exact Nat.le_refl _
    · have h102 := outDegree_one_eq_102
      have h101 := outDegree_le_101_of_ne_one u h1
      omega

theorem copeland_nonempty : ∃ v : Fin 177, InCopeland T177 v :=
  ⟨⟨1, by decide⟩, (copeland_unique ⟨1, by decide⟩).mpr rfl⟩

/-! ## Part 2: `0, 1 ∉ BA(T177)` via Quotient Projection to `Q11` -/

private def maskHas (mask : Nat) (x : Fin 11) : Bool := mask.testBit x.val

/-- Check via exhaustive 11-bit scan that vertex `b ∈ {0, 1}` is NOT in `BA(Q11)`:
    every transitive subset of `Q11` topped by `b` has a common dominator in `Q11`. -/
private def q11IsTransMask (mask : Nat) : Bool :=
  (List.finRange 11).all fun a =>
    if !maskHas mask a then true else
    (List.finRange 11).all fun b =>
      if !maskHas mask b || !Q11.beats a b then true else
      (List.finRange 11).all fun c =>
        if !maskHas mask c || !Q11.beats b c then true else
        Q11.beats a c

private def q11IsTopMask (mask : Nat) (top : Fin 11) : Bool :=
  maskHas mask top &&
  (List.finRange 11).all fun u =>
    if !maskHas mask u || u == top then true else Q11.beats top u

private def q11HasDominator (mask : Nat) : Bool :=
  (List.finRange 11).any fun w =>
    (List.finRange 11).all fun u =>
      if !maskHas mask u then true else Q11.beats w u

private def checkQ11Range (top : Fin 11) (base : Nat) : Nat → Bool
  | 0 => true
  | cnt + 1 =>
    (if q11IsTransMask base && q11IsTopMask base top then q11HasDominator base else true) &&
    checkQ11Range top (base + 1) cnt

private theorem checkQ11Range_sound (top : Fin 11) :
    ∀ (cnt base : Nat), checkQ11Range top base cnt = true →
    ∀ (m : Nat), base ≤ m → m < base + cnt →
    q11IsTransMask m = true → q11IsTopMask m top = true → q11HasDominator m = true
  | 0, _, _, _, h1, h2, _, _ => by omega
  | cnt + 1, base, h, m, h1, h2, htr, htop => by
    simp only [checkQ11Range, Bool.and_eq_true] at h
    by_cases hmb : m = base
    · subst hmb; have := h.1; simp [htr, htop] at this; exact this
    · exact checkQ11Range_sound top cnt (base + 1) h.2 m (by omega) (by omega) htr htop

private def checkQ11All16 (top : Fin 11) : Bool :=
  checkQ11Range top 0 128 && checkQ11Range top 128 128 &&
  checkQ11Range top 256 128 && checkQ11Range top 384 128 &&
  checkQ11Range top 512 128 && checkQ11Range top 640 128 &&
  checkQ11Range top 768 128 && checkQ11Range top 896 128 &&
  checkQ11Range top 1024 128 && checkQ11Range top 1152 128 &&
  checkQ11Range top 1280 128 && checkQ11Range top 1408 128 &&
  checkQ11Range top 1536 128 && checkQ11Range top 1664 128 &&
  checkQ11Range top 1792 128 && checkQ11Range top 1920 128

private theorem checkQ11NotBanks_zero : checkQ11All16 ⟨0, by decide⟩ = true := by decide
private theorem checkQ11NotBanks_one  : checkQ11All16 ⟨1, by decide⟩ = true := by decide

private theorem checkQ11All16_sound (top : Fin 11) (h : checkQ11All16 top = true)
    (m : Nat) (hm : m < 2048) (htr : q11IsTransMask m = true) (htop : q11IsTopMask m top = true) :
    q11HasDominator m = true := by
  unfold checkQ11All16 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩
  by_cases c0 : m < 128
  · exact checkQ11Range_sound top 128 0 h0 m (by omega) c0 htr htop
  by_cases c1 : m < 256
  · exact checkQ11Range_sound top 128 128 h1 m (by omega) c1 htr htop
  by_cases c2 : m < 384
  · exact checkQ11Range_sound top 128 256 h2 m (by omega) c2 htr htop
  by_cases c3 : m < 512
  · exact checkQ11Range_sound top 128 384 h3 m (by omega) c3 htr htop
  by_cases c4 : m < 640
  · exact checkQ11Range_sound top 128 512 h4 m (by omega) c4 htr htop
  by_cases c5 : m < 768
  · exact checkQ11Range_sound top 128 640 h5 m (by omega) c5 htr htop
  by_cases c6 : m < 896
  · exact checkQ11Range_sound top 128 768 h6 m (by omega) c6 htr htop
  by_cases c7 : m < 1024
  · exact checkQ11Range_sound top 128 896 h7 m (by omega) c7 htr htop
  by_cases c8 : m < 1152
  · exact checkQ11Range_sound top 128 1024 h8 m (by omega) c8 htr htop
  by_cases c9 : m < 1280
  · exact checkQ11Range_sound top 128 1152 h9 m (by omega) c9 htr htop
  by_cases c10 : m < 1408
  · exact checkQ11Range_sound top 128 1280 h10 m (by omega) c10 htr htop
  by_cases c11 : m < 1536
  · exact checkQ11Range_sound top 128 1408 h11 m (by omega) c11 htr htop
  by_cases c12 : m < 1664
  · exact checkQ11Range_sound top 128 1536 h12 m (by omega) c12 htr htop
  by_cases c13 : m < 1792
  · exact checkQ11Range_sound top 128 1664 h13 m (by omega) c13 htr htop
  by_cases c14 : m < 1920
  · exact checkQ11Range_sound top 128 1792 h14 m (by omega) c14 htr htop
  exact checkQ11Range_sound top 128 1920 h15 m (by omega) hm htr htop

private def setToMaskPrefix (P : Fin 11 → Bool) : (k : Nat) → k ≤ 11 → Nat
  | 0, _ => 0
  | k + 1, hk =>
    setToMaskPrefix P k (by omega) ||| (if P ⟨k, by omega⟩ then 2 ^ k else 0)

private def setToMask11 (P : Fin 11 → Bool) : Nat :=
  setToMaskPrefix P 11 (Nat.le_refl 11)

private theorem testBit_setToMaskPrefix (P : Fin 11 → Bool) :
    ∀ (k : Nat) (hk : k ≤ 11) (x : Fin 11),
      (setToMaskPrefix P k hk).testBit x.val = (if x.val < k then P x else false)
  | 0, _, x => by simp [setToMaskPrefix]
  | k + 1, hk, x => by
    simp only [setToMaskPrefix, Nat.testBit_or]
    rw [testBit_setToMaskPrefix P k (by omega) x]
    by_cases hxk : x.val = k
    · have hx_eq : x = ⟨k, by omega⟩ := Fin.ext hxk
      rw [hx_eq]
      have hlt1 : ¬ (k < k) := Nat.lt_irrefl k
      have hlt2 : k < k + 1 := Nat.lt_succ_self k
      simp only [hlt1, hlt2, ↓reduceIte, Bool.false_or]
      cases hp : P ⟨k, by omega⟩ <;> simp
    · by_cases hlt : x.val < k
      · have hlt2 : x.val < k + 1 := by omega
        have hbit : (if P ⟨k, by omega⟩ then 2 ^ k else 0).testBit x.val = false := by
          cases P ⟨k, by omega⟩ <;> simp [Ne.symm hxk]
        simp [hlt, hlt2, hbit]
      · have hlt2 : ¬ (x.val < k + 1) := by omega
        have hbit : (if P ⟨k, by omega⟩ then 2 ^ k else 0).testBit x.val = false := by
          cases P ⟨k, by omega⟩ <;> simp [Ne.symm hxk]
        simp [hlt, hlt2, hbit]

private theorem testBit_setToMask11 (P : Fin 11 → Bool) (x : Fin 11) :
    (setToMask11 P).testBit x.val = P x := by
  unfold setToMask11
  rw [testBit_setToMaskPrefix P 11 (Nat.le_refl 11) x]
  simp [x.isLt]

private theorem setToMaskPrefix_lt (P : Fin 11 → Bool) :
    ∀ (k : Nat) (hk : k ≤ 11), setToMaskPrefix P k hk < 2 ^ k
  | 0, _ => by simp [setToMaskPrefix]
  | k + 1, hk => by
    simp only [setToMaskPrefix]
    have h1 := setToMaskPrefix_lt P k (by omega)
    have h2 : (if P ⟨k, by omega⟩ then 2 ^ k else 0) < 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; cases P ⟨k, by omega⟩ <;> simp <;> omega
    have h1' : setToMaskPrefix P k (by omega) < 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; omega
    exact Nat.or_lt_two_pow h1' h2

private theorem setToMask11_lt (P : Fin 11 → Bool) : setToMask11 P < 2048 :=
  setToMaskPrefix_lt P 11 (Nat.le_refl 11)

private theorem q11_dominated_of_top (top : Fin 11) (hchk : checkQ11All16 top = true)
    (P : Fin 11 → Bool) (htr : IsTransitiveSubset Q11 P) (htop : IsTopOf Q11 P top) :
    ∃ w : Fin 11, ∀ u : Fin 11, P u = true → Q11.beats w u = true := by
  let m := setToMask11 P
  have hm_bit : ∀ u : Fin 11, maskHas m u = P u := testBit_setToMask11 P
  have htr_m : q11IsTransMask m = true := by
    unfold q11IsTransMask
    rw [List.all_eq_true]; intro a _
    by_cases ha : P a = true
    · simp only [hm_bit, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [List.all_eq_true]; intro b _
      by_cases hb : P b = true ∧ Q11.beats a b = true
      · simp only [hb.1, hb.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [List.all_eq_true]; intro c _
        by_cases hc : P c = true ∧ Q11.beats b c = true
        · simp only [hc.1, hc.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          exact htr a b c ha hb.1 hc.1 hb.2 hc.2
        · have hnot : (!P c || !Q11.beats b c) = true := by
            cases hpc : P c <;> cases hbc : Q11.beats b c <;> simp_all
          simp [hnot]
      · have hnot : (!P b || !Q11.beats a b) = true := by
          cases hpb : P b <;> cases hab : Q11.beats a b <;> simp_all
        simp [hnot]
    · have haf : P a = false := Bool.eq_false_iff.mpr ha
      simp [hm_bit, haf]
  have htop_m : q11IsTopMask m top = true := by
    unfold q11IsTopMask
    simp only [Bool.and_eq_true, hm_bit, htop.1, true_and]
    rw [List.all_eq_true]; intro u _
    by_cases hu : P u = true ∧ u ≠ top
    · have hne : (u == top) = false := beq_false_of_ne hu.2
      simp only [hu.1, hne, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact htop.2 u hu.1 hu.2
    · have hnot : (!P u || (u == top)) = true := by
        cases hpu : P u with
        | false => simp
        | true =>
          have heq : u = top := Classical.byContradiction fun hne => hu ⟨hpu, hne⟩
          simp [heq]
      simp [hnot]
  have hdom := checkQ11All16_sound top hchk m (setToMask11_lt P) htr_m htop_m
  unfold q11HasDominator at hdom
  rw [List.any_eq_true] at hdom
  rcases hdom with ⟨w, _, hw⟩
  refine ⟨w, fun u hu => ?_⟩
  rw [List.all_eq_true] at hw
  have hwu := hw u (List.mem_finRange u)
  simp only [hm_bit, hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwu
  exact hwu

/-- Adding a common dominator `w` to a transitive subset `S` preserves transitivity (and extends `S` strictly). -/
private theorem extend_by_dominator {n : Nat} (T : Tournament n) (S : Fin n → Bool)
    (htr : IsTransitiveSubset T S) (w : Fin n) (hdom : ∀ x : Fin n, S x = true → T.beats w x = true) :
    ¬ IsMaximalTransitive T S := by
  intro ⟨_, hmax⟩
  let S' : Fin n → Bool := fun x => S x || (x == w)
  have htr' : IsTransitiveSubset T S' := by
    intro a b c ha hb hc hab hbc
    simp only [S', Bool.or_eq_true, beq_iff_eq] at ha hb hc
    rcases ha with ha | haw
    · rcases hb with hb | hbw
      · rcases hc with hc | hcw
        · exact htr a b c ha hb hc hab hbc
        · subst hcw
          have hwb := hdom b hb
          have hnbw : b ≠ c := fun h => by subst h; rw [T.irrefl] at hwb; exact absurd hwb (by decide)
          have hbw' := T.complete_asym b c hnbw
          rw [hwb, hbc] at hbw'; exact absurd hbw' (by decide)
      · subst hbw
        have hwa := hdom a ha
        have hne : a ≠ b := fun h => by subst h; rw [T.irrefl] at hwa; exact absurd hwa (by decide)
        have haw' := T.complete_asym a b hne
        rw [hwa, hab] at haw'; exact absurd haw' (by decide)
    · subst haw
      rcases hc with hc | hcw
      · exact hdom c hc
      · subst hcw
        rcases hb with hb | hbw
        · have hwb := hdom b hb
          have hnbw : b ≠ c := fun h => by subst h; rw [T.irrefl] at hwb; exact absurd hwb (by decide)
          have hbw' := T.complete_asym b c hnbw
          rw [hwb, hbc] at hbw'; exact absurd hbw' (by decide)
        · subst hbw; rw [T.irrefl] at hbc; exact absurd hbc (by decide)
  have hsub : ∀ x, S x = true → S' x = true := fun x hx => by simp [S', hx]
  have hws : S w = true := hmax S' htr' hsub w (by simp [S'])
  have hww := hdom w hws
  rw [T.irrefl] at hww
  exact absurd hww (by decide)

private theorem not_banks_of_q11 (v : Fin 177) (hchk : checkQ11All16 (blockOf v) = true) :
    ¬ InBanks T177 v := by
  intro ⟨S, hmax, htop⟩
  let P : Fin 11 → Bool := fun b => (List.finRange 177).any (fun x => S x && (blockOf x == b))
  have hP_iff : ∀ b : Fin 11, P b = true ↔ ∃ x : Fin 177, S x = true ∧ blockOf x = b := by
    intro b; simp [P, List.any_eq_true]
  have hP_tr : IsTransitiveSubset Q11 P := by
    intro a b c ha hb hc hab hbc
    rcases (hP_iff a).mp ha with ⟨xa, hxa, rfl⟩
    rcases (hP_iff b).mp hb with ⟨xb, hxb, rfl⟩
    rcases (hP_iff c).mp hc with ⟨xc, hxc, rfl⟩
    have hne_ab : blockOf xa ≠ blockOf xb := fun h => by rw [h, Q11.irrefl] at hab; exact absurd hab (by decide)
    have hne_bc : blockOf xb ≠ blockOf xc := fun h => by rw [h, Q11.irrefl] at hbc; exact absurd hbc (by decide)
    have htab : T177.beats xa xb = true := by rw [T177_modular xa xb hne_ab]; exact hab
    have htbc : T177.beats xb xc = true := by rw [T177_modular xb xc hne_bc]; exact hbc
    have htac := hmax.1 xa xb xc hxa hxb hxc htab htbc
    by_cases hne_ac : blockOf xa = blockOf xc
    · -- Impossible: xa -> xb -> xc -> xa in Q11? No, blockOf xa = blockOf xc means Q11.beats a b and Q11.beats b a!
      rw [← hne_ac] at hbc
      have := Q11.complete_asym (blockOf xa) (blockOf xb) hne_ab
      rw [hab, hbc] at this; exact absurd this (by decide)
    · rw [T177_modular xa xc hne_ac] at htac; exact htac
  have hP_top : IsTopOf Q11 P (blockOf v) := by
    refine ⟨(hP_iff (blockOf v)).mpr ⟨v, htop.1, rfl⟩, fun b hb hne => ?_⟩
    rcases (hP_iff b).mp hb with ⟨x, hx, rfl⟩
    have hvx : x ≠ v := fun h => hne (congrArg blockOf h)
    have htvx := htop.2 x hx hvx
    rw [T177_modular v x (Ne.symm hne)] at htvx
    exact htvx
  rcases q11_dominated_of_top (blockOf v) hchk P hP_tr hP_top with ⟨w, hw⟩
  have hdom : ∀ x : Fin 177, S x = true → T177.beats (repOf w) x = true := by
    intro x hx
    have hpx : P (blockOf x) = true := (hP_iff (blockOf x)).mpr ⟨x, hx, rfl⟩
    have hqw := hw (blockOf x) hpx
    have hrep : blockOf (repOf w) = w := by clear hqw hpx hw P hP_iff hP_tr hP_top S hmax htop v hchk x hx; revert w; decide
    have hne : blockOf (repOf w) ≠ blockOf x := by
      rw [hrep]; intro heq; rw [heq, Q11.irrefl] at hqw; exact absurd hqw (by decide)
    rw [T177_modular (repOf w) x hne, hrep]
    exact hqw
  exact extend_by_dominator T177 S hmax.1 (repOf w) hdom hmax

theorem not_banks_zero : ¬ InBanks T177 ⟨0, by decide⟩ :=
  not_banks_of_q11 ⟨0, by decide⟩ checkQ11NotBanks_zero

theorem not_banks_one : ¬ InBanks T177 ⟨1, by decide⟩ :=
  not_banks_of_q11 ⟨1, by decide⟩ checkQ11NotBanks_one

/-! ## Part 3: `InBipartisan T177 v → ¬ InBanks T177 v` via `BG36` Pruned DFS -/

/-- Bitmask of in-neighbors of vertex `u` in `BG36`. -/
private def bgInMask (u : Fin 36) : Nat :=
  (((1 <<< 36) - 1) ^^^ (1 <<< u.val)) ^^^ bgRowMask u

private theorem bgInMask_testBit (u v : Fin 36) :
    (bgInMask u).testBit v.val = BG36.beats v u := by
  revert u v; decide

private theorem bgRowMask_testBit (u v : Fin 36) :
    (bgRowMask u).testBit v.val = BG36.beats u v := by
  revert u v; decide

/-- Sound pruned DFS checking that NO transitive subset inside `cand` can kill all dominators in `doms`. -/
private def bgNoWitnessDFS (fuel : Nat) (cand doms : Nat) : Bool :=
  if doms == 0 then false
  else
    -- Fast sound pruning: if ANY single w in `doms` beats ALL of `cand`, then w dominates every subset of `cand`!
    if (List.finRange 36).any (fun w => doms.testBit w.val && ((cand &&& bgRowMask w) == cand)) then true
    else
      match fuel with
      | 0 => false
      | fuel' + 1 =>
        (List.finRange 36).all fun u =>
          if !cand.testBit u.val then true
          else bgNoWitnessDFS fuel' (cand &&& bgRowMask u) (doms &&& bgInMask u)

private def checkBG36Delta0NotBanks : Bool :=
  (List.finRange 9).all fun a =>
    let v : Fin 36 := ⟨a.val, by omega⟩
    bgNoWitnessDFS 6 (bgRowMask v) (bgInMask v)

private theorem bg36_delta0_dfs_ok : checkBG36Delta0NotBanks = true := by decide

/-- Helper: every nonempty finite transitive subset has a top element. -/
private theorem exists_top_of_nonempty_trans {n : Nat} (T : Tournament n) (S : Fin n → Bool)
    (htr : IsTransitiveSubset T S) (hne : ∃ x : Fin n, S x = true) :
    ∃ t : Fin n, IsTopOf T S t := by
  -- Find maximum over a list of vertices in S
  have hlist : ∀ (l : List (Fin n)), (∀ x ∈ l, S x = true) → l ≠ [] →
      ∃ t ∈ l, ∀ u ∈ l, u ≠ t → T.beats t u = true := by
    intro l
    induction l with
    | nil => intro _ h; exact absurd rfl h
    | cons a tl ih =>
      intro hall _
      cases tl with
      | nil =>
        refine ⟨a, List.mem_cons_self .., fun u hu hne => ?_⟩
        simp at hu; exact absurd hu hne
      | cons b tl' =>
        have htl_mem : ∀ x ∈ (b :: tl'), S x = true := fun x hx => hall x (List.mem_cons_of_mem _ hx)
        rcases ih htl_mem (by simp) with ⟨t, ht_mem, ht_top⟩
        by_cases hat : a = t
        · subst hat
          refine ⟨a, List.mem_cons_self .., fun u hu hne => ?_⟩
          rcases List.mem_cons.mp hu with rfl | htail
          · exact absurd rfl hne
          · exact ht_top u htail hne
        · by_cases hbeat : T.beats a t = true
          · refine ⟨a, List.mem_cons_self .., fun u hu hne => ?_⟩
            rcases List.mem_cons.mp hu with rfl | htail
            · exact absurd rfl hne
            · by_cases hut : u = t
              · subst hut; exact hbeat
              · exact htr a t u (hall a (List.mem_cons_self ..)) (htl_mem t ht_mem) (htl_mem u htail) hbeat (ht_top u htail hut)
          · have hta : T.beats t a = true := by
              have h := T.complete_asym a t hat
              cases hta' : T.beats t a <;> simp_all
            refine ⟨t, List.mem_cons_of_mem _ ht_mem, fun u hu hne => ?_⟩
            rcases List.mem_cons.mp hu with rfl | htail
            · exact hta
            · exact ht_top u htail hne
  let L := (List.finRange n).filter S
  have hL_ne : L ≠ [] := by
    rcases hne with ⟨x, hx⟩
    intro hempty
    have hmem : x ∈ L := List.mem_filter.mpr ⟨List.mem_finRange x, hx⟩
    rw [hempty] at hmem; cases hmem
  have hL_all : ∀ x ∈ L, S x = true := fun x hx => (List.mem_filter.mp hx).2
  rcases hlist L hL_all hL_ne with ⟨t, ht_mem, ht_top⟩
  refine ⟨t, hL_all t ht_mem, fun u hu hne => ?_⟩
  exact ht_top u (List.mem_filter.mpr ⟨List.mem_finRange u, hu⟩) hne

private theorem exists_bit_of_ne_zero_of_lt (k : Nat) :
    ∀ m : Nat, m ≠ 0 → m < 2 ^ k → ∃ i : Fin k, m.testBit i.val = true := by
  induction k with
  | zero => intro m hm hlt; simp at hlt; omega
  | succ k ih =>
    intro m hm hlt
    by_cases h0 : m.testBit 0 = true
    · exact ⟨⟨0, Nat.zero_lt_succ k⟩, h0⟩
    · have heven : m % 2 = 0 := by
        have htb := Nat.testBit_zero m
        by_cases h1 : m % 2 = 1
        · rw [h1] at htb; simp only [decide_true] at htb; exact absurd htb h0
        · omega
      have hdiv_ne : m / 2 ≠ 0 := by omega
      have hdiv_lt : m / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hlt; omega
      rcases ih (m / 2) hdiv_ne hdiv_lt with ⟨⟨j, hj⟩, hj_bit⟩
      refine ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, ?_⟩
      rw [Nat.testBit_succ]; exact hj_bit

private theorem bgInMask_lt (u : Fin 36) : bgInMask u < 2 ^ 36 := by
  revert u; decide

private theorem and_lt_pow {a b k : Nat} (ha : a < 2 ^ k) : (a &&& b) < 2 ^ k := by
  have hle : (a &&& b) ≤ a := Nat.and_le_left
  omega

private theorem bgNoWitnessDFS_sound (fuel : Nat) :
    ∀ (cand doms : Nat), doms < 2 ^ 36 → bgNoWitnessDFS fuel cand doms = true →
    ∀ (S : Fin 36 → Bool), IsTransitiveSubset BG36 S →
      (∀ x : Fin 36, S x = true → cand.testBit x.val = true) →
      ∃ w : Fin 36, doms.testBit w.val = true ∧ ∀ x : Fin 36, S x = true → BG36.beats w x = true := by
  induction fuel with
  | zero =>
    intro cand doms _ h S _ hsub
    unfold bgNoWitnessDFS at h
    by_cases hd0 : (doms == 0) = true
    · simp [hd0] at h
    · simp only [hd0, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hany
        rw [List.any_eq_true] at hany
        rcases hany with ⟨w, _, hw⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hw
        refine ⟨w, hw.1, fun x hx => ?_⟩
        have hcx := hsub x hx
        have hbit : (cand &&& bgRowMask w).testBit x.val = true := by rw [hw.2]; exact hcx
        rw [Nat.testBit_and] at hbit
        simp only [Bool.and_eq_true] at hbit
        rw [← bgRowMask_testBit]; exact hbit.2
      · simp at h
  | succ fuel' ih =>
    intro cand doms hdoms_lt h S htr hsub
    unfold bgNoWitnessDFS at h
    by_cases hd0 : (doms == 0) = true
    · simp [hd0] at h
    · simp only [hd0, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hany
        rw [List.any_eq_true] at hany
        rcases hany with ⟨w, _, hw⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hw
        refine ⟨w, hw.1, fun x hx => ?_⟩
        have hcx := hsub x hx
        have hbit : (cand &&& bgRowMask w).testBit x.val = true := by rw [hw.2]; exact hcx
        rw [Nat.testBit_and] at hbit
        simp only [Bool.and_eq_true] at hbit
        rw [← bgRowMask_testBit]; exact hbit.2
      · by_cases hne : ∃ x : Fin 36, S x = true
        · rcases exists_top_of_nonempty_trans BG36 S htr hne with ⟨u, huS, huTop⟩
          have hcu : cand.testBit u.val = true := hsub u huS
          rw [List.all_eq_true] at h
          have hu_dfs := h u (List.mem_finRange u)
          simp only [hcu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hu_dfs
          let S' : Fin 36 → Bool := fun x => S x && decide (x ≠ u)
          have htr' : IsTransitiveSubset BG36 S' := by
            intro a b c ha hb hc hab hbc
            simp only [S', Bool.and_eq_true] at ha hb hc
            exact htr a b c ha.1 hb.1 hc.1 hab hbc
          have hsub' : ∀ x : Fin 36, S' x = true → (cand &&& bgRowMask u).testBit x.val = true := by
            intro x hx
            simp only [S', Bool.and_eq_true, decide_eq_true_eq] at hx
            rw [Nat.testBit_and, bgRowMask_testBit]
            simp [hsub x hx.1, huTop x hx.1 hx.2]
          rcases ih (cand &&& bgRowMask u) (doms &&& bgInMask u) (and_lt_pow hdoms_lt) hu_dfs S' htr' hsub' with ⟨w, hw_dom, hw_beats⟩
          rw [Nat.testBit_and, bgInMask_testBit] at hw_dom
          simp only [Bool.and_eq_true] at hw_dom
          refine ⟨w, hw_dom.1, fun x hx => ?_⟩
          by_cases hxu : x = u
          · subst hxu; exact hw_dom.2
          · exact hw_beats x (by simp [S', hx, hxu])
        · have hd_ne : doms ≠ 0 := fun hz => by simp [hz] at hd0
          rcases exists_bit_of_ne_zero_of_lt 36 doms hd_ne hdoms_lt with ⟨w, hw⟩
          exact ⟨w, hw, fun x hx => absurd ⟨x, hx⟩ hne⟩

private theorem bg36_delta0_dominated (a0 : Fin 36) (ha : a0.val < 9)
    (S : Fin 36 → Bool) (htr : IsTransitiveSubset BG36 S) (htop : IsTopOf BG36 S a0) :
    ∃ w : Fin 36, ∀ x : Fin 36, S x = true → BG36.beats w x = true := by
  have hchk := bg36_delta0_dfs_ok
  unfold checkBG36Delta0NotBanks at hchk
  rw [List.all_eq_true] at hchk
  have ha_dfs := hchk ⟨a0.val, ha⟩ (List.mem_finRange _)
  dsimp only at ha_dfs
  have ha_eq : (⟨a0.val, by omega⟩ : Fin 36) = a0 := Fin.ext rfl
  rw [ha_eq] at ha_dfs
  let S' : Fin 36 → Bool := fun x => S x && decide (x ≠ a0)
  have htr' : IsTransitiveSubset BG36 S' := by
    intro a b c ha' hb' hc' hab hbc
    simp only [S', Bool.and_eq_true] at ha' hb' hc'
    exact htr a b c ha'.1 hb'.1 hc'.1 hab hbc
  have hsub' : ∀ x : Fin 36, S' x = true → (bgRowMask a0).testBit x.val = true := by
    intro x hx
    simp only [S', Bool.and_eq_true, decide_eq_true_eq] at hx
    rw [bgRowMask_testBit]
    exact htop.2 x hx.1 hx.2
  rcases bgNoWitnessDFS_sound 6 (bgRowMask a0) (bgInMask a0) (bgInMask_lt a0) ha_dfs S' htr' hsub' with ⟨w, hw_in, hw_beats⟩
  rw [bgInMask_testBit] at hw_in
  refine ⟨w, fun x hx => ?_⟩
  by_cases hxa : x = a0
  · subst hxa; exact hw_in
  · exact hw_beats x (by simp [S', hx, hxa])

private theorem bgBlock_offset_bound (b : Fin 11) (hb : b.val = 2 ∨ b.val = 3 ∨ b.val = 4) :
    offsetOf b + 36 ≤ 177 := by
  have h1 := offsetOf_add_w11_le b
  have hw36 : w11 b = 36 := by
    rcases b with ⟨bv, _⟩; dsimp only at hb
    rcases hb with rfl | rfl | rfl <;> rfl
  omega

private theorem bgBlock_member_blockOf (b : Fin 11) (hb : b.val = 2 ∨ b.val = 3 ∨ b.val = 4) (a : Fin 36) :
    blockOf ⟨offsetOf b + a.val, by have := bgBlock_offset_bound b hb; omega⟩ = b := by
  have hmem : (⟨offsetOf b + a.val, by have := bgBlock_offset_bound b hb; omega⟩ : Fin 177) ∈ blockElems b := by
    unfold blockElems
    have hw36 : w11 b = 36 := by
      rcases b with ⟨bv, _⟩; dsimp only at hb
      rcases hb with rfl | rfl | rfl <;> rfl
    refine List.mem_map.mpr ⟨⟨a.val, by omega⟩, List.mem_finRange _, rfl⟩
  exact blockOf_blockElems b _ hmem

private theorem bgBlock_beats_eq (b : Fin 11) (hb : b.val = 2 ∨ b.val = 3 ∨ b.val = 4) (a1 a2 : Fin 36) :
    T177.beats ⟨offsetOf b + a1.val, by have := bgBlock_offset_bound b hb; omega⟩
               ⟨offsetOf b + a2.val, by have := bgBlock_offset_bound b hb; omega⟩ = BG36.beats a1 a2 := by
  have hb1 := bgBlock_member_blockOf b hb a1
  have hb2 := bgBlock_member_blockOf b hb a2
  have hbg_cond : (b.val == 2 || b.val == 3 || b.val == 4) = true := by
    rcases hb with h2 | h3 | h4
    · simp [h2]
    · simp [h3]
    · simp [h4]
  have hl1 : localIdx ⟨offsetOf b + a1.val, by have := bgBlock_offset_bound b hb; omega⟩ = a1.val := by
    unfold localIdx; rw [hb1]; dsimp only; omega
  have hl2 : localIdx ⟨offsetOf b + a2.val, by have := bgBlock_offset_bound b hb; omega⟩ = a2.val := by
    unfold localIdx; rw [hb2]; dsimp only; omega
  simp only [T177, t177Beats, hb1, hb2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    modBeats, hbg_cond, hl1, hl2, a1.isLt, a2.isLt, ↓reduceDIte, BG36]

private theorem w11_eq_36_of_bg (b : Fin 11) (hb : b.val = 2 ∨ b.val = 3 ∨ b.val = 4) : w11 b = 36 := by
  rcases b with ⟨bv, _⟩; dsimp only at hb; rcases hb with rfl | rfl | rfl <;> rfl

/-- Every vertex in `BP(T177)` is excluded from `BA(T177)`. -/
theorem not_banks_of_bipartisan (v : Fin 177) (hbp : InBipartisan T177 v) : ¬ InBanks T177 v := by
  rw [bipartisan_iff] at hbp
  have hinfo : ((blockOf v).val = 2 ∨ (blockOf v).val = 3 ∨ (blockOf v).val = 4) ∧ localIdx v < 9 := by
    simp only [wStar] at hbp
    split at hbp
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      exact ⟨by rcases hcond.1 with (h2 | h3) | h4; exact Or.inl h2; exact Or.inr (Or.inl h3); exact Or.inr (Or.inr h4), hcond.2⟩
    · exact absurd hbp (by decide)
  rcases hinfo with ⟨hb, hlt9⟩
  intro ⟨S, hmax, htop⟩
  let b := blockOf v
  have hbound := bgBlock_offset_bound b hb
  let embed : Fin 36 → Fin 177 := fun a => ⟨offsetOf b + a.val, by omega⟩
  let S_bg : Fin 36 → Bool := fun a => S (embed a)
  have hv_eq : embed ⟨localIdx v, by omega⟩ = v := by
    have hge := offsetOf_le v
    apply Fin.ext; simp only [embed, localIdx, b]; omega
  have htr_bg : IsTransitiveSubset BG36 S_bg := by
    intro a1 a2 a3 ha1 ha2 ha3 h12 h23
    rw [← bgBlock_beats_eq b hb a1 a2] at h12
    rw [← bgBlock_beats_eq b hb a2 a3] at h23
    rw [← bgBlock_beats_eq b hb a1 a3]
    exact hmax.1 (embed a1) (embed a2) (embed a3) ha1 ha2 ha3 h12 h23
  have htop_bg : IsTopOf BG36 S_bg ⟨localIdx v, by omega⟩ := by
    refine ⟨by simp only [S_bg, hv_eq]; exact htop.1, fun a ha hne => ?_⟩
    rw [← bgBlock_beats_eq b hb ⟨localIdx v, by omega⟩ a]
    have hne' : embed a ≠ v := by
      intro heq
      rw [← hv_eq] at heq
      have hval := congrArg Fin.val heq
      simp only [embed] at hval
      exact hne (Fin.ext (by dsimp only; omega))
    have hbeat := htop.2 (embed a) ha hne'
    change T177.beats (embed ⟨localIdx v, by omega⟩) (embed a) = true
    rw [hv_eq]; exact hbeat
  rcases bg36_delta0_dominated ⟨localIdx v, by omega⟩ hlt9 S_bg htr_bg htop_bg with ⟨w, hw⟩
  have hdom : ∀ x : Fin 177, S x = true → T177.beats (embed w) x = true := by
    intro x hx
    have hbw : blockOf (embed w) = b := bgBlock_member_blockOf b hb w
    by_cases hbx : blockOf x = b
    · have hxl : localIdx x < 36 := by
        have hlt := localIdx_lt x; rw [hbx, w11_eq_36_of_bg b hb] at hlt; exact hlt
      have hx_eq : embed ⟨localIdx x, hxl⟩ = x := by
        have hge := offsetOf_le x
        apply Fin.ext; simp only [embed, localIdx]; rw [hbx] at hge ⊢; omega
      rw [← hx_eq, bgBlock_beats_eq b hb w ⟨localIdx x, hxl⟩]
      exact hw ⟨localIdx x, hxl⟩ (by simp only [S_bg, hx_eq]; exact hx)
    · have hxv : x ≠ v := fun h => hbx (congrArg blockOf h)
      have htvx := htop.2 x hx hxv
      have hne_bv : blockOf v ≠ blockOf x := fun h => hbx h.symm
      rw [T177_modular v x hne_bv] at htvx
      rw [T177_modular (embed w) x (by rw [hbw]; exact hne_bv), hbw]
      exact htvx
  exact extend_by_dominator T177 S hmax.1 (embed w) hdom hmax

/-! ## Part 4: Generic Nonemptiness of `BA(T)` for Any Nonempty Finite Tournament -/

private def setCard {n : Nat} (S : Fin n → Bool) : Nat :=
  ((List.finRange n).filter S).length

private theorem setCard_le {n : Nat} (S : Fin n → Bool) : setCard S ≤ n := by
  unfold setCard
  have h1 := List.length_filter_le S (List.finRange n)
  rw [List.length_finRange] at h1
  exact h1

private theorem setCard_lt_of_strict_sup {n : Nat} (S S' : Fin n → Bool)
    (hsub : ∀ x : Fin n, S x = true → S' x = true)
    (v : Fin n) (hv0 : S v = false) (hv1 : S' v = true) :
    setCard S < setCard S' := by
  unfold setCard
  have hmem : v ∈ List.finRange n := List.mem_finRange v
  generalize List.finRange n = l at hmem
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · rw [hv0, hv1]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hle : ∀ (l' : List (Fin n)), (l'.filter S).length ≤ (l'.filter S').length := by
        intro l'; induction l' with
        | nil => exact Nat.le_refl 0
        | cons a t ih' =>
          simp only [List.filter_cons]
          cases hsa : S a with
          | false => cases S' a <;> simp <;> omega
          | true => rw [hsub a hsa]; simp; omega
      have := hle tl; omega
    · have hih := ih htail
      cases hshd : S hd with
      | false => cases S' hd <;> simp <;> omega
      | true => rw [hsub hd hshd]; simp; omega

private theorem exists_maximal_trans_from {n : Nat} (T : Tournament n) :
    ∀ (k : Nat) (S : Fin n → Bool),
      n - setCard S ≤ k →
      IsTransitiveSubset T S →
      (∃ x : Fin n, S x = true) →
      ∃ M : Fin n → Bool, IsMaximalTransitive T M ∧ (∃ x : Fin n, M x = true) := by
  intro k
  induction k with
  | zero =>
    intro S hk htr hne
    refine ⟨S, ⟨htr, fun S' _ hsub x hx => ?_⟩, hne⟩
    cases hsx : S x with
    | true => rfl
    | false =>
      have hlt := setCard_lt_of_strict_sup S S' hsub x hsx hx
      have hle := setCard_le S'
      omega
  | succ k ih =>
    intro S hk htr hne
    by_cases hmax : ∀ S' : Fin n → Bool, IsTransitiveSubset T S' →
        (∀ x : Fin n, S x = true → S' x = true) → (∀ x : Fin n, S' x = true → S x = true)
    · exact ⟨S, ⟨htr, hmax⟩, hne⟩
    · have hex : ∃ S' : Fin n → Bool, IsTransitiveSubset T S' ∧
          (∀ x : Fin n, S x = true → S' x = true) ∧ (∃ v : Fin n, S' v = true ∧ S v = false) :=
        Classical.byContradiction fun hno => hmax fun S' htr' hsub x hx => by
          cases hsx : S x with
          | true => rfl
          | false => exact absurd ⟨S', htr', hsub, ⟨x, hx, hsx⟩⟩ hno
      rcases hex with ⟨S', htr', hsub, ⟨v, hv1, hv0⟩⟩
      have hlt := setCard_lt_of_strict_sup S S' hsub v hv0 hv1
      have hne' : ∃ x : Fin n, S' x = true := ⟨v, hv1⟩
      exact ih S' (by omega) htr' hne'

theorem banks_nonempty : ∃ v : Fin 177, InBanks T177 v := by
  let S0 : Fin 177 → Bool := fun x => x == ⟨0, by decide⟩
  have htr0 : IsTransitiveSubset T177 S0 := by
    intro a b c ha hb hc hab _
    simp only [S0, beq_iff_eq] at ha hb hc
    subst ha hb hc; rw [T177.irrefl] at hab; exact absurd hab (by decide)
  have hne0 : ∃ x : Fin 177, S0 x = true := ⟨⟨0, by decide⟩, by simp [S0]⟩
  rcases exists_maximal_trans_from T177 177 S0 (by omega) htr0 hne0 with ⟨M, hmax, hneM⟩
  rcases exists_top_of_nonempty_trans T177 M hmax.1 hneM with ⟨v, htop⟩
  exact ⟨v, M, hmax, htop⟩

end FourWayDisjoint

