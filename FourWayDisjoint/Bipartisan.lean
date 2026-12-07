module

public import FourWayDisjoint.Defs
public import FourWayDisjoint.Data

@[expose] public section

/-!
# Exact Bipartisan Set Characterization for `T177`

Proves:
1. Generic complementary slackness for skew-symmetric tournament games:
   if `wStar` and `w` are Nash weight vectors and `payoff T wStar v < 0`, then `w v = 0`.
2. For `T177`, the 27-vertex support `wStar u = 1` iff `blockOf u ∈ {2, 3, 4}` and `localIdx u < 9`
   satisfies `payoff T177 wStar u = 0` on its support and `payoff T177 wStar u < 0` outside.
3. Consequently, `InBipartisan T177 v ↔ wStar v = 1`.
-/

namespace FourWayDisjoint

/-- Explicit 27-vertex Nash equilibrium weight vector on `T177` (1 on `Delta^0` of blocks 2, 3, 4; 0 elsewhere). -/
def wStar (u : Fin 177) : Nat :=
  let b := (blockOf u).val
  if (b == 2 || b == 3 || b == 4) && localIdx u < 9 then 1 else 0

/-! ## Part 1: Generic Complementary Slackness for Tournament Games -/

private theorem margin_skew {n : Nat} (T : Tournament n) (u v : Fin n) :
    margin T u v = - margin T v u := by
  unfold margin
  by_cases huv : u = v
  · subst huv
    simp [T.irrefl]
  · have h := T.complete_asym u v huv
    cases h1 : T.beats v u with
    | true =>
      rw [h1] at h
      simp [h]
    | false =>
      rw [h1] at h
      simp [h]

private theorem list_sum_map_neg {α : Type} (l : List α) (f : α → Int) :
    (l.map fun x => - f x).sum = - (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem list_sum_map_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

private theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Int) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem list_sum_map_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    (l1.map fun a => (l2.map fun b => f a b).sum).sum =
    (l2.map fun b => (l1.map fun a => f a b).sum).sum := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    have hz : ∀ l : List β, (l.map fun _ => (0 : Int)).sum = 0 := by
      intro l; induction l with | nil => rfl | cons _ tl ih2 => simp only [List.map_cons, List.sum_cons, ih2]; rfl
    exact (hz l2).symm
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← list_sum_map_add]

private theorem list_sum_nonpos {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, f x ≤ 0) : (l.map f).sum ≤ 0 := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h hd (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem list_sum_lt_zero_of_mem {α : Type} (l : List α) (f : α → Int)
    (hle : ∀ x ∈ l, f x ≤ 0) (v : α) (hmem : v ∈ l) (hlt : f v < 0) :
    (l.map f).sum < 0 := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · have h2 := list_sum_nonpos tl f (fun x hx => hle x (List.mem_cons_of_mem _ hx))
      omega
    · have h1 := hle hd (List.mem_cons_self ..)
      have h2 := ih (fun x hx => hle x (List.mem_cons_of_mem _ hx)) htail
      omega

/-- Generic complementary slackness: if `wStar` and `w` are both Nash weight vectors of `T`,
    and pure strategy `v` has strictly negative payoff against `wStar`, then `w v = 0`. -/
theorem nash_zero_of_neg_payoff {n : Nat} (T : Tournament n) (wStar w : Fin n → Nat)
    (hStar : IsNashWeight T wStar) (hw : IsNashWeight T w)
    (v : Fin n) (hneg : payoff T wStar v < 0) : w v = 0 := by
  -- Show ∑_u w(u) * payoff(T, wStar, u) = - ∑_x wStar(x) * payoff(T, w, x)
  have hbilin :
      ((List.finRange n).map fun u => Int.ofNat (w u) * payoff T wStar u).sum =
      - ((List.finRange n).map fun x => Int.ofNat (wStar x) * payoff T w x).sum := by
    have hL :
        ((List.finRange n).map fun u => Int.ofNat (w u) * payoff T wStar u).sum =
        ((List.finRange n).map fun u =>
          ((List.finRange n).map fun x => Int.ofNat (w u) * (margin T u x * Int.ofNat (wStar x))).sum).sum := by
      congr 1; apply List.map_congr_left; intro u _
      unfold payoff
      rw [← list_sum_map_mul_left]
    have hR :
        ((List.finRange n).map fun x => Int.ofNat (wStar x) * payoff T w x).sum =
        ((List.finRange n).map fun x =>
          ((List.finRange n).map fun u => Int.ofNat (wStar x) * (margin T x u * Int.ofNat (w u))).sum).sum := by
      congr 1; apply List.map_congr_left; intro x _
      unfold payoff
      rw [← list_sum_map_mul_left]
    rw [hL, hR, list_sum_map_swap, ← list_sum_map_neg]
    congr 1; apply List.map_congr_left; intro x _
    rw [← list_sum_map_neg]
    congr 1; apply List.map_congr_left; intro u _
    rw [margin_skew T u x]
    have h1 : Int.ofNat (w u) * (-margin T x u * Int.ofNat (wStar x)) =
              -(Int.ofNat (wStar x) * (margin T x u * Int.ofNat (w u))) := by
      rw [Int.neg_mul, Int.mul_neg]
      congr 1
      have : ∀ a b c : Int, a * (b * c) = c * (b * a) := fun a b c => by
        rw [Int.mul_comm a (b * c), Int.mul_assoc b c a, Int.mul_comm b (c * a), Int.mul_assoc c a b, Int.mul_comm a b]
      exact this _ _ _
    exact h1
  -- Both sums are ≤ 0, so the LHS must be ≥ 0 (hence = 0)
  have hR_le : ((List.finRange n).map fun x => Int.ofNat (wStar x) * payoff T w x).sum ≤ 0 := by
    apply list_sum_nonpos
    intro x _
    have hpx := hw.2 x
    have hwx : (0 : Int) ≤ Int.ofNat (wStar x) := Int.natCast_nonneg _
    exact Int.mul_nonpos_of_nonneg_of_nonpos hwx hpx
  have hL_ge : 0 ≤ ((List.finRange n).map fun u => Int.ofNat (w u) * payoff T wStar u).sum := by
    omega
  -- If w v > 0, then w v * payoff T wStar v < 0, forcing LHS < 0, contradiction!
  by_cases hwv : w v = 0
  · exact hwv
  · have hpos : (0 : Int) < Int.ofNat (w v) := Int.ofNat_lt.mpr (Nat.pos_of_ne_zero hwv)
    have hterm_neg : Int.ofNat (w v) * payoff T wStar v < 0 :=
      Int.mul_neg_of_pos_of_neg hpos hneg
    have hL_neg : ((List.finRange n).map fun u => Int.ofNat (w u) * payoff T wStar u).sum < 0 := by
      apply list_sum_lt_zero_of_mem _ _ _ v (List.mem_finRange v) hterm_neg
      intro u _
      exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (hStar.2 u)
    omega

/-! ## Part 2: Exact Payoff Computation for `wStar` on `T177` -/

/-- The 27 vertices in the support of `wStar` (9 from each of blocks 2, 3, 4). -/
private def bpBlockList (off : Nat) (h : off + 9 ≤ 177) : List (Fin 177) :=
  (List.finRange 9).map fun k => ⟨off + k.val, by omega⟩

private def bpSupport : List (Fin 177) :=
  bpBlockList 2 (by decide) ++ bpBlockList 38 (by decide) ++ bpBlockList 74 (by decide)

private theorem wStar_eq_zero_or_one (v : Fin 177) : wStar v = 0 ∨ wStar v = 1 := by
  unfold wStar; dsimp only; split <;> simp

private theorem margin_mul_wStar_eq (u v : Fin 177) :
    margin T177 u v * Int.ofNat (wStar v) =
    if wStar v == 1 then margin T177 u v else 0 := by
  rcases wStar_eq_zero_or_one v with h | h <;> simp [h]

private theorem filter_bpSupport_eq :
    (List.finRange 177).filter (fun v => wStar v == 1) = bpSupport := by
  have hEq : (((List.finRange 177).filter (fun v => wStar v == 1)).map Fin.val) =
             (bpSupport.map Fin.val) := by
    decide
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

private theorem sum_filter_ite {α : Type} (l : List α) (p : α → Bool) (f : α → Int) :
    (l.map fun x => if p x then f x else 0).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.filter_cons, List.sum_cons]
    cases p hd <;> simp [ih]

private theorem payoff_wStar_eq_bpSupport (u : Fin 177) :
    payoff T177 wStar u = (bpSupport.map fun v => margin T177 u v).sum := by
  unfold payoff
  have h1 : ((List.finRange 177).map fun v => margin T177 u v * Int.ofNat (wStar v)) =
            ((List.finRange 177).map fun v => if wStar v == 1 then margin T177 u v else 0) := by
    apply List.map_congr_left; intro v _; exact margin_mul_wStar_eq u v
  rw [h1, sum_filter_ite, filter_bpSupport_eq]

/-- Internal BG36 payoff of vertex `a : Fin 36` against the 9 vertices `Delta^0 = {0..8}`. -/
private def bgPayoff9 (a : Fin 36) : Int :=
  ((List.finRange 9).map fun k => margin BG36 a ⟨k.val, by omega⟩).sum

private theorem bgPayoff9_zero_of_lt (a : Fin 36) (ha : a.val < 9) : bgPayoff9 a = 0 := by
  revert a ha; decide

private theorem bgPayoff9_neg_of_ge (a : Fin 36) (ha : 9 ≤ a.val) : bgPayoff9 a < 0 := by
  revert a ha; decide

private theorem margin_T177_of_ne_block (u v : Fin 177) (h : blockOf u ≠ blockOf v) :
    margin T177 u v = margin Q11 (blockOf u) (blockOf v) := by
  simp only [margin, T177_modular u v h, T177_modular v u (Ne.symm h)]

private theorem blockOf_bpBlockList2 (k : Fin 9) :
    blockOf ⟨2 + k.val, by omega⟩ = ⟨2, by decide⟩ := by
  revert k; decide

private theorem blockOf_bpBlockList38 (k : Fin 9) :
    blockOf ⟨38 + k.val, by omega⟩ = ⟨3, by decide⟩ := by
  revert k; decide

private theorem blockOf_bpBlockList74 (k : Fin 9) :
    blockOf ⟨74 + k.val, by omega⟩ = ⟨4, by decide⟩ := by
  revert k; decide

private theorem sum_bpBlock_ne (u : Fin 177) (off : Nat) (h : off + 9 ≤ 177) (b : Fin 11)
    (hblk : ∀ k : Fin 9, blockOf ⟨off + k.val, by omega⟩ = b)
    (hne : blockOf u ≠ b) :
    ((bpBlockList off h).map fun v => margin T177 u v).sum = 9 * margin Q11 (blockOf u) b := by
  unfold bpBlockList
  rw [List.map_map]
  have hcongr : ((List.finRange 9).map ((fun v => margin T177 u v) ∘ fun k => ⟨off + k.val, by omega⟩)) =
                ((List.finRange 9).map fun _ => margin Q11 (blockOf u) b) := by
    apply List.map_congr_left; intro k _
    simp only [Function.comp_apply]
    have hne' : blockOf u ≠ blockOf ⟨off + k.val, by omega⟩ := by rw [hblk k]; exact hne
    rw [margin_T177_of_ne_block u _ hne', hblk k]
  rw [hcongr]
  have h9 : ∀ c : Int, ((List.finRange 9).map fun _ => c).sum = 9 * c := by
    intro c
    have hfr : List.finRange 9 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
      ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩] := by decide
    rw [hfr]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  exact h9 _

private theorem localIdx_lt_36_of_bg (u : Fin 177) (b : Fin 11)
    (hb : b.val = 2 ∨ b.val = 3 ∨ b.val = 4) (hu : blockOf u = b) : localIdx u < 36 := by
  have hlt := localIdx_lt u
  rw [hu] at hlt
  have hw36 : w11 b = 36 := by
    rcases b with ⟨bv, _⟩
    dsimp only at hb
    rcases hb with rfl | rfl | rfl <;> rfl
  omega

private theorem margin_T177_same_bg (u : Fin 177) (off : Nat) (h : off + 9 ≤ 177) (b : Fin 11)
    (hb : b.val = 2 ∨ b.val = 3 ∨ b.val = 4)
    (hoff : offsetOf b = off)
    (hu : blockOf u = b)
    (hblk : ∀ k : Fin 9, blockOf ⟨off + k.val, by omega⟩ = b)
    (k : Fin 9) :
    margin T177 u ⟨off + k.val, by omega⟩ =
    margin BG36 ⟨localIdx u, localIdx_lt_36_of_bg u b hb hu⟩ ⟨k.val, by omega⟩ := by
  have hbg_cond : (b.val == 2 || b.val == 3 || b.val == 4) = true := by
    rcases hb with h2 | h3 | h4
    · simp [h2]
    · simp [h3]
    · simp [h4]
  have hlk : localIdx ⟨off + k.val, by omega⟩ = k.val := by
    unfold localIdx; rw [hblk k, hoff]; dsimp only; omega
  have hlu : localIdx u < 36 := localIdx_lt_36_of_bg u b hb hu
  have hk36 : k.val < 36 := by omega
  have hbeats1 : T177.beats u ⟨off + k.val, by omega⟩ = BG36.beats ⟨localIdx u, hlu⟩ ⟨k.val, hk36⟩ := by
    simp only [T177, t177Beats, hu, hblk k, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      modBeats, hbg_cond, hlu, hlk, hk36, ↓reduceDIte, BG36]
  have hbeats2 : T177.beats ⟨off + k.val, by omega⟩ u = BG36.beats ⟨k.val, hk36⟩ ⟨localIdx u, hlu⟩ := by
    simp only [T177, t177Beats, hu, hblk k, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      modBeats, hbg_cond, hlu, hlk, hk36, ↓reduceDIte, BG36]
  simp only [margin, hbeats1, hbeats2]

private theorem sum_bpBlock_same (u : Fin 177) (off : Nat) (h : off + 9 ≤ 177) (b : Fin 11)
    (hb : b.val = 2 ∨ b.val = 3 ∨ b.val = 4) (hoff : offsetOf b = off)
    (hu : blockOf u = b) (hblk : ∀ k : Fin 9, blockOf ⟨off + k.val, by omega⟩ = b) :
    ((bpBlockList off h).map fun v => margin T177 u v).sum =
    bgPayoff9 ⟨localIdx u, localIdx_lt_36_of_bg u b hb hu⟩ := by
  unfold bpBlockList bgPayoff9
  rw [List.map_map]
  congr 1; apply List.map_congr_left; intro k _
  simp only [Function.comp_apply]
  exact margin_T177_same_bg u off h b hb hoff hu hblk k

private theorem q11_non_bp_payoff_neg (b : Fin 11)
    (hnb : b ≠ ⟨2, by decide⟩ ∧ b ≠ ⟨3, by decide⟩ ∧ b ≠ ⟨4, by decide⟩) :
    margin Q11 b ⟨2, by decide⟩ + margin Q11 b ⟨3, by decide⟩ + margin Q11 b ⟨4, by decide⟩ < 0 := by
  revert b hnb; decide

private theorem q11_bp_cycle :
    margin Q11 ⟨2, by decide⟩ ⟨3, by decide⟩ + margin Q11 ⟨2, by decide⟩ ⟨4, by decide⟩ = 0 ∧
    margin Q11 ⟨3, by decide⟩ ⟨2, by decide⟩ + margin Q11 ⟨3, by decide⟩ ⟨4, by decide⟩ = 0 ∧
    margin Q11 ⟨4, by decide⟩ ⟨2, by decide⟩ + margin Q11 ⟨4, by decide⟩ ⟨3, by decide⟩ = 0 := by
  decide

theorem payoff_wStar_spec (u : Fin 177) :
    (wStar u = 1 → payoff T177 wStar u = 0) ∧
    (wStar u = 0 → payoff T177 wStar u < 0) := by
  rw [payoff_wStar_eq_bpSupport]
  unfold bpSupport
  simp only [List.map_append, List.sum_append]
  have hcyc := q11_bp_cycle
  by_cases h2 : blockOf u = ⟨2, by decide⟩
  · have s2 := sum_bpBlock_same u 2 (by decide) ⟨2, by decide⟩ (Or.inl rfl) rfl h2 blockOf_bpBlockList2
    have s3 := sum_bpBlock_ne u 38 (by decide) ⟨3, by decide⟩ blockOf_bpBlockList38 (by rw [h2]; decide)
    have s4 := sum_bpBlock_ne u 74 (by decide) ⟨4, by decide⟩ blockOf_bpBlockList74 (by rw [h2]; decide)
    rw [s2, s3, s4, h2]
    have h0 : 9 * margin Q11 ⟨2, by decide⟩ ⟨3, by decide⟩ + 9 * margin Q11 ⟨2, by decide⟩ ⟨4, by decide⟩ = 0 := by omega
    unfold wStar; rw [h2]; simp only [beq_self_eq_true, Bool.true_or, Bool.true_and]
    by_cases hl : localIdx u < 9
    · simp only [hl, decide_true, ↓reduceIte]
      exact ⟨fun _ => by rw [bgPayoff9_zero_of_lt _ hl]; omega, fun h => absurd h (by decide)⟩
    · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun h => absurd h (by decide), fun _ => by have := bgPayoff9_neg_of_ge ⟨localIdx u, localIdx_lt_36_of_bg u ⟨2, by decide⟩ (Or.inl rfl) h2⟩ (by dsimp only; omega); omega⟩
  · by_cases h3 : blockOf u = ⟨3, by decide⟩
    · have s2 := sum_bpBlock_ne u 2 (by decide) ⟨2, by decide⟩ blockOf_bpBlockList2 (by rw [h3]; decide)
      have s3 := sum_bpBlock_same u 38 (by decide) ⟨3, by decide⟩ (Or.inr (Or.inl rfl)) rfl h3 blockOf_bpBlockList38
      have s4 := sum_bpBlock_ne u 74 (by decide) ⟨4, by decide⟩ blockOf_bpBlockList74 (by rw [h3]; decide)
      rw [s2, s3, s4, h3]
      have h0 : 9 * margin Q11 ⟨3, by decide⟩ ⟨2, by decide⟩ + 9 * margin Q11 ⟨3, by decide⟩ ⟨4, by decide⟩ = 0 := by omega
      unfold wStar; rw [h3]; simp only [beq_self_eq_true, Bool.or_true, Bool.true_or, Bool.true_and]
      by_cases hl : localIdx u < 9
      · simp only [hl, decide_true, ↓reduceIte]
        exact ⟨fun _ => by rw [bgPayoff9_zero_of_lt _ hl]; omega, fun h => absurd h (by decide)⟩
      · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun h => absurd h (by decide), fun _ => by have := bgPayoff9_neg_of_ge ⟨localIdx u, localIdx_lt_36_of_bg u ⟨3, by decide⟩ (Or.inr (Or.inl rfl)) h3⟩ (by dsimp only; omega); omega⟩
    · by_cases h4 : blockOf u = ⟨4, by decide⟩
      · have s2 := sum_bpBlock_ne u 2 (by decide) ⟨2, by decide⟩ blockOf_bpBlockList2 (by rw [h4]; decide)
        have s3 := sum_bpBlock_ne u 38 (by decide) ⟨3, by decide⟩ blockOf_bpBlockList38 (by rw [h4]; decide)
        have s4 := sum_bpBlock_same u 74 (by decide) ⟨4, by decide⟩ (Or.inr (Or.inr rfl)) rfl h4 blockOf_bpBlockList74
        rw [s2, s3, s4, h4]
        have h0 : 9 * margin Q11 ⟨4, by decide⟩ ⟨2, by decide⟩ + 9 * margin Q11 ⟨4, by decide⟩ ⟨3, by decide⟩ = 0 := by omega
        unfold wStar; rw [h4]; simp only [beq_self_eq_true, Bool.or_true, Bool.true_and]
        by_cases hl : localIdx u < 9
        · simp only [hl, decide_true, ↓reduceIte]
          exact ⟨fun _ => by rw [bgPayoff9_zero_of_lt _ hl]; omega, fun h => absurd h (by decide)⟩
        · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun h => absurd h (by decide), fun _ => by have := bgPayoff9_neg_of_ge ⟨localIdx u, localIdx_lt_36_of_bg u ⟨4, by decide⟩ (Or.inr (Or.inr rfl)) h4⟩ (by dsimp only; omega); omega⟩
      · have s2 := sum_bpBlock_ne u 2 (by decide) ⟨2, by decide⟩ blockOf_bpBlockList2 h2
        have s3 := sum_bpBlock_ne u 38 (by decide) ⟨3, by decide⟩ blockOf_bpBlockList38 h3
        have s4 := sum_bpBlock_ne u 74 (by decide) ⟨4, by decide⟩ blockOf_bpBlockList74 h4
        rw [s2, s3, s4]
        have hneg := q11_non_bp_payoff_neg (blockOf u) ⟨h2, h3, h4⟩
        have hwf : wStar u = 0 := by
          unfold wStar
          have h2' : ((blockOf u).val == 2) = false := beq_false_of_ne (fun h => h2 (Fin.ext h))
          have h3' : ((blockOf u).val == 3) = false := beq_false_of_ne (fun h => h3 (Fin.ext h))
          have h4' : ((blockOf u).val == 4) = false := beq_false_of_ne (fun h => h4 (Fin.ext h))
          simp [h2', h3', h4']
        rw [hwf]
        exact ⟨fun h => absurd h (by decide), fun _ => by omega⟩

theorem wStar_isNash : IsNashWeight T177 wStar := by
  refine ⟨⟨⟨2, by decide⟩, by decide⟩, fun u => ?_⟩
  have h := payoff_wStar_spec u
  rcases wStar_eq_zero_or_one u with h0 | h1
  · have := h.2 h0; omega
  · have := h.1 h1; omega

/-- Exact characterization of `BP(T177)`: `v ∈ BP(T177) ↔ wStar v = 1`. -/
theorem bipartisan_iff (v : Fin 177) : InBipartisan T177 v ↔ wStar v = 1 := by
  constructor
  · intro ⟨w, hw, hpos⟩
    rcases wStar_eq_zero_or_one v with h0 | h1
    · have hneg := (payoff_wStar_spec v).2 h0
      have hz := nash_zero_of_neg_payoff T177 wStar w wStar_isNash hw v hneg
      omega
    · exact h1
  · intro h1
    exact ⟨wStar, wStar_isNash, by omega⟩

theorem bipartisan_nonempty : ∃ v : Fin 177, InBipartisan T177 v :=
  ⟨⟨2, by decide⟩, (bipartisan_iff ⟨2, by decide⟩).mpr (by decide)⟩

theorem not_bipartisan_zero : ¬ InBipartisan T177 ⟨0, by decide⟩ := by
  rw [bipartisan_iff]; decide

theorem not_bipartisan_one : ¬ InBipartisan T177 ⟨1, by decide⟩ := by
  rw [bipartisan_iff]; decide

end FourWayDisjoint
