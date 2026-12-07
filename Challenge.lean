module

@[expose] public section

/-!
# Challenge Statement: Order-177 Tournament with Mutually Disjoint Banks, Slater, Copeland, and Bipartisan Sets

Self-contained trusted surface (Lean core only, no custom imports).
All definitions follow the standard Social Choice formulations (Moulin 1986; Banks 1985;
Laffond & Laslier 1991; Fisher & Ryan 1992; Laffond, Laslier & Le Breton 1993;
Laslier 1997; Brandt, Brill & Harrenstein 2016; Brandt & Grundbacher 2025).
-/

namespace FourWayDisjoint

/-- A tournament on `n` vertices (`Fin n`): an irreflexive, asymmetric, complete binary relation.
    `beats u v = true` means `u` dominates (beats) `v`. -/
structure Tournament (n : Nat) where
  beats : Fin n → Fin n → Bool
  irrefl : ∀ v : Fin n, beats v v = false
  complete_asym : ∀ u v : Fin n, u ≠ v → beats u v = !beats v u

/-- Out-degree (Copeland score) of vertex `v`: number of vertices beaten by `v`. -/
def outDegree {n : Nat} (T : Tournament n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => T.beats v u)).length

/-- The Copeland set: vertices maximizing out-degree in `T`. -/
def InCopeland {n : Nat} (T : Tournament n) (v : Fin n) : Prop :=
  ∀ u : Fin n, outDegree T u ≤ outDegree T v

/-- A subset `S : Fin n → Bool` of vertices is transitive in `T` if `beats` is transitive on `S`. -/
def IsTransitiveSubset {n : Nat} (T : Tournament n) (S : Fin n → Bool) : Prop :=
  ∀ a b c : Fin n, S a = true → S b = true → S c = true →
    T.beats a b = true → T.beats b c = true → T.beats a c = true

/-- `v` is the top (maximum) vertex of subset `S`: `v ∈ S` and `v` beats every other vertex in `S`. -/
def IsTopOf {n : Nat} (T : Tournament n) (S : Fin n → Bool) (v : Fin n) : Prop :=
  S v = true ∧ ∀ u : Fin n, S u = true → u ≠ v → T.beats v u = true

/-- `S` is an inclusion-maximal transitive subtournament of `T`. -/
def IsMaximalTransitive {n : Nat} (T : Tournament n) (S : Fin n → Bool) : Prop :=
  IsTransitiveSubset T S ∧
  ∀ S' : Fin n → Bool, IsTransitiveSubset T S' →
    (∀ x : Fin n, S x = true → S' x = true) →
    (∀ x : Fin n, S' x = true → S x = true)

/-- The Banks set: vertices that are the top element of some inclusion-maximal
    transitive subtournament of `T`. -/
def InBanks {n : Nat} (T : Tournament n) (v : Fin n) : Prop :=
  ∃ S : Fin n → Bool, IsMaximalTransitive T S ∧ IsTopOf T S v

/-- A strict linear ordering of `Fin n`, represented by an injective rank function `pos : Fin n → Fin n`
    mapping each vertex to its position `0` (first / top) through `n - 1` (last / bottom). -/
structure LinearOrder (n : Nat) where
  pos : Fin n → Fin n
  inj : ∀ u v : Fin n, pos u = pos v → u = v

/-- Number of upsets (reversals) of a linear ordering `ord` with respect to `T`:
    ordered pairs `(u, v)` where `u` precedes `v` (`ord.pos u < ord.pos v`) yet `v` beats `u`. -/
def upsets {n : Nat} (T : Tournament n) (ord : LinearOrder n) : Nat :=
  ((List.finRange n).flatMap fun u =>
    (List.finRange n).filter fun v => decide (ord.pos u < ord.pos v) && T.beats v u).length

/-- The Slater set: vertices that appear first (`ord.pos v = 0`) in some linear ordering
    minimizing the number of upsets. -/
def InSlater {n : Nat} (T : Tournament n) (hn : 0 < n) (v : Fin n) : Prop :=
  ∃ ord : LinearOrder n, ord.pos v = ⟨0, hn⟩ ∧
    ∀ ord' : LinearOrder n, upsets T ord ≤ upsets T ord'

/-- Skew-symmetric tournament game payoff `M(u, v) ∈ {-1, 0, 1}`:
    `+1` if `u` beats `v`, `-1` if `v` beats `u`, and `0` if `u = v`. -/
def margin {n : Nat} (T : Tournament n) (u v : Fin n) : Int :=
  if T.beats u v then 1 else if T.beats v u then -1 else 0

/-- Net payoff `(M w)_u = ∑_v M(u, v) * w(v)` of pure strategy `u` against
    unnormalized nonnegative integer weights `w`. -/
def payoff {n : Nat} (T : Tournament n) (w : Fin n → Nat) (u : Fin n) : Int :=
  ((List.finRange n).map fun v => margin T u v * Int.ofNat (w v)).sum

/-- `w` is an unnormalized optimal mixed strategy (Nash equilibrium) of the symmetric
    zero-sum tournament game `T`: `w` has positive total weight and every pure strategy `u`
    has non-positive expected payoff against `w`. (Every finite tournament game has a unique
    Nash equilibrium, which is rational; Fisher & Ryan 1992; Laffond, Laslier & Le Breton 1993.) -/
def IsNashWeight {n : Nat} (T : Tournament n) (w : Fin n → Nat) : Prop :=
  (∃ u : Fin n, 0 < w u) ∧ ∀ u : Fin n, payoff T w u ≤ 0

/-- The Bipartisan set `BP(T)`: vertices receiving positive weight in an optimal mixed
    strategy of the tournament game `T`. -/
def InBipartisan {n : Nat} (T : Tournament n) (v : Fin n) : Prop :=
  ∃ w : Fin n → Nat, IsNashWeight T w ∧ 0 < w v

/-- Existence of a strict tournament of order 177 whose Banks set, Slater set, Copeland set,
    and Bipartisan set are all nonempty and mutually pairwise disjoint. -/
theorem exists_four_way_disjoint_tournament_order_177 :
    ∃ T : Tournament 177,
      (∃ v : Fin 177, InBanks T v) ∧
      (∃ v : Fin 177, InSlater T (Nat.zero_lt_succ 176) v) ∧
      (∃ v : Fin 177, InCopeland T v) ∧
      (∃ v : Fin 177, InBipartisan T v) ∧
      (∀ v : Fin 177, InBanks T v → ¬ InSlater T (Nat.zero_lt_succ 176) v) ∧
      (∀ v : Fin 177, InBanks T v → ¬ InCopeland T v) ∧
      (∀ v : Fin 177, InBanks T v → ¬ InBipartisan T v) ∧
      (∀ v : Fin 177, InSlater T (Nat.zero_lt_succ 176) v → ¬ InCopeland T v) ∧
      (∀ v : Fin 177, InSlater T (Nat.zero_lt_succ 176) v → ¬ InBipartisan T v) ∧
      (∀ v : Fin 177, InCopeland T v → ¬ InBipartisan T v) := by
  sorry

end FourWayDisjoint
