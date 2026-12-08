import DistLapBrouwer.KyFan
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Exact Graph Distances, Transmissions, and Wiener Indices

We prove a general characterization of shortest-path graph distances (`dist_eq_of_lipschitz_and_step`)
and apply it to establish exact closed-form distances, connectivity, non-path / non-tree witnesses,
vertex transmissions, and Wiener indices for four explicit families of simple graphs on `Fin n`:

1. `pathGraph n` (`P_n`, for `n ≥ 1`),
2. `broomGraph n` (`B_n`, non-path trees with a degree-3 vertex, for `n ≥ 4`),
3. `lollipopGraph n` (`L_n = L(K_3, P_{n-3})`, unicyclic graphs containing a triangle, for `n ≥ 4`),
4. `doubleStar22` (`DS(2, 2)`, the 6-vertex diameter-3 non-path tree).
-/

open scoped BigOperators

namespace DistLapBrouwer

section GeneralDistance

variable {V : Type*}

/-- Any 1-Lipschitz function `d : V → V → ℕ` vanishing on the diagonal lower-bounds walk lengths. -/
lemma lipschitz_le_walk_length (G : SimpleGraph V) (d : V → V → ℕ)
    (hdiag : ∀ u, d u u = 0)
    (hlip : ∀ u v w, G.Adj u v → d u w ≤ d v w + 1)
    {u w : V} (p : G.Walk u w) : d u w ≤ p.length := by
  induction p with
  | nil => simp [hdiag]
  | @cons a b c hab p ih =>
    have h1 := hlip a b c hab
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Existence of a 1-step-closer neighbor implies a walk of exact length `d u v`. -/
lemma exists_walk_of_step (G : SimpleGraph V) (d : V → V → ℕ)
    (hzero : ∀ u v, d u v = 0 → u = v)
    (hstep : ∀ u v, 0 < d u v → ∃ u', G.Adj u u' ∧ d u' v + 1 = d u v) :
    ∀ k u v, d u v = k → ∃ p : G.Walk u v, p.length = k := by
  intro k
  induction k with
  | zero =>
    intro u v h
    obtain rfl := hzero u v h
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ k ih =>
    intro u v h
    obtain ⟨u', hadj, hu'⟩ := hstep u v (by omega)
    obtain ⟨p, hp⟩ := ih u' v (by omega)
    exact ⟨SimpleGraph.Walk.cons hadj p, by simp [hp]⟩

/-- Master characterization of `SimpleGraph.dist` and `SimpleGraph.Connected` via 1-Lipschitz and
1-step-closer properties. -/
theorem dist_eq_of_lipschitz_and_step (G : SimpleGraph V) (d : V → V → ℕ)
    (hdiag : ∀ u, d u u = 0)
    (hzero : ∀ u v, d u v = 0 → u = v)
    (hlip : ∀ u v w, G.Adj u v → d u w ≤ d v w + 1)
    (hstep : ∀ u v, 0 < d u v → ∃ u', G.Adj u u' ∧ d u' v + 1 = d u v) :
    (∀ u v, G.Reachable u v) ∧ (∀ u v, G.dist u v = d u v) := by
  have hreach : ∀ u v, G.Reachable u v := fun u v => by
    obtain ⟨p, _⟩ := exists_walk_of_step G d hzero hstep (d u v) u v rfl
    exact ⟨p⟩
  refine ⟨hreach, fun u v => le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := exists_walk_of_step G d hzero hstep (d u v) u v rfl
    calc G.dist u v ≤ p.length := SimpleGraph.dist_le p
      _ = d u v := hp
  · obtain ⟨p, hp⟩ := (hreach u v).exists_walk_length_eq_dist
    calc d u v ≤ p.length := lipschitz_le_walk_length G d hdiag hlip p
      _ = G.dist u v := hp

end GeneralDistance

section ArithmeticSums

/-- `2 * ∑_{i=0}^{m-1} i = m * (m - 1)`. -/
lemma two_mul_sum_range (m : ℕ) :
    2 * (∑ i ∈ Finset.range m, i) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

/-- `6 * ∑_{i=0}^{m-1} i^2 = m * (m - 1) * (2 * m - 1)`. -/
lemma six_mul_sum_range_sq (m : ℕ) :
    6 * (∑ i ∈ Finset.range m, i ^ 2) = m * (m - 1) * (2 * m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases m with
    | zero => simp
    | succ k =>
      have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have h2 : 2 * (k + 1 + 1) - 1 = 2 * k + 3 := by omega
      simp only [Nat.add_sub_cancel, h1, h2]
      ring

/-- `2 * ∑_{j : Fin n} |i - j| = i*(i+1) + (n - 1 - i)*(n - i)`. -/
lemma two_mul_sum_natAbs_fin (n : ℕ) (i : Fin n) :
    2 * (∑ j : Fin n, Int.natAbs ((i.val : ℤ) - j.val)) =
      i.val * (i.val + 1) + (n - 1 - i.val) * (n - i.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => Int.natAbs ((i.val : ℤ) - j))]
  have hi_le : i.val ≤ n := le_of_lt i.isLt
  have hsplit : Finset.range n = Finset.range i.val ∪ Finset.Ico i.val n := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range i.val) (Finset.Ico i.val n) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
    omega
  rw [hsplit, Finset.sum_union hdisj, mul_add]
  have hleft : 2 * (∑ x ∈ Finset.range i.val, Int.natAbs ((i.val : ℤ) - x)) =
      i.val * (i.val + 1) := by
    have hrew : ∑ x ∈ Finset.range i.val, Int.natAbs ((i.val : ℤ) - x) =
        ∑ x ∈ Finset.range i.val, (i.val - x) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxlt : x < i.val := Finset.mem_range.mp hx
      omega
    rw [hrew]
    have hbij : ∑ x ∈ Finset.range i.val, (i.val - x) =
        ∑ y ∈ Finset.range i.val, (y + 1) := by
      refine Finset.sum_bij (fun x _ => i.val - 1 - x) ?_ ?_ ?_ ?_
      · intro x hx
        have := Finset.mem_range.mp hx
        exact Finset.mem_range.mpr (by omega)
      · intro x₁ hx₁ x₂ hx₂ h
        have := Finset.mem_range.mp hx₁
        have := Finset.mem_range.mp hx₂
        omega
      · intro y hy
        have := Finset.mem_range.mp hy
        exact ⟨i.val - 1 - y, Finset.mem_range.mpr (by omega), by omega⟩
      · intro x hx
        have := Finset.mem_range.mp hx
        omega
    rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      mul_add, two_mul_sum_range]
    cases h : i.val with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring
  have hright : 2 * (∑ x ∈ Finset.Ico i.val n, Int.natAbs ((i.val : ℤ) - x)) =
      (n - 1 - i.val) * (n - i.val) := by
    have hbij : ∑ x ∈ Finset.Ico i.val n, Int.natAbs ((i.val : ℤ) - x) =
        ∑ d ∈ Finset.range (n - i.val), d := by
      refine Finset.sum_bij (fun x _ => x - i.val) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_Ico] at hx
        exact Finset.mem_range.mpr (by omega)
      · intro x₁ hx₁ x₂ hx₂ h
        simp only [Finset.mem_Ico] at hx₁ hx₂
        omega
      · intro d hd
        have := Finset.mem_range.mp hd
        exact ⟨i.val + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro x hx
        simp only [Finset.mem_Ico] at hx
        omega
    rw [hbij, two_mul_sum_range]
    have hsub : n - i.val - 1 = n - 1 - i.val := by omega
    rw [hsub, mul_comm]
  rw [hleft, hright]

lemma two_dvd_mul_succ (k : ℕ) : 2 ∣ k * (k + 1) := by
  rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t * (k + 1), by rw [ht]; ring⟩
  · exact ⟨k * (t + 1), by rw [ht]; ring⟩

end ArithmeticSums

/-! ## 1. Path Graphs `P_n` -/

section PathGraph

/-- The path graph `P_n` on `Fin n` with edges `i ~ (i + 1)`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

lemma pathGraph_dist_and_reach (n : ℕ) :
    (∀ u v : Fin n, (pathGraph n).Reachable u v) ∧
    (∀ u v : Fin n, (pathGraph n).dist u v = Int.natAbs ((u.val : ℤ) - v.val)) := by
  refine dist_eq_of_lipschitz_and_step (pathGraph n)
    (fun u v => Int.natAbs ((u.val : ℤ) - v.val)) ?_ ?_ ?_ ?_
  · intro u; simp
  · intro u v h; exact Fin.ext (by omega)
  · intro u v w huv
    change u.val + 1 = v.val ∨ v.val + 1 = u.val at huv
    omega
  · intro u v hpos
    by_cases hlt : u.val < v.val
    · refine ⟨⟨u.val + 1, by omega⟩, Or.inl rfl, ?_⟩
      dsimp only; omega
    · refine ⟨⟨u.val - 1, by omega⟩, Or.inr (by dsimp only; omega), ?_⟩
      dsimp only; omega

lemma pathGraph_connected {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).Connected :=
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  SimpleGraph.Connected.mk (pathGraph_dist_and_reach n).1

lemma pathGraph_dist (n : ℕ) (u v : Fin n) :
    (pathGraph n).dist u v = Int.natAbs ((u.val : ℤ) - v.val) :=
  (pathGraph_dist_and_reach n).2 u v

lemma two_mul_pathGraph_transmission (n : ℕ) (i : Fin n) :
    2 * transmission (pathGraph n) i =
      i.val * (i.val + 1) + (n - 1 - i.val) * (n - i.val) := by
  unfold transmission
  simp_rw [pathGraph_dist]
  exact two_mul_sum_natAbs_fin n i

/-- Closed form for the Wiener index of `P_n`: `6 * W(P_n) = (n - 1) * n * (n + 1)`. -/
lemma six_mul_pathGraph_wienerIndex (n : ℕ) :
    6 * wienerIndex (pathGraph n) = (n - 1) * n * (n + 1) := by
  have h2W := two_mul_wienerIndex (pathGraph n)
  have h6 : 6 * wienerIndex (pathGraph n) = 3 * twiceWienerIndex (pathGraph n) := by omega
  rw [h6]
  have htwice : 2 * twiceWienerIndex (pathGraph n) =
      ∑ i ∈ Finset.range n, (i * (i + 1) + (n - 1 - i) * (n - i)) := by
    unfold twiceWienerIndex
    rw [Finset.mul_sum]
    simp_rw [two_mul_pathGraph_transmission]
    exact Fin.sum_univ_eq_sum_range (fun i => i * (i + 1) + (n - 1 - i) * (n - i)) n
  have hsym_sum : ∑ i ∈ Finset.range n, (n - 1 - i) * (n - i) =
      ∑ i ∈ Finset.range n, i * (i + 1) := by
    refine Finset.sum_bij (fun i _ => n - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi
      have := Finset.mem_range.mp hi
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h
      have := Finset.mem_range.mp hi₁
      have := Finset.mem_range.mp hi₂
      omega
    · intro j hj
      have := Finset.mem_range.mp hj
      exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      have := Finset.mem_range.mp hi
      have : n - i = (n - 1 - i) + 1 := by omega
      rw [this]
  have hstep : ∑ i ∈ Finset.range n, (i * (i + 1) + (n - 1 - i) * (n - i)) =
      2 * ∑ i ∈ Finset.range n, i * (i + 1) := by
    rw [Finset.sum_add_distrib, hsym_sum, two_mul]
  have hsum_ii : 3 * ∑ i ∈ Finset.range n, i * (i + 1) = (n - 1) * n * (n + 1) := by
    have h6sq := six_mul_sum_range_sq n
    have h2lin := two_mul_sum_range n
    have hexp : ∑ i ∈ Finset.range n, i * (i + 1) =
        (∑ i ∈ Finset.range n, i ^ 2) + (∑ i ∈ Finset.range n, i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at h6sq h2lin ⊢
      have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h2m] at h6sq
      nlinarith
  omega

end PathGraph

/-! ## 2. Broom Graphs `B_n` (Non-Path Trees, `n ≥ 4`) -/

section BroomGraph

/-- The broom tree `B_n` on `Fin n` (`n ≥ 4`): path `0 - 1 - ... - (n - 2)` plus a pendant leaf
`n - 1` attached to vertex `1`. -/
def broomGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    (i.val < n - 1 ∧ j.val < n - 1 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) ∨
    (i.val = n - 1 ∧ j.val = 1 ∧ i ≠ j) ∨
    (j.val = n - 1 ∧ i.val = 1 ∧ i ≠ j)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inr ⟨h1, h2, h3.symm⟩)
    · exact Or.inr (Or.inl ⟨h1, h2, h3.symm⟩)⟩
  loopless := ⟨fun i h => by
    rcases h with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩
    · omega
    · exact h3 rfl
    · exact h3 rfl⟩

/-- Closed-form distance formula for `broomGraph n`. -/
def broomDistFun (n : ℕ) (u v : Fin n) : ℕ :=
  if u.val = n - 1 then
    if v.val = n - 1 then 0 else if v.val = 0 then 2 else v.val
  else if v.val = n - 1 then
    if u.val = 0 then 2 else u.val
  else
    Int.natAbs ((u.val : ℤ) - v.val)

lemma broomGraph_dist_and_reach {n : ℕ} (hn : 4 ≤ n) :
    (∀ u v : Fin n, (broomGraph n).Reachable u v) ∧
    (∀ u v : Fin n, (broomGraph n).dist u v = broomDistFun n u v) := by
  refine dist_eq_of_lipschitz_and_step (broomGraph n) (broomDistFun n) ?_ ?_ ?_ ?_
  · intro u
    unfold broomDistFun
    split_ifs <;> omega
  · intro u v h
    unfold broomDistFun at h
    apply Fin.ext
    split_ifs at h <;> omega
  · intro u v w huv
    change (u.val < n - 1 ∧ v.val < n - 1 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
      (u.val = n - 1 ∧ v.val = 1 ∧ u ≠ v) ∨ (v.val = n - 1 ∧ u.val = 1 ∧ u ≠ v) at huv
    unfold broomDistFun
    split_ifs <;> omega
  · intro u v hpos
    have hu_lt : u.val < n := u.isLt
    have hv_lt : v.val < n := v.isLt
    unfold broomDistFun at hpos ⊢
    by_cases hu : u.val = n - 1
    · rw [if_pos hu] at hpos
      refine ⟨⟨1, by omega⟩, Or.inr (Or.inl ⟨hu, rfl, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩), ?_⟩
      dsimp only
      split_ifs at hpos ⊢ <;> omega
    · rw [if_neg hu] at hpos
      by_cases hv : v.val = n - 1
      · rw [if_pos hv] at hpos
        by_cases hu1 : u.val = 1
        · refine ⟨⟨n - 1, by omega⟩, Or.inr (Or.inr ⟨rfl, hu1, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩), ?_⟩
          dsimp only; split_ifs at hpos ⊢ <;> omega
        · by_cases hu0 : u.val = 0
          · refine ⟨⟨1, by omega⟩, Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inl (by dsimp; omega)⟩, ?_⟩
            dsimp only; split_ifs at hpos ⊢ <;> omega
          · refine ⟨⟨u.val - 1, by omega⟩, Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inr (by dsimp; omega)⟩, ?_⟩
            dsimp only; split_ifs at hpos ⊢ <;> omega
      · rw [if_neg hv] at hpos
        by_cases hlt : u.val < v.val
        · refine ⟨⟨u.val + 1, by omega⟩, Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inl rfl⟩, ?_⟩
          dsimp only; split_ifs <;> omega
        · refine ⟨⟨u.val - 1, by omega⟩, Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inr (by dsimp; omega)⟩, ?_⟩
          dsimp only; split_ifs <;> omega

lemma broomGraph_connected {n : ℕ} (hn : 4 ≤ n) : (broomGraph n).Connected :=
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  SimpleGraph.Connected.mk (broomGraph_dist_and_reach hn).1

lemma broomGraph_dist {n : ℕ} (hn : 4 ≤ n) (u v : Fin n) :
    (broomGraph n).dist u v = broomDistFun n u v :=
  (broomGraph_dist_and_reach hn).2 u v

/-- `broomGraph n` (`n ≥ 4`) has a vertex of degree at least `3` (`1` is adjacent to `0`, `2`, and
`n - 1`), so it is NOT a path graph. -/
lemma broomGraph_exists_three_neighbors {n : ℕ} (hn : 4 ≤ n) :
    ∃ v a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (broomGraph n).Adj v a ∧ (broomGraph n).Adj v b ∧ (broomGraph n).Adj v c := by
  refine ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨n - 1, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg Fin.val h; dsimp at this; omega
  · intro h; have := congrArg Fin.val h; dsimp at this; omega
  · intro h; have := congrArg Fin.val h; dsimp at this; omega
  · exact Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inr rfl⟩
  · exact Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inl rfl⟩
  · exact Or.inr (Or.inr ⟨rfl, rfl, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩)

/-- Exact transmissions of vertices of `broomGraph n` (`n ≥ 4`). -/
lemma two_mul_broomGraph_transmission_last {n : ℕ} (hn : 4 ≤ n) :
    2 * transmission (broomGraph n) ⟨n - 1, by omega⟩ = (n - 2) * (n - 1) + 4 := by
  unfold transmission
  simp_rw [broomGraph_dist hn, broomDistFun]
  simp only [↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    if j = n - 1 then 0 else if j = 0 then 2 else j)]
  rw [show Finset.range n = Finset.range ((n - 1) + 1) by congr 1; omega, Finset.sum_range_succ]
  have hlast : (if n - 1 = n - 1 then 0 else if n - 1 = 0 then 2 else n - 1) = 0 := by simp
  rw [hlast, add_zero]
  have h0 : ∑ j ∈ Finset.range (n - 1), (if j = n - 1 then 0 else if j = 0 then 2 else j) =
      2 + ∑ j ∈ Finset.range (n - 1), j := by
    rw [show Finset.range (n - 1) = Finset.range ((n - 2) + 1) by congr 1; omega,
      Finset.sum_range_succ', Finset.sum_range_succ']
    have hne0 : (0 : ℕ) ≠ n - 1 := by omega
    simp only [hne0, ↓reduceIte, add_zero]
    have hcongr : ∑ k ∈ Finset.range (n - 2),
        (if k + 1 = n - 1 then 0 else if k + 1 = 0 then 2 else k + 1) =
        ∑ k ∈ Finset.range (n - 2), (k + 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.mp hk
      rw [if_neg (by omega), if_neg (by omega)]
    rw [hcongr]
    omega
  rw [h0, mul_add, two_mul_sum_range]
  have : n - 1 - 1 = n - 2 := by omega
  rw [this]; ring

lemma two_mul_broomGraph_transmission_lt {n : ℕ} (hn : 4 ≤ n) (i : Fin n) (hi : i.val < n - 1) :
    2 * transmission (broomGraph n) i =
      i.val * (i.val + 1) + (n - 2 - i.val) * (n - 1 - i.val) +
        2 * (if i.val = 0 then 2 else i.val) := by
  unfold transmission
  simp_rw [broomGraph_dist hn, broomDistFun]
  have hne : i.val ≠ n - 1 := ne_of_lt hi
  simp_rw [if_neg hne]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    if j = n - 1 then (if i.val = 0 then 2 else i.val) else Int.natAbs ((i.val : ℤ) - j))]
  rw [show Finset.range n = Finset.range ((n - 1) + 1) by congr 1; omega, Finset.sum_range_succ]
  simp only [↓reduceIte]
  have hmain : ∑ j ∈ Finset.range (n - 1),
      (if j = n - 1 then (if i.val = 0 then 2 else i.val) else Int.natAbs ((i.val : ℤ) - j)) =
      ∑ j : Fin (n - 1), Int.natAbs ((i.val : ℤ) - j.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => Int.natAbs ((i.val : ℤ) - j)) (n - 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    rw [if_neg (by omega)]
  rw [hmain, mul_add]
  have hsub := two_mul_sum_natAbs_fin (n - 1) ⟨i.val, hi⟩
  dsimp only at hsub
  have hsub' : n - 1 - 1 - i.val = n - 2 - i.val := by omega
  rw [hsub'] at hsub
  rw [hsub]

/-- Closed form for the Wiener index of `broomGraph n`: `6 * W(B_n) = n^3 - 7n + 18`. -/
lemma six_mul_broomGraph_wienerIndex {n : ℕ} (hn : 4 ≤ n) :
    6 * wienerIndex (broomGraph n) + 7 * n = n ^ 3 + 18 := by
  have h2W := two_mul_wienerIndex (broomGraph n)
  have heven : 2 ∣ (n - 2) * (n - 1) := by
    simpa [show n - 2 + 1 = n - 1 by omega] using two_dvd_mul_succ (n - 2)
  have htwice : 2 * twiceWienerIndex (broomGraph n) =
      2 * twiceWienerIndex (pathGraph (n - 1)) + 4 * ((n - 2) * (n - 1) / 2 + 2) := by
    rw [show twiceWienerIndex (broomGraph n) = ∑ v : Fin n, transmission (broomGraph n) v from rfl,
      Finset.mul_sum]
    have hsplit : ∑ v : Fin n, 2 * transmission (broomGraph n) v =
        (∑ v ∈ Finset.range (n - 1), (v * (v + 1) + (n - 2 - v) * (n - 1 - v) +
          2 * (if v = 0 then 2 else v))) + ((n - 2) * (n - 1) + 4) := by
      have hLHS : ∑ v : Fin n, 2 * transmission (broomGraph n) v =
          ∑ v ∈ Finset.range n, if h : v < n then 2 * transmission (broomGraph n) ⟨v, h⟩ else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun v =>
          if h : v < n then 2 * transmission (broomGraph n) ⟨v, h⟩ else 0) n]
        refine Finset.sum_congr rfl fun v _ => by simp [v.isLt]
      rw [hLHS, show Finset.range n = Finset.range ((n - 1) + 1) by congr 1; omega,
        Finset.sum_range_succ]
      have hlast : (if h : n - 1 < n then 2 * transmission (broomGraph n) ⟨n - 1, h⟩ else 0) =
          (n - 2) * (n - 1) + 4 := by
        rw [dif_pos (by omega)]
        exact two_mul_broomGraph_transmission_last hn
      rw [hlast]
      congr 1
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvlt : v < n - 1 := Finset.mem_range.mp hv
      rw [dif_pos (by omega)]
      exact two_mul_broomGraph_transmission_lt hn ⟨v, by omega⟩ hvlt
    rw [hsplit]
    have hpath : 2 * twiceWienerIndex (pathGraph (n - 1)) =
        ∑ v ∈ Finset.range (n - 1), (v * (v + 1) + (n - 2 - v) * (n - 1 - v)) := by
      unfold twiceWienerIndex
      rw [Finset.mul_sum]
      simp_rw [two_mul_pathGraph_transmission]
      have hsub : ∀ v : Fin (n - 1), n - 1 - 1 - v.val = n - 2 - v.val := fun _ => by omega
      simp_rw [hsub]
      exact Fin.sum_univ_eq_sum_range (fun v => v * (v + 1) + (n - 2 - v) * (n - 1 - v)) (n - 1)
    have htail : ∑ v ∈ Finset.range (n - 1), 2 * (if v = 0 then 2 else v) =
        (n - 2) * (n - 1) + 4 := by
      rw [← Finset.mul_sum, show Finset.range (n - 1) = Finset.range ((n - 2) + 1) by congr 1; omega,
        Finset.sum_range_succ']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have h1 : ∑ k ∈ Finset.range (n - 2), (k + 1) =
          (∑ k ∈ Finset.range (n - 2), k) + (n - 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      rw [h1, mul_add, mul_add, two_mul_sum_range]
      cases h : n - 2 with
      | zero => omega
      | succ m =>
        have hnm : n - 1 = m + 2 := by omega
        simp only [Nat.add_sub_cancel, hnm]
        ring
    rw [Finset.sum_add_distrib, ← hpath, htail]
    obtain ⟨q, hq⟩ := heven
    rw [hq, Nat.mul_div_cancel_left q (by decide)]
    ring
  have hpW := six_mul_pathGraph_wienerIndex (n - 1)
  have hp2 := two_mul_wienerIndex (pathGraph (n - 1))
  obtain ⟨q, hq⟩ := heven
  rw [hq, Nat.mul_div_cancel_left q (by decide)] at htwice
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at hpW hq htwice ⊢
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 1 - 1 = m := by omega
  rw [h1] at hpW hq htwice hp2
  rw [h2] at hpW
  nlinarith

end BroomGraph

/-! ## 3. Lollipop Graphs `L_n = L(K_3, P_{n-3})` (Unicyclic Non-Trees, `n ≥ 4`) -/

section LollipopGraph

/-- The lollipop graph `L_n = L(K_3, P_{n-3})` on `Fin n` (`n ≥ 4`): path `0 - 1 - ... - (n - 2)`
plus vertex `n - 1` adjacent to both `0` and `1`, forming a triangle `{0, 1, n - 1}`. -/
def lollipopGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    (i.val < n - 1 ∧ j.val < n - 1 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) ∨
    (i.val = n - 1 ∧ (j.val = 0 ∨ j.val = 1) ∧ i ≠ j) ∨
    (j.val = n - 1 ∧ (i.val = 0 ∨ i.val = 1) ∧ i ≠ j)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inr ⟨h1, h2, h3.symm⟩)
    · exact Or.inr (Or.inl ⟨h1, h2, h3.symm⟩)⟩
  loopless := ⟨fun i h => by
    rcases h with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩
    · omega
    · exact h3 rfl
    · exact h3 rfl⟩

/-- Closed-form distance formula for `lollipopGraph n`. -/
def lollipopDistFun (n : ℕ) (u v : Fin n) : ℕ :=
  if u.val = n - 1 then
    if v.val = n - 1 then 0 else if v.val = 0 then 1 else v.val
  else if v.val = n - 1 then
    if u.val = 0 then 1 else u.val
  else
    Int.natAbs ((u.val : ℤ) - v.val)

lemma lollipopGraph_dist_and_reach {n : ℕ} (hn : 4 ≤ n) :
    (∀ u v : Fin n, (lollipopGraph n).Reachable u v) ∧
    (∀ u v : Fin n, (lollipopGraph n).dist u v = lollipopDistFun n u v) := by
  refine dist_eq_of_lipschitz_and_step (lollipopGraph n) (lollipopDistFun n) ?_ ?_ ?_ ?_
  · intro u
    unfold lollipopDistFun
    split_ifs <;> omega
  · intro u v h
    unfold lollipopDistFun at h
    apply Fin.ext
    split_ifs at h <;> omega
  · intro u v w huv
    change (u.val < n - 1 ∧ v.val < n - 1 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
      (u.val = n - 1 ∧ (v.val = 0 ∨ v.val = 1) ∧ u ≠ v) ∨
      (v.val = n - 1 ∧ (u.val = 0 ∨ u.val = 1) ∧ u ≠ v) at huv
    unfold lollipopDistFun
    split_ifs <;> omega
  · intro u v hpos
    have hu_lt : u.val < n := u.isLt
    have hv_lt : v.val < n := v.isLt
    unfold lollipopDistFun at hpos ⊢
    by_cases hu : u.val = n - 1
    · rw [if_pos hu] at hpos
      by_cases hv0 : v.val = 0
      · refine ⟨⟨0, by omega⟩, Or.inr (Or.inl ⟨hu, Or.inl rfl, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩), ?_⟩
        dsimp only; split_ifs at hpos ⊢ <;> omega
      · refine ⟨⟨1, by omega⟩, Or.inr (Or.inl ⟨hu, Or.inr rfl, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩), ?_⟩
        dsimp only; split_ifs at hpos ⊢ <;> omega
    · rw [if_neg hu] at hpos
      by_cases hv : v.val = n - 1
      · rw [if_pos hv] at hpos
        by_cases hu01 : u.val = 0 ∨ u.val = 1
        · refine ⟨⟨n - 1, by omega⟩, Or.inr (Or.inr ⟨rfl, hu01, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩), ?_⟩
          dsimp only; split_ifs at hpos ⊢ <;> omega
        · refine ⟨⟨u.val - 1, by omega⟩, Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inr (by dsimp; omega)⟩, ?_⟩
          dsimp only; split_ifs at hpos ⊢ <;> omega
      · rw [if_neg hv] at hpos
        by_cases hlt : u.val < v.val
        · refine ⟨⟨u.val + 1, by omega⟩, Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inl rfl⟩, ?_⟩
          dsimp only; split_ifs <;> omega
        · refine ⟨⟨u.val - 1, by omega⟩, Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inr (by dsimp; omega)⟩, ?_⟩
          dsimp only; split_ifs <;> omega

lemma lollipopGraph_connected {n : ℕ} (hn : 4 ≤ n) : (lollipopGraph n).Connected :=
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  SimpleGraph.Connected.mk (lollipopGraph_dist_and_reach hn).1

lemma lollipopGraph_dist {n : ℕ} (hn : 4 ≤ n) (u v : Fin n) :
    (lollipopGraph n).dist u v = lollipopDistFun n u v :=
  (lollipopGraph_dist_and_reach hn).2 u v

/-- `lollipopGraph n` (`n ≥ 4`) contains the triangle `{0, 1, n - 1}`, hence is neither a path nor
a tree. -/
lemma lollipopGraph_has_triangle {n : ℕ} (hn : 4 ≤ n) :
    ∃ a b c : Fin n, (lollipopGraph n).Adj a b ∧ (lollipopGraph n).Adj b c ∧
      (lollipopGraph n).Adj c a := by
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨n - 1, by omega⟩, ?_, ?_, ?_⟩
  · exact Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inl rfl⟩
  · exact Or.inr (Or.inr ⟨rfl, Or.inr rfl, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩)
  · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩)

/-- Exact comparison between `lollipopGraph n` and `broomGraph n` transmissions. -/
lemma lollipopGraph_transmission_eq {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    transmission (lollipopGraph n) v + (if v.val = 0 ∨ v.val = n - 1 then 1 else 0) =
      transmission (broomGraph n) v := by
  unfold transmission
  simp_rw [lollipopGraph_dist hn, broomGraph_dist hn]
  by_cases hv0 : v.val = 0
  · rw [if_pos (Or.inl hv0)]
    have hdiff : ∑ u : Fin n, broomDistFun n v u =
        (∑ u : Fin n, lollipopDistFun n v u) + 1 := by
      have hpt : ∀ u : Fin n, broomDistFun n v u =
          lollipopDistFun n v u + (if u.val = n - 1 then 1 else 0) := by
        intro u; unfold broomDistFun lollipopDistFun; split_ifs <;> omega
      simp_rw [hpt, Finset.sum_add_distrib]
      congr 1
      have hsingle : ∑ u : Fin n, (if u.val = n - 1 then 1 else 0) =
          ∑ u : Fin n, (if u = ⟨n - 1, by omega⟩ then 1 else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases h : u.val = n - 1
        · have heq : u = ⟨n - 1, by omega⟩ := Fin.ext h
          simp [heq]
        · have hne : u ≠ ⟨n - 1, by omega⟩ := fun heq => h (congrArg Fin.val heq)
          simp [h, hne]
      rw [hsingle, Finset.sum_ite_eq']
      simp
    exact hdiff.symm
  · by_cases hvn : v.val = n - 1
    · rw [if_pos (Or.inr hvn)]
      have hdiff : ∑ u : Fin n, broomDistFun n v u =
          (∑ u : Fin n, lollipopDistFun n v u) + 1 := by
        have hpt : ∀ u : Fin n, broomDistFun n v u =
            lollipopDistFun n v u + (if u.val = 0 then 1 else 0) := by
          intro u; unfold broomDistFun lollipopDistFun; split_ifs <;> omega
        simp_rw [hpt, Finset.sum_add_distrib]
        congr 1
        have hsingle : ∑ u : Fin n, (if u.val = 0 then 1 else 0) =
            ∑ u : Fin n, (if u = ⟨0, by omega⟩ then 1 else 0) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases h : u.val = 0
          · have heq : u = ⟨0, by omega⟩ := Fin.ext h
            simp [heq]
          · have hne : u ≠ ⟨0, by omega⟩ := fun heq => h (congrArg Fin.val heq)
            simp [h, hne]
        rw [hsingle, Finset.sum_ite_eq']
        simp
      exact hdiff.symm
    · rw [if_neg (by tauto), add_zero]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold lollipopDistFun broomDistFun
      split_ifs <;> omega

lemma lollipopGraph_wienerIndex_add_one {n : ℕ} (hn : 4 ≤ n) :
    wienerIndex (lollipopGraph n) + 1 = wienerIndex (broomGraph n) := by
  have h2L := two_mul_wienerIndex (lollipopGraph n)
  have h2B := two_mul_wienerIndex (broomGraph n)
  have hsum : twiceWienerIndex (lollipopGraph n) + 2 = twiceWienerIndex (broomGraph n) := by
    unfold twiceWienerIndex
    have hpt := fun v : Fin n => lollipopGraph_transmission_eq hn v
    have htot := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun v _ => hpt v)
    rw [Finset.sum_add_distrib] at htot
    have h2 : ∑ v : Fin n, (if v.val = 0 ∨ v.val = n - 1 then 1 else 0) = 2 := by
      have hsep : ∀ v : Fin n, (if v.val = 0 ∨ v.val = n - 1 then 1 else 0) =
          (if v = ⟨0, by omega⟩ then 1 else 0) + (if v = ⟨n - 1, by omega⟩ then 1 else 0) := by
        intro v
        have h0ne : (0 : ℕ) ≠ n - 1 := by omega
        by_cases h0 : v.val = 0
        · have heq : v = ⟨0, by omega⟩ := Fin.ext h0
          have hne : v ≠ ⟨n - 1, by omega⟩ := fun h => h0ne (by rw [← h0]; exact congrArg Fin.val h)
          rw [if_pos (Or.inl h0), if_pos heq, if_neg hne]
        · by_cases hn1 : v.val = n - 1
          · have heq : v = ⟨n - 1, by omega⟩ := Fin.ext hn1
            have hne : v ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
            rw [if_pos (Or.inr hn1), if_neg hne, if_pos heq]
          · have hne0 : v ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
            have hnen : v ≠ ⟨n - 1, by omega⟩ := fun h => hn1 (congrArg Fin.val h)
            rw [if_neg (by tauto), if_neg hne0, if_neg hnen]
      simp_rw [hsep, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [h2] at htot
    exact htot
  omega

/-- Closed form for the Wiener index of `lollipopGraph n`: `6 * W(L_n) = n^3 - 7n + 12`. -/
lemma six_mul_lollipopGraph_wienerIndex {n : ℕ} (hn : 4 ≤ n) :
    6 * wienerIndex (lollipopGraph n) + 7 * n = n ^ 3 + 12 := by
  have hB := six_mul_broomGraph_wienerIndex hn
  have hL := lollipopGraph_wienerIndex_add_one hn
  omega

end LollipopGraph

/-! ## 4. Double Star `DS(2, 2)` (6-Vertex Diameter-3 Non-Path Tree) -/

section DoubleStar22

/-- The balanced double star `DS(2, 2)` on `Fin 6`: hubs `0` and `1` joined by an edge, leaves
`2, 3` attached to `0`, and leaves `4, 5` attached to `1`. -/
def doubleStar22 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ (v = 4 ∨ v = 5)) ∨
    (v = 1 ∧ (u = 4 ∨ u = 5))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel doubleStar22.Adj := fun u v => by
  unfold doubleStar22; dsimp; infer_instance

/-- Exact distance table for `doubleStar22`. -/
def ds22Dist (u v : Fin 6) : ℕ :=
  if u = v then 0
  else if doubleStar22.Adj u v then 1
  else if (u = 0 ∧ (v = 4 ∨ v = 5)) ∨ (v = 0 ∧ (u = 4 ∨ u = 5)) ∨
          (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ (v = 1 ∧ (u = 2 ∨ u = 3)) ∨
          (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
          (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) then 2
  else 3

lemma doubleStar22_dist_and_reach :
    (∀ u v : Fin 6, doubleStar22.Reachable u v) ∧
    (∀ u v : Fin 6, doubleStar22.dist u v = ds22Dist u v) :=
  dist_eq_of_lipschitz_and_step doubleStar22 ds22Dist
    (by decide) (by decide) (by decide) (by decide)

lemma doubleStar22_connected : doubleStar22.Connected :=
  SimpleGraph.Connected.mk doubleStar22_dist_and_reach.1

lemma doubleStar22_dist (u v : Fin 6) : doubleStar22.dist u v = ds22Dist u v :=
  doubleStar22_dist_and_reach.2 u v

lemma doubleStar22_diam_le_three (u v : Fin 6) : doubleStar22.dist u v ≤ 3 := by
  rw [doubleStar22_dist]
  revert u v
  decide

lemma doubleStar22_wienerIndex : wienerIndex doubleStar22 = 29 := by
  have h2 := two_mul_wienerIndex doubleStar22
  have ht : twiceWienerIndex doubleStar22 = 58 := by
    unfold twiceWienerIndex transmission
    simp_rw [doubleStar22_dist]
    decide
  omega

end DoubleStar22

end DistLapBrouwer
