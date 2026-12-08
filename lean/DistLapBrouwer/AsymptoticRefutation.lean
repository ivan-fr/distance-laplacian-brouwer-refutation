import DistLapBrouwer.GraphDistances

/-!
# Infinite-Family Cubic Refutation via Schur-Horn Diagonal Lower Bounds

We prove that for **any** real symmetric matrix `A : Matrix (Fin n) (Fin n) ℝ` whose diagonal
equals the vertex transmission vector `Tr_G` — hence **simultaneously** for both the distance
Laplacian `D^L(G) = Tr(G) - D(G)` and the distance signless Laplacian `D^Q(G) = Tr(G) + D(G)` —
the partial eigenvalue sum strictly exceeds `W(G) + C(r + 2, 3)` with cubic divergence
`+ (5 / 162) n^3 - O(n^2)` across three infinite graph families:

1. All path graphs `P_n` for `n ≥ 9` (`r = 2 * (n / 3)`),
2. All non-path broom trees `B_n` for `n ≥ 10` (`r = 2 * (n / 3)`),
3. All unicyclic non-tree lollipop graphs `L_n = L(K_3, P_{n-3})` for `n ≥ 10`.
-/

open scoped BigOperators

namespace DistLapBrouwer

section IntSumHelpers

/-- Exact integer prefix sum of `2 * Tr_{P_n}(i)` over `i ∈ {0, ..., m - 1}`. -/
lemma six_mul_sum_path_tr_int (n m : ℕ) :
    6 * (∑ i ∈ Finset.range m, ((i : ℤ) * ((i : ℤ) + 1) + ((n : ℤ) - 1 - i) * ((n : ℤ) - i))) =
      2 * (m : ℤ) * (2 * (m : ℤ) ^ 2 - 3 * (m : ℤ) * (n : ℤ) + 3 * (n : ℤ) ^ 2 - 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Exact integer sum of `2 * i` over `i ∈ {0, ..., m - 1}`. -/
lemma sum_two_mul_int (m : ℕ) :
    ∑ i ∈ Finset.range m, (2 * (i : ℤ)) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Exact integer sum of `2 * (n - 2 - i)` over `i ∈ {0, ..., m - 1}`. -/
lemma sum_two_mul_rev_int (n m : ℕ) :
    ∑ i ∈ Finset.range m, (2 * ((n : ℤ) - 2 - (i : ℤ))) =
      (m : ℤ) * (2 * (n : ℤ) - (m : ℤ) - 3) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

end IntSumHelpers

/-! ## 1. Path Graphs `P_n` (`n ≥ 9`) -/

section PathAsymptotic

/-- Injective selection of the `2 * m` outermost vertices `{0, ..., m - 1} ∪ {n - m, ..., n - 1}`
of `P_n` (valid whenever `2 * m ≤ n`). -/
def pathOuterEmb {n m : ℕ} (hm : 2 * m ≤ n) : Fin (2 * m) → Fin n := fun k =>
  if h : k.val < m then ⟨k.val, by omega⟩
  else ⟨n - 1 - (k.val - m), by omega⟩

lemma pathOuterEmb_injective {n m : ℕ} (hm : 2 * m ≤ n) :
    Function.Injective (pathOuterEmb hm) := by
  intro a b hab
  have ha := a.isLt
  have hb := b.isLt
  have hval := congrArg Fin.val hab
  unfold pathOuterEmb at hval
  apply Fin.ext
  split_ifs at hval <;> omega

/-- Exact closed-form sum of transmissions on the `2 * m` outermost vertices of `P_n`. -/
lemma six_mul_sum_path_outer_tr {n m : ℕ} (hm : 2 * m ≤ n) :
    6 * (∑ k : Fin (2 * m), (transmission (pathGraph n) (pathOuterEmb hm k) : ℤ)) =
      2 * (m : ℤ) * (2 * (m : ℤ) ^ 2 - 3 * (m : ℤ) * (n : ℤ) + 3 * (n : ℤ) ^ 2 - 2) := by
  have hdouble : 2 * (∑ k : Fin (2 * m), (transmission (pathGraph n) (pathOuterEmb hm k) : ℤ)) =
      ∑ k ∈ Finset.range (2 * m),
        if k < m then ((k : ℤ) * (k + 1) + ((n : ℤ) - 1 - k) * ((n : ℤ) - k))
        else (((n - 1 - (k - m) : ℕ) : ℤ) * (((n - 1 - (k - m) : ℕ) : ℤ) + 1) +
          (((n - 1 - (n - 1 - (k - m)) : ℕ) : ℤ) * (((n - (n - 1 - (k - m)) : ℕ) : ℤ)))) := by
    rw [Finset.mul_sum]
    have hrew_univ : ∑ k : Fin (2 * m), 2 * (transmission (pathGraph n) (pathOuterEmb hm k) : ℤ) =
        ∑ k : Fin (2 * m),
          (if h : k.val < 2 * m then 2 * (transmission (pathGraph n) (pathOuterEmb hm ⟨k.val, h⟩) : ℤ) else 0) :=
      Finset.sum_congr rfl fun k _ => by simp [k.isLt]
    rw [hrew_univ, Fin.sum_univ_eq_sum_range (fun k =>
      if h : k < 2 * m then 2 * (transmission (pathGraph n) (pathOuterEmb hm ⟨k, h⟩) : ℤ) else 0)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < 2 * m := Finset.mem_range.mp hk
    rw [dif_pos hklt]
    have htr := two_mul_pathGraph_transmission n (pathOuterEmb hm ⟨k, hklt⟩)
    have htrZ : 2 * (transmission (pathGraph n) (pathOuterEmb hm ⟨k, hklt⟩) : ℤ) =
        ((pathOuterEmb hm ⟨k, hklt⟩).val : ℤ) * (((pathOuterEmb hm ⟨k, hklt⟩).val : ℤ) + 1) +
          (((n - 1 - (pathOuterEmb hm ⟨k, hklt⟩).val : ℕ) : ℤ) *
            (((n - (pathOuterEmb hm ⟨k, hklt⟩).val : ℕ) : ℤ))) := by
      exact_mod_cast htr
    rw [htrZ]
    unfold pathOuterEmb
    by_cases hkm : k < m
    · rw [dif_pos hkm, if_pos hkm]
      dsimp only
      have h1 : ((n - 1 - k : ℕ) : ℤ) = (n : ℤ) - 1 - k := by omega
      have h2 : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by omega
      rw [h1, h2]
    · rw [dif_neg hkm, if_neg hkm]
  have hsplit : Finset.range (2 * m) = Finset.range m ∪ Finset.Ico m (2 * m) := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range m) (Finset.Ico m (2 * m)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
    omega
  rw [hsplit, Finset.sum_union hdisj] at hdouble
  have hfirst : ∑ k ∈ Finset.range m,
      (if k < m then ((k : ℤ) * (k + 1) + ((n : ℤ) - 1 - k) * ((n : ℤ) - k))
       else (((n - 1 - (k - m) : ℕ) : ℤ) * (((n - 1 - (k - m) : ℕ) : ℤ) + 1) +
          (((n - 1 - (n - 1 - (k - m)) : ℕ) : ℤ) * (((n - (n - 1 - (k - m)) : ℕ) : ℤ))))) =
      ∑ i ∈ Finset.range m, ((i : ℤ) * (i + 1) + ((n : ℤ) - 1 - i) * ((n : ℤ) - i)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [if_pos (Finset.mem_range.mp hk)]
  have hsecond : ∑ k ∈ Finset.Ico m (2 * m),
      (if k < m then ((k : ℤ) * (k + 1) + ((n : ℤ) - 1 - k) * ((n : ℤ) - k))
       else (((n - 1 - (k - m) : ℕ) : ℤ) * (((n - 1 - (k - m) : ℕ) : ℤ) + 1) +
          (((n - 1 - (n - 1 - (k - m)) : ℕ) : ℤ) * (((n - (n - 1 - (k - m)) : ℕ) : ℤ))))) =
      ∑ i ∈ Finset.range m, ((i : ℤ) * (i + 1) + ((n : ℤ) - 1 - i) * ((n : ℤ) - i)) := by
    refine Finset.sum_bij (fun k _ => k - m) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro i hi; have := Finset.mem_range.mp hi
      exact ⟨m + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      rw [if_neg (by omega)]
      have ha : ((n - 1 - (k - m) : ℕ) : ℤ) = (n : ℤ) - 1 - ((k - m : ℕ) : ℤ) := by omega
      have hb : ((n - 1 - (n - 1 - (k - m)) : ℕ) : ℤ) = ((k - m : ℕ) : ℤ) := by omega
      have hc : ((n - (n - 1 - (k - m)) : ℕ) : ℤ) = ((k - m : ℕ) : ℤ) + 1 := by omega
      rw [ha, hb, hc]
      ring
  rw [hfirst, hsecond, ← two_mul] at hdouble
  have hsum_eq : ∑ k : Fin (2 * m), (transmission (pathGraph n) (pathOuterEmb hm k) : ℤ) =
      ∑ i ∈ Finset.range m, ((i : ℤ) * (i + 1) + ((n : ℤ) - 1 - i) * ((n : ℤ) - i)) := by
    linarith
  rw [hsum_eq]
  exact six_mul_sum_path_tr_int n m

/-- Exact algebraic excess of the Schur-Horn diagonal lower bound on `P_n` (`n ≥ 9`) with
`r = 2 * (n / 3)`: strictly positive AND bounded below by `(5 n^3 - 72 n^2) / 162`. -/
lemma path_diag_excess_ge9 {n : ℕ} (hn : 9 ≤ n) :
    let m := n / 3
    let r := 2 * m
    have hr : r ≤ n := by omega
    let S : ℤ := ∑ k : Fin r, (transmission (pathGraph n) (pathOuterEmb hr k) : ℤ)
    let rhs : ℤ := (wienerIndex (pathGraph n) : ℤ) + (Nat.choose (r + 2) 3 : ℤ)
    S > rhs ∧ 162 * (S - rhs) ≥ 5 * (n : ℤ) ^ 3 - 72 * (n : ℤ) ^ 2 := by
  intro m r hr S rhs
  have hS := six_mul_sum_path_outer_tr hr
  have hW : 6 * (wienerIndex (pathGraph n) : ℤ) = ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) := by
    have hnat := six_mul_pathGraph_wienerIndex n
    have h1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hcast : (6 : ℤ) * (wienerIndex (pathGraph n) : ℤ) =
        ((n - 1 : ℕ) : ℤ) * (n : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast hnat
    rwa [h1] at hcast
  have hC : 6 * (Nat.choose (r + 2) 3 : ℤ) = (r : ℤ) * ((r : ℤ) + 1) * ((r : ℤ) + 2) := by
    exact_mod_cast six_mul_choose_three r
  have hrZ : (r : ℤ) = 2 * (m : ℤ) := by push_cast [r]; ring
  rw [hrZ] at hC
  have h6diff : 6 * (S - rhs) =
      2 * (m : ℤ) * (2 * (m : ℤ) ^ 2 - 3 * (m : ℤ) * (n : ℤ) + 3 * (n : ℤ) ^ 2 - 2) -
        ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) -
        (2 * (m : ℤ)) * (2 * (m : ℤ) + 1) * (2 * (m : ℤ) + 2) := by
    dsimp only [S, rhs]
    linarith [hS, hW, hC]
  have hm_ge3 : 3 ≤ m := by omega
  have hrem : n = 3 * m ∨ n = 3 * m + 1 ∨ n = 3 * m + 2 := by omega
  have hmZ : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_ge3
  rcases hrem with h0 | h1 | h2
  · have hnZ : (n : ℤ) = 3 * (m : ℤ) := by exact_mod_cast h0
    have hpoly : 6 * (S - rhs) = 5 * (m : ℤ) ^ 3 - 12 * (m : ℤ) ^ 2 - 5 * (m : ℤ) := by
      rw [h6diff, hnZ]; ring
    have hpos : 6 * (S - rhs) > 0 := by
      rw [hpoly]
      have : 5 * (m : ℤ) ^ 3 - 12 * (m : ℤ) ^ 2 - 5 * (m : ℤ) =
          (m : ℤ) * (((m : ℤ) - 3) * (5 * (m : ℤ) + 3) + 4) := by ring
      rw [this]; nlinarith
    refine ⟨by omega, ?_⟩
    rw [hnZ]; nlinarith [hpoly]
  · have hnZ : (n : ℤ) = 3 * (m : ℤ) + 1 := by exact_mod_cast h1
    have hpoly : 6 * (S - rhs) = 5 * (m : ℤ) ^ 3 - 9 * (m : ℤ) ^ 2 - 8 * (m : ℤ) := by
      rw [h6diff, hnZ]; ring
    have hpos : 6 * (S - rhs) > 0 := by
      rw [hpoly]
      have : 5 * (m : ℤ) ^ 3 - 9 * (m : ℤ) ^ 2 - 8 * (m : ℤ) =
          (m : ℤ) * (((m : ℤ) - 3) * (5 * (m : ℤ) + 6) + 10) := by ring
      rw [this]; nlinarith
    refine ⟨by omega, ?_⟩
    rw [hnZ]; nlinarith [hpoly]
  · have hnZ : (n : ℤ) = 3 * (m : ℤ) + 2 := by exact_mod_cast h2
    have hpoly : 6 * (S - rhs) = 5 * (m : ℤ) ^ 3 - 6 * (m : ℤ) ^ 2 - 17 * (m : ℤ) - 6 := by
      rw [h6diff, hnZ]; ring
    have hpos : 6 * (S - rhs) > 0 := by
      rw [hpoly]
      have : 5 * (m : ℤ) ^ 3 - 6 * (m : ℤ) ^ 2 - 17 * (m : ℤ) - 6 =
          ((m : ℤ) - 3) * (5 * (m : ℤ) ^ 2 + 9 * (m : ℤ) + 10) + 24 := by ring
      rw [this]; nlinarith
    refine ⟨by omega, ?_⟩
    rw [hnZ]; nlinarith [hpoly]

/-- **Universal Schur-Horn Refutation on Paths (`n ≥ 9`)**:
For ANY real symmetric matrix `A` with diagonal `Tr_{P_n}` (in particular both `D^L(P_n)` and
`D^Q(P_n)`), setting `r = 2 * (n / 3)` yields strict violation AND cubic divergence. -/
theorem path_symm_refutation_ge9 {n : ℕ} (hn : 9 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hdiag : ∀ i : Fin n, A i i = (transmission (pathGraph n) i : ℝ)) :
    let r := 2 * (n / 3)
    have hr : r ≤ n := by omega
    sumTopEigenvalues hA hr > brouwerRHS (pathGraph n) r ∧
    162 * (sumTopEigenvalues hA hr - brouwerRHS (pathGraph n) r) ≥
      5 * (n : ℝ) ^ 3 - 72 * (n : ℝ) ^ 2 := by
  intro r hr
  have hschur := schurHorn_diag_le hA hr (pathOuterEmb hr) (pathOuterEmb_injective hr)
  simp_rw [hdiag] at hschur
  obtain ⟨hgt, hcub⟩ := path_diag_excess_ge9 hn
  have hsum_cast : (∑ k : Fin r, (transmission (pathGraph n) (pathOuterEmb hr k) : ℝ)) =
      ((∑ k : Fin r, (transmission (pathGraph n) (pathOuterEmb hr k) : ℤ)) : ℝ) := by
    push_cast; rfl
  have hrhs_cast : brouwerRHS (pathGraph n) r =
      (((wienerIndex (pathGraph n) : ℤ) + (Nat.choose (r + 2) 3 : ℤ)) : ℝ) := by
    unfold brouwerRHS; push_cast; rfl
  have hgtR : ((∑ k : Fin r, (transmission (pathGraph n) (pathOuterEmb hr k) : ℤ)) : ℝ) >
      (((wienerIndex (pathGraph n) : ℤ) + (Nat.choose (r + 2) 3 : ℤ)) : ℝ) := by
    exact_mod_cast hgt
  have hcubR : 162 * (((∑ k : Fin r, (transmission (pathGraph n) (pathOuterEmb hr k) : ℤ)) : ℝ) -
      (((wienerIndex (pathGraph n) : ℤ) + (Nat.choose (r + 2) 3 : ℤ)) : ℝ)) ≥
      5 * (n : ℝ) ^ 3 - 72 * (n : ℝ) ^ 2 := by
    exact_mod_cast hcub
  rw [hsum_cast] at hschur
  rw [hrhs_cast]
  exact ⟨lt_of_lt_of_le hgtR hschur, by linarith⟩

end PathAsymptotic

/-! ## 2. Non-Path Trees (`broomGraph n`) and Unicyclic Graphs (`lollipopGraph n`), `n ≥ 10` -/

section BroomAndLollipopAsymptotic

/-- Injective selection of `2 * m` high-transmission vertices of `broomGraph n` and `lollipopGraph n`
(valid for `m ≥ 2` and `2 * m ≤ n`):
- `k = 0 ↦ n - 1` (pendant leaf / triangle tip),
- `1 ≤ k < m ↦ k - 1` (vertices `0, 1, ..., m - 2`),
- `m ≤ k < 2 * m ↦ n - 2 - (k - m)` (vertices `n - 1 - m, ..., n - 2`). -/
def broomOuterEmb {n m : ℕ} (hm2 : 2 ≤ m) (hmn : 2 * m ≤ n) : Fin (2 * m) → Fin n := fun k =>
  if h0 : k.val = 0 then ⟨n - 1, by omega⟩
  else if h1 : k.val < m then ⟨k.val - 1, by omega⟩
  else ⟨n - 2 - (k.val - m), by omega⟩

lemma broomOuterEmb_injective {n m : ℕ} (hm2 : 2 ≤ m) (hmn : 2 * m ≤ n) :
    Function.Injective (broomOuterEmb hm2 hmn) := by
  intro a b hab
  have ha := a.isLt
  have hb := b.isLt
  have hval := congrArg Fin.val hab
  unfold broomOuterEmb at hval
  apply Fin.ext
  split_ifs at hval <;> omega

/-- Exact closed-form sum of transmissions of `broomGraph n` on `broomOuterEmb`. -/
lemma six_mul_sum_broom_outer_tr {n m : ℕ} (hm2 : 2 ≤ m) (hmn : 2 * m ≤ n) :
    6 * (∑ k : Fin (2 * m), (transmission (broomGraph n) (broomOuterEmb hm2 hmn k) : ℤ)) =
      4 * (m : ℤ) ^ 3 - 6 * (m : ℤ) ^ 2 * (n : ℤ) + 6 * (m : ℤ) * (n : ℤ) ^ 2 -
        16 * (m : ℤ) - 6 * (n : ℤ) + 36 := by
  have hn4 : 4 ≤ n := by omega
  -- Split 2 * ∑ k into k = 0, 1 ≤ k < m (i = k - 1 ∈ range (m - 1)), and m ≤ k < 2m (j = k - m ∈ range m)
  have hdouble : 2 * (∑ k : Fin (2 * m), (transmission (broomGraph n) (broomOuterEmb hm2 hmn k) : ℤ)) =
      (((n : ℤ) - 2) * ((n : ℤ) - 1) + 4) +
      (∑ i ∈ Finset.range (m - 1),
        ((i : ℤ) * ((i : ℤ) + 1) + ((n : ℤ) - 2 - i) * ((n : ℤ) - 1 - i) +
          2 * (if i = 0 then (2 : ℤ) else (i : ℤ)))) +
      (∑ j ∈ Finset.range m,
        (((n : ℤ) - 2 - j) * ((n : ℤ) - 1 - j) + (j : ℤ) * ((j : ℤ) + 1) +
          2 * ((n : ℤ) - 2 - j))) := by
    rw [Finset.mul_sum]
    have hrew_univ : ∑ k : Fin (2 * m), 2 * (transmission (broomGraph n) (broomOuterEmb hm2 hmn k) : ℤ) =
        ∑ k : Fin (2 * m),
          (if h : k.val < 2 * m then 2 * (transmission (broomGraph n) (broomOuterEmb hm2 hmn ⟨k.val, h⟩) : ℤ) else 0) :=
      Finset.sum_congr rfl fun k _ => by simp [k.isLt]
    rw [hrew_univ, Fin.sum_univ_eq_sum_range (fun k =>
      if h : k < 2 * m then 2 * (transmission (broomGraph n) (broomOuterEmb hm2 hmn ⟨k, h⟩) : ℤ)
      else 0)]
    have hsplit : Finset.range (2 * m) =
        ({0} ∪ Finset.Ico 1 m) ∪ Finset.Ico m (2 * m) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
      omega
    have hd1 : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 m) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_singleton, Finset.mem_Ico] at hx1 hx2; omega
    have hd2 : Disjoint ({0} ∪ Finset.Ico 1 m) (Finset.Ico m (2 * m)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    congr 1
    · congr 1
      · rw [dif_pos (by omega)]
        have heq : broomOuterEmb hm2 hmn ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
          simp [broomOuterEmb]
        rw [heq]
        have hlast := two_mul_broomGraph_transmission_last hn4
        have hcast : 2 * (transmission (broomGraph n) ⟨n - 1, by omega⟩ : ℤ) =
            ((n - 2 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) + 4 := by exact_mod_cast hlast
        have h1 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
        have h2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        rw [hcast, h1, h2]
      · refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro i hi; have := Finset.mem_range.mp hi
          exact ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          rw [dif_pos (by omega)]
          have heq : broomOuterEmb hm2 hmn ⟨k, by omega⟩ = ⟨k - 1, by omega⟩ := by
            unfold broomOuterEmb
            simp only [Fin.val_mk]
            rw [dif_neg (by omega), dif_pos (by omega)]
          rw [heq]
          have hlt := two_mul_broomGraph_transmission_lt hn4 ⟨k - 1, by omega⟩ (by dsimp; omega)
          have hcast : 2 * (transmission (broomGraph n) ⟨k - 1, by omega⟩ : ℤ) =
              ((k - 1 : ℕ) : ℤ) * (((k - 1 : ℕ) : ℤ) + 1) +
              ((n - 2 - (k - 1) : ℕ) : ℤ) * ((n - 1 - (k - 1) : ℕ) : ℤ) +
              2 * ((if k - 1 = 0 then 2 else k - 1 : ℕ) : ℤ) := by exact_mod_cast hlt
          rw [hcast]
          have h1 : ((n - 2 - (k - 1) : ℕ) : ℤ) = (n : ℤ) - 2 - ((k - 1 : ℕ) : ℤ) := by omega
          have h2 : ((n - 1 - (k - 1) : ℕ) : ℤ) = (n : ℤ) - 1 - ((k - 1 : ℕ) : ℤ) := by omega
          rw [h1, h2]
          by_cases h0 : k - 1 = 0 <;> simp [h0]
    · refine Finset.sum_bij (fun k _ => k - m) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro j hj; have := Finset.mem_range.mp hj
        exact ⟨m + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        rw [dif_pos (by omega)]
        have heq : broomOuterEmb hm2 hmn ⟨k, by omega⟩ = ⟨n - 2 - (k - m), by omega⟩ := by
          unfold broomOuterEmb
          simp only [Fin.val_mk]
          rw [dif_neg (by omega), dif_neg (by omega)]
        rw [heq]
        have hlt := two_mul_broomGraph_transmission_lt hn4
          ⟨n - 2 - (k - m), by omega⟩ (by dsimp; omega)
        have hpos : n - 2 - (k - m) ≠ 0 := by omega
        have hcast : 2 * (transmission (broomGraph n) ⟨n - 2 - (k - m), by omega⟩ : ℤ) =
            ((n - 2 - (k - m) : ℕ) : ℤ) * (((n - 2 - (k - m) : ℕ) : ℤ) + 1) +
            ((n - 2 - (n - 2 - (k - m)) : ℕ) : ℤ) * ((n - 1 - (n - 2 - (k - m)) : ℕ) : ℤ) +
            2 * ((if n - 2 - (k - m) = 0 then 2 else n - 2 - (k - m) : ℕ) : ℤ) := by
          exact_mod_cast hlt
        rw [hcast, if_neg hpos]
        have h1 : ((n - 2 - (k - m) : ℕ) : ℤ) = (n : ℤ) - 2 - ((k - m : ℕ) : ℤ) := by omega
        have h2 : ((n - 2 - (n - 2 - (k - m)) : ℕ) : ℤ) = ((k - m : ℕ) : ℤ) := by omega
        have h3 : ((n - 1 - (n - 2 - (k - m)) : ℕ) : ℤ) = ((k - m : ℕ) : ℤ) + 1 := by omega
        rw [h1, h2, h3]
        ring
  -- Now evaluate the two range sums using six_mul_sum_path_tr_int and sum_two_mul_int!
  have hmid1 : 6 * (∑ i ∈ Finset.range (m - 1),
      ((i : ℤ) * ((i : ℤ) + 1) + ((n : ℤ) - 2 - i) * ((n : ℤ) - 1 - i) +
        2 * (if i = 0 then (2 : ℤ) else (i : ℤ)))) =
      2 * ((m : ℤ) - 1) * (2 * ((m : ℤ) - 1) ^ 2 - 3 * ((m : ℤ) - 1) * ((n : ℤ) - 1) +
        3 * ((n : ℤ) - 1) ^ 2 - 2) + 6 * (((m : ℤ) - 1) * ((m : ℤ) - 2) + 4) := by
    rw [Finset.sum_add_distrib, mul_add]
    congr 1
    · have hp := six_mul_sum_path_tr_int (n - 1) (m - 1)
      have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      have hcongr : ∑ i ∈ Finset.range (m - 1),
          ((i : ℤ) * ((i : ℤ) + 1) + ((n : ℤ) - 2 - i) * ((n : ℤ) - 1 - i)) =
          ∑ i ∈ Finset.range (m - 1),
          ((i : ℤ) * ((i : ℤ) + 1) + (((n - 1 : ℕ) : ℤ) - 1 - i) * (((n - 1 : ℕ) : ℤ) - i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hn1]; ring
      rw [hcongr, hp, hn1, hm1]
    · have htail : ∑ i ∈ Finset.range (m - 1), (2 * (if i = 0 then (2 : ℤ) else (i : ℤ))) =
          ((m : ℤ) - 1) * ((m : ℤ) - 2) + 4 := by
        have hpos : m - 1 = (m - 2) + 1 := by omega
        have hrew : ∑ i ∈ Finset.range (m - 1), (2 * (if i = 0 then (2 : ℤ) else (i : ℤ))) =
            (∑ i ∈ Finset.range (m - 1), (2 * (i : ℤ))) + 4 := by
          rw [hpos, Finset.sum_range_succ', Finset.sum_range_succ']
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_zero,
            mul_zero, add_zero]
          ring
        rw [hrew, sum_two_mul_int (m - 1)]
        have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
        rw [hm1]; ring
      rw [htail]
  have hmid2 : 6 * (∑ j ∈ Finset.range m,
      (((n : ℤ) - 2 - j) * ((n : ℤ) - 1 - j) + (j : ℤ) * ((j : ℤ) + 1) +
        2 * ((n : ℤ) - 2 - j))) =
      2 * (m : ℤ) * (2 * (m : ℤ) ^ 2 - 3 * (m : ℤ) * ((n : ℤ) - 1) +
        3 * ((n : ℤ) - 1) ^ 2 - 2) + 6 * ((m : ℤ) * (2 * (n : ℤ) - (m : ℤ) - 3)) := by
    rw [Finset.sum_add_distrib, mul_add]
    congr 1
    · have hp := six_mul_sum_path_tr_int (n - 1) m
      have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have hcongr : ∑ j ∈ Finset.range m,
          (((n : ℤ) - 2 - j) * ((n : ℤ) - 1 - j) + (j : ℤ) * ((j : ℤ) + 1)) =
          ∑ j ∈ Finset.range m,
          ((j : ℤ) * ((j : ℤ) + 1) + (((n - 1 : ℕ) : ℤ) - 1 - j) * (((n - 1 : ℕ) : ℤ) - j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hn1]; ring
      rw [hcongr, hp, hn1]
    · rw [sum_two_mul_rev_int]
  linarith [hdouble, hmid1, hmid2]

/-- Exact comparison on `broomOuterEmb`: lollipop sum = broom sum - 2 (since both `0` and `n - 1`
belong to the image of `broomOuterEmb` whenever `m ≥ 2`). -/
lemma sum_lollipop_outer_tr_add_two {n m : ℕ} (hm2 : 2 ≤ m) (hmn : 2 * m ≤ n) :
    (∑ k : Fin (2 * m), (transmission (lollipopGraph n) (broomOuterEmb hm2 hmn k) : ℤ)) + 2 =
      ∑ k : Fin (2 * m), (transmission (broomGraph n) (broomOuterEmb hm2 hmn k) : ℤ) := by
  have hn4 : 4 ≤ n := by omega
  have hpt : ∀ k : Fin (2 * m),
      (transmission (lollipopGraph n) (broomOuterEmb hm2 hmn k) : ℤ) +
        (if (broomOuterEmb hm2 hmn k).val = 0 ∨ (broomOuterEmb hm2 hmn k).val = n - 1 then 1 else 0) =
      (transmission (broomGraph n) (broomOuterEmb hm2 hmn k) : ℤ) := by
    intro k
    have h := lollipopGraph_transmission_eq hn4 (broomOuterEmb hm2 hmn k)
    have hcast : (transmission (lollipopGraph n) (broomOuterEmb hm2 hmn k) : ℤ) +
        ((if (broomOuterEmb hm2 hmn k).val = 0 ∨ (broomOuterEmb hm2 hmn k).val = n - 1
          then 1 else 0 : ℕ) : ℤ) =
        (transmission (broomGraph n) (broomOuterEmb hm2 hmn k) : ℤ) := by exact_mod_cast h
    split_ifs at hcast ⊢ <;> simpa using hcast
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (2 * m))))
    (s₂ := Finset.univ) rfl (fun k _ => hpt k)
  rw [Finset.sum_add_distrib] at hsum
  have h2 : ∑ k : Fin (2 * m),
      (if (broomOuterEmb hm2 hmn k).val = 0 ∨ (broomOuterEmb hm2 hmn k).val = n - 1
       then (1 : ℤ) else 0) = 2 := by
    have hsep : ∀ k : Fin (2 * m),
        (if (broomOuterEmb hm2 hmn k).val = 0 ∨ (broomOuterEmb hm2 hmn k).val = n - 1
         then (1 : ℤ) else 0) =
        (if k = ⟨0, by omega⟩ then (1 : ℤ) else 0) + (if k = ⟨1, by omega⟩ then (1 : ℤ) else 0) := by
      intro k
      have hk := k.isLt
      unfold broomOuterEmb
      by_cases hk0 : k.val = 0
      · have heq : k = ⟨0, by omega⟩ := Fin.ext hk0
        have hne : k ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [dif_pos hk0, if_pos (Or.inr rfl), if_pos heq, if_neg hne, add_zero]
      · by_cases hk1 : k.val = 1
        · have heq : k = ⟨1, by omega⟩ := Fin.ext hk1
          have hne : k ≠ ⟨0, by omega⟩ := fun h => hk0 (congrArg Fin.val h)
          have h1m : k.val < m := by omega
          rw [dif_neg hk0, dif_pos h1m, if_pos (Or.inl (by simp only [Fin.val_mk]; omega)),
            if_neg hne, if_pos heq, zero_add]
        · have hne0 : k ≠ ⟨0, by omega⟩ := fun h => hk0 (congrArg Fin.val h)
          have hne1 : k ≠ ⟨1, by omega⟩ := fun h => hk1 (congrArg Fin.val h)
          rw [if_neg hne0, if_neg hne1, add_zero]
          by_cases hkm : k.val < m
          · rw [dif_neg hk0, dif_pos hkm, if_neg (by simp only [Fin.val_mk]; omega)]
          · rw [dif_neg hk0, dif_neg hkm, if_neg (by simp only [Fin.val_mk]; omega)]
    simp_rw [hsep, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rw [h2] at hsum
  exact hsum

/-- Exact algebraic excess on `broomGraph n` for all `n ≥ 10` (`m = n / 3, r = 2 * m`). -/
lemma broom_diag_excess_ge10 {n : ℕ} (hn : 10 ≤ n) :
    let m := n / 3
    let r := 2 * m
    have hm2 : 2 ≤ m := by omega
    have hr : r ≤ n := by omega
    let S : ℤ := ∑ k : Fin r, (transmission (broomGraph n) (broomOuterEmb hm2 hr k) : ℤ)
    let rhs : ℤ := (wienerIndex (broomGraph n) : ℤ) + (Nat.choose (r + 2) 3 : ℤ)
    S > rhs ∧ 162 * (S - rhs) ≥ 5 * (n : ℤ) ^ 3 - 96 * (n : ℤ) ^ 2 := by
  intro m r hm2 hr S rhs
  have hn4 : 4 ≤ n := by omega
  have hS := six_mul_sum_broom_outer_tr hm2 hr
  have hW : 6 * (wienerIndex (broomGraph n) : ℤ) = (n : ℤ) ^ 3 - 7 * (n : ℤ) + 18 := by
    have hnat := six_mul_broomGraph_wienerIndex hn4
    have hcast : 6 * (wienerIndex (broomGraph n) : ℤ) + 7 * (n : ℤ) = (n : ℤ) ^ 3 + 18 := by
      exact_mod_cast hnat
    linarith
  have hC : 6 * (Nat.choose (r + 2) 3 : ℤ) = (r : ℤ) * ((r : ℤ) + 1) * ((r : ℤ) + 2) := by
    exact_mod_cast six_mul_choose_three r
  have hrZ : (r : ℤ) = 2 * (m : ℤ) := by push_cast [r]; ring
  rw [hrZ] at hC
  have h6diff : 6 * (S - rhs) =
      4 * (m : ℤ) ^ 3 - 6 * (m : ℤ) ^ 2 * (n : ℤ) + 6 * (m : ℤ) * (n : ℤ) ^ 2 -
        16 * (m : ℤ) - 6 * (n : ℤ) + 36 -
        ((n : ℤ) ^ 3 - 7 * (n : ℤ) + 18) -
        (2 * (m : ℤ)) * (2 * (m : ℤ) + 1) * (2 * (m : ℤ) + 2) := by
    dsimp only [S, rhs]
    linarith [hS, hW, hC]
  have hrem : n = 3 * m ∨ n = 3 * m + 1 ∨ n = 3 * m + 2 := by omega
  rcases hrem with h0 | h1 | h2
  · have hm4 : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast (show 4 ≤ m by omega)
    have hnZ : (n : ℤ) = 3 * (m : ℤ) := by exact_mod_cast h0
    have hpoly : 6 * (S - rhs) = 5 * (m : ℤ) ^ 3 - 12 * (m : ℤ) ^ 2 - 17 * (m : ℤ) + 18 := by
      rw [h6diff, hnZ]; ring
    have hpos : 6 * (S - rhs) > 0 := by
      rw [hpoly]
      have : 5 * (m : ℤ) ^ 3 - 12 * (m : ℤ) ^ 2 - 17 * (m : ℤ) + 18 =
          ((m : ℤ) - 4) * (5 * (m : ℤ) ^ 2 + 8 * (m : ℤ) + 15) + 78 := by ring
      rw [this]; nlinarith
    refine ⟨by omega, ?_⟩
    rw [hnZ]; nlinarith [hpoly]
  · have hm3 : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast (show 3 ≤ m by omega)
    have hnZ : (n : ℤ) = 3 * (m : ℤ) + 1 := by exact_mod_cast h1
    have hpoly : 6 * (S - rhs) = 5 * (m : ℤ) ^ 3 - 9 * (m : ℤ) ^ 2 - 20 * (m : ℤ) + 18 := by
      rw [h6diff, hnZ]; ring
    have hpos : 6 * (S - rhs) > 0 := by
      rw [hpoly]
      have : 5 * (m : ℤ) ^ 3 - 9 * (m : ℤ) ^ 2 - 20 * (m : ℤ) + 18 =
          ((m : ℤ) - 3) * (5 * (m : ℤ) ^ 2 + 6 * (m : ℤ) - 2) + 12 := by ring
      rw [this]; nlinarith
    refine ⟨by omega, ?_⟩
    rw [hnZ]; nlinarith [hpoly]
  · have hm3 : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast (show 3 ≤ m by omega)
    have hnZ : (n : ℤ) = 3 * (m : ℤ) + 2 := by exact_mod_cast h2
    have hpoly : 6 * (S - rhs) = 5 * (m : ℤ) ^ 3 - 6 * (m : ℤ) ^ 2 - 29 * (m : ℤ) + 12 := by
      rw [h6diff, hnZ]; ring
    have hpos : 6 * (S - rhs) > 0 := by
      rw [hpoly]
      have : 5 * (m : ℤ) ^ 3 - 6 * (m : ℤ) ^ 2 - 29 * (m : ℤ) + 12 =
          ((m : ℤ) - 3) * (5 * (m : ℤ) ^ 2 + 9 * (m : ℤ) - 2) + 6 := by ring
      rw [this]; nlinarith
    refine ⟨by omega, ?_⟩
    rw [hnZ]; nlinarith [hpoly]

/-- **Universal Schur-Horn Refutation on Non-Path Trees (`broomGraph n`, `n ≥ 10`)**:
Simultaneously refutes the Brouwer-type bound for BOTH `D^L(B_n)` and `D^Q(B_n)`. -/
theorem broom_symm_refutation_ge10 {n : ℕ} (hn : 10 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hdiag : ∀ i : Fin n, A i i = (transmission (broomGraph n) i : ℝ)) :
    let r := 2 * (n / 3)
    have hr : r ≤ n := by omega
    sumTopEigenvalues hA hr > brouwerRHS (broomGraph n) r ∧
    162 * (sumTopEigenvalues hA hr - brouwerRHS (broomGraph n) r) ≥
      5 * (n : ℝ) ^ 3 - 96 * (n : ℝ) ^ 2 := by
  intro r hr
  have hm2 : 2 ≤ n / 3 := by omega
  have hschur := schurHorn_diag_le hA hr (broomOuterEmb hm2 hr) (broomOuterEmb_injective hm2 hr)
  simp_rw [hdiag] at hschur
  obtain ⟨hgt, hcub⟩ := broom_diag_excess_ge10 hn
  have hsum_cast : (∑ k : Fin r, (transmission (broomGraph n) (broomOuterEmb hm2 hr k) : ℝ)) =
      ((∑ k : Fin r, (transmission (broomGraph n) (broomOuterEmb hm2 hr k) : ℤ)) : ℝ) := by
    push_cast; rfl
  have hrhs_cast : brouwerRHS (broomGraph n) r =
      (((wienerIndex (broomGraph n) : ℤ) + (Nat.choose (r + 2) 3 : ℤ)) : ℝ) := by
    unfold brouwerRHS; push_cast; rfl
  have hgtR : ((∑ k : Fin r, (transmission (broomGraph n) (broomOuterEmb hm2 hr k) : ℤ)) : ℝ) >
      (((wienerIndex (broomGraph n) : ℤ) + (Nat.choose (r + 2) 3 : ℤ)) : ℝ) := by
    exact_mod_cast hgt
  have hcubR : 162 * (((∑ k : Fin r, (transmission (broomGraph n) (broomOuterEmb hm2 hr k) : ℤ)) : ℝ) -
      (((wienerIndex (broomGraph n) : ℤ) + (Nat.choose (r + 2) 3 : ℤ)) : ℝ)) ≥
      5 * (n : ℝ) ^ 3 - 96 * (n : ℝ) ^ 2 := by
    exact_mod_cast hcub
  rw [hsum_cast] at hschur
  rw [hrhs_cast]
  exact ⟨lt_of_lt_of_le hgtR hschur, by linarith⟩

/-- Exact algebraic excess on `lollipopGraph n` for all `n ≥ 10`, `n ≠ 11` (`r = 2 * (n / 3)`). -/
lemma lollipop_diag_excess_ge10_ne11 {n : ℕ} (hn : 10 ≤ n) (hne11 : n ≠ 11) :
    let m := n / 3
    let r := 2 * m
    have hm2 : 2 ≤ m := by omega
    have hr : r ≤ n := by omega
    let S : ℤ := ∑ k : Fin r, (transmission (lollipopGraph n) (broomOuterEmb hm2 hr k) : ℤ)
    let rhs : ℤ := (wienerIndex (lollipopGraph n) : ℤ) + (Nat.choose (r + 2) 3 : ℤ)
    S > rhs ∧ 162 * (S - rhs) ≥ 5 * (n : ℤ) ^ 3 - 108 * (n : ℤ) ^ 2 := by
  intro m r hm2 hr S rhs
  have hn4 : 4 ≤ n := by omega
  have hSB := six_mul_sum_broom_outer_tr hm2 hr
  have hdiffS := sum_lollipop_outer_tr_add_two hm2 hr
  have hWL := six_mul_lollipopGraph_wienerIndex hn4
  have hWLZ : 6 * (wienerIndex (lollipopGraph n) : ℤ) = (n : ℤ) ^ 3 - 7 * (n : ℤ) + 12 := by
    have hcast : 6 * (wienerIndex (lollipopGraph n) : ℤ) + 7 * (n : ℤ) = (n : ℤ) ^ 3 + 12 := by
      exact_mod_cast hWL
    linarith
  have hC : 6 * (Nat.choose (r + 2) 3 : ℤ) = (r : ℤ) * ((r : ℤ) + 1) * ((r : ℤ) + 2) := by
    exact_mod_cast six_mul_choose_three r
  have hrZ : (r : ℤ) = 2 * (m : ℤ) := by push_cast [r]; ring
  rw [hrZ] at hC
  have h6diff : 6 * (S - rhs) =
      4 * (m : ℤ) ^ 3 - 6 * (m : ℤ) ^ 2 * (n : ℤ) + 6 * (m : ℤ) * (n : ℤ) ^ 2 -
        16 * (m : ℤ) - 6 * (n : ℤ) + 24 -
        ((n : ℤ) ^ 3 - 7 * (n : ℤ) + 12) -
        (2 * (m : ℤ)) * (2 * (m : ℤ) + 1) * (2 * (m : ℤ) + 2) := by
    dsimp only [S, rhs]
    linarith [hSB, hdiffS, hWLZ, hC]
  have hrem : n = 3 * m ∨ n = 3 * m + 1 ∨ n = 3 * m + 2 := by omega
  rcases hrem with h0 | h1 | h2
  · have hm4 : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast (show 4 ≤ m by omega)
    have hnZ : (n : ℤ) = 3 * (m : ℤ) := by exact_mod_cast h0
    have hpoly : 6 * (S - rhs) = 5 * (m : ℤ) ^ 3 - 12 * (m : ℤ) ^ 2 - 17 * (m : ℤ) + 12 := by
      rw [h6diff, hnZ]; ring
    have hpos : 6 * (S - rhs) > 0 := by
      rw [hpoly]
      have : 5 * (m : ℤ) ^ 3 - 12 * (m : ℤ) ^ 2 - 17 * (m : ℤ) + 12 =
          ((m : ℤ) - 4) * (5 * (m : ℤ) ^ 2 + 8 * (m : ℤ) + 15) + 72 := by ring
      rw [this]; nlinarith
    refine ⟨by omega, ?_⟩
    rw [hnZ]; nlinarith [hpoly]
  · have hm3 : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast (show 3 ≤ m by omega)
    have hnZ : (n : ℤ) = 3 * (m : ℤ) + 1 := by exact_mod_cast h1
    have hpoly : 6 * (S - rhs) = 5 * (m : ℤ) ^ 3 - 9 * (m : ℤ) ^ 2 - 20 * (m : ℤ) + 12 := by
      rw [h6diff, hnZ]; ring
    have hpos : 6 * (S - rhs) > 0 := by
      rw [hpoly]
      have : 5 * (m : ℤ) ^ 3 - 9 * (m : ℤ) ^ 2 - 20 * (m : ℤ) + 12 =
          ((m : ℤ) - 3) * (5 * (m : ℤ) ^ 2 + 6 * (m : ℤ) - 2) + 6 := by ring
      rw [this]; nlinarith
    refine ⟨by omega, ?_⟩
    rw [hnZ]; nlinarith [hpoly]
  · have hm4 : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast (show 4 ≤ m by omega)
    have hnZ : (n : ℤ) = 3 * (m : ℤ) + 2 := by exact_mod_cast h2
    have hpoly : 6 * (S - rhs) = 5 * (m : ℤ) ^ 3 - 6 * (m : ℤ) ^ 2 - 29 * (m : ℤ) + 6 := by
      rw [h6diff, hnZ]; ring
    have hpos : 6 * (S - rhs) > 0 := by
      rw [hpoly]
      have : 5 * (m : ℤ) ^ 3 - 6 * (m : ℤ) ^ 2 - 29 * (m : ℤ) + 6 =
          ((m : ℤ) - 4) * (5 * (m : ℤ) ^ 2 + 14 * (m : ℤ) + 27) + 114 := by ring
      rw [this]; nlinarith
    refine ⟨by omega, ?_⟩
    rw [hnZ]; nlinarith [hpoly]

/-- Explicit Schur-Horn diagonal witness for `lollipopGraph 11` at `r = 7`
(`∑_{v ∈ {10, 0, 1, 6, 7, 8, 9}} Tr(v) = 300 > 295 = 211 + 84`). -/
lemma lollipop11_diag_refutation
    {A : Matrix (Fin 11) (Fin 11) ℝ} (hA : A.IsHermitian)
    (hdiag : ∀ i : Fin 11, A i i = (transmission (lollipopGraph 11) i : ℝ)) :
    sumTopEigenvalues hA (show 7 ≤ 11 by decide) > brouwerRHS (lollipopGraph 11) 7 := by
  let f : Fin 7 → Fin 11 := ![10, 0, 1, 6, 7, 8, 9]
  have hf : Function.Injective f := by decide
  have hschur := schurHorn_diag_le hA (show 7 ≤ 11 by decide) f hf
  simp_rw [hdiag] at hschur
  have hS : ∑ k : Fin 7, transmission (lollipopGraph 11) (f k) = 300 := by
    unfold transmission
    simp_rw [lollipopGraph_dist (show 4 ≤ 11 by decide)]
    decide
  have hW : wienerIndex (lollipopGraph 11) = 211 := by
    have h6 := six_mul_lollipopGraph_wienerIndex (show 4 ≤ 11 by decide)
    omega
  have hC : Nat.choose (7 + 2) 3 = 84 := by decide
  have hSR : (∑ k : Fin 7, (transmission (lollipopGraph 11) (f k) : ℝ)) = 300 := by
    exact_mod_cast hS
  rw [hSR] at hschur
  unfold brouwerRHS
  rw [hW, hC]
  push_cast
  linarith

/-- **Universal Schur-Horn Refutation on Unicyclic Lollipop Graphs (`lollipopGraph n`, `n ≥ 10`)**:
Simultaneously refutes the Brouwer-type bound for BOTH `D^L(L_n)` and `D^Q(L_n)`. -/
theorem lollipop_symm_refutation_ge10 {n : ℕ} (hn : 10 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hdiag : ∀ i : Fin n, A i i = (transmission (lollipopGraph n) i : ℝ)) :
    ∃ (r : ℕ) (hr : 1 ≤ r ∧ r < n),
      sumTopEigenvalues hA (le_of_lt hr.2) > brouwerRHS (lollipopGraph n) r := by
  by_cases h11 : n = 11
  · subst h11
    exact ⟨7, ⟨by decide, by decide⟩, lollipop11_diag_refutation hA hdiag⟩
  · let r := 2 * (n / 3)
    have hr_lt : r < n := by omega
    have hr_pos : 1 ≤ r := by omega
    have hm2 : 2 ≤ n / 3 := by omega
    have hr_le : r ≤ n := le_of_lt hr_lt
    have hschur := schurHorn_diag_le hA hr_le (broomOuterEmb hm2 hr_le)
      (broomOuterEmb_injective hm2 hr_le)
    simp_rw [hdiag] at hschur
    obtain ⟨hgt, _⟩ := lollipop_diag_excess_ge10_ne11 hn h11
    have hsum_cast : (∑ k : Fin r, (transmission (lollipopGraph n) (broomOuterEmb hm2 hr_le k) : ℝ)) =
        ((∑ k : Fin r, (transmission (lollipopGraph n) (broomOuterEmb hm2 hr_le k) : ℤ)) : ℝ) := by
      push_cast; rfl
    have hrhs_cast : brouwerRHS (lollipopGraph n) r =
        (((wienerIndex (lollipopGraph n) : ℤ) + (Nat.choose (r + 2) 3 : ℤ)) : ℝ) := by
      unfold brouwerRHS; push_cast; rfl
    have hgtR : ((∑ k : Fin r, (transmission (lollipopGraph n) (broomOuterEmb hm2 hr_le k) : ℤ)) : ℝ) >
        (((wienerIndex (lollipopGraph n) : ℤ) + (Nat.choose (r + 2) 3 : ℤ)) : ℝ) := by
      exact_mod_cast hgt
    rw [hsum_cast] at hschur
    refine ⟨r, ⟨hr_pos, hr_lt⟩, ?_⟩
    rw [hrhs_cast]
    exact lt_of_lt_of_le hgtR hschur

/-- Explicit cubic divergence on unicyclic lollipop graphs (`n ≥ 12`, `r = 2 * (n / 3)`). -/
theorem lollipop_cubic_divergence_ge12 {n : ℕ} (hn : 12 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hdiag : ∀ i : Fin n, A i i = (transmission (lollipopGraph n) i : ℝ)) :
    let r := 2 * (n / 3)
    have hr : r ≤ n := by omega
    162 * (sumTopEigenvalues hA hr - brouwerRHS (lollipopGraph n) r) ≥
      5 * (n : ℝ) ^ 3 - 108 * (n : ℝ) ^ 2 := by
  intro r hr
  have hm2 : 2 ≤ n / 3 := by omega
  have hschur := schurHorn_diag_le hA hr (broomOuterEmb hm2 hr) (broomOuterEmb_injective hm2 hr)
  simp_rw [hdiag] at hschur
  obtain ⟨_, hcub⟩ := lollipop_diag_excess_ge10_ne11 (show 10 ≤ n by omega) (show n ≠ 11 by omega)
  have hsum_cast : (∑ k : Fin r, (transmission (lollipopGraph n) (broomOuterEmb hm2 hr k) : ℝ)) =
      ((∑ k : Fin r, (transmission (lollipopGraph n) (broomOuterEmb hm2 hr k) : ℤ)) : ℝ) := by
    push_cast; rfl
  have hrhs_cast : brouwerRHS (lollipopGraph n) r =
      (((wienerIndex (lollipopGraph n) : ℤ) + (Nat.choose (r + 2) 3 : ℤ)) : ℝ) := by
    unfold brouwerRHS; push_cast; rfl
  have hcubR : 162 * (((∑ k : Fin r, (transmission (lollipopGraph n) (broomOuterEmb hm2 hr k) : ℤ)) : ℝ) -
      (((wienerIndex (lollipopGraph n) : ℤ) + (Nat.choose (r + 2) 3 : ℤ)) : ℝ)) ≥
      5 * (n : ℝ) ^ 3 - 108 * (n : ℝ) ^ 2 := by
    exact_mod_cast hcub
  rw [hsum_cast] at hschur
  rw [hrhs_cast]
  linarith

end BroomAndLollipopAsymptotic

end DistLapBrouwer
