import DistLapBrouwer.AsymptoticRefutation
import DistLapBrouwer.SmallCases

/-!
# Master Theorems: Complete Infinite-Family Refutation of the Distance Laplacian Brouwer Conjecture

This module packages the six main theorems refuting the Zhou-Wang-Chai (2025) distance Laplacian
analog of Brouwer's conjecture (and simultaneously the corresponding distance signless Laplacian
bound) across every order `n ≥ 4` (paths), every order `n ≥ 5` (non-path trees), every order
`n ≥ 6` (unicyclic non-trees), diameter-3 non-path trees (`DS(2, 2)`), and with explicit cubic
divergence `Ω(n^3)`.
-/

namespace DistLapBrouwer

/-- **Master Theorem 1 (All Paths `P_n`, `n ≥ 4`)**:
For every integer `n ≥ 4`, the path graph `P_n` is connected and strictly violates the
Zhou-Wang-Chai (2025) distance Laplacian Brouwer conjecture for some `1 ≤ r < n`. -/
theorem zhou_wang_chai_refuted_all_paths {n : ℕ} (hn : 4 ≤ n) :
    (pathGraph n).Connected ∧
    ∃ (r : ℕ) (hr : 1 ≤ r ∧ r < n),
      sumTopEigenvalues (distLaplacian_isHermitian (pathGraph n)) (le_of_lt hr.2) >
        brouwerRHS (pathGraph n) r := by
  refine ⟨pathGraph_connected (by omega), ?_⟩
  by_cases h9 : 9 ≤ n
  · refine ⟨2 * (n / 3), ⟨by omega, by omega⟩, ?_⟩
    exact (path_symm_refutation_ge9 h9 (distLaplacian_isHermitian (pathGraph n))
      (distLaplacian_diag (pathGraph n))).1
  · have hcases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, ⟨by decide, by decide⟩, path4_refutation⟩
    · exact ⟨3, ⟨by decide, by decide⟩, path5_refutation⟩
    · exact ⟨4, ⟨by decide, by decide⟩, path6_refutation⟩
    · exact ⟨4, ⟨by decide, by decide⟩, path7_refutation⟩
    · exact ⟨5, ⟨by decide, by decide⟩, path8_refutation⟩

/-- **Master Theorem 2 (All Non-Path Trees `B_n`, `n ≥ 5`)**:
For every integer `n ≥ 5`, the broom tree `B_n` is connected, is NOT a path (it has a vertex of
degree at least 3), and strictly violates the Zhou-Wang-Chai (2025) conjecture for some `1 ≤ r < n`. -/
theorem zhou_wang_chai_refuted_all_nonpath_trees {n : ℕ} (hn : 5 ≤ n) :
    (broomGraph n).Connected ∧
    (∃ v a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (broomGraph n).Adj v a ∧ (broomGraph n).Adj v b ∧ (broomGraph n).Adj v c) ∧
    ∃ (r : ℕ) (hr : 1 ≤ r ∧ r < n),
      sumTopEigenvalues (distLaplacian_isHermitian (broomGraph n)) (le_of_lt hr.2) >
        brouwerRHS (broomGraph n) r := by
  refine ⟨broomGraph_connected (by omega), broomGraph_exists_three_neighbors (by omega), ?_⟩
  by_cases h10 : 10 ≤ n
  · refine ⟨2 * (n / 3), ⟨by omega, by omega⟩, ?_⟩
    exact (broom_symm_refutation_ge10 h10 (distLaplacian_isHermitian (broomGraph n))
      (distLaplacian_diag (broomGraph n))).1
  · have hcases : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, ⟨by decide, by decide⟩, broom5_refutation⟩
    · exact ⟨4, ⟨by decide, by decide⟩, broom6_refutation⟩
    · exact ⟨4, ⟨by decide, by decide⟩, broom7_refutation⟩
    · exact ⟨5, ⟨by decide, by decide⟩, broom8_refutation⟩
    · exact ⟨6, ⟨by decide, by decide⟩, broom9_refutation⟩

/-- **Master Theorem 3 (All Unicyclic Non-Trees `L_n = L(K_3, P_{n-3})`, `n ≥ 6`)**:
For every integer `n ≥ 6`, the lollipop graph `L_n` is connected, contains a triangle `K_3`
(hence is neither a path nor a tree), and strictly violates the Zhou-Wang-Chai (2025) conjecture. -/
theorem zhou_wang_chai_refuted_all_unicyclic {n : ℕ} (hn : 6 ≤ n) :
    (lollipopGraph n).Connected ∧
    (∃ a b c : Fin n, (lollipopGraph n).Adj a b ∧ (lollipopGraph n).Adj b c ∧
      (lollipopGraph n).Adj c a) ∧
    ∃ (r : ℕ) (hr : 1 ≤ r ∧ r < n),
      sumTopEigenvalues (distLaplacian_isHermitian (lollipopGraph n)) (le_of_lt hr.2) >
        brouwerRHS (lollipopGraph n) r := by
  refine ⟨lollipopGraph_connected (by omega), lollipopGraph_has_triangle (by omega), ?_⟩
  by_cases h10 : 10 ≤ n
  · exact lollipop_symm_refutation_ge10 h10 (distLaplacian_isHermitian (lollipopGraph n))
      (distLaplacian_diag (lollipopGraph n))
  · have hcases : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨4, ⟨by decide, by decide⟩, lollipop6_refutation⟩
    · exact ⟨4, ⟨by decide, by decide⟩, lollipop7_refutation⟩
    · exact ⟨5, ⟨by decide, by decide⟩, lollipop8_refutation⟩
    · exact ⟨6, ⟨by decide, by decide⟩, lollipop9_refutation⟩

/-- **Master Theorem 4 (Diameter-3 Non-Path Tree `DS(2, 2)`, `n = 6`)**:
The connected 6-vertex double star `DS(2, 2)` has diameter at most `3` and strictly violates the
Zhou-Wang-Chai (2025) conjecture at `r = 3` (with `W = 29`, `C(5, 3) = 10`, and partial sum `≥ 41 > 39`). -/
theorem zhou_wang_chai_refuted_diam3_doubleStar22 :
    doubleStar22.Connected ∧
    (∀ u v : Fin 6, doubleStar22.dist u v ≤ 3) ∧
    sumTopEigenvalues (distLaplacian_isHermitian doubleStar22) (show 3 ≤ 6 by decide) >
      brouwerRHS doubleStar22 3 :=
  ⟨doubleStar22_connected, doubleStar22_diam_le_three, doubleStar22_refutation⟩

/-- **Master Theorem 5 (Distance Signless Laplacian `D^Q` Refutation on Non-Paths)**:
For every `n ≥ 10`, BOTH non-path trees (`broomGraph n`) AND unicyclic non-trees (`lollipopGraph n`)
strictly violate `∑_{i=1}^r ρ_i^Q(G) ≤ W(G) + C(r + 2, 3)` (and `B_6`, `L_6` already violate at
`n = 6, k = 3`). -/
theorem dist_signless_laplacian_refuted_ge10 {n : ℕ} (hn : 10 ≤ n) :
    (∃ (r : ℕ) (hr : 1 ≤ r ∧ r < n),
      sumTopEigenvalues (distSignlessLaplacian_isHermitian (broomGraph n)) (le_of_lt hr.2) >
        brouwerRHS (broomGraph n) r) ∧
    (∃ (r : ℕ) (hr : 1 ≤ r ∧ r < n),
      sumTopEigenvalues (distSignlessLaplacian_isHermitian (lollipopGraph n)) (le_of_lt hr.2) >
        brouwerRHS (lollipopGraph n) r) := by
  refine ⟨⟨2 * (n / 3), ⟨by omega, by omega⟩, ?_⟩, ?_⟩
  · exact (broom_symm_refutation_ge10 hn (distSignlessLaplacian_isHermitian (broomGraph n))
      (distSignlessLaplacian_diag (broomGraph n))).1
  · exact lollipop_symm_refutation_ge10 hn (distSignlessLaplacian_isHermitian (lollipopGraph n))
      (distSignlessLaplacian_diag (lollipopGraph n))

/-- **Master Theorem 6 (Cubic Divergence `Ω(n^3)` for Both `D^L` and `D^Q`)**:
For every `n ≥ 12`, with `r = 2 * (n / 3)`, the violation exceeds `(5 n^3 - 108 n^2) / 162`
simultaneously across paths `P_n`, non-path broom trees `B_n`, and unicyclic lollipops `L_n`,
for BOTH the distance Laplacian `D^L` and the distance signless Laplacian `D^Q`. -/
theorem cubic_divergence_both_laplacians {n : ℕ} (hn : 12 ≤ n) :
    let r := 2 * (n / 3)
    have hr : r ≤ n := by omega
    162 * (sumTopEigenvalues (distLaplacian_isHermitian (pathGraph n)) hr -
      brouwerRHS (pathGraph n) r) ≥ 5 * (n : ℝ) ^ 3 - 72 * (n : ℝ) ^ 2 ∧
    162 * (sumTopEigenvalues (distSignlessLaplacian_isHermitian (pathGraph n)) hr -
      brouwerRHS (pathGraph n) r) ≥ 5 * (n : ℝ) ^ 3 - 72 * (n : ℝ) ^ 2 ∧
    162 * (sumTopEigenvalues (distLaplacian_isHermitian (broomGraph n)) hr -
      brouwerRHS (broomGraph n) r) ≥ 5 * (n : ℝ) ^ 3 - 96 * (n : ℝ) ^ 2 ∧
    162 * (sumTopEigenvalues (distSignlessLaplacian_isHermitian (broomGraph n)) hr -
      brouwerRHS (broomGraph n) r) ≥ 5 * (n : ℝ) ^ 3 - 96 * (n : ℝ) ^ 2 ∧
    162 * (sumTopEigenvalues (distLaplacian_isHermitian (lollipopGraph n)) hr -
      brouwerRHS (lollipopGraph n) r) ≥ 5 * (n : ℝ) ^ 3 - 108 * (n : ℝ) ^ 2 ∧
    162 * (sumTopEigenvalues (distSignlessLaplacian_isHermitian (lollipopGraph n)) hr -
      brouwerRHS (lollipopGraph n) r) ≥ 5 * (n : ℝ) ^ 3 - 108 * (n : ℝ) ^ 2 := by
  intro r hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (path_symm_refutation_ge9 (by omega) (distLaplacian_isHermitian (pathGraph n))
      (distLaplacian_diag (pathGraph n))).2
  · exact (path_symm_refutation_ge9 (by omega) (distSignlessLaplacian_isHermitian (pathGraph n))
      (distSignlessLaplacian_diag (pathGraph n))).2
  · exact (broom_symm_refutation_ge10 (by omega) (distLaplacian_isHermitian (broomGraph n))
      (distLaplacian_diag (broomGraph n))).2
  · exact (broom_symm_refutation_ge10 (by omega) (distSignlessLaplacian_isHermitian (broomGraph n))
      (distSignlessLaplacian_diag (broomGraph n))).2
  · exact lollipop_cubic_divergence_ge12 hn (distLaplacian_isHermitian (lollipopGraph n))
      (distLaplacian_diag (lollipopGraph n))
  · exact lollipop_cubic_divergence_ge12 hn (distSignlessLaplacian_isHermitian (lollipopGraph n))
      (distSignlessLaplacian_diag (lollipopGraph n))

end DistLapBrouwer
