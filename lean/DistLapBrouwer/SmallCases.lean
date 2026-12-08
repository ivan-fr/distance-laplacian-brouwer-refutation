import DistLapBrouwer.GraphDistances

/-!
# Exact Integer-Vector Ky Fan Refutations for All Small Boundary Orders

Using a single exact `ℤ`/`ℚ`-to-`ℝ` Ky Fan bridge (`kyFan_int_cert`), we discharge every small order
not covered by the diagonal Schur-Horn lower bound via explicit pairwise-orthogonal integer vectors
checked purely in the Lean 4 kernel (`decide`, with ZERO `native_decide` and ZERO floating point):

- Paths `P_4, P_5, P_6, P_7, P_8` (`D^L`), closing all `n ≥ 4` together with `AsymptoticRefutation`.
- Diameter-3 non-path tree `DS(2, 2)` (`n = 6, r = 3`: Rayleigh sum `41 > 39`).
- Non-path broom trees `B_5, B_6, B_7, B_8, B_9` (`D^L`) and `B_6` (`D^Q`), closing all `n ≥ 5`.
- Unicyclic lollipops `L_6, L_7, L_8, L_9` (`D^L`) and `L_6` (`D^Q`), closing all `n ≥ 6`.
-/

open scoped BigOperators

namespace DistLapBrouwer

section Bridge

/-- Exact integer-vector Ky Fan bridge: casts pure-`ℤ` orthogonality, positivity, and cleared-denominator
Rayleigh-quotient sum excess directly into `ℝ` via `kyFan_orthogonal_le`. All finite verification
hypotheses are decidable over `ℤ` with zero `ℚ` division or floating point. -/
lemma kyFan_int_cert {n r : ℕ} (hr : r ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (M : Fin n → Fin n → ℤ) (hAM : ∀ i j, A i j = (M i j : ℝ))
    (V : Fin r → Fin n → ℤ) (rhs : ℕ)
    (hpos : ∀ k : Fin r, 0 < ∑ i : Fin n, (V k i) ^ 2)
    (horth : ∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → ∑ i : Fin n, V k₁ i * V k₂ i = 0)
    (hstrict : (rhs : ℤ) * (∏ k : Fin r, ∑ i : Fin n, (V k i) ^ 2) <
      ∑ k : Fin r, (∑ i : Fin n, ∑ j : Fin n, V k i * M i j * V k j) *
        (∏ l ∈ Finset.univ.erase k, ∑ i : Fin n, (V l i) ^ 2)) :
    (rhs : ℝ) < sumTopEigenvalues hA hr := by
  let vR : Fin r → Fin n → ℝ := fun k i => (V k i : ℝ)
  let denR : Fin r → ℝ := fun k => ∑ i : Fin n, (vR k i) ^ 2
  let numR : Fin r → ℝ := fun k => ∑ i : Fin n, ∑ j : Fin n, vR k i * A i j * vR k j
  have hposR : ∀ k : Fin r, 0 < denR k := fun k => by
    have : ((0 : ℤ) : ℝ) < ((∑ i : Fin n, (V k i) ^ 2 : ℤ) : ℝ) := by exact_mod_cast hpos k
    simpa [denR, vR] using this
  have horthR : ∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → ∑ i : Fin n, vR k₁ i * vR k₂ i = 0 := fun k₁ k₂ hne => by
    have : ((∑ i : Fin n, V k₁ i * V k₂ i : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
      exact_mod_cast horth k₁ k₂ hne
    simpa [vR] using this
  have hky := kyFan_orthogonal_le hA hr vR hposR horthR
  have hD_pos : 0 < ∏ k : Fin r, denR k :=
    Finset.prod_pos fun k _ => hposR k
  have hstrictR : (rhs : ℝ) * (∏ k : Fin r, denR k) <
      ∑ k : Fin r, numR k * (∏ l ∈ Finset.univ.erase k, denR l) := by
    have hcast : (((rhs : ℤ) * (∏ k : Fin r, ∑ i : Fin n, (V k i) ^ 2) : ℤ) : ℝ) <
        ((∑ k : Fin r, (∑ i : Fin n, ∑ j : Fin n, V k i * M i j * V k j) *
          (∏ l ∈ Finset.univ.erase k, ∑ i : Fin n, (V l i) ^ 2) : ℤ) : ℝ) := by
      exact_mod_cast hstrict
    simpa only [denR, numR, vR, hAM, Int.cast_mul, Int.cast_natCast, Int.cast_prod, Int.cast_sum,
      Int.cast_pow] using hcast
  have hclear : (∑ k : Fin r, numR k / denR k) * (∏ k : Fin r, denR k) =
      ∑ k : Fin r, numR k * (∏ l ∈ Finset.univ.erase k, denR l) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hprod : denR k * (∏ l ∈ Finset.univ.erase k, denR l) = ∏ l : Fin r, denR l :=
      Finset.mul_prod_erase Finset.univ denR (Finset.mem_univ k)
    rw [← hprod, div_mul_eq_mul_div, ← mul_assoc, mul_comm (numR k) (denR k), mul_assoc,
      mul_div_cancel_left₀ _ (ne_of_gt (hposR k))]
  have hlt : (rhs : ℝ) < ∑ k : Fin r, numR k / denR k := by
    refine lt_of_mul_lt_mul_right ?_ (le_of_lt hD_pos)
    rwa [hclear]
  exact lt_of_lt_of_le hlt hky

/-- Computable integer distance Laplacian built from an explicit distance table `d`. -/
def intDL {n : ℕ} (d : Fin n → Fin n → ℕ) (i j : Fin n) : ℤ :=
  if i = j then ((∑ u : Fin n, d i u : ℕ) : ℤ) else -((d i j : ℕ) : ℤ)

/-- Computable integer distance signless Laplacian built from an explicit distance table `d`. -/
def intDQ {n : ℕ} (d : Fin n → Fin n → ℕ) (i j : Fin n) : ℤ :=
  if i = j then ((∑ u : Fin n, d i u : ℕ) : ℤ) else ((d i j : ℕ) : ℤ)

lemma distLaplacian_eq_intDL {n : ℕ} (G : SimpleGraph (Fin n)) (d : Fin n → Fin n → ℕ)
    (hd : ∀ i j, G.dist i j = d i j) (i j : Fin n) :
    distLaplacian G i j = (intDL d i j : ℝ) := by
  unfold distLaplacian intDL transmission
  simp only [Matrix.of_apply, hd]
  split_ifs <;> simp

lemma distSignlessLaplacian_eq_intDQ {n : ℕ} (G : SimpleGraph (Fin n)) (d : Fin n → Fin n → ℕ)
    (hd : ∀ i j, G.dist i j = d i j) (i j : Fin n) :
    distSignlessLaplacian G i j = (intDQ d i j : ℝ) := by
  unfold distSignlessLaplacian intDQ transmission
  simp only [Matrix.of_apply, hd]
  split_ifs <;> simp

/-- Computable path distance function on `Fin n`. -/
def pathDistFun (n : ℕ) (u v : Fin n) : ℕ := Int.natAbs ((u.val : ℤ) - v.val)

end Bridge

/-! ## 1. Small Paths `P_4, P_5, P_6, P_7, P_8` (`D^L`) -/

section SmallPaths

/-- `P_4` (`n = 4, r = 2`): orthogonal vectors `(-1,0,0,1)` and `(-1,1,1,-1)` give
Rayleigh sum `9 + 6 = 15 > 14 = W(P_4) + C(4, 3)`. -/
theorem path4_refutation :
    sumTopEigenvalues (distLaplacian_isHermitian (pathGraph 4)) (show 2 ≤ 4 by decide) >
      brouwerRHS (pathGraph 4) 2 := by
  have hW : wienerIndex (pathGraph 4) = 10 := by
    have := six_mul_pathGraph_wienerIndex 4; omega
  have hrhs : brouwerRHS (pathGraph 4) 2 = ((14 : ℕ) : ℝ) := by
    unfold brouwerRHS; rw [hW]; norm_num [Nat.choose]
  rw [hrhs]
  let V : Fin 2 → Fin 4 → ℤ := ![ ![-1, 0, 0, 1], ![-1, 1, 1, -1] ]
  exact kyFan_int_cert (show 2 ≤ 4 by decide) (distLaplacian_isHermitian (pathGraph 4))
    (intDL (pathDistFun 4)) (distLaplacian_eq_intDL _ _ (pathGraph_dist 4)) V 14
    (by decide) (by decide) (by decide)

/-- `P_5` (`n = 5, r = 3`): orthogonal vectors `(1,0,0,0,-1)`, `(0,1,0,-1,0)`, `(1,0,-2,0,1)`
give exact rational Rayleigh sum `14 + 9 + 26/3 = 95/3 > 30 = W(P_5) + C(5, 3)`. -/
theorem path5_refutation :
    sumTopEigenvalues (distLaplacian_isHermitian (pathGraph 5)) (show 3 ≤ 5 by decide) >
      brouwerRHS (pathGraph 5) 3 := by
  have hW : wienerIndex (pathGraph 5) = 20 := by
    have := six_mul_pathGraph_wienerIndex 5; omega
  have hrhs : brouwerRHS (pathGraph 5) 3 = ((30 : ℕ) : ℝ) := by
    unfold brouwerRHS; rw [hW]; norm_num [Nat.choose]
  rw [hrhs]
  let V : Fin 3 → Fin 5 → ℤ :=
    ![ ![1, 0, 0, 0, -1], ![0, 1, 0, -1, 0], ![1, 0, -2, 0, 1] ]
  exact kyFan_int_cert (show 3 ≤ 5 by decide) (distLaplacian_isHermitian (pathGraph 5))
    (intDL (pathDistFun 5)) (distLaplacian_eq_intDL _ _ (pathGraph_dist 5)) V 30
    (by decide) (by decide) (by decide)

/-- `P_6` (`n = 6, r = 4`): orthogonal `{-1, 0, 1}` vectors give `175/3 > 55 = W(P_6) + C(6, 3)`. -/
theorem path6_refutation :
    sumTopEigenvalues (distLaplacian_isHermitian (pathGraph 6)) (show 4 ≤ 6 by decide) >
      brouwerRHS (pathGraph 6) 4 := by
  have hW : wienerIndex (pathGraph 6) = 35 := by
    have := six_mul_pathGraph_wienerIndex 6; omega
  have hrhs : brouwerRHS (pathGraph 6) 4 = ((55 : ℕ) : ℝ) := by
    unfold brouwerRHS; rw [hW]; norm_num [Nat.choose]
  rw [hrhs]
  let V : Fin 4 → Fin 6 → ℤ :=
    ![ ![1, 1, 0, 0, -1, -1],
       ![1, -1, -1, -1, -1, 1],
       ![-1, 1, 0, 0, -1, 1],
       ![0, -1, 1, 1, -1, 0] ]
  exact kyFan_int_cert (show 4 ≤ 6 by decide) (distLaplacian_isHermitian (pathGraph 6))
    (intDL (pathDistFun 6)) (distLaplacian_eq_intDL _ _ (pathGraph_dist 6)) V 55
    (by decide) (by decide) (by decide)

/-- `P_7` (`n = 7, r = 4`): orthogonal `{-1, 0, 1}` vectors give `388/5 > 76 = W(P_7) + C(6, 3)`. -/
theorem path7_refutation :
    sumTopEigenvalues (distLaplacian_isHermitian (pathGraph 7)) (show 4 ≤ 7 by decide) >
      brouwerRHS (pathGraph 7) 4 := by
  have hW : wienerIndex (pathGraph 7) = 56 := by
    have := six_mul_pathGraph_wienerIndex 7; omega
  have hrhs : brouwerRHS (pathGraph 7) 4 = ((76 : ℕ) : ℝ) := by
    unfold brouwerRHS; rw [hW]; norm_num [Nat.choose]
  rw [hrhs]
  let V : Fin 4 → Fin 7 → ℤ :=
    ![ ![-1, -1, 0, 0, 0, 1, 1],
       ![1, 0, 0, 0, 0, 0, 1],
       ![-1, 1, 0, 0, 0, -1, 1],
       ![0, -1, 1, 1, 1, -1, 0] ]
  exact kyFan_int_cert (show 4 ≤ 7 by decide) (distLaplacian_isHermitian (pathGraph 7))
    (intDL (pathDistFun 7)) (distLaplacian_eq_intDL _ _ (pathGraph_dist 7)) V 76
    (by decide) (by decide) (by decide)

/-- `P_8` (`n = 8, r = 5`): orthogonal `{-1, 0, 1}` vectors give `373/3 > 119 = W(P_8) + C(7, 3)`. -/
theorem path8_refutation :
    sumTopEigenvalues (distLaplacian_isHermitian (pathGraph 8)) (show 5 ≤ 8 by decide) >
      brouwerRHS (pathGraph 8) 5 := by
  have hW : wienerIndex (pathGraph 8) = 84 := by
    have := six_mul_pathGraph_wienerIndex 8; omega
  have hrhs : brouwerRHS (pathGraph 8) 5 = ((119 : ℕ) : ℝ) := by
    unfold brouwerRHS; rw [hW]; norm_num [Nat.choose]
  rw [hrhs]
  let V : Fin 5 → Fin 8 → ℤ :=
    ![ ![-1, -1, 0, 0, 0, 0, 1, 1],
       ![1, 0, 0, 0, 0, 0, 0, 1],
       ![-1, 1, 0, 0, 0, 0, -1, 1],
       ![0, 1, -1, -1, -1, -1, 1, 0],
       ![0, 0, 1, 0, 0, -1, 0, 0] ]
  exact kyFan_int_cert (show 5 ≤ 8 by decide) (distLaplacian_isHermitian (pathGraph 8))
    (intDL (pathDistFun 8)) (distLaplacian_eq_intDL _ _ (pathGraph_dist 8)) V 119
    (by decide) (by decide) (by decide)

end SmallPaths

/-! ## 2. Diameter-3 Non-Path Tree `DS(2, 2)` (`n = 6, r = 3`) -/

section DoubleStarCase

/-- `DS(2, 2)` (`n = 6, D = 3, r = 3`): orthogonal `{-1, 0, 1}` vectors give exact integer
Rayleigh sum `13 + 13 + 15 = 41 > 39 = W(DS(2, 2)) + C(5, 3)`. -/
theorem doubleStar22_refutation :
    sumTopEigenvalues (distLaplacian_isHermitian doubleStar22) (show 3 ≤ 6 by decide) >
      brouwerRHS doubleStar22 3 := by
  have hrhs : brouwerRHS doubleStar22 3 = ((39 : ℕ) : ℝ) := by
    unfold brouwerRHS; rw [doubleStar22_wienerIndex]; norm_num [Nat.choose]
  rw [hrhs]
  let V : Fin 3 → Fin 6 → ℤ :=
    ![ ![0, 0, 1, -1, 0, 0],
       ![0, 0, 0, 0, 1, -1],
       ![0, 0, 1, 1, -1, -1] ]
  exact kyFan_int_cert (show 3 ≤ 6 by decide) (distLaplacian_isHermitian doubleStar22)
    (intDL ds22Dist) (distLaplacian_eq_intDL _ _ doubleStar22_dist) V 39
    (by decide) (by decide) (by decide)

end DoubleStarCase

/-! ## 3. Small Non-Path Brooms `B_5, B_6, B_7, B_8, B_9` (`D^L`) and `B_6` (`D^Q`) -/

section SmallBrooms

theorem broom5_refutation :
    sumTopEigenvalues (distLaplacian_isHermitian (broomGraph 5)) (show 3 ≤ 5 by decide) >
      brouwerRHS (broomGraph 5) 3 := by
  have hW : wienerIndex (broomGraph 5) = 18 := by
    have := six_mul_broomGraph_wienerIndex (show 4 ≤ 5 by decide); omega
  have hrhs : brouwerRHS (broomGraph 5) 3 = ((28 : ℕ) : ℝ) := by
    unfold brouwerRHS; rw [hW]; norm_num [Nat.choose]
  rw [hrhs]
  let V : Fin 3 → Fin 5 → ℤ :=
    ![ ![1, 0, 0, -2, 1], ![-1, 0, 0, 0, 1], ![-1, 0, 2, -1, -1] ]
  exact kyFan_int_cert (show 3 ≤ 5 by decide) (distLaplacian_isHermitian (broomGraph 5))
    (intDL (broomDistFun 5)) (distLaplacian_eq_intDL _ _ (broomGraph_dist (by decide))) V 28
    (by decide) (by decide) (by decide)

theorem broom6_refutation :
    sumTopEigenvalues (distLaplacian_isHermitian (broomGraph 6)) (show 4 ≤ 6 by decide) >
      brouwerRHS (broomGraph 6) 4 := by
  have hW : wienerIndex (broomGraph 6) = 32 := by
    have := six_mul_broomGraph_wienerIndex (show 4 ≤ 6 by decide); omega
  have hrhs : brouwerRHS (broomGraph 6) 4 = ((52 : ℕ) : ℝ) := by
    unfold brouwerRHS; rw [hW]; norm_num [Nat.choose]
  rw [hrhs]
  let V : Fin 4 → Fin 6 → ℤ :=
    ![ ![1, 0, 0, 0, -2, 1],
       ![1, 0, 0, 0, 0, -1],
       ![-1, 0, 1, 1, -1, -1],
       ![-4, 15, 9, -21, -4, -4] ]
  exact kyFan_int_cert (show 4 ≤ 6 by decide) (distLaplacian_isHermitian (broomGraph 6))
    (intDL (broomDistFun 6)) (distLaplacian_eq_intDL _ _ (broomGraph_dist (by decide))) V 52
    (by decide) (by decide) (by decide)

theorem broom7_refutation :
    sumTopEigenvalues (distLaplacian_isHermitian (broomGraph 7)) (show 4 ≤ 7 by decide) >
      brouwerRHS (broomGraph 7) 4 := by
  have hW : wienerIndex (broomGraph 7) = 52 := by
    have := six_mul_broomGraph_wienerIndex (show 4 ≤ 7 by decide); omega
  have hrhs : brouwerRHS (broomGraph 7) 4 = ((72 : ℕ) : ℝ) := by
    unfold brouwerRHS; rw [hW]; norm_num [Nat.choose]
  rw [hrhs]
  let V : Fin 4 → Fin 7 → ℤ :=
    ![ ![-1, 0, 0, 0, 1, 1, -1],
       ![1, 0, 0, 0, 0, 0, -1],
       ![-1, 0, 0, 2, 1, -3, -1],
       ![9, -16, -16, -10, 23, -5, 9] ]
  exact kyFan_int_cert (show 4 ≤ 7 by decide) (distLaplacian_isHermitian (broomGraph 7))
    (intDL (broomDistFun 7)) (distLaplacian_eq_intDL _ _ (broomGraph_dist (by decide))) V 72
    (by decide) (by decide) (by decide)

theorem broom8_refutation :
    sumTopEigenvalues (distLaplacian_isHermitian (broomGraph 8)) (show 5 ≤ 8 by decide) >
      brouwerRHS (broomGraph 8) 5 := by
  have hW : wienerIndex (broomGraph 8) = 79 := by
    have := six_mul_broomGraph_wienerIndex (show 4 ≤ 8 by decide); omega
  have hrhs : brouwerRHS (broomGraph 8) 5 = ((114 : ℕ) : ℝ) := by
    unfold brouwerRHS; rw [hW]; norm_num [Nat.choose]
  rw [hrhs]
  let V : Fin 5 → Fin 8 → ℤ :=
    ![ ![1, 0, 0, 0, 0, -1, -1, 1],
       ![1, 0, 0, 0, -2, -1, 3, 1],
       ![1, 0, 0, 0, 0, 0, 0, -1],
       ![-9, 16, 16, 16, 10, -23, 5, -9],
       ![-3, 31, -2, -2, -26, 7, -13, -3] ]
  exact kyFan_int_cert (show 5 ≤ 8 by decide) (distLaplacian_isHermitian (broomGraph 8))
    (intDL (broomDistFun 8)) (distLaplacian_eq_intDL _ _ (broomGraph_dist (by decide))) V 114
    (by decide) (by decide) (by decide)

theorem broom9_refutation :
    sumTopEigenvalues (distLaplacian_isHermitian (broomGraph 9)) (show 6 ≤ 9 by decide) >
      brouwerRHS (broomGraph 9) 6 := by
  have hW : wienerIndex (broomGraph 9) = 114 := by
    have := six_mul_broomGraph_wienerIndex (show 4 ≤ 9 by decide); omega
  have hrhs : brouwerRHS (broomGraph 9) 6 = ((170 : ℕ) : ℝ) := by
    unfold brouwerRHS; rw [hW]; norm_num [Nat.choose]
  rw [hrhs]
  let V : Fin 6 → Fin 9 → ℤ :=
    ![ ![1, 0, 0, 0, 0, 0, -1, -1, 1],
       ![1, 0, 0, 0, 0, -2, -1, 3, 1],
       ![-1, 0, 0, 0, 0, 0, 0, 0, 1],
       ![-9, 16, 16, 16, 16, 10, -23, 5, -9],
       ![-12, -132, -17, -17, -17, 90, -69, 45, -12],
       ![2, 119, -78, -78, -78, 82, -37, 41, 2] ]
  exact kyFan_int_cert (show 6 ≤ 9 by decide) (distLaplacian_isHermitian (broomGraph 9))
    (intDL (broomDistFun 9)) (distLaplacian_eq_intDL _ _ (broomGraph_dist (by decide))) V 170
    (by decide) (by decide) (by decide)

/-- Distance signless Laplacian `D^Q(B_6)` refutation at `k = 3`: Rayleigh sum `214/5 > 42`. -/
theorem broom6_signless_refutation :
    sumTopEigenvalues (distSignlessLaplacian_isHermitian (broomGraph 6)) (show 3 ≤ 6 by decide) >
      brouwerRHS (broomGraph 6) 3 := by
  have hW : wienerIndex (broomGraph 6) = 32 := by
    have := six_mul_broomGraph_wienerIndex (show 4 ≤ 6 by decide); omega
  have hrhs : brouwerRHS (broomGraph 6) 3 = ((42 : ℕ) : ℝ) := by
    unfold brouwerRHS; rw [hW]; norm_num [Nat.choose]
  rw [hrhs]
  let V : Fin 3 → Fin 6 → ℤ :=
    ![ ![-1, -1, -1, -1, -2, -1],
       ![1, 0, 0, 2, -2, 1],
       ![1, 0, 0, 0, 0, -1] ]
  exact kyFan_int_cert (show 3 ≤ 6 by decide) (distSignlessLaplacian_isHermitian (broomGraph 6))
    (intDQ (broomDistFun 6)) (distSignlessLaplacian_eq_intDQ _ _ (broomGraph_dist (by decide)))
    V 42 (by decide) (by decide) (by decide)

end SmallBrooms

/-! ## 4. Small Unicyclic Lollipops `L_6, L_7, L_8, L_9` (`D^L`) and `L_6` (`D^Q`) -/

section SmallLollipops

theorem lollipop6_refutation :
    sumTopEigenvalues (distLaplacian_isHermitian (lollipopGraph 6)) (show 4 ≤ 6 by decide) >
      brouwerRHS (lollipopGraph 6) 4 := by
  have hW : wienerIndex (lollipopGraph 6) = 31 := by
    have := six_mul_lollipopGraph_wienerIndex (show 4 ≤ 6 by decide); omega
  have hrhs : brouwerRHS (lollipopGraph 6) 4 = ((51 : ℕ) : ℝ) := by
    unfold brouwerRHS; rw [hW]; norm_num [Nat.choose]
  rw [hrhs]
  let V : Fin 4 → Fin 6 → ℤ :=
    ![ ![1, 0, 0, 0, -2, 1],
       ![1, 0, -1, -1, 1, 1],
       ![-1, 0, 0, 0, 0, 1],
       ![4, -15, -9, 21, 4, 4] ]
  exact kyFan_int_cert (show 4 ≤ 6 by decide) (distLaplacian_isHermitian (lollipopGraph 6))
    (intDL (lollipopDistFun 6)) (distLaplacian_eq_intDL _ _ (lollipopGraph_dist (by decide))) V 51
    (by decide) (by decide) (by decide)

theorem lollipop7_refutation :
    sumTopEigenvalues (distLaplacian_isHermitian (lollipopGraph 7)) (show 4 ≤ 7 by decide) >
      brouwerRHS (lollipopGraph 7) 4 := by
  have hW : wienerIndex (lollipopGraph 7) = 51 := by
    have := six_mul_lollipopGraph_wienerIndex (show 4 ≤ 7 by decide); omega
  have hrhs : brouwerRHS (lollipopGraph 7) 4 = ((71 : ℕ) : ℝ) := by
    unfold brouwerRHS; rw [hW]; norm_num [Nat.choose]
  rw [hrhs]
  let V : Fin 4 → Fin 7 → ℤ :=
    ![ ![-1, 0, 0, 0, 1, 1, -1],
       ![1, 0, 0, -2, -1, 3, 1],
       ![-1, 0, 0, 0, 0, 0, 1],
       ![9, -16, -16, -10, 23, -5, 9] ]
  exact kyFan_int_cert (show 4 ≤ 7 by decide) (distLaplacian_isHermitian (lollipopGraph 7))
    (intDL (lollipopDistFun 7)) (distLaplacian_eq_intDL _ _ (lollipopGraph_dist (by decide))) V 71
    (by decide) (by decide) (by decide)

theorem lollipop8_refutation :
    sumTopEigenvalues (distLaplacian_isHermitian (lollipopGraph 8)) (show 5 ≤ 8 by decide) >
      brouwerRHS (lollipopGraph 8) 5 := by
  have hW : wienerIndex (lollipopGraph 8) = 78 := by
    have := six_mul_lollipopGraph_wienerIndex (show 4 ≤ 8 by decide); omega
  have hrhs : brouwerRHS (lollipopGraph 8) 5 = ((113 : ℕ) : ℝ) := by
    unfold brouwerRHS; rw [hW]; norm_num [Nat.choose]
  rw [hrhs]
  let V : Fin 5 → Fin 8 → ℤ :=
    ![ ![1, 0, 0, 0, 0, -1, -1, 1],
       ![1, 0, 0, 0, -2, -1, 3, 1],
       ![-1, 0, 0, 0, 0, 0, 0, 1],
       ![-9, 16, 16, 16, 10, -23, 5, -9],
       ![3, -31, 2, 2, 26, -7, 13, 3] ]
  exact kyFan_int_cert (show 5 ≤ 8 by decide) (distLaplacian_isHermitian (lollipopGraph 8))
    (intDL (lollipopDistFun 8)) (distLaplacian_eq_intDL _ _ (lollipopGraph_dist (by decide))) V 113
    (by decide) (by decide) (by decide)

theorem lollipop9_refutation :
    sumTopEigenvalues (distLaplacian_isHermitian (lollipopGraph 9)) (show 6 ≤ 9 by decide) >
      brouwerRHS (lollipopGraph 9) 6 := by
  have hW : wienerIndex (lollipopGraph 9) = 113 := by
    have := six_mul_lollipopGraph_wienerIndex (show 4 ≤ 9 by decide); omega
  have hrhs : brouwerRHS (lollipopGraph 9) 6 = ((169 : ℕ) : ℝ) := by
    unfold brouwerRHS; rw [hW]; norm_num [Nat.choose]
  rw [hrhs]
  let V : Fin 6 → Fin 9 → ℤ :=
    ![ ![1, 0, 0, 0, 0, 0, -1, -1, 1],
       ![1, 0, 0, 0, 0, -2, -1, 3, 1],
       ![-1, 0, 0, 0, 0, 0, 0, 0, 1],
       ![-9, 16, 16, 16, 16, 10, -23, 5, -9],
       ![12, 132, 17, 17, 17, -90, 69, -45, 12],
       ![2, 119, -78, -78, -78, 82, -37, 41, 2] ]
  exact kyFan_int_cert (show 6 ≤ 9 by decide) (distLaplacian_isHermitian (lollipopGraph 9))
    (intDL (lollipopDistFun 9)) (distLaplacian_eq_intDL _ _ (lollipopGraph_dist (by decide))) V 169
    (by decide) (by decide) (by decide)

/-- Distance signless Laplacian `D^Q(L_6)` refutation at `k = 3`: Rayleigh sum `125/3 > 41`. -/
theorem lollipop6_signless_refutation :
    sumTopEigenvalues (distSignlessLaplacian_isHermitian (lollipopGraph 6)) (show 3 ≤ 6 by decide) >
      brouwerRHS (lollipopGraph 6) 3 := by
  have hW : wienerIndex (lollipopGraph 6) = 31 := by
    have := six_mul_lollipopGraph_wienerIndex (show 4 ≤ 6 by decide); omega
  have hrhs : brouwerRHS (lollipopGraph 6) 3 = ((41 : ℕ) : ℝ) := by
    unfold brouwerRHS; rw [hW]; norm_num [Nat.choose]
  rw [hrhs]
  let V : Fin 3 → Fin 6 → ℤ :=
    ![ ![-1, -1, -1, -1, -1, -1],
       ![0, 0, 0, 1, -1, 0],
       ![-1, 0, 0, 0, 0, 1] ]
  exact kyFan_int_cert (show 3 ≤ 6 by decide) (distSignlessLaplacian_isHermitian (lollipopGraph 6))
    (intDQ (lollipopDistFun 6)) (distSignlessLaplacian_eq_intDQ _ _ (lollipopGraph_dist (by decide)))
    V 41 (by decide) (by decide) (by decide)

end SmallLollipops

end DistLapBrouwer
