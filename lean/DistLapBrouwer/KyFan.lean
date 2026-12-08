import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.Choose.Basic

/-!
# Ky Fan and Schur-Horn Trace Lower Bounds for Real Symmetric Matrices

We prove the Ky Fan trace lower bound for any real symmetric (`IsHermitian`) matrix
`A : Matrix (Fin n) (Fin n) ℝ` and any `r ≤ n`:
1. `kyFan_orthonormal_le`: for any orthonormal family `u : Fin r → EuclideanSpace ℝ (Fin n)`,
   `∑ k, ⟪u k, A.toEuclideanLin (u k)⟫_ℝ ≤ ∑ i : Fin r, sortedEigenvalues hA (Fin.castLE hr i)`.
2. `kyFan_orthogonal_le`: for any pairwise orthogonal nonzero vectors `v : Fin r → Fin n → ℝ`,
   the sum of their Rayleigh quotients is bounded above by the sum of the `r` largest eigenvalues.
3. `schurHorn_diag_le`: for any injective map `f : Fin r → Fin n`,
   `∑ k, A (f k) (f k) ≤ ∑ i : Fin r, sortedEigenvalues hA (Fin.castLE hr i)`.

We also define the graph vertex transmission, Wiener index, distance Laplacian `D^L(G)`,
and distance signless Laplacian `D^Q(G)` directly from Mathlib's `SimpleGraph.dist`.
-/

open scoped RealInnerProductSpace BigOperators

namespace DistLapBrouwer

section KyFan

variable {n : ℕ}

/-- The eigenvalues of a real symmetric `n × n` matrix `A`, indexed by `Fin n` in
non-increasing order: `sortedEigenvalues hA 0 ≥ sortedEigenvalues hA 1 ≥ ...`. -/
noncomputable def sortedEigenvalues {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Fin n → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace_fin

lemma sortedEigenvalues_antitone {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Antitone (sortedEigenvalues hA) :=
  LinearMap.IsSymmetric.eigenvalues_antitone _ _

/-- The sum of the `r` largest eigenvalues of a real symmetric `n × n` matrix `A`. -/
noncomputable def sumTopEigenvalues {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {r : ℕ} (hr : r ≤ n) : ℝ :=
  ∑ i : Fin r, sortedEigenvalues hA (Fin.castLE hr i)

/-- **Ky Fan trace lower bound** for an orthonormal system of `r` vectors in `ℝ^n`. -/
theorem kyFan_orthonormal_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {r : ℕ} (hr : r ≤ n) (u : Fin r → EuclideanSpace ℝ (Fin n)) (hu : Orthonormal ℝ u) :
    ∑ k : Fin r, ⟪u k, A.toEuclideanLin (u k)⟫ ≤ sumTopEigenvalues hA hr := by
  classical
  set T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := A.toEuclideanLin
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    hT.eigenvectorBasis finrank_euclideanSpace_fin
  set lam : Fin n → ℝ := sortedEigenvalues hA
  have hlam_anti : Antitone lam := sortedEigenvalues_antitone hA
  -- Step 1: Spectral expansion of each Rayleigh quotient ⟪u k, T (u k)⟫
  have h_ray : ∀ k : Fin r, ⟪u k, T (u k)⟫ = ∑ i : Fin n, lam i * ⟪e i, u k⟫ ^ 2 := by
    intro k
    have hparse := OrthonormalBasis.sum_inner_mul_inner e (u k) (T (u k))
    rw [← hparse]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsym : ⟪e i, T (u k)⟫ = ⟪T (e i), u k⟫ := (hT (e i) (u k)).symm
    have heig : T (e i) = lam i • e i := hT.apply_eigenvectorBasis finrank_euclideanSpace_fin i
    rw [hsym, heig, real_inner_smul_left, real_inner_comm (u k) (e i)]
    ring
  -- Step 2: Swap sums to obtain ∑ i, lam i * w i
  let w : Fin n → ℝ := fun i => ∑ k : Fin r, ⟪e i, u k⟫ ^ 2
  have h_lhs : ∑ k : Fin r, ⟪u k, T (u k)⟫ = ∑ i : Fin n, lam i * w i := by
    simp_rw [h_ray]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [h_lhs]
  -- Step 3: Double-stochastic / Bessel bounds on weights w i
  have hw_nonneg : ∀ i : Fin n, 0 ≤ w i := fun i =>
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hw_le_one : ∀ i : Fin n, w i ≤ 1 := by
    intro i
    have hbessel := hu.sum_inner_products_le (s := Finset.univ) (e i)
    have henorm : ‖e i‖ = 1 := e.orthonormal.1 i
    have hrew : ∑ k : Fin r, ‖⟪u k, e i⟫‖ ^ 2 = w i := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
    rw [hrew, henorm, one_pow] at hbessel
    exact hbessel
  have hw_sum : ∑ i : Fin n, w i = (r : ℝ) := by
    dsimp only [w]
    rw [Finset.sum_comm]
    have hk : ∀ k : Fin r, ∑ i : Fin n, ⟪e i, u k⟫ ^ 2 = 1 := by
      intro k
      rw [e.sum_sq_inner_right (u k), hu.1 k, one_pow]
    simp_rw [hk]
    simp
  -- Step 4: Handle r = 0 vs r ≥ 1 using threshold theta = lam (r - 1)
  by_cases hr0 : r = 0
  · subst hr0
    simp only [sumTopEigenvalues, Finset.univ_eq_empty, Finset.sum_empty]
    have hw0 : ∀ i : Fin n, w i = 0 := fun i => by simp [w]
    simp [hw0]
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    let idx_th : Fin n := ⟨r - 1, by omega⟩
    let theta : ℝ := lam idx_th
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < r)
    have hS_sum : sumTopEigenvalues hA hr = ∑ i ∈ S, lam i := by
      unfold sumTopEigenvalues
      refine Finset.sum_bij (fun (i : Fin r) _ => Fin.castLE hr i) ?_ ?_ ?_ ?_
      · intro i _
        simp [S, Fin.castLE]
      · intro i₁ _ i₂ _ h
        exact Fin.ext (by simpa [Fin.castLE] using congrArg Fin.val h)
      · intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro i _
        rfl
    have hS_card : (S.card : ℝ) = (r : ℝ) := by
      have hcard : S.card = r := by
        have hbij : S.card = (Finset.univ : Finset (Fin r)).card := by
          refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro b _
            refine ⟨Fin.castLE hr b, ?_, Fin.ext rfl⟩
            simp [S]
        simpa using hbij
      exact_mod_cast hcard
    rw [hS_sum, ← sub_nonneg]
    -- Rewrite ∑_{i ∈ S} lam i - ∑_i lam i * w i =
    --   ∑_{i ∈ S} (lam i - theta) * (1 - w i) + ∑_{i ∈ Sᶜ} (theta - lam i) * w i
    have hsplit_w : ∑ i : Fin n, w i = (∑ i ∈ S, w i) + (∑ i ∈ Sᶜ, w i) :=
      (Finset.sum_add_sum_compl S w).symm
    have hsplit_lw : ∑ i : Fin n, lam i * w i =
        (∑ i ∈ S, lam i * w i) + (∑ i ∈ Sᶜ, lam i * w i) :=
      (Finset.sum_add_sum_compl S (fun i => lam i * w i)).symm
    have htheta_eq : theta * (∑ i ∈ S, (1 - w i)) = theta * (∑ i ∈ Sᶜ, w i) := by
      have h1 : ∑ i ∈ S, (1 - w i) = (S.card : ℝ) - ∑ i ∈ S, w i := by
        simp [Finset.sum_sub_distrib]
      rw [h1, hS_card]
      have h2 : (r : ℝ) - ∑ i ∈ S, w i = ∑ i ∈ Sᶜ, w i := by linarith
      rw [h2]
    have h_ident :
        (∑ i ∈ S, lam i) - (∑ i : Fin n, lam i * w i) =
          (∑ i ∈ S, (lam i - theta) * (1 - w i)) + (∑ i ∈ Sᶜ, (theta - lam i) * w i) := by
      rw [hsplit_lw]
      have hA_eq : ∑ i ∈ S, (lam i - theta) * (1 - w i) =
          (∑ i ∈ S, lam i) - (∑ i ∈ S, lam i * w i) - theta * (∑ i ∈ S, (1 - w i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hB_eq : ∑ i ∈ Sᶜ, (theta - lam i) * w i =
          theta * (∑ i ∈ Sᶜ, w i) - ∑ i ∈ Sᶜ, lam i * w i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hA_eq, hB_eq, htheta_eq]
      ring
    rw [h_ident]
    refine add_nonneg ?_ ?_
    · refine Finset.sum_nonneg fun i hi => ?_
      have hi_lt : i.val < r := (Finset.mem_filter.mp hi).2
      have hle : i ≤ idx_th := by
        change i.val ≤ r - 1
        omega
      exact mul_nonneg (sub_nonneg.mpr (hlam_anti hle)) (sub_nonneg.mpr (hw_le_one i))
    · refine Finset.sum_nonneg fun i hi => ?_
      have hi_ge : ¬ (i.val < r) := by
        simpa [S, Finset.mem_compl, Finset.mem_filter] using hi
      have hle : idx_th ≤ i := by
        change r - 1 ≤ i.val
        omega
      exact mul_nonneg (sub_nonneg.mpr (hlam_anti hle)) (hw_nonneg i)

/-- Helper connecting Euclidean inner product with `Matrix.toEuclideanLin` to explicit finite sums. -/
lemma inner_toEuclideanLin_eq_sum (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    ⟪WithLp.toLp 2 x, A.toEuclideanLin (WithLp.toLp 2 y)⟫ =
      ∑ i : Fin n, ∑ j : Fin n, x i * A i j * y j := by
  change dotProduct (Matrix.mulVec A y) (star x) = ∑ i : Fin n, ∑ j : Fin n, x i * A i j * y j
  simp only [star_trivial, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma inner_toLp_eq_sum (x y : Fin n → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫ = ∑ i : Fin n, x i * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Ky Fan trace lower bound for pairwise orthogonal nonzero vectors** (exact rational Rayleigh
quotient form, requiring zero square roots in downstream applications). -/
theorem kyFan_orthogonal_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {r : ℕ} (hr : r ≤ n) (v : Fin r → Fin n → ℝ)
    (hpos : ∀ k : Fin r, 0 < ∑ i : Fin n, (v k i) ^ 2)
    (horth : ∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → ∑ i : Fin n, v k₁ i * v k₂ i = 0) :
    ∑ k : Fin r, (∑ i : Fin n, ∑ j : Fin n, v k i * A i j * v k j) /
      (∑ i : Fin n, (v k i) ^ 2) ≤ sumTopEigenvalues hA hr := by
  let x : Fin r → EuclideanSpace ℝ (Fin n) := fun k => WithLp.toLp 2 (v k)
  have hnorm_sq : ∀ k : Fin r, ‖x k‖ ^ 2 = ∑ i : Fin n, (v k i) ^ 2 := by
    intro k
    rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_sum]
    refine Finset.sum_congr rfl fun i _ => (sq (v k i)).symm
  have hnorm_pos : ∀ k : Fin r, 0 < ‖x k‖ := by
    intro k
    have hsq : 0 < ‖x k‖ ^ 2 := by rw [hnorm_sq]; exact hpos k
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hsq; norm_num at hsq)
  let u : Fin r → EuclideanSpace ℝ (Fin n) := fun k => (‖x k‖⁻¹) • x k
  have hu : Orthonormal ℝ u := by
    refine ⟨?_, ?_⟩
    · intro k
      simp only [u, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (ne_of_gt (hnorm_pos k))
    · intro k₁ k₂ hne
      simp only [u, real_inner_smul_left, real_inner_smul_right]
      have h0 : ⟪x k₁, x k₂⟫ = 0 := by
        rw [inner_toLp_eq_sum]
        exact horth k₁ k₂ hne
      rw [h0, mul_zero, mul_zero]
  have hky := kyFan_orthonormal_le hA hr u hu
  have hterm : ∀ k : Fin r,
      ⟪u k, A.toEuclideanLin (u k)⟫ =
        (∑ i : Fin n, ∑ j : Fin n, v k i * A i j * v k j) / (∑ i : Fin n, (v k i) ^ 2) := by
    intro k
    simp only [u, map_smul, real_inner_smul_left, real_inner_smul_right]
    rw [inner_toEuclideanLin_eq_sum, ← hnorm_sq k]
    field_simp [ne_of_gt (hnorm_pos k)]
  simp_rw [hterm] at hky
  exact hky

/-- **Schur-Horn diagonal trace lower bound**: for any real symmetric matrix `A` and any `r`
distinct indices `f : Fin r → Fin n`, the sum of those `r` diagonal entries is bounded above
by the sum of the `r` largest eigenvalues of `A`. -/
theorem schurHorn_diag_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {r : ℕ} (hr : r ≤ n) (f : Fin r → Fin n) (hf : Function.Injective f) :
    ∑ k : Fin r, A (f k) (f k) ≤ sumTopEigenvalues hA hr := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let u : Fin r → EuclideanSpace ℝ (Fin n) := fun k => b (f k)
  have hu : Orthonormal ℝ u := b.orthonormal.comp f hf
  have hky := kyFan_orthonormal_le hA hr u hu
  have hdiag : ∀ k : Fin r, ⟪u k, A.toEuclideanLin (u k)⟫ = A (f k) (f k) := by
    intro k
    have hbk : u k = WithLp.toLp 2 (Pi.single (f k) (1 : ℝ)) := by
      simp [u, b, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    rw [hbk, inner_toEuclideanLin_eq_sum]
    simp [Pi.single_apply]
  simp_rw [hdiag] at hky
  exact hky

end KyFan

section GraphMatrices

variable {n : ℕ}

/-- Vertex transmission `Tr_G(v) = ∑_{u} d_G(v, u)` of a vertex `v` in a graph `G` on `Fin n`. -/
noncomputable def transmission (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  ∑ u : Fin n, G.dist v u

/-- Twice the Wiener index: `∑_v Tr_G(v) = ∑_v ∑_u d_G(v, u)`. -/
noncomputable def twiceWienerIndex (G : SimpleGraph (Fin n)) : ℕ :=
  ∑ v : Fin n, transmission G v

/-- The Wiener index `W(G) = (1/2) ∑_v Tr_G(v)`. -/
noncomputable def wienerIndex (G : SimpleGraph (Fin n)) : ℕ :=
  twiceWienerIndex G / 2

/-- `twiceWienerIndex G` is always even because `G.dist` is symmetric and zero on the diagonal. -/
lemma even_twiceWienerIndex (G : SimpleGraph (Fin n)) : Even (twiceWienerIndex G) := by
  unfold twiceWienerIndex transmission
  -- Partition Fin n × Fin n into diagonal, upper (i < j), and lower (j < i)
  have h1 : (∑ v : Fin n, ∑ u : Fin n, G.dist v u) =
      ∑ p : Fin n × Fin n, G.dist p.1 p.2 :=
    (Fintype.sum_prod_type (fun p : Fin n × Fin n => G.dist p.1 p.2)).symm
  rw [h1]
  let ltSet : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  let gtSet : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 < p.1)
  have hdisj : Disjoint ltSet gtSet := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [ltSet, gtSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hsym : ∑ p ∈ gtSet, G.dist p.1 p.2 = ∑ p ∈ ltSet, G.dist p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [gtSet, ltSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, Prod.ext rfl rfl⟩
      simp only [gtSet, ltSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p _
      exact G.dist_comm
  have htotal : (∑ p : Fin n × Fin n, G.dist p.1 p.2) =
      (∑ p ∈ ltSet, G.dist p.1 p.2) + (∑ p ∈ gtSet, G.dist p.1 p.2) := by
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
    simp only [Finset.mem_union, ltSet, gtSet, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at hp
    have heq : p.1 = p.2 := le_antisymm (not_lt.mp hp.2) (not_lt.mp hp.1)
    rw [heq, SimpleGraph.dist_self]
  rw [htotal, hsym]
  exact ⟨∑ p ∈ ltSet, G.dist p.1 p.2, rfl⟩

lemma two_mul_wienerIndex (G : SimpleGraph (Fin n)) :
    2 * wienerIndex G = twiceWienerIndex G := by
  obtain ⟨k, hk⟩ := even_twiceWienerIndex G
  unfold wienerIndex
  omega

/-- Distance Laplacian matrix `D^L(G) = Tr(G) - D(G)`. -/
noncomputable def distLaplacian (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then (transmission G i : ℝ) else -(G.dist i j : ℝ)

lemma distLaplacian_isHermitian (G : SimpleGraph (Fin n)) :
    (distLaplacian G).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, distLaplacian, Matrix.of_apply]
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := Ne.symm h
    simp [h, hji, SimpleGraph.dist_comm]

lemma distLaplacian_diag (G : SimpleGraph (Fin n)) (i : Fin n) :
    distLaplacian G i i = (transmission G i : ℝ) := by
  simp [distLaplacian]

/-- Distance signless Laplacian matrix `D^Q(G) = Tr(G) + D(G)`. -/
noncomputable def distSignlessLaplacian (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then (transmission G i : ℝ) else (G.dist i j : ℝ)

lemma distSignlessLaplacian_isHermitian (G : SimpleGraph (Fin n)) :
    (distSignlessLaplacian G).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, distSignlessLaplacian, Matrix.of_apply]
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := Ne.symm h
    simp [h, hji, SimpleGraph.dist_comm]

lemma distSignlessLaplacian_diag (G : SimpleGraph (Fin n)) (i : Fin n) :
    distSignlessLaplacian G i i = (transmission G i : ℝ) := by
  simp [distSignlessLaplacian]

/-- The conjectured Brouwer-type upper bound `W(G) + C(r + 2, 3)`. -/
noncomputable def brouwerRHS (G : SimpleGraph (Fin n)) (r : ℕ) : ℝ :=
  (wienerIndex G : ℝ) + ((Nat.choose (r + 2) 3 : ℕ) : ℝ)

/-- Exact closed form `2 * C(r + 2, 2) = (r + 2) * (r + 1)`. -/
lemma two_mul_choose_two (r : ℕ) : 2 * Nat.choose (r + 2) 2 = (r + 2) * (r + 1) := by
  induction r with
  | zero => decide
  | succ r ih =>
    have hpas : Nat.choose (r + 3) 2 = Nat.choose (r + 2) 1 + Nat.choose (r + 2) 2 := by
      simpa [Nat.add_assoc] using Nat.choose_succ_succ (r + 2) 1
    have h1 : Nat.choose (r + 2) 1 = r + 2 := Nat.choose_one_right (r + 2)
    nlinarith

/-- Exact closed form `6 * C(r + 2, 3) = r * (r + 1) * (r + 2)`. -/
lemma six_mul_choose_three (r : ℕ) : 6 * Nat.choose (r + 2) 3 = r * (r + 1) * (r + 2) := by
  induction r with
  | zero => decide
  | succ r ih =>
    have hpas : Nat.choose (r + 3) 3 = Nat.choose (r + 2) 2 + Nat.choose (r + 2) 3 := by
      simpa [Nat.add_assoc] using Nat.choose_succ_succ (r + 2) 2
    have h2 : 2 * Nat.choose (r + 2) 2 = (r + 2) * (r + 1) := two_mul_choose_two r
    nlinarith

end GraphMatrices

end DistLapBrouwer
