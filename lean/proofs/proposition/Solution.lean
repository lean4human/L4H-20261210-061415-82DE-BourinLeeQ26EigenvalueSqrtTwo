import Target

open Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace

private lemma lin_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  apply (WithLp.equiv 2 _).injective
  change (A * B) *ᵥ x.ofLp = A *ᵥ (B *ᵥ x.ofLp)
  exact (Matrix.mulVec_mulVec x.ofLp A B).symm

private lemma lin_isometry_factor {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (h : Bᴴ * B = Aᴴ * A) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧ U * B = A := by
  let E := EuclideanSpace ℂ (Fin n)
  let a : E →ₗ[ℂ] E := A.toEuclideanLin
  let b : E →ₗ[ℂ] E := B.toEuclideanLin
  have hnorm (x : E) : ‖b x‖ = ‖a x‖ := by
    have hi : ⟪b x, b x⟫_ℂ = ⟪a x, a x⟫_ℂ := by
      dsimp only [a,b]
      rw [← LinearMap.adjoint_inner_right, ← LinearMap.adjoint_inner_right,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← lin_mul, ← lin_mul, h]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
    have hi' : ‖b x‖ ^ 2 = ‖a x‖ ^ 2 := by exact_mod_cast hi
    nlinarith [norm_nonneg (b x), norm_nonneg (a x)]
  have hk : LinearMap.ker b ≤ LinearMap.ker a := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have h0 := hnorm x
    rw [hx, norm_zero] at h0
    exact norm_eq_zero.mp h0.symm
  let M : LinearMap.range b →ₗ[ℂ] E :=
    ((LinearMap.ker b).liftQ a hk).comp b.quotKerEquivRange.symm.toLinearMap
  have hM (x : E) (hx : b x ∈ LinearMap.range b) : M ⟨b x,hx⟩ = a x := by
    change (LinearMap.ker b).liftQ a hk (b.quotKerEquivRange.symm ⟨b x,hx⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  let F : LinearMap.range b →ₗᵢ[ℂ] E :=
    { toLinearMap := M
      norm_map' := by
        rintro ⟨e, he⟩
        obtain ⟨x, rfl⟩ := he
        change ‖M ⟨b x, _⟩‖ = ‖b x‖
        have hx : b x ∈ LinearMap.range b := LinearMap.mem_range_self b x
        exact (congrArg norm (hM x hx)).trans (hnorm x).symm }
  let L := F.extend
  let U := Matrix.toEuclideanLin.symm L.toLinearMap
  have hu : U.toEuclideanLin = L.toLinearMap := Matrix.toEuclideanLin.apply_symm_apply _
  refine ⟨U, ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    ext x : 1
    apply ext_inner_left ℂ
    intro y
    rw [lin_mul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, hu]
    have hone : (toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℂ)) x = x := by
      apply (WithLp.equiv 2 _).injective
      change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ x.ofLp = x.ofLp
      exact Matrix.one_mulVec _
    rw [hone]
    change ⟪L y, L x⟫_ℂ = ⟪y, x⟫_ℂ
    exact L.inner_map_map y x
  · apply Matrix.toEuclideanLin.injective
    ext x : 1
    rw [lin_mul, hu]
    change L (b x) = a x
    exact (F.extend_apply ⟨b x, ⟨x,rfl⟩⟩).trans (hM x _)

private lemma polar_factor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        A = U * CFC.sqrt (Aᴴ * A) ∧
        CFC.sqrt (A * Aᴴ) = U * CFC.sqrt (Aᴴ * A) * Uᴴ := by
  let B := CFC.sqrt (Aᴴ * A)
  have hpos : B.PosSemidef := (CFC.sqrt_nonneg (Aᴴ * A)).posSemidef
  have hB : Bᴴ = B := hpos.1.eq
  have hBB : B * B = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  obtain ⟨U,hU,hA⟩ := lin_isometry_factor A B (by rw [hB,hBB])
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  refine ⟨U,hU,hU',hA.symm,?_⟩
  apply CFC.sqrt_unique
  · calc
      (U * B * Uᴴ) * (U * B * Uᴴ) =
          U * B * (Uᴴ * U) * B * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = (U * B) * (U * B)ᴴ := by rw [hU, mul_one, conjTranspose_mul, hB, Matrix.mul_assoc]
      _ = _ := by rw [hA]
  · have hh := hpos.mul_mul_conjTranspose_same U
    exact hh.nonneg

private noncomputable def orderedBasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : A.IsHermitian) : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
  h.eigenvectorBasis.reindex
    (((finCongr (Fintype.card_fin n).symm).trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))) : Fin n ≃ Fin n).symm

private lemma ordered_eigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : A.IsHermitian) (i : Fin n) :
    A.toEuclideanLin (orderedBasis h i) =
      (BourinLeeCorollary24.eigenvalue h i : ℂ) • orderedBasis h i := by
  unfold orderedBasis
  rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let k := Fin.cast (Fintype.card_fin n).symm i
  change A.toEuclideanLin (h.eigenvectorBasis (e k)) =
    (BourinLeeCorollary24.eigenvalue h i : ℂ) • h.eigenvectorBasis (e k)
  rw [BourinLeeCorollary24.eigenvalue, dite_eq_left i.isLt]
  apply (WithLp.equiv 2 _).injective
  have he : h.eigenvalues (e k) = h.eigenvalues₀ k := by
    change h.eigenvalues₀ (e.symm (e k)) = _
    rw [e.symm_apply_apply]
  have hv := h.mulVec_eigenvectorBasis (e k)
  rw [he] at hv
  exact hv

private lemma eigen_order {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : A.IsHermitian) (i j : Fin n) (hij : i ≤ j) :
    BourinLeeCorollary24.eigenvalue h j ≤ BourinLeeCorollary24.eigenvalue h i := by
  rw [BourinLeeCorollary24.eigenvalue, dite_eq_left j.isLt,
    BourinLeeCorollary24.eigenvalue, dite_eq_left i.isLt]
  exact h.eigenvalues₀_antitone hij

private noncomputable def rayleigh {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (⟪x, A.toEuclideanLin x⟫_ℂ).re

private lemma rayleigh_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : A.IsHermitian) (x : EuclideanSpace ℂ (Fin n)) :
    rayleigh A x = ∑ i : Fin n, BourinLeeCorollary24.eigenvalue h i *
      ‖⟪orderedBasis h i, x⟫_ℂ‖ ^ 2 := by
  let b := orderedBasis h
  have hh : A.toEuclideanLin x =
      ∑ i, ⟪b i,x⟫_ℂ • ((BourinLeeCorollary24.eigenvalue h i : ℂ) • b i) := by
    calc
      _ = A.toEuclideanLin (∑ i, ⟪b i, x⟫_ℂ • b i) :=
        congrArg A.toEuclideanLin (b.sum_repr' x).symm
      _ = _ := by
        rw [map_sum]
        apply sum_congr rfl
        intro i _
        rw [map_smul]
        exact congrArg (fun y => ⟪b i,x⟫_ℂ • y) (ordered_eigenvector h i)
  rw [rayleigh,hh,inner_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  let z : ℂ := ⟪b i, x⟫_ℂ
  simp only [inner_smul_right]
  have hconj : ⟪x, b i⟫_ℂ = star z := by
    exact (inner_conj_symm x (b i)).symm
  rw [hconj]
  have hm : z * star z = (Complex.normSq z : ℂ) := Complex.mul_conj z
  rw [← mul_assoc, mul_comm z, mul_assoc, hm]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [Complex.normSq_eq_norm_sq]

private lemma rayleigh_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : A.IsHermitian) (x : EuclideanSpace ℂ (Fin n))
    (r : ℝ) (hc : ∀ i : Fin n, ⟪orderedBasis h i, x⟫_ℂ ≠ 0 →
      BourinLeeCorollary24.eigenvalue h i ≤ r) :
    rayleigh A x ≤ r * ‖x‖^2 := by
  rw [rayleigh_sum h, ← (orderedBasis h).sum_sq_norm_inner_right x, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : ⟪orderedBasis h i, x⟫_ℂ = 0
  · simp [hi]
  · exact mul_le_mul_of_nonneg_right (hc i hi) (sq_nonneg _)

private lemma le_rayleigh {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : A.IsHermitian) (x : EuclideanSpace ℂ (Fin n))
    (r : ℝ) (hc : ∀ i : Fin n, ⟪orderedBasis h i, x⟫_ℂ ≠ 0 →
      r ≤ BourinLeeCorollary24.eigenvalue h i) :
    r * ‖x‖^2 ≤ rayleigh A x := by
  rw [rayleigh_sum h, ← (orderedBasis h).sum_sq_norm_inner_right x, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : ⟪orderedBasis h i, x⟫_ℂ = 0
  · simp [hi]
  · exact mul_le_mul_of_nonneg_right (hc i hi) (sq_nonneg _)

private noncomputable def topVectors {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hk : k < n) :
    (Fin (k+1) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun f := ∑ i : Fin (k+1), f i • orderedBasis hA (Fin.castLE (Nat.succ_le_of_lt hk) i)
  map_add' f g := by
    change (∑ i : Fin (k+1), (f i + g i) • _) = _
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    change (∑ i : Fin (k+1), (c * f i) • _) = c • _
    simp only [Finset.smul_sum, mul_smul]

private lemma top_coordinate {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hk : k < n) (f : Fin (k+1) → ℂ) (i : Fin n) :
    ⟪orderedBasis hA i, topVectors hA hk f⟫_ℂ =
      if hi : i.val ≤ k then f ⟨i.val, Nat.lt_succ_of_le hi⟩ else 0 := by
  change ⟪orderedBasis hA i,
    ∑ t : Fin (k+1), f t • orderedBasis hA (Fin.castLE (Nat.succ_le_of_lt hk) t)⟫_ℂ = _
  rw [inner_sum]
  simp only [inner_smul_right, OrthonormalBasis.inner_eq_ite, mul_ite, mul_one, mul_zero]
  by_cases hi : i.val ≤ k
  · let t : Fin (k+1) := ⟨i.val, Nat.lt_succ_of_le hi⟩
    have ht : i = Fin.castLE (Nat.succ_le_of_lt hk) t := Fin.ext rfl
    rw [dite_eq_left hi, sum_eq_single t]
    · rw [ite_eq_left ht]
    · intro t' _ hne
      split
      · rename_i heq
        have hv : t'.val = t.val := congrArg (fun q : Fin n => q.val) heq.symm
        exact (hne (Fin.ext hv)).elim
      · rfl
    · simp
  · rw [dite_eq_right hi]
    refine sum_eq_zero fun t _ => ?_
    have ht : i ≠ Fin.castLE (Nat.succ_le_of_lt hk) t := by
      intro hEq
      have hv : i.val = t.val := congrArg (fun q : Fin n => q.val) hEq
      have := t.isLt
      omega
    simp [ht]

private lemma top_injective {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hk : k < n) : Function.Injective (topVectors hA hk) := by
  intro f g heq
  funext i
  let l : Fin n := Fin.castLE (Nat.succ_le_of_lt hk) i
  have hi : l.val ≤ k := Nat.le_of_lt_succ i.isLt
  have hh := congrArg (fun x : EuclideanSpace ℂ (Fin n) => ⟪orderedBasis hA l,x⟫_ℂ) heq
  rw [top_coordinate hA hk f l, top_coordinate hA hk g l,
    dite_eq_left hi, dite_eq_left hi] at hh
  exact hh

private lemma nontrivial_kernel {k j : ℕ} (h : 3*j < k+1)
    (F : (Fin (k+1) → ℂ) →ₗ[ℂ] (Fin 3 × Fin j → ℂ)) :
    ∃ v, v ≠ 0 ∧ F v = 0 := by
  have hker : LinearMap.ker F ≠ ⊥ := by
    intro hb
    have h' := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hb)
    simp [Module.finrank_fintype_fun_eq_card] at h'
    omega
  obtain ⟨v,hv,hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨v,hnz,LinearMap.mem_ker.mp hv⟩

private lemma three_eigen_bound {n j : ℕ} {A S : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hS : S.IsHermitian) (hj : 3*j < n)
    (L : Fin 3 → EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    (hL : ∀ i x, ‖L i x‖ = ‖x‖)
    (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hpoint : ∀ x, rayleigh A x ≤ ∑ i, w i * rayleigh S (L i x)) :
    BourinLeeCorollary24.eigenvalue hA (3*j) ≤
      (∑ i, w i) * BourinLeeCorollary24.eigenvalue hS j := by
  let E := EuclideanSpace ℂ (Fin n)
  have hjn : j ≤ n := by omega
  let C : E →ₗ[ℂ] (Fin 3 × Fin j → ℂ) := LinearMap.pi fun p =>
    (innerSL ℂ (orderedBasis hS (Fin.castLE hjn p.2))).toLinearMap.comp (L p.1)
  let T := topVectors hA hj
  obtain ⟨v,hv,hCv⟩ := nontrivial_kernel (by omega) (C.comp T)
  let x := T v
  have hx : x ≠ 0 := by
    intro he
    apply hv
    apply top_injective hA hj
    change x = T 0
    rw [he, map_zero]
  have hCx : C x = 0 := hCv
  have hlower : BourinLeeCorollary24.eigenvalue hA (3*j) * ‖x‖^2 ≤ rayleigh A x := by
    apply le_rayleigh hA
    intro i hi
    have hik : i.val ≤ 3*j := by
      by_contra! hi'
      apply hi
      change ⟪orderedBasis hA i, topVectors hA hj v⟫_ℂ = 0
      rw [top_coordinate, dite_eq_right (Nat.not_le_of_gt hi')]
    exact eigen_order hA i ⟨3*j,hj⟩ hik
  have hupper (p : Fin 3) : rayleigh S (L p x) ≤
      BourinLeeCorollary24.eigenvalue hS j * ‖x‖^2 := by
    rw [← hL p x]
    apply rayleigh_le hS
    intro i hi
    have hij : j ≤ i.val := by
      by_contra! hlt
      let t : Fin j := ⟨i.val,hlt⟩
      have hi' : Fin.castLE hjn t = i := Fin.ext rfl
      have h0 := congrFun hCx (p,t)
      change ⟪orderedBasis hS (Fin.castLE hjn t), L p x⟫_ℂ = 0 at h0
      exact hi (hi' ▸ h0)
    exact eigen_order hS ⟨j,by omega⟩ i hij
  have hb : rayleigh A x ≤ (∑ i, w i) *
      (BourinLeeCorollary24.eigenvalue hS j * ‖x‖^2) := by
    rw [Finset.sum_mul]
    exact (hpoint x).trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hupper i) (hw i))
  have hc := hlower.trans hb
  rw [← mul_assoc] at hc
  exact le_of_mul_le_mul_right hc (pow_pos (norm_pos_iff.mpr hx) _)

private noncomputable def rightMod {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :=
  CFC.sqrt (Aᴴ * A)

private lemma q_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : 0 ≤ A)
    (x : EuclideanSpace ℂ (Fin n)) : 0 ≤ rayleigh A x := by
  unfold rayleigh
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact (Complex.nonneg_iff.mp (h.posSemidef.dotProduct_mulVec_nonneg x.ofLp)).1

private lemma q_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    rayleigh (A+B) x = rayleigh A x + rayleigh B x := by
  simp [rayleigh, Complex.add_re]

private lemma q_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (t : ℝ) :
    rayleigh (t • A) x = t * rayleigh A x := by
  have h : (t • A).toEuclideanLin x = (t : ℂ) • A.toEuclideanLin x := by
    rw [show t • A = (t : ℂ) • A by ext; simp [Complex.real_smul]]
    rw [map_smul Matrix.toEuclideanLin]
    rfl
  unfold rayleigh
  rw [h, inner_smul_right]
  simp [Complex.mul_re]

private lemma q_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    rayleigh (∑ i ∈ s, A i) x = ∑ i ∈ s, rayleigh (A i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rayleigh]
  | insert a s h ih => rw [sum_insert h, q_add, ih, sum_insert h]

private lemma q_conj {n : ℕ} (A V : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    rayleigh (V * A * Vᴴ) x = rayleigh A (Vᴴ.toEuclideanLin x) := by
  unfold rayleigh
  rw [lin_mul, lin_mul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← LinearMap.adjoint_inner_right, LinearMap.adjoint_adjoint]

private lemma selfAdjoint_cross {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian)
    (x y : EuclideanSpace ℂ (Fin n)) :
    (⟪x, B.toEuclideanLin y⟫_ℂ).re = (⟪y, B.toEuclideanLin x⟫_ℂ).re := by
  have h := inner_conj_symm (𝕜 := ℂ) (B.toEuclideanLin y) x
  change (starRingEnd ℂ) ⟪x, B.toEuclideanLin y⟫_ℂ = ⟪B.toEuclideanLin y,x⟫_ℂ at h
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    hB.eq] at h
  calc
    _ = ((starRingEnd ℂ) ⟪x, B.toEuclideanLin y⟫_ℂ).re := (Complex.conj_re _).symm
    _ = _ := congrArg Complex.re h

private lemma positive_cross {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) (x y : EuclideanSpace ℂ (Fin n)) :
    2 * t * (⟪y, X.toEuclideanLin x⟫_ℂ).re ≤
    t^2 * rayleigh (rightMod X) x + rayleigh (rightMod Xᴴ) y := by
  obtain ⟨V,_,_,hX,hY⟩ := polar_factor X
  let B := rightMod X
  let z := Vᴴ.toEuclideanLin y
  have hpos : 0 ≤ B := CFC.sqrt_nonneg _
  have h := q_nonneg hpos ((t : ℂ) • x - z)
  have haux : (⟪z, B.toEuclideanLin x⟫_ℂ).re = (⟪y, X.toEuclideanLin x⟫_ℂ).re := by
    change (⟪Vᴴ.toEuclideanLin y, B.toEuclideanLin x⟫_ℂ).re = _
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_left, ← lin_mul]
    rw [show V * B = X from hX.symm]
  have hz : rayleigh B z = rayleigh (rightMod Xᴴ) y := by
    unfold rightMod
    rw [conjTranspose_conjTranspose, hY]
    exact (q_conj B V y).symm
  have hsym := selfAdjoint_cross B hpos.posSemidef.1 x z
  have hcalc : rayleigh B ((t : ℂ) • x - z) =
      t^2 * rayleigh B x + rayleigh B z - 2*t*(⟪z, B.toEuclideanLin x⟫_ℂ).re := by
    unfold rayleigh
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right]
    have ht : (starRingEnd ℂ) (t : ℂ) = t := by simp
    simp only [inner_smul_left, inner_smul_right, ht, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, hsym]
    ring
  rw [hcalc, haux, hz] at h
  linarith

private lemma lin_one {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    (toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℂ)) x = x := by
  apply (WithLp.equiv 2 _).injective
  exact Matrix.one_mulVec x.ofLp

private lemma inner_unitary {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : Vᴴ * V = 1) (x y : EuclideanSpace ℂ (Fin n)) :
    ⟪V.toEuclideanLin x, V.toEuclideanLin y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← lin_mul, hV, lin_one]

private lemma norm_unitary {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : Vᴴ * V = 1) (x : EuclideanSpace ℂ (Fin n)) :
    ‖V.toEuclideanLin x‖ = ‖x‖ := by
  have h := inner_unitary hV x x
  simp only [inner_self_eq_norm_sq_to_K] at h
  have h' : ‖V.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg (V.toEuclideanLin x), norm_nonneg x]

private lemma sum_cross {n : ℕ} {ι : Type*} (p : Finset ι)
    (X : ι → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (x y : EuclideanSpace ℂ (Fin n)) :
    2 * t * (⟪y, (∑ i ∈ p, X i).toEuclideanLin x⟫_ℂ).re ≤
      t^2 * rayleigh (∑ i ∈ p, rightMod (X i)) x +
        rayleigh (∑ i ∈ p, rightMod ((X i)ᴴ)) y := by
  have hh : (⟪y, (∑ i ∈ p, X i).toEuclideanLin x⟫_ℂ).re =
      ∑ i ∈ p, (⟪y, (X i).toEuclideanLin x⟫_ℂ).re := by
    rw [map_sum Matrix.toEuclideanLin, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  rw [hh, q_sum, q_sum, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => positive_cross (X i) t x y

private lemma q_mono {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : A ≤ B) (x : EuclideanSpace ℂ (Fin n)) : rayleigh A x ≤ rayleigh B x := by
  have hz := q_nonneg (sub_nonneg.mpr h) x
  unfold rayleigh at hz ⊢
  simp [Complex.sub_re] at hz
  linarith

private lemma q_sym {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    rayleigh (BourinLeeCorollary24.symmetricModulus A) x =
      (rayleigh (rightMod A) x + rayleigh (rightMod Aᴴ) x) / 2 := by
  unfold BourinLeeCorollary24.symmetricModulus
  rw [q_smul, q_add]
  unfold rightMod
  rw [conjTranspose_conjTranspose]
  ring

private lemma sym_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ BourinLeeCorollary24.symmetricModulus A := by
  unfold BourinLeeCorollary24.symmetricModulus
  exact smul_nonneg (by norm_num) (add_nonneg (CFC.sqrt_nonneg _) (CFC.sqrt_nonneg _))

private lemma sum_right_bound {n m : ℕ}
    (X : Fin m → Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1)
    (hA : (∑ i, X i) = U * rightMod (∑ i, X i))
    (x : EuclideanSpace ℂ (Fin n)) :
    2*t*rayleigh (rightMod (∑ i, X i)) x ≤
      t^2*rayleigh (∑ i, rightMod (X i)) x +
      rayleigh (∑ i, rightMod ((X i)ᴴ)) (U.toEuclideanLin x) := by
  have h := sum_cross univ X t x (U.toEuclideanLin x)
  have he : (⟪U.toEuclideanLin x, (∑ i, X i).toEuclideanLin x⟫_ℂ).re =
      rayleigh (rightMod (∑ i, X i)) x := by
    conv_lhs => rw [hA, lin_mul, inner_unitary hU]
    rfl
  rw [he] at h
  exact h

private theorem upper_bound : BourinLeeCorollary24.UniformBound (Real.sqrt 2) := by
  intro n m _ _ X
  let t := Real.sqrt 2
  let A : Matrix (Fin n) (Fin n) ℂ := ∑ i, X i
  let M := BourinLeeCorollary24.symmetricModulus A
  let S := ∑ i, BourinLeeCorollary24.symmetricModulus (X i)
  let P := ∑ i, rightMod (X i)
  let Q := ∑ i, rightMod ((X i)ᴴ)
  have ht : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  have ht2 : t^2 = 2 := Real.sq_sqrt (by norm_num)
  have hM : 0 ≤ M := sym_nonneg A
  have hS : 0 ≤ S := sum_nonneg fun i _ => sym_nonneg (X i)
  have hP : 0 ≤ P := sum_nonneg fun _ _ => CFC.sqrt_nonneg _
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ => CFC.sqrt_nonneg _
  let hMh := hM.posSemidef.1
  let hSh := hS.posSemidef.1
  refine ⟨hMh, hSh, ?_⟩
  intro j
  by_cases hj : 3*j < n
  · obtain ⟨U, hU, hU', hA, hLeft⟩ := polar_factor A
    have hA' : Aᴴ = Uᴴ * rightMod Aᴴ := by
      have hB : (rightMod A)ᴴ = rightMod A := (CFC.sqrt_nonneg (Aᴴ * A)).posSemidef.1.eq
      have hD : rightMod Aᴴ = U * rightMod A * Uᴴ := by
        unfold rightMod
        rw [conjTranspose_conjTranspose]
        exact hLeft
      calc
        _ = (U * rightMod A)ᴴ := congrArg Matrix.conjTranspose hA
        _ = _ := by rw [conjTranspose_mul, hB, hD, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, hU, one_mul]
    let L : Fin 3 → EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
      ![LinearMap.id, U.toEuclideanLin, Uᴴ.toEuclideanLin]
    let w : Fin 3 → ℝ := ![1/t, 1/(2*t), 1/(2*t)]
    have hL (i : Fin 3) (x : EuclideanSpace ℂ (Fin n)) : ‖L i x‖ = ‖x‖ := by
      fin_cases i
      · rfl
      · exact norm_unitary hU x
      · exact norm_unitary (by simpa using hU') x
    have hw (i : Fin 3) : 0 ≤ w i := by fin_cases i <;> simp [w] <;> positivity
    have hsum (x : EuclideanSpace ℂ (Fin n)) :
        rayleigh P x + rayleigh Q x = 2*rayleigh S x := by
      unfold P Q S
      rw [q_sum, q_sum, q_sum]
      simp_rw [q_sym]
      rw [← Finset.sum_div, sum_add_distrib]
      ring
    have hpoint (x : EuclideanSpace ℂ (Fin n)) :
        rayleigh M x ≤ ∑ i, w i * rayleigh S (L i x) := by
      have hR := sum_right_bound X t U hU hA x
      have hsumstar : (∑ i, (X i)ᴴ) = Aᴴ := (conjTranspose_sum _ _).symm
      have hUs : (Uᴴ)ᴴ * Uᴴ = 1 := by simpa using hU'
      have hRev : (∑ i, (X i)ᴴ) = Uᴴ * rightMod (∑ i, (X i)ᴴ) := by
        rw [hsumstar]
        exact hA'
      have hD := sum_right_bound (fun i => (X i)ᴴ) t Uᴴ hUs hRev x
      simp only [conjTranspose_conjTranspose] at hD
      rw [hsumstar] at hD
      have hQbound : rayleigh Q (U.toEuclideanLin x) ≤
          2 * rayleigh S (U.toEuclideanLin x) := by
        linarith only [hsum (U.toEuclideanLin x), q_nonneg hP (U.toEuclideanLin x)]
      have hPbound : rayleigh P (Uᴴ.toEuclideanLin x) ≤
          2 * rayleigh S (Uᴴ.toEuclideanLin x) := by
        linarith only [hsum (Uᴴ.toEuclideanLin x), q_nonneg hQ (Uᴴ.toEuclideanLin x)]
      change _ ≤ t^2 * rayleigh P x + rayleigh Q (U.toEuclideanLin x) at hR
      change _ ≤ t^2 * rayleigh Q x + rayleigh P (Uᴴ.toEuclideanLin x) at hD
      rw [ht2] at hR hD
      apply le_of_mul_le_mul_left _ (show 0 < 4*t by positivity)
      calc
        (4*t)*rayleigh M x = 2*t*rayleigh (rightMod A) x +
            2*t*rayleigh (rightMod Aᴴ) x := by
          dsimp only [M]
          rw [q_sym]
          ring
        _ ≤ 4 * rayleigh S x + 2 * rayleigh S (U.toEuclideanLin x) +
            2 * rayleigh S (Uᴴ.toEuclideanLin x) := by
          change 2*t*rayleigh (rightMod A) x ≤ _ at hR
          change 2*t*rayleigh (rightMod Aᴴ) x ≤ _ at hD
          linarith only [hR,hD,hQbound,hPbound,hsum x]
        _ = _ := by
          rw [Fin.sum_univ_three]
          simp [w,L]
          field_simp [ht.ne']
          ring
    have hc := three_eigen_bound hMh hSh hj L hL w hw hpoint
    have hweight : (∑ i, w i) = t := by
      rw [Fin.sum_univ_three]
      simp [w]
      field_simp [ht.ne']
      nlinarith only [ht2]
    rw [hweight] at hc
    exact hc
  · rw [BourinLeeCorollary24.eigenvalue, dite_eq_right hj]
    apply mul_nonneg ht.le
    by_cases hj' : j < n
    · have hi := q_nonneg hS (orderedBasis hSh ⟨j,hj'⟩)
      rw [rayleigh, ordered_eigenvector, inner_smul_right] at hi
      simpa using hi
    · rw [BourinLeeCorollary24.eigenvalue, dite_eq_right hj']

private noncomputable def s : ℂ := (Real.sqrt 2 : ℝ)

private lemma s_sq : s * s = 2 := by
  change ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2
  exact_mod_cast (Real.mul_self_sqrt (by norm_num : 0 ≤ (2 : ℝ)))

private lemma star_s : star s = s := by simp [s]
private lemma conj_s : (starRingEnd ℂ) s = s := star_s

private noncomputable def u (t : ℂ) : Fin 3 → ℂ := ![1,t*s,0]
private noncomputable def v (t : ℂ) : Fin 3 → ℂ := ![t,0,s]

private def outer {n : ℕ} (a b : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  vecMulVec a (star b)

private theorem rank_one_sqrt {n : ℕ} (u v : Fin n → ℂ)
    (h : star u ⬝ᵥ u = star v ⬝ᵥ v) :
    CFC.sqrt ((outer u v)ᴴ * outer u v) = outer v v := by
  apply CFC.sqrt_unique
  · simp only [outer, conjTranspose_vecMulVec, star_star, vecMulVec_mul_vecMulVec, h]
  · exact (Matrix.posSemidef_vecMulVec_self_star v).nonneg

private noncomputable def x (i : Fin 2) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![outer (u 1) (v 1), outer (u (-1)) (v (-1))] i

private lemma uv_len (t : ℂ) (ht : star t = t) (htsq : t*t = 1) :
    star (u t) ⬝ᵥ u t = star (v t) ⬝ᵥ v t := by
  have ht' : (starRingEnd ℂ) t = t := ht
  simp [u, v, dotProduct, Fin.sum_univ_three, Pi.star_apply, map_mul, ht', conj_s]
  calc
    _ = 1 + (t*t)*(s*s) := by ring
    _ = t*t + s*s := by simp [htsq]
    _ = _ := by ring

private lemma mod_of_outer (u v : Fin 3 → ℂ)
    (h : star u ⬝ᵥ u = star v ⬝ᵥ v) :
    BourinLeeCorollary24.symmetricModulus (outer u v) =
      (1/2 : ℝ) • (outer v v + outer u u) := by
  unfold BourinLeeCorollary24.symmetricModulus
  rw [rank_one_sqrt u v h]
  have hstar : (outer u v)ᴴ = outer v u := by simp [outer]
  have hstar' : (outer v u)ᴴ = outer u v := by simp [outer]
  conv_lhs => rw [hstar, ← hstar']
  rw [rank_one_sqrt v u h.symm]

private lemma normsum : ∑ i : Fin 2, BourinLeeCorollary24.symmetricModulus (x i) =
    diagonal (fun _ => (2 : ℂ)) := by
  rw [Fin.sum_univ_two]
  change BourinLeeCorollary24.symmetricModulus (outer (u 1) (v 1)) +
    BourinLeeCorollary24.symmetricModulus (outer (u (-1)) (v (-1))) = _
  rw [mod_of_outer _ _ (uv_len 1 (by simp) (by norm_num)),
    mod_of_outer _ _ (uv_len (-1) (by simp) (by norm_num))]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, outer, vecMulVec_apply, Pi.star_apply,
    Complex.real_smul]
  fin_cases i <;> fin_cases j <;>
    norm_num [u, v, diagonal_apply, map_mul, conj_s]
  all_goals norm_num [s_sq]

private noncomputable def total : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0,0,2*s;2*s,0,0;0,0,0]

private lemma xsum : (∑ i : Fin 2, x i) = total := by
  rw [Fin.sum_univ_two]
  change outer (u 1) (v 1) + outer (u (-1)) (v (-1)) = _
  ext i j
  simp only [Matrix.add_apply, outer, vecMulVec_apply, Pi.star_apply]
  fin_cases i <;> fin_cases j <;> simp [total, u, v, conj_s] <;> ring

private noncomputable def right : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![2*s,0,2*s]
private noncomputable def left : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![2*s,2*s,0]

private lemma right_nonneg : 0 ≤ right := by
  apply Matrix.PosSemidef.nonneg
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> simp [s] <;>
    exact_mod_cast (mul_nonneg (by norm_num) (Real.sqrt_nonneg 2) : 0 ≤ 2 * Real.sqrt 2)

private lemma left_nonneg : 0 ≤ left := by
  apply Matrix.PosSemidef.nonneg
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> simp [s] <;>
    exact_mod_cast (mul_nonneg (by norm_num) (Real.sqrt_nonneg 2) : 0 ≤ 2 * Real.sqrt 2)

private lemma mod_total :
    BourinLeeCorollary24.symmetricModulus total = diagonal ![2*s,s,s] := by
  unfold BourinLeeCorollary24.symmetricModulus
  have hR : right * right = totalᴴ * total := by
    rw [right, diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [total, Matrix.mul_apply, Fin.sum_univ_three, conj_s, map_ofNat]
  have hL : left * left = total * totalᴴ := by
    rw [left, diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [total, Matrix.mul_apply, Fin.sum_univ_three, conj_s, map_ofNat]
  rw [CFC.sqrt_unique hR right_nonneg, CFC.sqrt_unique hL left_nonneg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [right,left,Complex.real_smul]
  all_goals ring

private theorem eigen_range (n : ℕ) (d : Fin n → ℝ)
    (hd : (diagonal (fun i => (d i : ℂ))).IsHermitian) :
    Set.range hd.eigenvalues = Set.range d := by
  rw [← hd.spectrum_real_eq_range_eigenvalues]
  ext r
  rw [← spectrum.algebraMap_mem_iff ℂ, spectrum_diagonal]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, by simpa using congrArg Complex.re hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩

private theorem eigen_top {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℂ} (ha : A.IsHermitian)
    {r : ℝ} (hr : r ∈ Set.range ha.eigenvalues)
    (hmax : ∀ y ∈ Set.range ha.eigenvalues, y ≤ r) :
    BourinLeeCorollary24.eigenvalue ha 0 = r := by
  rw [BourinLeeCorollary24.eigenvalue, dite_eq_left hn]
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let i0 : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm ⟨0, hn⟩
  have himg (i) : ha.eigenvalues (e i) = ha.eigenvalues₀ i := by
    change ha.eigenvalues₀ (e.symm (e i)) = _
    rw [e.symm_apply_apply]
  apply le_antisymm
  · apply hmax
    exact ⟨e i0, himg i0⟩
  · obtain ⟨i, hi⟩ := hr
    rw [← hi]
    exact ha.eigenvalues₀_antitone
      (show i0 ≤ e.symm i from Nat.zero_le _)

private theorem top_of_diagonal {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (d : Fin n → ℝ) (h : A = diagonal (fun i => (d i : ℂ)))
    (r : ℝ) (hr : r ∈ Set.range d) (hm : ∀ i, d i ≤ r) :
    BourinLeeCorollary24.eigenvalue hA 0 = r := by
  subst A
  apply eigen_top hn hA
  · rw [eigen_range n d hA]
    exact hr
  · rw [eigen_range n d hA]
    rintro _ ⟨i, rfl⟩
    exact hm i

private lemma sharpness (c : ℝ) (hc : BourinLeeCorollary24.UniformBound c) :
    Real.sqrt 2 ≤ c := by
  obtain ⟨hA, hB, h⟩ := hc 3 2 (by decide) (by decide) x
  have h0 := h 0
  change BourinLeeCorollary24.eigenvalue hA 0 ≤
    c * BourinLeeCorollary24.eigenvalue hB 0 at h0
  have ha : BourinLeeCorollary24.symmetricModulus (∑ i : Fin 2, x i) =
      diagonal (fun i => ((![(2 * Real.sqrt 2), Real.sqrt 2, Real.sqrt 2] i : ℝ) : ℂ)) := by
    rw [xsum, mod_total]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [s]
  have hb : (∑ i : Fin 2, BourinLeeCorollary24.symmetricModulus (x i)) =
      diagonal (fun _ : Fin 3 => ((2 : ℝ) : ℂ)) := by
    rw [normsum]
    simp
  have htopA : BourinLeeCorollary24.eigenvalue hA 0 = 2 * Real.sqrt 2 := by
    apply top_of_diagonal (by decide) hA _ ha
    · exact ⟨0,rfl⟩
    · intro i
      have hs := Real.sqrt_nonneg 2
      fin_cases i <;> simp
  have htopB : BourinLeeCorollary24.eigenvalue hB 0 = 2 := by
    exact top_of_diagonal (by decide) hB _ hb _ ⟨0,rfl⟩ (fun _ => le_rfl)
  rw [htopA, htopB] at h0
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  exact ⟨upper_bound, fun c hc => sharpness c hc⟩
