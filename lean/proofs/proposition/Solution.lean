import Mathlib
import Target

private lemma trace_conjTranspose_mul_self_re {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.trace (Matrix.conjTranspose C * C)).re =
      ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (C j i) := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply, Complex.mul_conj, Complex.normSq_apply, mul_comm]

private lemma exists_povm_basis {d m : ℕ} (M : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hsum : (∑ z, M z) = 1) :
    ∃ (z_of : Fin d → Fin m) (w : Fin d → Fin d → ℂ),
      (∀ i, ∃ v, (M (z_of i)).mulVec v = w i) ∧ LinearIndependent ℂ w := by
  let T : Set (Fin d → ℂ) := { u | ∃ z v, (M z).mulVec v = u }
  have hspanT : Submodule.span ℂ T = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ z : Fin m, (M z).mulVec v := by
      calc v = (1 : Matrix (Fin d) (Fin d) ℂ).mulVec v := (Matrix.one_mulVec v).symm
        _ = (∑ z : Fin m, M z).mulVec v := by rw [hsum]
        _ = ∑ z : Fin m, (M z).mulVec v := Matrix.sum_mulVec _ _ _
    rw [hv]
    exact Submodule.sum_mem _ fun z _ => Submodule.subset_span ⟨z, v, rfl⟩
  obtain ⟨s, hsT, hspan_s, hli_s⟩ := exists_linearIndependent ℂ T
  rw [hspanT] at hspan_s
  have hspan_range : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : s → Fin d → ℂ)) := by
    rw [Subtype.range_coe_subtype]
    exact le_of_eq hspan_s.symm
  let b : Module.Basis s ℂ (Fin d → ℂ) := Module.Basis.mk hli_s hspan_range
  have hfin : Finite s := Module.Finite.finite_basis b
  let _instFin : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = d := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi, Fintype.card_fin] at h1
    exact h1.symm
  let e : Fin d ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ i : Fin d, ∃ z v, (M z).mulVec v = (e i).1 := fun i => hsT (e i).2
  choose z_of v_of hv using hmem
  refine ⟨z_of, fun i => (e i).1, fun i => ⟨v_of i, hv i⟩, ?_⟩
  exact hli_s.comp e e.injective

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  rintro ⟨d, n, hd, hdn, q, ρ, hqpos, hqsum, hρinj, hρ, m, M, f, hMpsd, hMsum, hfne, hprob⟩
  have psd_factor : ∀ {A : Matrix (Fin d) (Fin d) ℂ},
      Matrix.PosSemidef A → ∃ X : Matrix (Fin d) (Fin d) ℂ, A = Matrix.conjTranspose X * X := by
    intro A hA
    let U : Matrix (Fin d) (Fin d) ℂ := (hA.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    let D : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.diagonal (fun i => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ))
    refine ⟨D * Matrix.conjTranspose U, ?_⟩
    have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) *
        Matrix.conjTranspose U := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.1.spectral_theorem
    have hD_herm : Matrix.conjTranspose D = D := by
      simp [D, Matrix.diagonal_conjTranspose]
    have hD_sq : D * D = Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      norm_cast
      exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_herm, hspec]
    calc U * Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) * Matrix.conjTranspose U
        = U * (D * D) * Matrix.conjTranspose U := by rw [hD_sq]
      _ = U * D * (D * Matrix.conjTranspose U) := by simp [Matrix.mul_assoc]
  have psd_trace_mul_re_nonneg : ∀ {A B : Matrix (Fin d) (Fin d) ℂ},
      Matrix.PosSemidef A → Matrix.PosSemidef B → 0 ≤ (Matrix.trace (A * B)).re := by
    intro A B hA hB
    obtain ⟨X, rfl⟩ := psd_factor hA
    obtain ⟨Y, rfl⟩ := psd_factor hB
    have hAB : Matrix.trace (Matrix.conjTranspose X * X * (Matrix.conjTranspose Y * Y)) =
        Matrix.trace (Matrix.conjTranspose (Y * Matrix.conjTranspose X) *
          (Y * Matrix.conjTranspose X)) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc (Matrix.conjTranspose X), Matrix.trace_mul_comm]
      simp [Matrix.mul_assoc]
    rw [hAB, trace_conjTranspose_mul_self_re]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have psd_mul_eq_zero_of_trace_re_eq_zero : ∀ {A B : Matrix (Fin d) (Fin d) ℂ},
      Matrix.PosSemidef A → Matrix.PosSemidef B → (Matrix.trace (A * B)).re = 0 → A * B = 0 := by
    intro A B hA hB h0
    obtain ⟨X, rfl⟩ := psd_factor hA
    obtain ⟨Y, rfl⟩ := psd_factor hB
    have hAB : Matrix.trace (Matrix.conjTranspose X * X * (Matrix.conjTranspose Y * Y)) =
        Matrix.trace (Matrix.conjTranspose (Y * Matrix.conjTranspose X) *
          (Y * Matrix.conjTranspose X)) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc (Matrix.conjTranspose X), Matrix.trace_mul_comm]
      simp [Matrix.mul_assoc]
    rw [hAB, trace_conjTranspose_mul_self_re] at h0
    have hC : Y * Matrix.conjTranspose X = 0 := by
      ext j i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _)).mp h0 i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
        Complex.normSq_nonneg _)).mp hi j (Finset.mem_univ j)
      exact Complex.normSq_eq_zero.mp hj
    have hCt : X * Matrix.conjTranspose Y = 0 := by
      have := congrArg Matrix.conjTranspose hC
      simpa [Matrix.conjTranspose_mul] using this
    calc Matrix.conjTranspose X * X * (Matrix.conjTranspose Y * Y)
        = Matrix.conjTranspose X * (X * Matrix.conjTranspose Y) * Y := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [hCt, Matrix.mul_zero, Matrix.zero_mul]
  have htotal : (∑ z : Fin m, ∑ x : Fin n, q x * (Matrix.trace (ρ x * M z)).re) = 1 := by
    rw [Finset.sum_comm]
    have hinner : ∀ x : Fin n,
        (∑ z : Fin m, q x * (Matrix.trace (ρ x * M z)).re) = q x := by
      intro x
      rw [← Finset.mul_sum, ← Complex.re_sum]
      have htr_sum : (∑ z : Fin m, Matrix.trace (ρ x * M z)) =
          Matrix.trace (ρ x * ∑ z : Fin m, M z) := by
        rw [Finset.mul_sum, Matrix.trace_sum]
      rw [htr_sum, hMsum, mul_one, (hρ x).2]
      simp
    simp_rw [hinner]
    exact hqsum
  have hzero : ∀ z : Fin m, ∀ x : Fin n, x ≠ f z 0 → x ≠ f z 1 → ρ x * M z = 0 := by
    have hpair : ∀ z : Fin m,
        (∑ ℓ : Fin 2, q (f z ℓ) * (Matrix.trace (ρ (f z ℓ) * M z)).re) =
        ∑ x ∈ ({f z 0, f z 1} : Finset (Fin n)), q x * (Matrix.trace (ρ x * M z)).re := by
      intro z
      rw [Fin.sum_univ_two, Finset.sum_pair (hfne z)]
    have hrem : (∑ z : Fin m, ∑ x ∈ Finset.univ \ ({f z 0, f z 1} : Finset (Fin n)),
        q x * (Matrix.trace (ρ x * M z)).re) = 0 := by
      have hsplit : ∀ z : Fin m,
          (∑ x ∈ ({f z 0, f z 1} : Finset (Fin n)), q x * (Matrix.trace (ρ x * M z)).re) +
          (∑ x ∈ Finset.univ \ ({f z 0, f z 1} : Finset (Fin n)),
            q x * (Matrix.trace (ρ x * M z)).re) =
          ∑ x : Fin n, q x * (Matrix.trace (ρ x * M z)).re := by
        intro z
        rw [add_comm]
        exact Finset.sum_sdiff (Finset.subset_univ ({f z 0, f z 1} : Finset (Fin n)))
      have hsum_split :
          (∑ z : Fin m, ∑ x ∈ ({f z 0, f z 1} : Finset (Fin n)),
            q x * (Matrix.trace (ρ x * M z)).re) +
          (∑ z : Fin m, ∑ x ∈ Finset.univ \ ({f z 0, f z 1} : Finset (Fin n)),
            q x * (Matrix.trace (ρ x * M z)).re) =
          ∑ z : Fin m, ∑ x : Fin n, q x * (Matrix.trace (ρ x * M z)).re := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => hsplit z
      simp_rw [← hpair] at hsum_split
      linarith
    intro z x hx0 hx1
    have hterm_nonneg : ∀ z' : Fin m, ∀ x' : Fin n,
        0 ≤ q x' * (Matrix.trace (ρ x' * M z')).re := fun z' x' =>
      mul_nonneg (le_of_lt (hqpos x')) (psd_trace_mul_re_nonneg (hρ x').1 (hMpsd z'))
    have hz0 := (Finset.sum_eq_zero_iff_of_nonneg (fun z' _ =>
      Finset.sum_nonneg fun x' _ => hterm_nonneg z' x')).mp hrem z (Finset.mem_univ z)
    have hxmem : x ∈ Finset.univ \ ({f z 0, f z 1} : Finset (Fin n)) := by
      simp [hx0, hx1]
    have hxzero := (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ =>
      hterm_nonneg z x')).mp hz0 x hxmem
    have htr0 : (Matrix.trace (ρ x * M z)).re = 0 := by
      rcases mul_eq_zero.mp hxzero with hq0 | htr0
      · exact absurd hq0 (ne_of_gt (hqpos x))
      · exact htr0
    exact psd_mul_eq_zero_of_trace_re_eq_zero (hρ x).1 (hMpsd z) htr0
  obtain ⟨z_of, w, hw_mem, hw_li⟩ := exists_povm_basis M hMsum
  let W : Matrix (Fin d) (Fin d) ℂ := fun r c => w c r
  have hW_unit : IsUnit W.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hlin : (∑ c : Fin d, u c • w c) = 0 := by
      ext r
      have hr := congr_fun hu_mul r
      simpa [W, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using hr
    have h0 := Fintype.linearIndependent_iff.mp hw_li u hlin
    exact hu_ne (funext h0)
  have hW_mul_inv : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hW_unit
  have hWh_unit : IsUnit (Matrix.conjTranspose W).det := by
    rw [Matrix.det_conjTranspose]
    exact hW_unit.map (starRingEnd ℂ)
  have hWh_inv_mul : (Matrix.conjTranspose W)⁻¹ * Matrix.conjTranspose W = 1 :=
    Matrix.nonsing_inv_mul (Matrix.conjTranspose W) hWh_unit
  have hcol_zero : ∀ x : Fin n, ∀ i : Fin d,
      x ≠ f (z_of i) 0 → x ≠ f (z_of i) 1 → ∀ r : Fin d, (ρ x * W) r i = 0 := by
    intro x i hx0 hx1 r
    obtain ⟨v, hv⟩ := hw_mem i
    have hmul0 : ρ x * M (z_of i) = 0 := hzero (z_of i) x hx0 hx1
    have hmv : (ρ x).mulVec (w i) = 0 := by
      rw [← hv, Matrix.mulVec_mulVec, hmul0, Matrix.zero_mulVec]
    have hEq : (ρ x * W) r i = (ρ x).mulVec (w i) r := by
      rw [Matrix.mul_apply]
      simp [W, Matrix.mulVec, dotProduct]
    rw [hEq, hmv, Pi.zero_apply]
  let I : Fin n → Finset (Fin d) :=
    fun x => Finset.univ.filter (fun i => x = f (z_of i) 0 ∨ x = f (z_of i) 1)
  have hI_nonempty : ∀ x : Fin n, (I x).Nonempty := by
    intro x
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hρW : ρ x * W = 0 := by
      ext r i
      have hi : i ∉ I x := by rw [hne]; exact Finset.notMem_empty i
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
      exact hcol_zero x i hi.1 hi.2 r
    have hρ0 : ρ x = 0 := by
      calc ρ x = ρ x * 1 := (Matrix.mul_one _).symm
        _ = ρ x * (W * W⁻¹) := by rw [hW_mul_inv]
        _ = (ρ x * W) * W⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = 0 := by rw [hρW, Matrix.zero_mul]
    have htr := (hρ x).2
    rw [hρ0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  have hI_single_inj : ∀ x y : Fin n, ∀ i0 : Fin d, I x = {i0} → I y = {i0} → x = y := by
    intro x y i0 hx hy
    have hR_eq : ∀ u : Fin n, I u = {i0} →
        Matrix.conjTranspose W * ρ u * W =
          ((Matrix.conjTranspose W * ρ u * W) i0 i0) • Matrix.single i0 i0 (1 : ℂ) := by
      intro u hu
      have hR_col : ∀ r j : Fin d, j ≠ i0 → (Matrix.conjTranspose W * ρ u * W) r j = 0 := by
        intro r j hj
        have hj' : j ∉ I u := by rw [hu]; simp [hj]
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj'
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ => by rw [hcol_zero u j hj'.1 hj'.2 k, mul_zero]
      have hR_herm : Matrix.conjTranspose (Matrix.conjTranspose W * ρ u * W) =
          Matrix.conjTranspose W * ρ u * W := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (hρ u).1.isHermitian, Matrix.mul_assoc]
      ext r c
      by_cases hc : c = i0
      · rw [hc]
        by_cases hr : r = i0
        · rw [hr]; simp [Matrix.single]
        · have h1 : (Matrix.conjTranspose W * ρ u * W) r i0 =
              star ((Matrix.conjTranspose W * ρ u * W) i0 r) := by
            have := congr_fun (congr_fun hR_herm r) i0
            simpa [Matrix.conjTranspose_apply] using this.symm
          rw [h1, hR_col i0 r hr, star_zero]
          simp [Matrix.single, Ne.symm hr]
      · rw [hR_col r c hc]
        simp [Matrix.single, Ne.symm hc]
    let E : Matrix (Fin d) (Fin d) ℂ :=
      (Matrix.conjTranspose W)⁻¹ * Matrix.single i0 i0 (1 : ℂ) * W⁻¹
    have hρ_eq : ∀ u : Fin n, I u = {i0} →
        ρ u = ((Matrix.conjTranspose W * ρ u * W) i0 i0) • E := by
      intro u hu
      set c := (Matrix.conjTranspose W * ρ u * W) i0 i0
      have hRu : Matrix.conjTranspose W * ρ u * W = c • Matrix.single i0 i0 (1 : ℂ) := hR_eq u hu
      calc ρ u = 1 * ρ u * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = ((Matrix.conjTranspose W)⁻¹ * Matrix.conjTranspose W) * ρ u * (W * W⁻¹) := by
            rw [hWh_inv_mul, hW_mul_inv]
        _ = (Matrix.conjTranspose W)⁻¹ * (Matrix.conjTranspose W * ρ u * W) * W⁻¹ := by
            simp [Matrix.mul_assoc]
        _ = (Matrix.conjTranspose W)⁻¹ * (c • Matrix.single i0 i0 (1 : ℂ)) * W⁻¹ := by
            rw [hRu]
        _ = c • E := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
    have hρx := hρ_eq x hx
    have hρy := hρ_eq y hy
    have htrx : ((Matrix.conjTranspose W * ρ x * W) i0 i0) * Matrix.trace E = 1 := by
      have := (hρ x).2
      rw [hρx, Matrix.trace_smul, smul_eq_mul] at this
      exact this
    have htry : ((Matrix.conjTranspose W * ρ y * W) i0 i0) * Matrix.trace E = 1 := by
      have := (hρ y).2
      rw [hρy, Matrix.trace_smul, smul_eq_mul] at this
      exact this
    have htrE_ne : Matrix.trace E ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at htrx
      exact zero_ne_one htrx
    have hcoeff : (Matrix.conjTranspose W * ρ x * W) i0 i0 =
        (Matrix.conjTranspose W * ρ y * W) i0 i0 :=
      mul_right_cancel₀ htrE_ne (htrx.trans htry.symm)
    exact hρinj (by rw [hρx, hρy, hcoeff])
  let singles : Finset (Fin n) := Finset.univ.filter (fun x => (I x).card = 1)
  have hsingles_le : singles.card ≤ d := by
    have hchoose : ∀ x ∈ singles, ∃ i0 : Fin d, I x = {i0} := by
      intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.card_eq_one.mp hx.2
    have hmap : ∃ g : Fin n → Fin d, ∀ x ∈ singles, I x = {g x} := by
      classical
      exact ⟨fun x => if h : x ∈ singles then (hchoose x h).choose else ⟨0, hd⟩,
        fun x hx => by simp only [dite_eq_left, hx]; exact (hchoose x hx).choose_spec⟩
    obtain ⟨g, hg⟩ := hmap
    have hinj : Set.InjOn g singles := by
      intro x hx y hy hxy
      exact hI_single_inj x y (g x) (hg x hx) (by rw [hxy]; exact hg y hy)
    calc singles.card = (singles.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = d := by simp
  have hsum_lower : 2 * n ≤ (∑ x : Fin n, (I x).card) + singles.card := by
    have hsplit : (∑ x : Fin n, (I x).card) =
        (∑ x ∈ singles, (I x).card) + (∑ x ∈ Finset.univ \ singles, (I x).card) := by
      rw [add_comm]
      exact (Finset.sum_sdiff (Finset.subset_univ singles)).symm
    have h1 : (∑ x ∈ singles, (I x).card) = singles.card := by
      have : ∀ x ∈ singles, (I x).card = 1 := fun x hx => (Finset.mem_filter.mp hx).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : 2 * (Finset.univ \ singles).card ≤ ∑ x ∈ Finset.univ \ singles, (I x).card := by
      have hge : ∀ x ∈ Finset.univ \ singles, 2 ≤ (I x).card := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        have hpos : 0 < (I x).card := Finset.card_pos.mpr (hI_nonempty x)
        have hne1 : (I x).card ≠ 1 := by
          intro hc
          exact hx.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hc⟩)
        omega
      calc 2 * (Finset.univ \ singles).card
          = ∑ _x ∈ Finset.univ \ singles, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ Finset.univ \ singles, (I x).card := Finset.sum_le_sum hge
    have hcard_split : singles.card + (Finset.univ \ singles).card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ singles)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    omega
  have hsum_upper : (∑ x : Fin n, (I x).card) = 2 * d := by
    have hcard_eq : ∀ x : Fin n,
        (I x).card = ∑ i : Fin d, if x = f (z_of i) 0 ∨ x = f (z_of i) 1 then 1 else 0 := by
      intro x
      rw [Finset.card_filter]
    simp_rw [hcard_eq]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin d,
        (∑ x : Fin n, if x = f (z_of i) 0 ∨ x = f (z_of i) 1 then 1 else 0) = 2 := by
      intro i
      have : (Finset.univ.filter (fun x : Fin n => x = f (z_of i) 0 ∨ x = f (z_of i) 1)) =
          {f (z_of i) 0, f (z_of i) 1} := by
        ext x; simp
      rw [← Finset.card_filter, this, Finset.card_pair (hfne (z_of i))]
    simp_rw [hinner]
    simp [mul_comm]
  omega
