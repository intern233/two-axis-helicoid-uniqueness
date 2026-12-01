import TwoAxisHelicoid.TubeDistanceRegular

/-!
A uniform tangential Hessian bound for the distance to a closed embedded
regular minimal surface.

Near a surface point, off the surface, `D²d(u, u) ≤ 2K‖u‖²` for every `u`
killed by `Dd`, where `K` bounds the chart normal derivative by the chart
position derivative: `u = A v + τ B v` with `|τ| K ≤ 1/2` gives `‖A v‖ ≤ 2‖u‖`.
A finite subcover of the compact piece of the surface near a compact set and a
Lebesgue number give one constant on the whole collar.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Derivatives of a signed copy of a smooth function. -/
theorem tube_signed_fderivs {S : Set 𝔼} {x : 𝔼} {τ : 𝔼 → ℝ} {σ : ℝ}
    (eq : (fun y => infDist y S)=ᶠ[𝓝 x] fun y => σ*τ y) (smooth : ContDiffAt ℝ ∞ τ x) :
    fderiv ℝ (fun y => infDist y S) x=σ•fderiv ℝ τ x ∧
      fderiv ℝ (fderiv ℝ (fun y => infDist y S)) x=σ•fderiv ℝ (fderiv ℝ τ) x := by
  have near1 : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ τ y :=
    ((smooth.of_le (by simp : (1:WithTop ℕ∞)≤∞)).eventually (by simp)).mono
      fun y h => h.differentiableAt (by norm_num)
  have dτ2 : DifferentiableAt ℝ (fderiv ℝ τ) x :=
    (smooth.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
  have firstNear : fderiv ℝ (fun y => infDist y S)=ᶠ[𝓝 x] fun y => σ•fderiv ℝ τ y := by
    filter_upwards [eq.eventuallyEq_nhds,near1] with y hy hd
    rw [hy.fderiv_eq]
    exact fderiv_const_mul hd σ
  refine ⟨firstNear.self_of_nhds,?_⟩
  rw [firstNear.fderiv_eq]
  exact fderiv_fun_const_smul dτ2 σ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}

set_option maxHeartbeats 4000000 in
/-- Regularity and the tangential Hessian bound near a surface point. -/
theorem tube_distance_tangential_near (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (m₀ : M) :
    ∃ ρ>0,∃ K,0≤K ∧ ∀ y∈ball (coordinateToEuclidean (Y m₀)) ρ,
      0 < infDist y (range (coordinateToEuclidean ∘ Y)) →
        TubeDistanceRegularAt (range (coordinateToEuclidean ∘ Y)) y ∧
          ∀ u : 𝔼,fderiv ℝ (fun x => infDist x (range (coordinateToEuclidean ∘ Y))) y u=0 →
            fderiv ℝ (fderiv ℝ (fun x => infDist x (range (coordinateToEuclidean ∘ Y)))) y u u≤
              2*K*‖u‖^2 := by
  obtain ⟨ρ₁,ρ₁pos,reg⟩ := tube_distance_regular_near embedded regular minimal m₀
  have hr := regular m₀
  have hm₀ : m₀∈(chartAt ℂ m₀).source := mem_chart_source ℂ m₀
  have hz : (chartAt ℂ m₀) m₀∈(chartAt ℂ m₀).target := (chartAt ℂ m₀).map_source hm₀
  obtain ⟨ζ,τ,centerζ,near⟩ := tube_local_normal_distance embedded hr hm₀
  obtain ⟨K,K0,hK⟩ := tube_chart_shape_local_bound hr hz
  have ζcont : ContinuousAt ζ (coordinateToEuclidean (Y m₀)) :=
    near.self_of_nhds.2.2.1.continuousAt
  rw [← centerζ] at hK
  have boundNear := ζcont.eventually hK
  obtain ⟨ρ₀,ρ₀pos,hρ₀⟩ := Metric.mem_nhds_iff.mp (near.and boundNear)
  refine ⟨min ρ₁ (min ρ₀ (1/(2*(K+1)))),lt_min ρ₁pos (lt_min ρ₀pos (by positivity)),K,K0,?_⟩
  intro y hy dpos
  have hy1 : y∈ball (coordinateToEuclidean (Y m₀)) ρ₁ := ball_subset_ball (min_le_left _ _) hy
  have hy₀ : y∈ball (coordinateToEuclidean (Y m₀)) ρ₀ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy
  refine ⟨reg y hy1 dpos,?_⟩
  obtain ⟨⟨target,sτ,_,_,grad,hess,_,tang,hd⟩,bnd⟩ := hρ₀ hy₀
  have absNear : (fun x => infDist x (range (coordinateToEuclidean ∘ Y)))=ᶠ[𝓝 y]
      fun x => |τ x| := by
    filter_upwards [isOpen_ball.mem_nhds hy₀] with x hx
    exact (hρ₀ hx).1.2.2.2.2.2.2.2.2
  have dle : infDist y (range (coordinateToEuclidean ∘ Y))≤
      dist y (coordinateToEuclidean (Y m₀)) :=
    infDist_le_dist_of_mem ⟨m₀,rfl⟩
  have dsmall : infDist y (range (coordinateToEuclidean ∘ Y))<1/(2*(K+1)) :=
    lt_of_le_of_lt dle (lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_right _ _)))
  have half : |τ y| *K≤1/2 := by
    rw [← hd]
    have h1 : infDist y (range (coordinateToEuclidean ∘ Y))*(2*(K+1))<1 := by
      rwa [lt_div_iff₀ (by positivity)] at dsmall
    nlinarith [infDist_nonneg (x := y) (s := range (coordinateToEuclidean ∘ Y))]
  have τne : τ y≠0 := by
    intro h0
    rw [hd,h0,abs_zero] at dpos
    exact lt_irrefl _ dpos
  -- the signed form of the distance near `y`
  obtain ⟨σ,hσ,eqNear⟩ : ∃ σ : ℝ,(σ=1 ∨ σ=-1) ∧
      (fun x => infDist x (range (coordinateToEuclidean ∘ Y)))=ᶠ[𝓝 y] fun x => σ*τ x := by
    rcases lt_or_gt_of_ne τne with neg|pos
    · refine ⟨-1,Or.inr rfl,?_⟩
      filter_upwards [absNear,sτ.continuousAt.eventually (gt_mem_nhds neg)] with x hx hneg
      rw [hx,abs_of_neg hneg]
      ring
    · refine ⟨1,Or.inl rfl,?_⟩
      filter_upwards [absNear,sτ.continuousAt.eventually (lt_mem_nhds pos)] with x hx hpos
      rw [hx,abs_of_pos hpos]
      ring
  obtain ⟨d1,d2⟩ := tube_signed_fderivs eqNear sτ
  have σne : σ≠0 := by rcases hσ with rfl|rfl <;> norm_num
  have σabs : |σ|=1 := by rcases hσ with rfl|rfl <;> norm_num
  intro u hu
  rw [d1,grad] at hu
  change σ*⟪euclideanUnitChartNormal (Y ∘ (chartAt ℂ m₀).symm) (ζ y),u⟫=0 at hu
  have hN := (mul_eq_zero.mp hu).resolve_left σne
  rw [d2]
  change σ*(fderiv ℝ (fderiv ℝ τ) y u u)≤_
  rw [hess u,innerSL_apply_apply]
  obtain ⟨v,hv⟩ : ∃ v,v=fderiv ℝ ζ y u := ⟨_,rfl⟩
  rw [← hv]
  have rep := tang u hN
  rw [← hv] at rep
  have bv := bnd v
  have Av : ‖fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ (chartAt ℂ m₀).symm)) (ζ y) v‖≤2*‖u‖ := by
    have e : fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ (chartAt ℂ m₀).symm)) (ζ y) v=
        u-τ y•fderiv ℝ (euclideanUnitChartNormal (Y ∘ (chartAt ℂ m₀).symm)) (ζ y) v := by
      rw [rep]
      abel
    have tri := norm_sub_le u (τ y•fderiv ℝ (euclideanUnitChartNormal (Y ∘ (chartAt ℂ m₀).symm)) (ζ y) v)
    rw [← e,norm_smul,Real.norm_eq_abs] at tri
    have : |τ y| *‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ (chartAt ℂ m₀).symm)) (ζ y) v‖≤
        |τ y| *(K*‖fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ (chartAt ℂ m₀).symm)) (ζ y) v‖) :=
      mul_le_mul_of_nonneg_left bv (abs_nonneg _)
    nlinarith [norm_nonneg (fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ (chartAt ℂ m₀).symm)) (ζ y) v)]
  have cs := abs_real_inner_le_norm (fderiv ℝ (euclideanUnitChartNormal (Y ∘ (chartAt ℂ m₀).symm)) (ζ y) v) u
  have step : |⟪fderiv ℝ (euclideanUnitChartNormal (Y ∘ (chartAt ℂ m₀).symm)) (ζ y) v,u⟫|≤
      2*K*‖u‖^2 := by
    calc _≤‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ (chartAt ℂ m₀).symm)) (ζ y) v‖*‖u‖ := cs
      _≤K*‖fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ (chartAt ℂ m₀).symm)) (ζ y) v‖*‖u‖ :=
        mul_le_mul_of_nonneg_right bv (norm_nonneg u)
      _≤K*(2*‖u‖)*‖u‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Av K0) (norm_nonneg u)
      _=2*K*‖u‖^2 := by ring
  have : σ*⟪fderiv ℝ (euclideanUnitChartNormal (Y ∘ (chartAt ℂ m₀).symm)) (ζ y) v,u⟫≤
      |⟪fderiv ℝ (euclideanUnitChartNormal (Y ∘ (chartAt ℂ m₀).symm)) (ζ y) v,u⟫| := by
    calc _≤|σ*⟪fderiv ℝ (euclideanUnitChartNormal (Y ∘ (chartAt ℂ m₀).symm)) (ζ y) v,u⟫| :=
          le_abs_self _
      _=_ := by rw [abs_mul,σabs,one_mul]
  linarith

/-- Uniform regularity and tangential Hessian bound on a compact set. -/
theorem tube_distance_strong_compact (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {C : Set 𝔼} (compact : IsCompact C) :
    ∃ r>0,∃ k,0≤k ∧ ∀ x∈C,0 < infDist x (range (coordinateToEuclidean ∘ Y)) →
      infDist x (range (coordinateToEuclidean ∘ Y))<r →
        TubeDistanceRegularAt (range (coordinateToEuclidean ∘ Y)) x ∧
          ∀ u : 𝔼,fderiv ℝ (fun y => infDist y (range (coordinateToEuclidean ∘ Y))) x u=0 →
            fderiv ℝ (fderiv ℝ (fun y => infDist y (range (coordinateToEuclidean ∘ Y)))) x u u≤
              k*‖u‖^2 := by
  choose ρ ρpos K K0 hρ using tube_distance_tangential_near embedded regular minimal
  have Tc : IsCompact (cthickening 1 C∩range (coordinateToEuclidean ∘ Y)) :=
    compact.cthickening.inter_right (tube_surface_isClosed embedded)
  have cover : cthickening 1 C∩range (coordinateToEuclidean ∘ Y)⊆
      ⋃ m,ball (coordinateToEuclidean (Y m)) (ρ m) := by
    rintro q ⟨_,m,rfl⟩
    exact mem_iUnion.mpr ⟨m,mem_ball_self (ρpos m)⟩
  obtain ⟨t,ht⟩ := Tc.elim_finite_subcover _ (fun m => isOpen_ball) cover
  have cover' : cthickening 1 C∩range (coordinateToEuclidean ∘ Y)⊆
      ⋃ i : t,ball (coordinateToEuclidean (Y i)) (ρ i) := by
    intro q hq
    obtain ⟨m,hm,hqm⟩ := mem_iUnion₂.mp (ht hq)
    exact mem_iUnion.mpr ⟨⟨m,hm⟩,hqm⟩
  obtain ⟨δ,δpos,hδ⟩ := lebesgue_number_lemma_of_metric Tc (fun i : t => isOpen_ball) cover'
  refine ⟨min δ 1,lt_min δpos one_pos,∑ m ∈ t,2*K m,
    Finset.sum_nonneg fun m _ => by have := K0 m; positivity,?_⟩
  intro x hx dpos dsmall
  have ne : (range (coordinateToEuclidean ∘ Y)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h,infDist_empty] at dpos
    exact lt_irrefl _ dpos
  obtain ⟨_,⟨m,rfl⟩⟩ := ne
  obtain ⟨q,hdist,_⟩ := tube_exists_nearest embedded ⟨m⟩ x
  have close : dist x (coordinateToEuclidean (Y q))<min δ 1 := by rw [← hdist]; exact dsmall
  have qT : coordinateToEuclidean (Y q)∈cthickening 1 C∩range (coordinateToEuclidean ∘ Y) := by
    refine ⟨mem_cthickening_of_dist_le _ x 1 C hx ?_,q,rfl⟩
    rw [dist_comm]
    exact (lt_of_lt_of_le close (min_le_right _ _)).le
  obtain ⟨i,hi⟩ := hδ _ qT
  have hxi : x∈ball (coordinateToEuclidean (Y i)) (ρ i) := hi (by
    rw [mem_ball]
    exact lt_of_lt_of_le close (min_le_left _ _))
  obtain ⟨regx,bound⟩ := hρ i x hxi dpos
  refine ⟨regx,fun u hu => (bound u hu).trans ?_⟩
  have le : 2*K i≤∑ m ∈ t,2*K m :=
    Finset.single_le_sum (f := fun m => 2*K m) (fun m _ => by have := K0 m; positivity) i.2
  exact mul_le_mul_of_nonneg_right le (sq_nonneg _)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_distance_tangential_near
#print axioms TwoAxisHelicoid.tube_distance_strong_compact
