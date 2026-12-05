import TwoAxisHelicoid.PaperLocalNormalIntrinsicBallsOnArbitraryMinimalSurfacesHaveTheScaleInvariantSturmAreaBound
import TwoAxisHelicoid.PStarSurfaceNet
import TwoAxisHelicoid.HalfStablePacking
set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceNet

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace Classical

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section MaximalNet
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [PreconnectedSpace M]

/-- The true intrinsic length distance has the original topology, in every genus. -/
theorem intrinsic_length_balls_on_every_connected_smooth_surface_are_open
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p:M) {r:ℝ} (hr:0<r) :
    IsOpen {q:M | riemannianEDistOf g p q<ENNReal.ofReal r}:=by
  let _:=intrinsicSurfaceMetric g
  have eqn:{q:M|riemannianEDistOf g p q<ENNReal.ofReal r}=ball p r:=by
    ext q
    rw [mem_ball,← ENNReal.ofReal_lt_ofReal_iff hr,←edist_dist,intrinsicSurfaceMetric_edist,riemannianEDistOf_comm]
    rfl
  rw [eqn]
  exact isOpen_ball

/-- A compact containing set suffices for a maximal actual intrinsic net, even
when the underlying complete surface has positive genus. -/
theorem every_subset_of_a_compact_surface_region_has_a_maximal_finite_intrinsic_net
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {K E:Set M}(hK:IsCompact K)(hEK:E⊆K){ρ:ℝ}(hρ:0<ρ) :
    ∃ F : Finset M, (F : Set M) ⊆ E ∧
      (∀ x₁ ∈ F, ∀ x₂ ∈ F, x₁ ≠ x₂ → ENNReal.ofReal ρ ≤ riemannianEDistOf g x₁ x₂) ∧
      (∀ x ∈ E, ∃ z ∈ F, riemannianEDistOf g x z < ENNReal.ofReal ρ) := by
  classical
  have hopen : ∀ z ∈ K, IsOpen {q : M | riemannianEDistOf g z q < ENNReal.ofReal (ρ/2)} :=
    fun z _=>intrinsic_length_balls_on_every_connected_smooth_surface_are_open g z (half_pos hρ)
  have hcover : K ⊆ ⋃ z ∈ K, {q : M | riemannianEDistOf g z q < ENNReal.ofReal (ρ / 2)} := by
    intro z hz
    exact mem_biUnion hz (by
      show riemannianEDistOf g z z < ENNReal.ofReal (ρ / 2)
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨Cset, _, hCfin, hCcov⟩ := hK.elim_finite_subcover_image hopen hcover
  let C : Finset M := hCfin.toFinset
  -- Every `ρ`-separated `Finset` `F ⊆ E` has `F.card ≤ C.card` via injection into `C`.
  have hcard_le : ∀ F : Finset M, (F : Set M) ⊆ E →
      (∀ x₁ ∈ F, ∀ x₂ ∈ F, x₁ ≠ x₂ → ENNReal.ofReal ρ ≤ riemannianEDistOf g x₁ x₂) →
      F.card ≤ C.card := by
    intro F hFE hFsep
    have hmap : ∀ x ∈ F, ∃ c ∈ C, riemannianEDistOf g c x < ENNReal.ofReal (ρ / 2) := fun x hx => by
      have hxK : x ∈ K := hEK (hFE hx)
      obtain ⟨c, hcC, hcx⟩ := mem_iUnion₂.mp (hCcov hxK)
      exact ⟨c, hCfin.mem_toFinset.mpr hcC, hcx⟩
    choose f hfC hfd using hmap
    refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ F then f x hx else x)
      (fun x hx => by
        have hxF : x ∈ F := hx
        show (if hx' : x ∈ F then f x hx' else x) ∈ (C : Set M)
        simp only [Finset.mem_coe, hxF, ↓reduceDIte]
        exact hfC x hxF) ?_
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁F : x₁ ∈ F := hx₁
    have hx₂F : x₂ ∈ F := hx₂
    dsimp only at heq
    simp only [hx₁F, hx₂F, ↓reduceDIte] at heq
    by_contra hne
    have hd₁ := hfd x₁ hx₁F
    have hd₂ := hfd x₂ hx₂F
    rw [heq] at hd₁
    have htri := riemannianEDistOf_triangle g x₁ (f x₂ hx₂F) x₂
    rw [riemannianEDistOf_comm g x₁ (f x₂ hx₂F)] at htri
    have hsum : riemannianEDistOf g (f x₂ hx₂F) x₁ + riemannianEDistOf g (f x₂ hx₂F) x₂ <
        ENNReal.ofReal ρ := by
      have h1 := ENNReal.add_lt_add hd₁ hd₂
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at h1
      exact h1
    exact not_lt_of_ge (hFsep x₁ hx₁F x₂ hx₂F hne) (htri.trans_lt hsum)
  let close:=fun x y:M=>riemannianEDistOf g x y<ENNReal.ofReal ρ
  obtain ⟨F,inE,sep,cover⟩:=exists_maximal_separated_finset E close (K:=C.card)
    (fun F sub pair=>hcard_le F sub (fun _ hx _ hy ne=>le_of_not_gt (pair hx hy ne)))
  refine ⟨F,inE,fun _ hx _ hy ne=>le_of_not_gt (sep hx hy ne),?_⟩
  intro x hx
  rcases cover x hx with mem|⟨y,hy,point|point⟩
  · exact ⟨x,mem,(riemannianEDistOf_self g x).trans_lt (ENNReal.ofReal_pos.mpr hρ)⟩
  · exact ⟨y,hy,point⟩
  · exact ⟨y,hy,riemannianEDistOf_comm g x y ▸ point⟩
end MaximalNet
section CutoffEnergy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]

private local instance pstarNetBorelMeas : MeasurableSpace M := borel M
private local instance pstarNetBorelSpace : BorelSpace M := ⟨rfl⟩

/-- **Single-bump construction with scale-invariant `L²` Dirichlet energy and support area.** -/
theorem scale_invariant_intrinsic_bumps_on_local_true_planar_patches_of_any_minimal_surface
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (z : M) {ρ' B : ℝ} (hρ' : 0 < ρ') (hBρ : B * (3 * ρ') ≤ 1)
    (compact : IsCompact {q : M | riemannianEDistOf g z q ≤ ENNReal.ofReal (12 * ρ')})
    {V : Set M} (openV:IsOpen V) (disk:V ≃ₜ ℂ)
    (fit:{q:M | riemannianEDistOf g z q<ENNReal.ofReal (4*ρ')}⊆V)
    (curv : ∀ q : M, riemannianEDistOf g z q ≤ ENNReal.ofReal (3 * ρ') →
      surfaceCurvatureScale Y q ≤ B) :
    ∃ η : M → ℝ,
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ η ∧
      (∀ q, 0 ≤ η q ∧ η q ≤ 1) ∧
      (∀ q, riemannianEDistOf g z q < ENNReal.ofReal (9 / 4 * ρ') → η q = 1) ∧
      (∀ q, ENNReal.ofReal (11 / 4 * ρ') < riemannianEDistOf g z q → η q = 0) ∧
      tsupport η ⊆ {q | riemannianEDistOf g z q < ENNReal.ofReal (3 * ρ')} ∧
      (∀ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g η q ≤ (pstarSmoothBumpGradConst / ρ') ^ 2) ∧
      riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
          {q | riemannianEDistOf g z q < ENNReal.ofReal (3 * ρ')} ≤
        ENNReal.ofReal (9 * pstarUnitSturmConst * ρ' ^ 2) ∧
      ∫⁻ q, ENNReal.ofReal (normGradSqFun (I := 𝓘(ℝ,ℂ)) g η q)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g ≤
        ENNReal.ofReal pstarSingleBumpEnergyConst := by
  have hcomp3 : IsCompact {q : M | riemannianEDistOf g z q ≤ ENNReal.ofReal (3 * (4 * ρ'))} := by
    simpa [show (3 : ℝ) * (4 * ρ') = 12 * ρ' by ring] using compact
  have hnorm : IsNormalIntrinsicBall g z (4 * ρ') :=
    minimal_nonpos_curv_disk_normal_ball_of_plane g smoothY isometric regular minimal z
      (by linarith only [hρ'] : 4 * ρ' ≤ 3 * (4 * ρ'))
      hcomp3 openV disk fit
  have hdom : ∀ w ∈ ball (0 : ℂ) (4 * ρ'), normalFrame g z w ∈ expDomain g z :=
    fun w hw => framed_exp_domain_of_compact_distance_ball g z hcomp3
      (ball_subset_ball (by linarith only [hρ']) hw)
  have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  let Uexp : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) (4 * ρ'), isOpen_ball⟩
  have localF : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g z) Uexp :=
    (finite_exponential_metric_data g z isOpen_ball hdom nonpos).2.2.2.2
  let Φz := injectiveLocalPartialChart Uexp localF hnorm.injective
  have hΦsrc : Φz.source = ball (0 : ℂ) (4 * ρ') := injectiveLocalPartialChart_source Uexp localF hnorm.injective
  have hΦcoe : (Φz : ℂ → M) = framedExpMap g z := injectiveLocalPartialChart_coe Uexp localF hnorm.injective
  have hΦtgt : Φz.target = {q : M | riemannianEDistOf g z q < ENNReal.ofReal (4 * ρ')} := by
    ext q; constructor
    · intro hq
      have hw : Φz.symm q ∈ Φz.source := Φz.map_target hq
      rw [hΦsrc] at hw
      have heq : framedExpMap g z (Φz.symm q) = q := by
        rw [← hΦcoe]; exact Φz.toPartialEquiv.right_inv hq
      rw [← heq]
      show riemannianEDistOf g z (framedExpMap g z (Φz.symm q)) < ENNReal.ofReal (4 * ρ')
      rw [hnorm.distance (Φz.symm q) hw]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (mem_ball_zero_iff.mp hw)
    · intro hq
      obtain ⟨w, hw, rfl⟩ := hnorm.surjective q hq
      rw [← hΦcoe]
      exact Φz.map_source (by rw [hΦsrc]; exact hw)
  obtain ⟨hsm, hbd, heq1, heq0, htsupp, hgrad⟩ :=
    pstar_smoothSingleBump_properties g z hρ' hdom hnorm Φz hΦsrc hΦcoe hΦtgt
  set η := pstarSmoothSingleBump Φz ρ'
  set B3 : Set M := {q : M | riemannianEDistOf g z q < ENNReal.ofReal (3 * ρ')}
  have harea : riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g B3 ≤
      ENNReal.ofReal (9 * pstarUnitSturmConst * ρ' ^ 2) := by
    have hup := locally_normal_minimal_surface_ball_area_upper_scaled g smoothY isometric regular minimal z
      (by positivity : 0 < 3 * ρ') (by linarith only [hρ'] : 3 * ρ' < 4 * ρ') zero_lt_one hBρ
      hcomp3 hnorm curv
    refine hup.trans_eq (congrArg ENNReal.ofReal ?_)
    unfold pstarUnitSturmConst; ring
  have hB3_meas : MeasurableSet B3 :=
    (intrinsic_length_balls_on_every_connected_smooth_surface_are_open g z (by positivity : 0<3*ρ')).measurableSet
  have hlent : ∫⁻ q, ENNReal.ofReal (normGradSqFun (I := 𝓘(ℝ,ℂ)) g η q)
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g ≤
      ENNReal.ofReal pstarSingleBumpEnergyConst := by
    set Cg : ℝ := (pstarSmoothBumpGradConst / ρ') ^ 2
    have hpt : ∀ q : M, ENNReal.ofReal (normGradSqFun (I := 𝓘(ℝ,ℂ)) g η q) ≤
        B3.indicator (fun _ => ENNReal.ofReal Cg) q := by
      intro q
      by_cases hq : q ∈ B3
      · rw [Set.indicator_of_mem hq]
        exact ENNReal.ofReal_le_ofReal (hgrad q)
      · rw [Set.indicator_of_notMem hq]
        have hnot : q ∉ tsupport η := fun h => hq (htsupp h)
        have h0 : gradFun (I := 𝓘(ℝ,ℂ)) g η q = 0 :=
          gradFun_eq_zero_of_eventuallyEq_zero (I := 𝓘(ℝ,ℂ)) g
            (notMem_tsupport_iff_eventuallyEq.mp hnot)
        have hng0 : normGradSqFun (I := 𝓘(ℝ,ℂ)) g η q = 0 := by
          rw [normGradSqFun_def, h0, map_zero]
        rw [hng0, ENNReal.ofReal_zero]
    calc ∫⁻ q, ENNReal.ofReal (normGradSqFun (I := 𝓘(ℝ,ℂ)) g η q)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
        ≤ ∫⁻ q, B3.indicator (fun _ => ENNReal.ofReal Cg) q
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g :=
          lintegral_mono hpt
      _ = ENNReal.ofReal Cg * riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g B3 := by
          rw [lintegral_indicator hB3_meas, setLIntegral_const]
      _ ≤ ENNReal.ofReal Cg * ENNReal.ofReal (9 * pstarUnitSturmConst * ρ' ^ 2) :=
          mul_le_mul' le_rfl harea
      _ = ENNReal.ofReal pstarSingleBumpEnergyConst := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1
          unfold pstarSingleBumpEnergyConst
          field_simp [hρ'.ne']
  exact ⟨η, hsm, hbd, heq1, heq0, htsupp, hgrad, harea, hlent⟩


end CutoffEnergy
end PStarSurfaceNet
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.intrinsic_length_balls_on_every_connected_smooth_surface_are_open
#print axioms TwoAxisHelicoid.every_subset_of_a_compact_surface_region_has_a_maximal_finite_intrinsic_net
#print axioms TwoAxisHelicoid.scale_invariant_intrinsic_bumps_on_local_true_planar_patches_of_any_minimal_surface
