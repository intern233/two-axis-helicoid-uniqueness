import TwoAxisHelicoid.PaperDilationMinimalLimitAlong
import TwoAxisHelicoid.PaperUniformBoundedGaussBilipschitz
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- No restriction on the ordinary tail is required. Indices outside one
ultrafilter-large set can be repaired during compactness, then removed
from the limiting statements. The physical lower chord is uniform. -/
theorem on_every_fixed_ultrafilter_eventually_controlled_centered_original_curvature_balls_have_true_harmonic_immersed_limits_with_uniform_bilipschitz_subdisks_and_original_material_jets :
    ∃δ>0,δ<1/4096 ∧ ∀(s:PaperSurface)(l:Ultrafilter ℕ)(b:ℕ→ℝ)(p:ℕ→s.carrier),
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    (∀ᶠ i in (l:Filter ℕ),0<b i ∧ ∀q:s.carrier,‖coordinateToEuclidean (Y i q)‖≤1→surfaceCurvatureScale (Y i) q≤2) →
    ∃(φ:ℕ→ℂ→s.carrier)(F:ℂ→Fin 3→ℝ),
      let U:=ball (0:ℂ) (1/4096)
      F 0=0 ∧ AnalyticOnNhd ℝ F U ∧ HarmonicOnNhd F U ∧
      (∀z∈U,ConformalCoordinateDerivatives F z ∧ Injective (fderiv ℝ F z) ∧ coordinateMeanCurvature F z=0) ∧
      (∀ᶠ i in (l:Filter ℕ),φ i 0=p i ∧ InjOn (φ i) U ∧ (∀z∈U,DifferentiableAt ℝ (Y i ∘ φ i) z) ∧
        ∀u∈closedBall (0:ℂ) δ,∀v∈closedBall (0:ℂ) δ,
          dist u v/4≤dist (coordinateToEuclidean (Y i (φ i u))) (coordinateToEuclidean (Y i (φ i v))) ∧
          dist (coordinateToEuclidean (Y i (φ i u))) (coordinateToEuclidean (Y i (φ i v)))≤20*dist u v) ∧
      TendstoLocallyUniformlyOn (fun i=>Y i ∘ φ i) F (l:Filter ℕ) U ∧
      TendstoLocallyUniformlyOn (fun i=>fderiv ℝ (Y i ∘ φ i)) (fderiv ℝ F) (l:Filter ℕ) U ∧
      (∀u∈closedBall (0:ℂ) δ,∀v∈closedBall (0:ℂ) δ,
        dist u v/4≤dist (coordinateToEuclidean (F u)) (coordinateToEuclidean (F v)) ∧
        dist (coordinateToEuclidean (F u)) (coordinateToEuclidean (F v))≤20*dist u v) := by
  classical
  obtain ⟨δ,dp,dr,chords⟩:=bounded_gauss_patches_uniform_bilipschitz_subdisk
  refine ⟨δ,dp,dr,?_⟩
  intro s l b p Y bounded
  let good:=fun i=>0<b i ∧ ∀q:s.carrier,‖coordinateToEuclidean (Y i q)‖≤1→surfaceCurvatureScale (Y i) q≤2
  obtain ⟨j,hj⟩:=bounded.exists
  let k:=fun i=>if good i then i else j
  have ok(i:ℕ):good (k i):=by
    by_cases h:good i
    · simpa only [k,ite_eq_left h] using h
    · simpa only [k,ite_eq_right h] using hj
  have same:∀ᶠ i in (l:Filter ℕ),k i=i:=bounded.mono fun i hi=>ite_eq_left hi
  obtain ⟨φ,G,g,F,jet,zero,_,an,hm,der,H,J⟩:=paper_normalized_bounded_dilations_minimal_limit_along s l (fun i=>b (k i)) (fun i=>(ok i).1) (fun i=>p (k i)) (fun i=>(ok i).2)
  let U:=ball (0:ℂ) (1/4096)
  have conf(z:ℂ)(hz:z∈U):ConformalCoordinateDerivatives F z:=by
    have nz:finiteGaussTriple (g z) 1≠0:=by
      intro e
      have h:=finiteGaussTriple_horizontal (g z) 1
      rw [e] at h
      norm_num [nullHorizontalMinus] at h
    obtain ⟨_,aa,bb,ab⟩:=nullRealDerivative_conformal (finiteGaussTriple_null (g z) 1) nz
    rw [conformalCoordinateDerivatives_iff_dot (der z hz).1.differentiableAt,(der z hz).1.fderiv]
    exact ⟨by simpa only [dotProduct,pow_two] using aa.trans bb.symm,by simpa only [dotProduct] using ab⟩
  let V:=fun i z=>coordinateToEuclidean (Y i (φ i z))
  have rows(i:ℕ)(hi:k i=i):φ i 0=p i ∧ InjOn (φ i) U ∧ (∀z∈U,DifferentiableAt ℝ (Y i ∘ φ i) z) ∧
      ∀u∈closedBall (0:ℂ) δ,∀v∈closedBall (0:ℂ) δ,dist u v/4≤dist (V i u) (V i v) ∧ dist (V i u) (V i v)≤20*dist u v:=by
    have jets:=jet i
    change φ i 0=p (k i) ∧ InjOn (φ i) U ∧ AnalyticOnNhd ℂ (G i) U ∧ ∀z∈U,‖G i z‖≤6 ∧ HasFDerivAt (Y (k i) ∘ φ i) (nullRealDerivative (finiteGaussTriple (G i z) 1)) z at jets
    rw [hi] at jets
    obtain ⟨center,inj,ag,all⟩:=jets
    refine ⟨center,inj,fun z hz=>(all z hz).2.differentiableAt,?_⟩
    have lip:=chords (G i) (V i) 1 zero_lt_one ag (fun z hz=>(all z hz).1) (fun z hz=>by
      rw [one_smul];exact coordinateToEuclidean.hasFDerivAt.comp z (all z hz).2)
    intro u hu v hv
    simpa only [one_div,mul_one,div_eq_inv_mul] using lip u hu v hv
  have row:=same.mono rows
  have lim:TendstoLocallyUniformlyOn (fun i=>Y i ∘ φ i) F (l:Filter ℕ) U:=by
    apply H.congr_inseparable
    filter_upwards [same] with i hi
    intro z _
    change Inseparable (Y (k i) (φ i z)) (Y i (φ i z))
    rw [hi]
  have dlim:TendstoLocallyUniformlyOn (fun i=>fderiv ℝ (Y i ∘ φ i)) (fderiv ℝ F) (l:Filter ℕ) U:=by
    apply (J.congr_inseparable ?_).congr_right
    · intro z hz;exact (der z hz).1.fderiv.symm
    · filter_upwards [same] with i hi
      intro z hz
      have jetAt:HasFDerivAt (Y (k i) ∘ φ i) (nullRealDerivative (finiteGaussTriple (G i z) 1)) z:=((jet i).2.2.2 z hz).2
      rw [hi] at jetAt
      exact Inseparable.of_eq jetAt.fderiv.symm
  refine ⟨φ,F,zero,an,hm,fun z hz=>⟨conf z hz,(der z hz).2⟩,row,lim,dlim,?_⟩
  intro u hu v hv
  have L(z:ℂ)(hz:z∈closedBall (0:ℂ) δ):Tendsto (fun i=>V i z) (l:Filter ℕ) (𝓝 (coordinateToEuclidean (F z))):=
    coordinateToEuclidean.continuous.continuousAt.tendsto.comp (lim.tendsto_at (closedBall_subset_ball dr hz))
  have pair:=(L u hu).dist (L v hv)
  exact ⟨ge_of_tendsto pair (row.mono fun i hi=>(hi.2.2.2 u hu v hv).1), le_of_tendsto pair (row.mono fun i hi=>(hi.2.2.2 u hu v hv).2)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_fixed_ultrafilter_eventually_controlled_centered_original_curvature_balls_have_true_harmonic_immersed_limits_with_uniform_bilipschitz_subdisks_and_original_material_jets
