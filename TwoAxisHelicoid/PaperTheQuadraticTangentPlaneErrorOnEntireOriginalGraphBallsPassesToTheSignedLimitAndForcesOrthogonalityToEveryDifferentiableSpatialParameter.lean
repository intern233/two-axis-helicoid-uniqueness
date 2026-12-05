import TwoAxisHelicoid.PaperAUniformMaterialNormalChordEstimateDeterminesOneContinuousSignedNormalLimitForEveryActualSpatialSampleOnTheSamePointedTrace
import TwoAxisHelicoid.PaperGeometricUnitNormalCore
import Mathlib.Analysis.Calculus.LocalExtr.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- A quadratic bound for the normal component of every local chord tests normality against
every differentiable ambient parameter of the spatial support. -/
theorem all_differentiable_spatial_parameters_are_tangent_to_an_actual_unit_field_with_quadratic_normal_chord_error
    {S:Set E3}{ν:E3→E3}(cont:ContinuousOn ν S)(unit:∀x∈S,‖ν x‖=1)
    (quad:∀x∈S,∃δ>0,∀y∈S,dist y x<δ → |inner ℝ (y-x) (ν x)|≤16*dist y x^2):
    IsGeometricUnitNormalField S ν:=by
  refine ⟨cont,unit,?_⟩
  intro f z D df image v
  let c:=f z
  have sc:c∈S:=image.self_of_nhds
  obtain ⟨δ,dp,bd⟩:=quad c sc
  let n:=ν c
  let H:=fun w=>f w-c
  have dh:HasFDerivAt H D z:=df.sub_const c
  have zero:H z=0:=sub_self _
  have sq:HasFDerivAt (fun w=>‖H w‖^2) (0:ℂ→L[ℝ]ℝ) z:=by simpa only [zero,map_zero,ContinuousLinearMap.zero_comp,smul_zero] using dh.norm_sq
  let L:=(innerSL ℝ n).comp D
  have linear:HasFDerivAt (fun w=>inner ℝ n (H w)) L z:=(innerSL ℝ n).hasFDerivAt.comp z dh
  let g:=fun w=>16*‖H w‖^2-inner ℝ n (H w)
  have dg:HasFDerivAt g (-L) z:=by simpa only [g,Pi.sub_def,Pi.smul_def,smul_eq_mul,smul_zero,zero_sub] using (sq.const_smul (16:ℝ)).sub linear
  have extrem:IsLocalMin g z:=by
    filter_upwards [image,df.continuousAt.eventually (ball_mem_nhds c dp)] with w sw near
    have h:=le_trans (le_abs_self _) (bd (f w) sw near)
    rw [dist_eq_norm,real_inner_comm (ν c) (f w-c)] at h
    change inner ℝ n (H w)≤16*‖H w‖^2 at h
    simpa only [g,zero,norm_zero,zero_pow two_ne_zero,mul_zero,inner_zero_right,sub_zero,sub_nonneg] using h
  have dead:=congrArg (fun T:ℂ→L[ℝ]ℝ=>T v) (extrem.hasFDerivAt_eq_zero dg)
  change -(inner ℝ n (D v))=0 at dead
  exact (real_inner_comm n (D v)).trans (neg_eq_zero.mp dead)

/-- The quadratic Cartesian height bound in an actual tangent graph holds for every point
captured by its spatial ball, in the original curvature units. -/
theorem entire_raw_tangent_graph_coverage_gives_quadratic_error_for_all_original_pointed_chords
    (s:PaperSurface)(q:ℕ→s.carrier)(b:ℕ→ℝ)(bp:∀i,0<b i){l:Filter ℕ}(N:s.carrier→E3)(unit:∀q,‖N q‖=1)
    (orth:∀w v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) v)) (N w)=0):
    let X:=coordinateToEuclidean ∘ s.position
    let W:=fun i (v:s.carrier)=>b i • X v
    let Z:=fun i (v:s.carrier)=>b i • (X v-X (q i))
    (∀T>0,∃ρ>0,∀ᶠ i in l,∀p:s.carrier,‖Z i p‖<T →
      ∃G:UniformTangentGraph (fun w=>b i • s.position w) N p 2 (1/32),
      ∀v:s.carrier,dist (W i v) (W i p)<ρ →
        ∃z∈ball (0:ℂ) (1/32),G.complexParameter (unit p) z=v ∧ ‖z‖≤dist (W i v) (W i p)) →
    ∀T>0,∃ρ>0,∀ᶠ i in l,∀p v:s.carrier,‖Z i p‖<T → dist (Z i v) (Z i p)<ρ →
      |inner ℝ (Z i v-Z i p) (N p)|≤16*dist (Z i v) (Z i p)^2:=by
  intro X W Z graphs T tp
  obtain ⟨ρ,rp,tail⟩:=graphs T tp
  refine ⟨ρ,rp,?_⟩
  filter_upwards [tail] with i charts p v hp near
  let Y:=fun w:s.carrier=>b i • s.position w
  have emb:IsEmbedding Y:=(Homeomorph.smulOfNeZero (b i) (bp i).ne').isEmbedding.comp s.closedEmbedding.isEmbedding
  have reg:∀w,RegularImmersionChart Y (chartAt ℂ w):=fun w=>by simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts w) (bp i) 0
  have tangent(w:s.carrier)(v:ℂ):inner ℝ (coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) v)) (N w)=0:=by
    simpa only [sub_zero] using positive_surface_dilation_normal s.regular_charts orth (b i) 0 w v
  have id(w:s.carrier):Z i w=W i w-W i (q i):=smul_sub _ _ _
  have diff:Z i v-Z i p=W i v-W i p:=by rw [id,id];abel
  have ed:dist (Z i v) (Z i p)=dist (W i v) (W i p):=by rw [id,id,dist_sub_right]
  obtain ⟨G,all⟩:=charts p hp
  obtain ⟨z,hz,h,low⟩:=all v (ed.symm.trans_lt near)
  have height:=G.height_bound emb reg tangent (by norm_num) ((normalReferencePlaneCoordinates_ball (unit p)).mpr hz)
  change |inner ℝ (G.complexPosition (unit p) z-coordinateToEuclidean (Y p)) (N p)|≤8*2*‖normalReferencePlaneCoordinates (unit p) z‖^2 at height
  have value:G.complexPosition (unit p) z=W i v:=by rw [←h];exact map_smul _ _ _
  have center:coordinateToEuclidean (Y p)=W i p:=map_smul _ _ _
  rw [value,center,LinearIsometryEquiv.norm_map] at height
  rw [diff,ed]
  nlinarith only [height,pow_le_pow_left₀ (norm_nonneg _) low 2]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_differentiable_spatial_parameters_are_tangent_to_an_actual_unit_field_with_quadratic_normal_chord_error
#print axioms TwoAxisHelicoid.Paper.entire_raw_tangent_graph_coverage_gives_quadratic_error_for_all_original_pointed_chords
