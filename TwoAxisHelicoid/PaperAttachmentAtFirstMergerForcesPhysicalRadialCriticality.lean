import TwoAxisHelicoid.PaperOriginalFirstMergerHasAGenuineAttachmentPoint
import TwoAxisHelicoid.PaperPhysicalCriticalMorseChart
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A point of genuine attachment cannot have a half-plane coordinate
simultaneously representing the closed and open sublevel cuts. -/
theorem first_merger_attachment_excludes_regular_cut_chart
    {M:Type*}[TopologicalSpace M](ρ:M→ℝ)(p o:M)(c:ℝ)
    (innerSide:o∈closure (connectedComponentIn {z|ρ z<c} p))
    (outside:o∈closure ({z|ρ z≤c}\closure (connectedComponentIn {z|ρ z<c} p)))
    (e:OpenPartialHomeomorph M (ℝ×ℝ))(near:o∈e.source)
    (openCut:∀z∈e.source,ρ z<c↔(e z).1<0)
    (closedCut:∀z∈e.source,ρ z≤c→(e z).1≤0):False:=by
  let C:=connectedComponentIn {z|ρ z<c} p
  obtain ⟨d,od,eq,_,cl,_⟩:=component_regular_half_plane innerSide e near openCut
  obtain ⟨z,⟨zd,ze⟩,bound,notC⟩:=mem_closure_iff.mp outside _ (d.open_source.inter e.open_source) ⟨od,near⟩
  have a:(d z).1≤0:=by rw [congrFun eq z];exact closedCut z ze bound
  exact notC ((cl zd).mp ⟨a,mem_univ _⟩)

/-- Physical squared distance has vanishing differential at a genuine
first-merger attachment. Its radial curvature product is strictly above
one half; a smaller product would give a genuine local disk minimum. -/
theorem original_first_merger_point_is_radially_critical_and_has_large_curvature
    (s:PaperSurface)(p o:s.carrier)(c:ℝ)(cp:0<c):
    let X:=coordinateToEuclidean ∘ s.position
    ‖X o‖=c→ o∈closure (connectedComponentIn {z|‖X z‖<c} p)→
    o∈closure ({z|‖X z‖≤c}\closure (connectedComponentIn {z|‖X z‖<c} p))→
    fderiv ℝ (fun w=>‖X ((chartAt ℂ o).symm w)‖^2) ((chartAt ℂ o) o)=0 ∧
      1/2<c*surfaceCurvatureScale s.position o:=by
  intro X level innerSide outside
  let e:=chartAt ℂ o
  let z:=e o
  let Q:=fun w:ℂ=>‖X (e.symm w)‖^2
  have src:o∈e.source:=mem_chart_source ℂ o
  have scat:ContDiffAt ℝ ∞ (X ∘ e.symm) z:=
    coordinateToEuclidean.contDiff.contDiffAt.comp _ ((s.regular_charts o) z (e.map_source src)).1
  have sq:ContDiffAt ℝ ∞ Q z:=scat.norm_sq (𝕜:=ℝ)
  have zero:fderiv ℝ Q z=0:=by
    by_contra non
    have direction:∃v:ℂ,fderiv ℝ Q z v≠0:=by
      by_contra! all
      exact non (ContinuousLinearMap.ext (fun v=>all v))
    let h:=fun w=>Q w-c^2
    have der:fderiv ℝ h z=fderiv ℝ Q z:=((sq.differentiableAt (by simp)).hasFDerivAt.sub_const (c^2)).fderiv
    obtain ⟨v,nz⟩:=direction
    obtain ⟨b,zb,formula,_,_⟩:=regular_real_level_coordinate (sq.sub contDiffAt_const) ⟨v,by change fderiv ℝ h z v≠0;rwa [der]⟩
    let E:=e.trans b
    have near:o∈E.source:=⟨src,zb⟩
    have value(q:s.carrier)(inE:q∈E.source):(E q).1=‖X q‖^2-c^2:=by
      change (b (e q)).1=_
      rw [formula];change ‖X (e.symm (e q))‖^2-c^2=_
      rw [e.left_inv inE.1]
    exact first_merger_attachment_excludes_regular_cut_chart (fun q=>‖X q‖) p o c innerSide outside E near
      (fun q inE=>by rw [value q inE,sub_lt_zero];exact (sq_lt_sq₀ (norm_nonneg _) cp.le).symm)
      (fun q inE low=>by rw [value q inE,sub_nonpos];exact pow_le_pow_left₀ (norm_nonneg _) low 2)
  refine ⟨zero,?_⟩
  by_contra! small
  obtain ⟨J,_,_,_,_,model⟩:=physical_squared_distance_has_smooth_minimum_chart s.position o 0 (s.regular_charts o)
    (s.minimal o) (by rw [sub_zero];change ‖X o‖*surfaceCurvatureScale s.position o≤1/2;rwa [level]) (by simp only [sub_zero];exact zero)
  have localMin:∀ᶠ w in 𝓝 o,c≤‖X w‖:=by
    filter_upwards [model] with w eq
    change ‖X w-0‖^2=‖X o-0‖^2+‖J w‖^2 at eq
    rw [sub_zero,sub_zero,level] at eq
    exact (sq_le_sq₀ cp.le (norm_nonneg _)).mp (by linarith only [eq,sq_nonneg ‖J w‖])
  obtain ⟨w,hw,atCore⟩:=mem_closure_iff_nhds.mp innerSide {q|c≤‖X q‖} localMin
  have left:c≤‖X w‖:=hw
  have right:‖X w‖<c:=connectedComponentIn_subset {q|‖X q‖<c} p atCore
  exact left.not_gt right
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.first_merger_attachment_excludes_regular_cut_chart
#print axioms TwoAxisHelicoid.Paper.original_first_merger_point_is_radially_critical_and_has_large_curvature

