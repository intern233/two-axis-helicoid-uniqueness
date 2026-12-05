import TwoAxisHelicoid.PaperAnyTwoActualRegularTangentGraphPlaquesOverAConnectedCommonProjectedBaseCoincideEverywhereAfterOneContactOrAreStrictlyOrderedThroughout
import TwoAxisHelicoid.PaperThePhysicalHeightOfAnActualAnalyticMinimalSpatialParametrizationInExponentialNormalPlaneCoordinatesSatisfiesTheTrueLogarithmicMinimalGraphEquation
import TwoAxisHelicoid.GraphMeanCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace Matrix ContDiff
namespace ActualTangentGraphPlaque
variable {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}
    {A:BlowdownRegularAtlas s a l S L}{n:E3}{un:‖n‖=1}{B:Set ℂ}{y:E3}
    (G:ActualTangentGraphPlaque A n un B y)

def parameterArgument (z:ℂ):ℂ:=by classical exact if h:z∈B then G.sectionMap ⟨z,h⟩ else 0
def physicalHeight (z:ℂ):ℝ:=inner ℝ n (coordinateToEuclidean (G.patch.position (G.parameterArgument z)))

theorem argument_on_base {z:ℂ}(hz:z∈B):G.parameterArgument z=G.sectionMap ⟨z,hz⟩:=by classical simp [parameterArgument,hz]

theorem height_on_base {z:ℂ}(hz:z∈B):G.physicalHeight z=inner ℝ n (G.space ⟨z,hz⟩):=by rw [physicalHeight,G.argument_on_base hz];rfl

theorem analytic_cartesian_minimal_height (op:IsOpen B){z:ℂ}(hz:z∈B):
    AnalyticAt ℝ G.physicalHeight z ∧ MinimalGraphEquation G.physicalHeight z:=by
  let P:=concentrationPlaneProjection un
  let Q:=G.patch
  let Y:=coordinateToEuclidean ∘ Q.position
  let f:=P ∘ Y
  let u:=G.parameterArgument z
  have atU:u∈ball (0:ℂ) G.radius:=by dsimp only [u];rw [G.argument_on_base hz];exact G.interior _
  have uv:=ball_subset_ball G.small.le atU
  have ay:AnalyticAt ℝ Y u:=(coordinateToEuclidean.analyticAt _).comp (Q.analytic u uv)
  have af:AnalyticAt ℝ f u:=(P.analyticAt _).comp ay
  let T:=fderiv ℝ f u
  have inj:Injective T:=G.projectedDerivativeInjective u atU
  let E:ℂ≃L[ℝ]ℂ:=(LinearEquiv.ofBijective T.toLinearMap ⟨inj,LinearMap.surjective_of_injective (f:=T.toLinearMap) inj⟩).toContinuousLinearEquiv
  have df:HasFDerivAt f (E:ℂ→L[ℝ]ℂ) u:=af.differentiableAt.hasFDerivAt
  have sm:ContDiffAt ℝ ω f u:=af.contDiffAt
  let e:=sm.toOpenPartialHomeomorph f df (by simp)
  have src:u∈e.source:=sm.mem_toOpenPartialHomeomorph_source df (by simp)
  have cen:e u=z:=by
    change P (Y (G.parameterArgument z))=z
    rw [G.argument_on_base hz];exact G.inverse _
  have back:e.symm z=u:=cen ▸ e.left_inv src
  have inv:ContDiffAt ℝ ω e.symm z:=cen ▸ sm.to_localInverse df (by simp)
  have co:ContinuousOn G.parameterArgument B:=continuousOn_iff_continuous_domRestrict.mpr (G.sectionMap.continuous.congr fun v=>(G.argument_on_base v.property).symm)
  have cu:ContinuousAt G.parameterArgument z:=(co z hz).continuousAt (op.mem_nhds hz)
  have agree:G.parameterArgument =ᶠ[𝓝 z] e.symm:=by
    filter_upwards [cu (e.open_source.mem_nhds src),op.mem_nhds hz] with v vs vb
    have fv:e (G.parameterArgument v)=v:=by
      change P (Y (G.parameterArgument v))=v
      rw [G.argument_on_base vb];exact G.inverse _
    exact (e.left_inv vs).symm.trans (congrArg e.symm fv)
  have aa:AnalyticAt ℝ G.parameterArgument z:=inv.analyticAt.congr agree.symm
  let F:=Y ∘ G.parameterArgument
  have aF:AnalyticAt ℝ F z:=ay.comp aa
  have H:AnalyticAt ℝ G.physicalHeight z:=(innerSL ℝ n).analyticAt _ |>.comp aF
  obtain ⟨len,ortho⟩:=(conformalCoordinateDerivatives_iff_dot (Q.analytic u uv).differentiableAt).mp (Q.conformal u uv)
  have minQ:=conformal_harmonic_coordinate_mean_curvature_zero (Q.harmonic u uv) rfl len.symm ortho
  have cart:surfaceCartesianEquiv ∘ F=Q.position ∘ G.parameterArgument:=by funext t;exact surfaceCartesian_toEuclidean _
  have minF:coordinateMeanCurvature (surfaceCartesianEquiv ∘ F) z=0:=by
    rw [cart];exact minimal_surface_reparametrization (Q.analytic u uv).contDiffAt aa.contDiffAt minQ
  obtain ⟨T,coords⟩:=the_signed_cartesian_frame_of_a_genuine_column_is_a_global_orthogonal_spatial_isometry un (e:=-1) (Or.inr rfl)
  let R:=paperRotationCoordinates T
  have frame(x:E3):R (surfaceCartesianEquiv x)=signedTrueColumnCartesianFrame un (-1) x:=by
    change surfaceCartesianEquiv (T (coordinateToEuclidean (surfaceCartesianEquiv x)))=_
    rw [surfaceEuclidean_toCartesian,coords,surfaceCartesian_toEuclidean]
  have shape:(fun t:ℂ=>0+R ((surfaceCartesianEquiv ∘ F) t)) =ᶠ[𝓝 z] euclideanGraph G.physicalHeight:=by
    filter_upwards [op.mem_nhds hz] with t ht
    have p:P (F t)=t:=by change P (Y (G.parameterArgument t))=t;rw [G.argument_on_base ht];exact G.inverse _
    rw [zero_add,Function.comp_apply,frame]
    change ![(P (F t)).re,(P (F t)).im,-(-1:ℝ)*inner ℝ (F t) n]=![t.re,t.im,G.physicalHeight t]
    rw [p,neg_neg,one_mul,real_inner_comm]
    rfl
  have zero:=coordinate_minimal_orthogonal_affine R (paperRotationCoordinates_inner T) (0:Fin 3→ℝ) minF
  exact ⟨H,(euclideanGraph_zero_mean_curvature_iff H.contDiffAt).mp ((coordinateMeanCurvature_congr shape).symm.trans zero)⟩
end ActualTangentGraphPlaque
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ActualTangentGraphPlaque.analytic_cartesian_minimal_height
