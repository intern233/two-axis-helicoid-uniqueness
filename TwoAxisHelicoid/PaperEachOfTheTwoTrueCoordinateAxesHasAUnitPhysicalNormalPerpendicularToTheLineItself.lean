import TwoAxisHelicoid.PaperTrueTwoAxisOriginalSurfacesHaveUniformlyLargeGaussTiltFromThePlaneOfTheirAxesArbitrarilyFarOut
import TwoAxisHelicoid.PaperStereographicGauss
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Complex
open scoped Topology RealInnerProductSpace
/-- At every point of either genuine coordinate line the indicated
component of the surface normal vanishes, directly from differentiation
of the straight physical parametrization. -/
theorem on_each_true_axial_line_the_actual_oriented_normal_annihilates_its_coordinate
    {M:Set E3}{N:E3→E3}(normal:IsGeometricUnitNormalField M N)(ax:x1Axis⊆M)(az:x3Axis⊆M)(t:ℝ):
    N (coordinateToEuclidean ![t,0,0]) 0=0 ∧ N (coordinateToEuclidean ![0,0,t]) 2=0:=by
  have general(e:E3)(axis:∀s:ℝ,s • e∈M):inner ℝ e (N (t • e))=0:=by
    let D:ℂ→L[ℝ]E3:=(ContinuousLinearMap.toSpanSingleton ℝ e).comp Complex.reCLM
    have hd:HasFDerivAt D D (t:ℂ):=D.hasFDerivAt
    have orth:=normal.perpendicular D t D hd (Eventually.of_forall (fun z=>axis z.re)) 1
    simpa only [D,ContinuousLinearMap.comp_apply,Complex.reCLM_apply,ContinuousLinearMap.toSpanSingleton_apply,Complex.ofReal_re,Complex.one_re,one_smul] using orth
  have first(s:ℝ):s • e1=coordinateToEuclidean ![s,0,0]:=by ext i;fin_cases i <;> simp [e1]
  have third(s:ℝ):s • e3=coordinateToEuclidean ![0,0,s]:=by ext i;fin_cases i <;> simp [e3]
  have a:=general e1 (fun s=>first s ▸ ax ⟨s,rfl⟩)
  have b:=general e3 (fun s=>third s ▸ az ⟨s,rfl⟩)
  rw [first] at a
  rw [third] at b
  exact ⟨by simpa [e1,PiLp.inner_apply,Fin.sum_univ_three] using a,by simpa [e3,PiLp.inner_apply,Fin.sum_univ_three] using b⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_each_true_axial_line_the_actual_oriented_normal_annihilates_its_coordinate
