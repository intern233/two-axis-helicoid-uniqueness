import TwoAxisHelicoid.ConformalMinimalHarmonic
import TwoAxisHelicoid.ChartSecondFundamentalWeingarten
import TwoAxisHelicoid.PaperStatements
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology ContDiff RealInnerProductSpace

theorem physical_cartesian_dot (x y:E3):surfaceCartesianEquiv x ⬝ᵥ surfaceCartesianEquiv y=inner ℝ x y:=by
  have h(u v:Fin 3→ℝ):inner ℝ (coordinateToEuclidean u) (coordinateToEuclidean v)=u ⬝ᵥ v:=by
    rw [coordinateToEuclidean_apply,coordinateToEuclidean_apply,EuclideanSpace.inner_toLp_toLp,star_trivial,dotProduct_comm]
  simpa only [surfaceEuclidean_toCartesian] using (h (surfaceCartesianEquiv x) (surfaceCartesianEquiv y)).symm

/-- Parseval expansion in a true conformal tangent frame and its actual
oriented unit normal. The tangent frame need not be normalized. -/
theorem physical_conformal_frame_expansion (A B:E3){g:ℝ}(gp:0<g)
    (aa:inner ℝ A A=g)(bb:inner ℝ B B=g)(ab:inner ℝ A B=0):
    let N:=coordinateToEuclidean (unitCrossNormal (surfaceCartesianEquiv A) (surfaceCartesianEquiv B))
    inner ℝ N N=1 ∧ inner ℝ N A=0 ∧ inner ℝ N B=0 ∧
    ∀u v:E3,inner ℝ u v=(inner ℝ u A*inner ℝ A v+inner ℝ u B*inner ℝ B v)/g+inner ℝ u N*inner ℝ N v:=by
  let X:=surfaceCartesianEquiv A
  let Y:=surfaceCartesianEquiv B
  let n:=unitCrossNormal X Y
  intro N
  have dot:=physical_cartesian_dot
  have hX:X ⬝ᵥ X=g:=(dot A A).trans aa
  have hY:Y ⬝ᵥ Y=g:=(dot B B).trans bb
  have hXY:X ⬝ᵥ Y=0:=(dot A B).trans ab
  obtain ⟨nn,nX,nY⟩:=conformal_unitCrossNormal gp hX hY hXY
  have nn':surfaceCartesianEquiv N=n:=surfaceCartesian_toEuclidean _
  refine ⟨(dot N N).symm.trans (by rw [nn'];exact nn),(dot N A).symm.trans (by rw [nn'];exact nX),(dot N B).symm.trans (by rw [nn'];exact nY),?_⟩
  intro u v
  let U:=surfaceCartesianEquiv u
  let V:=surfaceCartesianEquiv v
  have yx:Y ⬝ᵥ X=0:=(dotProduct_comm _ _).trans hXY
  have xn:X ⬝ᵥ n=0:=(dotProduct_comm _ _).trans nX
  have yn:Y ⬝ᵥ n=0:=(dotProduct_comm _ _).trans nY
  let E:=U-((U ⬝ᵥ X)/g) • X-((U ⬝ᵥ Y)/g) • Y-(U ⬝ᵥ n) • n
  have orth:E=0:=by
    apply conformal_frame_orthogonal_eq_zero gp hX hY hXY
    · dsimp only [E]
      rw [sub_dotProduct,sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,hX,yx,nX]
      simp [smul_eq_mul,gp.ne']
    · dsimp only [E]
      rw [sub_dotProduct,sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,hXY,hY,nY]
      simp [smul_eq_mul,gp.ne']
    · change E ⬝ᵥ n=0
      dsimp only [E]
      rw [sub_dotProduct,sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,xn,yn,nn]
      simp
  have ex:=congrArg (fun W:Fin 3→ℝ=>W ⬝ᵥ V) orth
  change E ⬝ᵥ V=0 ⬝ᵥ V at ex
  dsimp only [E] at ex
  rw [sub_dotProduct,sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,zero_dotProduct] at ex
  simp only [smul_eq_mul] at ex
  have tar:U ⬝ᵥ V=((U ⬝ᵥ X)*(X ⬝ᵥ V)+(U ⬝ᵥ Y)*(Y ⬝ᵥ V))/g+(U ⬝ᵥ n)*(n ⬝ᵥ V):=by
    linear_combination ex
  simpa only [U,V,X,Y,←nn',dot] using tar
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_conformal_frame_expansion
