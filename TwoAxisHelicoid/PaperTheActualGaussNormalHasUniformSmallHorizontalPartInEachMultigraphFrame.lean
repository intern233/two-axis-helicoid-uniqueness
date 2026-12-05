import TwoAxisHelicoid.PaperTiltOfTheActualUnitNormalInAnAnchoredLogGraphFrame
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Filter Topology Metric Function InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace Manifold
/-- The original Gauss vector in the graph's orthogonal frame has horizontal
length at most the prescribed slope, at every point of the actual multigraph. -/
theorem original_anchored_log_graph_normal_has_small_horizontal_part
    {s:PaperSurface}{M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {a:ℝ}(ap:0<a){q:s.carrier}{ℓ L σ b:ℝ}{n:ℕ}
    (G:OriginalAnchoredBlowupGraph (fun p=>a • coordinateToEuclidean (s.position p)) (fun p=>a • s.position p) q ℓ L n σ b)
    {w:ℂ}(hw:w∈almostFlatLogRegion (ℓ/4) L G.α n):
    let k:=G.T (surfaceCartesianEquiv (N (coordinateToEuclidean (s.position (G.Ψ w)))))
    k 0^2+k 1^2≤σ^2:=by
  intro k
  let e:=exp w
  let A:=fderiv ℝ G.u w 1
  let B:=fderiv ℝ G.u w I
  have p:=original_anchored_log_graph_normal_equations hs normal ap G hw 1
  have q':=original_anchored_log_graph_normal_equations hs normal ap G hw I
  change ![(1*e).re,(1*e).im,A] ⬝ᵥ k=0 at p
  change ![(I*e).re,(I*e).im,B] ⬝ᵥ k=0 at q'
  simp only [one_mul,dotProduct,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at p
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,zero_add,dotProduct,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at q'
  change e.re*k 0+e.im*k 1+A*k 2=0 at p
  change -e.im*k 0+e.re*k 1+B*k 2=0 at q'
  have p0:e.re*k 0+e.im*k 1= -(A*k 2):=by linarith only [p]
  have p1:-e.im*k 0+e.re*k 1= -(B*k 2):=by linarith only [q']
  have unit:‖N (coordinateToEuclidean (s.position (G.Ψ w)))‖=1:=normal.unit _ (hs ▸ ⟨G.Ψ w,rfl⟩)
  have kunit:k ⬝ᵥ k=1:=by
    have ort:=G.graph.orthogonal (surfaceCartesianEquiv (N (coordinateToEuclidean (s.position (G.Ψ w))))) (surfaceCartesianEquiv (N (coordinateToEuclidean (s.position (G.Ψ w)))))
    change k ⬝ᵥ k=_ at ort
    rw [ort,←disk_cartesian_inner,surfaceEuclidean_toCartesian,real_inner_self_eq_norm_sq,unit];norm_num
  simp only [dotProduct,Fin.sum_univ_three] at kunit
  have k2:k 2^2≤1:=by nlinarith only [kunit,sq_nonneg (k 0),sq_nonneg (k 1)]
  have id:(e.re^2+e.im^2)*(k 0^2+k 1^2)=(A^2+B^2)*k 2^2:=by
    calc _=(e.re*k 0+e.im*k 1)^2+(-e.im*k 0+e.re*k 1)^2:=by ring
         _=_:=by rw [p0,p1];ring
  have size:e.re^2+e.im^2=(Real.exp w.re)^2:=by
    have h:=Complex.sq_norm e
    rw [Complex.norm_exp,Complex.normSq_apply] at h
    nlinarith only [h]
  have gr:A^2+B^2≤σ^2*(Real.exp w.re)^2:=by
    rw [pow_two (Real.exp _),←Real.exp_add,←two_mul];exact G.graph.gradient w hw
  rw [size] at id
  have bound:(Real.exp w.re)^2*(k 0^2+k 1^2)≤(Real.exp w.re)^2*σ^2:=by
    rw [id,mul_comm ((Real.exp w.re)^2)];exact (mul_le_of_le_one_right (by positivity) k2).trans gr
  exact le_of_mul_le_mul_left bound (sq_pos_of_pos (Real.exp_pos _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_anchored_log_graph_normal_has_small_horizontal_part
