import TwoAxisHelicoid.PaperEquatorOriginalNormalWitness
import TwoAxisHelicoid.PaperRegularBlowdownNormalWitness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A physical equatorial estimate on the original surface controls
all regular points of each actual raw blowdown, including arbitrarily
far-out points on any nonflat leaf. The cone is homogeneous and the
normal tolerance is independent of the chosen atlas. -/
theorem original_equatorial_normal_cones_pass_to_every_actual_regular_blowdown_point
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {m:E3}(cone:∀ε:ℝ,0<ε→∃δ>0,∃R>0,∀q:s.carrier,
      R≤‖coordinateToEuclidean (s.position q)‖ →
      |inner ℝ (coordinateToEuclidean (s.position q)) m|<δ*‖coordinateToEuclidean (s.position q)‖ →
      ‖N (coordinateToEuclidean (s.position q))-m‖<ε ∨ ‖N (coordinateToEuclidean (s.position q))+m‖<ε)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(sh:Tendsto a atTop (𝓝 0))(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L):
    ∀ε:ℝ,0<ε →∃δ>0,∀x:E3,∀hx:x∈L\S,|inner ℝ x m|<δ*‖x‖ →
      let n:=euclideanUnitChartNormal (A.patches x hx).position 0
      ‖n-m‖<ε ∨ ‖n+m‖<ε:=by
  intro ε ep
  obtain ⟨δ,dp,R,_,control⟩:=cone (ε/2) (half_pos ep)
  refine ⟨δ,dp,?_⟩
  intro x hx inCone n
  obtain ⟨p,b,unit,sp,bp,plane⟩:=actual_blowdown_regular_normal_witness A hx normal
  let X:=fun i=>coordinateToEuclidean (s.position (p i))
  let Y:=fun i=>a i • X i
  have sy:Tendsto Y (l:Filter ℕ) (𝓝 x):=sp
  have nz:0<‖x‖:=by
    by_contra! hn
    have eq:x=0:=norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    simp [eq] at inCone
  have small:Tendsto (fun j=>a j*R) (l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul] using (sh.mono_left finer).mul_const R
  have far:=small.eventually_lt sy.norm nz
  have angle:=((sy.inner tendsto_const_nhds).abs).eventually_lt (sy.norm.const_mul δ) inCone
  have samples:∀ᶠ j in (l:Filter ℕ),min ‖N (X j)-m‖ ‖N (X j)+m‖≤ε/2:=by
    filter_upwards [far,angle] with i f smallAngle
    have norm:‖Y i‖=a i*‖X i‖:=by rw [show Y i=a i • X i from rfl,norm_smul,Real.norm_of_nonneg (A.positive i).le]
    change a i*R<‖Y i‖ at f
    rw [norm] at f
    change |inner ℝ (Y i) m|<δ*‖Y i‖ at smallAngle
    rw [norm,show Y i=a i • X i from rfl,real_inner_smul_left,abs_mul,abs_of_pos (A.positive i)] at smallAngle
    have yy:|inner ℝ (X i) m|<δ*‖X i‖:=(mul_lt_mul_iff_of_pos_left (A.positive i)).mp (by linarith only [smallAngle])
    exact min_le_iff.mpr ((control (p i) ((mul_lt_mul_iff_of_pos_left (A.positive i)).mp f).le yy).imp le_of_lt le_of_lt)
  have nb:Tendsto (fun i=>min ‖N (X i)-m‖ ‖N (X i)+m‖) (l:Filter ℕ) (𝓝 (min ‖b-m‖ ‖b+m‖)):=
    (bp.sub_const m).norm.min (bp.add_const m).norm
  have bound:=lt_of_le_of_lt (le_of_tendsto nb samples) (half_lt_self ep)
  have sign:b=n ∨ b= -n:=A.given_normal_eq_chart_sign hx unit (fun v hv=>(plane v).mp hv)
  rcases sign with eq|eq
  · exact eq ▸ min_lt_iff.mp bound
  · rw [eq,show -n-m= -(n+m) by abel,show -n+m= -(n-m) by abel,norm_neg,norm_neg] at bound
    exact (min_lt_iff.mp bound).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_equatorial_normal_cones_pass_to_every_actual_regular_blowdown_point
