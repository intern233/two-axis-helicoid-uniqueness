import TwoAxisHelicoid.PaperRawSecondaryMarkedConeTangent
import TwoAxisHelicoid.PaperEquatorOriginalNormalWitness
import TwoAxisHelicoid.PaperTwoAxisFoliationRigidity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- Two genuine lines on the original surface preclude a horizontal tangent
at a regular conical contact of positive height. -/
theorem BlowdownRegularAtlas.conical_contact_has_tilt
    {s:PaperSurface} (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(B:BlowdownRegularAtlas s a l S L)
    (finer:(l:Filter ℕ)≤atTop)
    (regular:∀x∉S,∃V∈𝓝 x,∃H:ℝ,∀ᶠ k in atTop,∀p:s.carrier,a k • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a k • s.position q) p≤H)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ k in atTop,∀p:s.carrier,a k • coordinateToEuclidean (s.position p)∉V)
    {m v:E3}{κ:ℝ}(axis:m=e1 ∨ m=e3)(unit:‖m‖=1)(vu:‖v‖=1)(hp:0 < inner ℝ v m)(kp:0<κ)
    (hx:v∈L\S)(contact:∀t∈B.tangentPlane v,inner ℝ (coordinateToEuclidean t) (m-κ • v)=0):
    ∃t∈B.tangentPlane v,inner ℝ (coordinateToEuclidean t) m≠0:=by
  classical
  by_contra! horizontal_tangent
  have vp : ∀t∈B.tangentPlane v,inner ℝ (coordinateToEuclidean t) v=0:=by
    intro t ht
    have c:=contact t ht
    rw [inner_sub_right,real_inner_smul_right,horizontal_tangent t ht] at c
    exact (mul_eq_zero.mp (by linarith : κ*inner ℝ (coordinateToEuclidean t) v=0)).resolve_left kp.ne'
  have ms:=B.given_normal_eq_chart_sign hx unit horizontal_tangent
  have vs:=B.given_normal_eq_chart_sign hx vu vp
  have alt : v=m ∨ v= -m:=by
    rcases ms with p|p <;> rcases vs with q|q <;> simp [p,q]
  have sq:inner ℝ m m=1:=by rw [real_inner_self_eq_norm_sq,unit];norm_num
  have eq:v=m:=alt.resolve_right (by intro neg;rw [neg,inner_neg_left,sq] at hp;linarith)
  subst v
  rcases axis with rfl|rfl
  · have mem:=two_axis_blowdown_horizontal_axis_tangent_in_regular s horizontal B finer regular outside (t:=1) hx
    have h:=horizontal_tangent _ mem
    exact (zero_ne_one (h.symm.trans sq))
  · have mem:=two_axis_blowdown_vertical_axis_tangent_in_regular s vertical B finer regular outside (t:=1) hx
    have h:=horizontal_tangent _ mem
    exact (zero_ne_one (h.symm.trans sq))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.conical_contact_has_tilt
