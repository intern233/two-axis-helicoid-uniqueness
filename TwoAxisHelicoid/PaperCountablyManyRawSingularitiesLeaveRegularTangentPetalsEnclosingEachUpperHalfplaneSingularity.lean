import TwoAxisHelicoid.PaperExactPhysicalDistancesBetweenTheTwoAxisProjectionAndItsVerticalHeights
import TwoAxisHelicoid.PaperEveryPositiveRangeOfRawProjectionRadiiContainsAnEntireSingularityFreeCylinderAnnulus
import Mathlib.Analysis.Real.Cardinality
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex Matrix
open scoped Topology Matrix

/-- Relative radial isolation off the origin gives a countable raw singular set. -/
theorem a_relatively_radially_separated_raw_singular_set_is_countable
    {S:Set E3}{δ:ℝ}(dp:0<δ)
    (gap:∀z∈S,z≠0→∀w∈S,w≠z→δ*‖z‖≤dist w z):S.Countable:=by
  let D:=S \ {0}
  have isolated:IsDiscrete D:=isDiscrete_iff_forall_mem_exists_isOpen.mpr (by
    intro z hz
    have nz:z≠0:=hz.2
    have pos:=mul_pos dp (norm_pos_iff.mpr nz)
    refine ⟨ball z (δ*‖z‖),isOpen_ball,?_⟩
    ext w
    constructor
    · intro h
      by_contra ne
      exact (gap z hz.1 nz w h.2.1 ne).not_gt (mem_ball.mp h.1)
    · rintro rfl
      exact ⟨mem_ball_self pos,hz⟩)
  have counted:D.Countable:=(HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete isolated
  exact (counted.union (countable_singleton (0:E3))).mono (fun z hz=>by
    by_cases zero:z=0
    · exact Or.inr zero
    · exact Or.inl ⟨hz,zero⟩)

private theorem real_interval_avoids_a_countable_set {u v:ℝ}(uv:u<v){K:Set ℝ}(small:K.Countable):
    ∃t∈Ioo u v,t∉K:=by
  by_contra! covered
  exact uv.not_ge (Cardinal.Real.Ioo_countable_iff.mp (small.mono covered))

/-- Any open interval of real basepoints contains one whose projected
vertical line is free of all prescribed singularities. -/
theorem dense_real_basepoints_avoiding_the_first_coordinates_of_a_countable_singular_set
    {S:Set E3}(sc:S.Countable){u v:ℝ}(uv:u<v):
    ∃x∈Ioo u v,∀z∈S,z 0≠x:=by
  obtain ⟨x,hx,off⟩:=real_interval_avoids_a_countable_set uv (sc.image (fun z:E3=>z 0))
  exact ⟨x,hx,fun z hz h=>off ⟨z,hz,h⟩⟩

/-- With any nonzero nonsingular base on the real line there are upper
tangent circles enclosing the specified upper-half-plane point. Both
the upper circle and its lower reflection avoid all the projected
singularities. Every open interval of sufficiently large radii works. -/
theorem arbitrarily_large_regular_tangent_circle_petals_enclose_every_strictly_upper_projected_singularity
    {S:Set E3}(sc:S.Countable){x:ℝ}(nz:x≠0)(base:∀z∈S,z 2=0→z 0≠x)
    (o:E3)(above:0<o 2):
    let Q:=physicalTwoAxisAmbientProjection
    ∃R≥0,∀u v:ℝ,R≤u→u<v→∃r∈Ioo u v,0<r ∧
      let c:=coordinateToEuclidean ![x,0,r]
      let d:=coordinateToEuclidean ![x,0,-r]
      r<‖c‖ ∧ r<‖d‖ ∧ ‖Q o-Q c‖<r ∧
        ∀z∈S,‖Q z-Q c‖≠r ∧ ‖Q z-Q d‖≠r:=by
  intro Q
  let critical:=fun z:E3=>((z 0-x)^2+(z 2)^2)/(2*z 2)
  let R:=max 0 (critical o)
  refine ⟨R,le_max_left _ _,?_⟩
  intro u v ru uv
  let bad:Set ℝ:=critical '' S ∪ (fun z=>-critical z) '' S
  have count:bad.Countable:=(sc.image critical).union (sc.image _)
  obtain ⟨r,hr,notBad⟩:=real_interval_avoids_a_countable_set uv count
  have rp:0<r:=((le_max_left _ _).trans ru).trans_lt hr.1
  have threshold:critical o<r:=((le_max_right _ _).trans ru).trans_lt hr.1
  have distSq(z:E3)(b:ℝ):‖Q z-Q (coordinateToEuclidean ![x,0,b])‖^2=
      (z 0-x)^2+(z 2-b)^2:=by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change _=(z 0-x)^2+(z 2-b)^2
    change (z 0-x)*(z 0-x)+(z 2-b)*(z 2-b)=_
    ring
  have cn(b:ℝ):‖coordinateToEuclidean ![x,0,b]‖^2=x^2+b^2:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    change ‖x‖^2+‖(0:ℝ)‖^2+‖b‖^2=_
    simp [Real.norm_eq_abs]
  refine ⟨r,hr,rp,?_,?_,?_,?_⟩
  · nlinarith only [cn r,sq_pos_of_ne_zero nz,norm_nonneg (coordinateToEuclidean ![x,0,r]),rp]
  · nlinarith only [cn (-r),sq_pos_of_ne_zero nz,norm_nonneg (coordinateToEuclidean ![x,0,-r]),rp]
  · have h:((o 0-x)^2+(o 2)^2)<r*(2*o 2):=(div_lt_iff₀ (by positivity : 0<2*o 2)).mp threshold
    nlinarith only [distSq o r,h,rp]
  · intro z sz
    have forbid(b:ℝ)(heq:‖Q z-Q (coordinateToEuclidean ![x,0,b])‖=r)(bsize:b^2=r^2):
        critical z=b:=by
      have identity:=distSq z b
      rw [heq] at identity
      have nozero:z 2≠0:=by
        intro eq
        rw [eq] at identity
        exact (base z sz eq) (by nlinarith only [identity,bsize,sq_nonneg (z 0-x)])
      apply (div_eq_iff (mul_ne_zero (by norm_num) nozero)).mpr
      nlinarith only [identity,bsize]
    constructor
    · exact fun eq=>notBad (Or.inl ⟨z,sz,forbid r eq rfl⟩)
    · intro eq
      have he:=forbid (-r) eq (by ring)
      exact notBad (Or.inr ⟨z,sz,by change -critical z=r;rw [he,neg_neg]⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_relatively_radially_separated_raw_singular_set_is_countable
#print axioms TwoAxisHelicoid.Paper.dense_real_basepoints_avoiding_the_first_coordinates_of_a_countable_singular_set
#print axioms TwoAxisHelicoid.Paper.arbitrarily_large_regular_tangent_circle_petals_enclose_every_strictly_upper_projected_singularity
