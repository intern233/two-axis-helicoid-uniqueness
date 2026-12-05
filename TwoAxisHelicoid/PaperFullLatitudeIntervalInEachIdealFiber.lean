import TwoAxisHelicoid.PaperExactPhysicalLatitudesAtTheSameIdealAngle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- An exact latitude is attained on each term of a genuine original
escaping sequence, with both physical observables converging jointly at w. -/
def HasExactOriginalSpatialLatitudeAtIdealAngle (s:PaperSurface){M:Set E3}
    (j:s.carrier≃ₜM)(d:OpenPartialHomeomorph M ℂ){r:ℝ}(w:RoundEndIdealCircle r)
    (N:E3→E3)(m:E3)(t:ℝ):Prop:=
  let X:=coordinateToEuclidean ∘ s.position
  ∃y∈idealJointSpatialGaussCluster d w N,inner ℝ y.1 m=t ∧
    ∃v:ℕ→s.carrier,(∀i,j (v i)∈d.source ∧ inner ℝ (‖X (v i)‖⁻¹ • X (v i)) m=t) ∧
      Tendsto (fun i=>d (j (v i))) atTop (𝓝 (w:ℂ)) ∧ Tendsto (fun i=>‖X (v i)‖) atTop atTop ∧
      Tendsto (fun i=>physicalDirectionGaussPair N (X (v i))) atTop (𝓝 y)

/-- An equatorial member and a polar member of a single joint cluster
give every closed intermediate latitude in that fiber and exact original
physical sequences at every strictly intermediate latitude. -/
theorem a_joint_pole_and_equatorial_member_force_every_physical_latitude_at_that_angle
    (s:PaperSurface){M:Set E3}{N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (w:RoundEndIdealCircle r)(cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    {m:E3}(unit:‖m‖=1)(equator:∃p∈idealJointSpatialGaussCluster d w N,inner ℝ p.1 m=0)
    (pole:∃b:E3,(m,b)∈idealJointSpatialGaussCluster d w N):
    (∀t∈Icc (0:ℝ) 1,∃y∈idealJointSpatialGaussCluster d w N,inner ℝ y.1 m=t) ∧
    ∀t∈Ioo (0:ℝ) 1,HasExactOriginalSpatialLatitudeAtIdealAngle s j d w N m t:=by
  obtain ⟨p,pc,pe⟩:=equator
  obtain ⟨b,pb⟩:=pole
  let h:=fun z:E3×E3=>inner ℝ z.1 m
  have ch:Continuous h:=continuous_fst.inner continuous_const
  have hm:h (m,b)=1:=by change inner ℝ m m=1;rw [real_inner_self_eq_norm_sq,unit,one_pow]
  have all(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):HasExactOriginalSpatialLatitudeAtIdealAngle s j d w N m t:=
    exact_physical_intermediate_level_with_one_genuine_joint_limit s normal j jp d rp rr target w cofinal pc pb h ch
      (by change inner ℝ p.1 m<t;rw [pe];exact ht.1) (by rw [hm];exact ht.2)
  refine ⟨?_,all⟩
  intro t ht
  rcases ht.1.eq_or_lt with eq|lo
  · exact ⟨p,pc,pe.trans eq⟩
  rcases ht.2.eq_or_lt with eq|hi
  · exact ⟨(m,b),pb,hm.trans eq.symm⟩
  obtain ⟨y,mem,eq,_⟩:=all t ⟨lo,hi⟩
  exact ⟨y,mem,eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_joint_pole_and_equatorial_member_force_every_physical_latitude_at_that_angle
