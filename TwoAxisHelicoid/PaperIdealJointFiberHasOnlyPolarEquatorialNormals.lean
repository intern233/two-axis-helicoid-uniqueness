import TwoAxisHelicoid.PaperActualSequencesInTheJointIdealFiber
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- Uniform true Gauss convergence in shrinking equatorial cones forces
each joint fiber over an actual equatorial spatial direction to consist
only of the two true polar normals. -/
theorem equatorial_spatial_members_of_an_ideal_joint_cluster_have_polar_normals
    (s:PaperSurface){M:Set E3}{N:E3→E3}(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rr:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (w:RoundEndIdealCircle r)(cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    {x b m:E3}(inF:(x,b)∈idealJointSpatialGaussCluster d w N)(height:inner ℝ x m=0)
    (uniform:let X:=coordinateToEuclidean ∘ s.position
      ∀η>0,∃δ>0,∃B>0,∀q:s.carrier,B≤‖X q‖ → |inner ℝ (‖X q‖⁻¹ • X q) m|<δ →
        ‖N (X q)-m‖<η ∨ ‖N (X q)+m‖<η):b=m ∨ b= -m:=by
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨p,_,_,far,spatial,normals⟩:=(mem_joint_ideal_spatial_Gauss_cluster_iff_actual_escaping_samples s N j jp d rr target w cofinal x b).mp inF
  by_contra! miss
  have dp:0<‖b-m‖:=norm_pos_iff.mpr (sub_ne_zero.mpr miss.1)
  have dn:0<‖b+m‖:=norm_pos_iff.mpr (by intro eq;exact miss.2 (eq_neg_of_add_eq_zero_left eq))
  let η:=min ‖b-m‖ ‖b+m‖/2
  have ep:0<η:=half_pos (lt_min dp dn)
  obtain ⟨δ,hδ,B,_,ge⟩:=uniform η ep
  have low:Tendsto (fun i=>|inner ℝ (‖X (p i)‖⁻¹ • X (p i)) m|) atTop (𝓝 0):=by
    have h:Tendsto (fun i=>inner ℝ (‖X (p i)‖⁻¹ • X (p i)) m) atTop (𝓝 (inner ℝ x m)):=spatial.inner (tendsto_const_nhds (x:=m))
    simpa only [height,abs_zero] using h.abs
  have ev:∀ᶠ i in atTop,‖N (X (p i))-m‖<η ∨ ‖N (X (p i))+m‖<η:=by
    filter_upwards [far.eventually_ge_atTop B,low.eventually (gt_mem_nhds hδ)] with i hi small
    exact ge _ hi small
  have plus:η<‖b-m‖:=lt_of_lt_of_le (half_lt_self (lt_min dp dn)) (min_le_left _ _)
  have minus:η<‖b+m‖:=lt_of_lt_of_le (half_lt_self (lt_min dp dn)) (min_le_right _ _)
  obtain ⟨i,jump,pos,neg⟩:=(ev.and (((normals.sub (tendsto_const_nhds (x:=m))).norm.eventually (lt_mem_nhds plus)).and
    ((normals.add (tendsto_const_nhds (x:=m))).norm.eventually (lt_mem_nhds minus)))).exists
  exact jump.elim (not_lt_of_ge pos.le) (not_lt_of_ge neg.le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.equatorial_spatial_members_of_an_ideal_joint_cluster_have_polar_normals
