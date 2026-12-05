import TwoAxisHelicoid.PaperAllOriginalComparableCylindersHaveFixedRelativeProjectionDisksOfVanishingSlope
import TwoAxisHelicoid.PaperTheActualHorizontalProjectionIsALocalChartOnEveryTransverseMaterialSheet
import TwoAxisHelicoid.PaperLargeComparableEquatorialCylindersContainOnlyTransversePointsOfTheMaterialProjection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The sharp small-slope estimate on one physical projection disk applies
locally to every continuous material family through its center. -/
theorem every_continuous_material_family_in_a_large_equatorial_cylinder_obeys_a_local_height_slope_bound
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε):
    let X:=coordinateToEuclidean ∘ s.position
    ∀ε>0,∃B>0,∀r≥B,∀(T:Type)[TopologicalSpace T](G:C(T,s.carrier))(t:T),
      r/2≤‖fixedNormalProjection m (X (G t))‖→‖fixedNormalProjection m (X (G t))‖≤2*r→|inner ℝ m (X (G t))|≤r→
      ∀ᶠ u in 𝓝 t,|inner ℝ m (X (G u)-X (G t))|≤ε*‖fixedNormalProjection m (X (G u)-X (G t))‖:=by
  intro X ε ep
  obtain ⟨A,ap,sectionAt⟩:=all_large_equatorial_cylinders_have_uniform_original_projection_disks_of_arbitrarily_small_slope s N nc unit orth mu tilt ε ep
  obtain ⟨K,_,regular⟩:=distant_comparable_equatorial_cylinders_only_contain_projection_regular_points X N mu tilt
  obtain ⟨_,loc⟩:=the_original_physical_projection_is_a_local_homeomorphism_everywhere_its_normal_is_transverse s N nc unit orth mu
  refine ⟨max A K,ap.trans_le (le_max_left _ _),?_⟩
  intro r big T inst G t lo hi ht
  have ra:A≤r:=(le_max_left _ _).trans big
  have rk:K≤r:=(le_max_right _ _).trans big
  have rp:0<r:=ap.trans_le ra
  obtain ⟨F,center,fc,data⟩:=sectionAt r ra _ lo hi (by change |inner ℝ (X (G t)) m|≤r; rw [real_inner_comm]; exact ht)
  let P:=concentrationPlaneProjection mu
  obtain ⟨e,src,eq⟩:=loc (G t) (regular r rk _ lo hi ht)
  let d:=fun u:T=>fixedNormalProjection m (X (G u)-X (G t))
  have cX:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  have cd:Continuous d:=(fixedNormalProjection m).continuous.comp ((cX.comp G.continuous).sub continuous_const)
  have dt:d t=0:=by simp [d]
  have zin:(0:E3)∈ball 0 (r/32):=mem_ball_self (by positivity)
  have cf:ContinuousAt F (d t):=by rw [dt];exact (fc 0 zin).continuousAt (isOpen_ball.mem_nhds zin)
  have fsrc:F (d t)∈e.source:=by rwa [dt,center]
  have nearby:∀ᶠ u in 𝓝 t,d u∈ball 0 (r/32):=cd.continuousAt (isOpen_ball.mem_nhds (dt.symm ▸ zin))
  have collapse(v:E3):P (fixedNormalProjection m v)=P v:=by
    rw [fixedNormalProjection_apply,projectedTangentVelocity,map_sub,map_smul,show P m=0 from (concentrationPlaneProjection_properties mu).2.1,smul_zero,sub_zero]
  filter_upwards [nearby,G.continuous.continuousAt (e.open_source.mem_nhds src),
    (cf.comp cd.continuousAt) (e.open_source.mem_nhds fsrc)] with u small gu fu
  have tang:inner ℝ (d u) m=0:=by
    simp only [d,fixedNormalProjection_apply,projectedTangentVelocity,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,mu,one_pow,mul_one,sub_self]
  obtain ⟨proj,err⟩:=data _ small tang
  have equal:P (X (F (d u)))=P (X (G u)):=by
    have h: P (X (F (d u))-X (G t))=P (X (G u)-X (G t)):=by
      rw [←collapse (X (F (d u))-X (G t)),proj]
      exact collapse _
    simpa only [map_sub,sub_left_inj] using h
  have same:F (d u)=G u:=e.injOn fu gu (by rw [←eq];exact equal)
  rwa [same] at err
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_continuous_material_family_in_a_large_equatorial_cylinder_obeys_a_local_height_slope_bound
