import TwoAxisHelicoid.PaperEveryUnfillableRawPuncturedTorusHasArbitrarilyFarTrueSupportingCirclesOnEveryGenericPhysicalPlaneAndOneUncountableFamilyOfPlanesWithRadialDescentForcesConformalFilling
import Mathlib.Analysis.Calculus.LocalExtr.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology RealInnerProductSpace
theorem a_true_material_supporting_circle_forces_all_inner_points_of_each_small_polar_sheet_onto_one_height_side_and_an_actual_angular_extremum_on_its_contact_circle
    {M:Set E3}(m:E3)(c:ℝ)(p:E3)(atHeight:inner ℝ p m=c){ε:ℝ}(ep:0<ε)
    (support:∀w∈M,inner ℝ w m=c → dist w p<ε → ‖p-c • m‖≤‖w-c • m‖)
    (X:ℝ×ℝ→E3){U:Set (ℝ×ℝ)}(op:IsOpen U)(start:(0,0)∈U)(xp:X (0,0)=p)
    (cx:ContinuousOn X U)(physical:∀z∈U,X z∈M)
    (rad:∀z∈U,z.1<0 → ‖X z-inner ℝ (X z) m • m‖<‖p-c • m‖):
    let h:=fun z=>inner ℝ (X z) m
    ∃d>0,((∀z∈Ioo (-d) 0 ×ˢ Ioo (-d) d,h z<c) ∧ (∀t∈Ioo (-d) d,h (0,t)≤c) ∨
           (∀z∈Ioo (-d) 0 ×ˢ Ioo (-d) d,c<h z) ∧ (∀t∈Ioo (-d) d,c≤h (0,t))) ∧
          IsLocalExtr (fun t:ℝ=>h (0,t)) 0 ∧ deriv (fun t:ℝ=>h (0,t)) 0=0:=by
  intro h
  have close:X ⁻¹' ball p ε∈𝓝 (0,0):=(cx.continuousAt (op.mem_nhds start)) (by rw [xp];exact ball_mem_nhds _ ep)
  obtain ⟨d,dp,small⟩:=Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds start) close)
  let O:=Ioo (-d) d ×ˢ Ioo (-d) d
  let K:=Ioo (-d) 0 ×ˢ Ioo (-d) d
  have within:O⊆ball (0,0) d:=by
    intro z hz
    change max (dist z.1 (0:ℝ)) (dist z.2 (0:ℝ))<d
    simpa only [Real.dist_eq,sub_zero,max_lt_iff,abs_lt] using (show (-d<z.1 ∧ z.1<d) ∧ -d<z.2 ∧ z.2<d from hz)
  have inside:K⊆O:=fun _ hz=>⟨⟨hz.1.1,hz.1.2.trans dp⟩,hz.2⟩
  have near(z:ℝ×ℝ)(hz:z∈O):z∈U ∧ dist (X z) p<ε:=small (within hz)
  have ch:ContinuousOn h U:=cx.inner continuousOn_const
  have excluded(z:ℝ×ℝ)(hz:z∈K):h z≠c:=by
    intro eq
    obtain ⟨used,closep⟩:=near z (inside hz)
    have shorter:=rad z used hz.1.2
    change inner ℝ (X z) m=c at eq
    rw [eq] at shorter
    exact shorter.not_ge (support _ (physical _ used) eq closep)
  let center:ℝ×ℝ:=(-d/2,0)
  have cn:center∈K:=by change (-d< -d/2 ∧ -d/2<0) ∧ -d<0 ∧ 0<d;constructor <;> constructor <;> linarith
  have con:IsPreconnected K:=isPreconnected_Ioo.prod isPreconnected_Ioo
  have ck:ContinuousOn h K:=ch.mono (fun z hz=>(near z (inside hz)).1)
  have sign:(∀z∈K,h z<c) ∨ (∀z∈K,c<h z):=by
    rcases lt_or_gt_of_ne (excluded _ cn) with low|high
    · left;intro z hz;by_contra! opp
      obtain ⟨w,hw,eq⟩:=con.intermediate_value cn hz ck (show c∈Icc (h center) (h z) from ⟨low.le,opp⟩)
      exact excluded w hw eq
    · right;intro z hz;by_contra! opp
      obtain ⟨w,hw,eq⟩:=con.intermediate_value hz cn ck (show c∈Icc (h z) (h center) from ⟨opp,high.le⟩)
      exact excluded w hw eq
  have bord(t:ℝ)(ht:t∈Ioo (-d) d):h (0,t)∈closure (h '' K):=by
    apply mem_closure_image (ch.continuousAt (op.mem_nhds (near (0,t) ⟨⟨by linarith,dp⟩,ht⟩).1))
    rw [show K=Ioo (-d) 0 ×ˢ Ioo (-d) d by rfl,closure_prod_eq,closure_Ioo (by linarith : -d≠0)]
    exact ⟨⟨by linarith,le_rfl⟩,subset_closure ht⟩
  have zero:h (0,0)=c:=by change inner ℝ (X (0,0)) m=c;rw [xp,atHeight]
  have nb:Ioo (-d) d∈𝓝 (0:ℝ):=Ioo_mem_nhds (by linarith) dp
  refine ⟨d,dp,?_⟩
  rcases sign with low|high
  · have sub:h '' K⊆Iic c:=by rintro _ ⟨z,hz,rfl⟩;exact (low z hz).le
    have side(t:ℝ)(ht:t∈Ioo (-d) d):h (0,t)≤c:=closure_minimal sub isClosed_Iic (bord t ht)
    have ext:IsLocalMax (fun t:ℝ=>h (0,t)) 0:=by filter_upwards [nb] with t ht;rw [zero];exact side t ht
    exact ⟨Or.inl ⟨low,side⟩,Or.inr ext,ext.deriv_eq_zero⟩
  · have sub:h '' K⊆Ici c:=by rintro _ ⟨z,hz,rfl⟩;exact (high z hz).le
    have side(t:ℝ)(ht:t∈Ioo (-d) d):c≤h (0,t):=closure_minimal sub isClosed_Ici (bord t ht)
    have ext:IsLocalMin (fun t:ℝ=>h (0,t)) 0:=by filter_upwards [nb] with t ht;rw [zero];exact side t ht
    exact ⟨Or.inr ⟨high,side⟩,Or.inl ext,ext.deriv_eq_zero⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_material_supporting_circle_forces_all_inner_points_of_each_small_polar_sheet_onto_one_height_side_and_an_actual_angular_extremum_on_its_contact_circle
