import TwoAxisHelicoid.PaperSpinSlitCrossingSign
import TwoAxisHelicoid.PaperRegularLevelForCurveProjection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex CategoryTheory
open scoped Topology ContDiff Manifold BigOperators SmoothPlanarSpin
local notation "P" => 𝓘(ℝ,ℂ)
variable {Y J:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y] [Fintype J]

theorem spin_exterior_sign_of_compact_filling (u:J→SpinEmbeddedCircle Y) (apart:spinEmbeddedFamilyApart u)
    (f:Y→ℝ) (sf:ContMDiff P 𝓘(ℝ) ∞ f) (rz:∀y,f y=0→spinSurfaceRegularAt f y) (zero:f ⁻¹' {0}=⋃j,range (u j).curve.map)
    (K:Set Y) (ck:IsCompact K) (core:∀ j,range (u j).curve.map⊆K) (V:J→C(OrientationCircle,K))
    (lift:∀j t,(V j t:Y)=(u j).curve.map t) (null:∑j,geometricCircleHomologyClass (V j)=0)
    {p q:Y} (pk:p∉K) (qk:q∉K):spinSignBit (f p)=spinSignBit (f q):=by
  classical
  by_cases eq:p=q
  · rw [eq]
  obtain ⟨e,ps,qs,ep,eq',big,fw,bw⟩:=spin_normalized_dipole_chart eq
  let y (i s:ℝ):=e.symm (spinSlitPoint i s)
  have at0:y 0 0=p:=by change e.symm (spinSlitPoint 0 0)=p;simpa [spinSlitPoint,ep] using e.left_inv ps
  have at1:y 1 0=q:=by change e.symm (spinSlitPoint 1 0)=q;simpa [spinSlitPoint,eq'] using e.left_inv qs
  have nz {w:Y} (out:w∉K):f w≠0:=by
    intro z
    have mem:w∈⋃j,range (u j).curve.map:=zero ▸ (show w∈f ⁻¹' {0} from z)
    obtain ⟨j,h⟩:=mem_iUnion.mp mem
    exact out (core j h)
  have stay (i:ℝ) (is:i∈Icc (0:ℝ) 1) (out:y i 0∉K):
      ∀ᶠ s in 𝓝 (0:ℝ),y i s∉K ∧ spinSignBit (f (y i s))=spinSignBit (f (y i 0)):=by
    have loc:ContinuousAt (y i) 0:=(e.symm.continuousAt (big (spin_slit_point_mem_disk is (by norm_num)))).comp
      (show ContinuousAt (spinSlitPoint i) 0 by unfold spinSlitPoint;fun_prop)
    have cf:=sf.continuous.continuousAt.comp loc
    have keep:=loc (ck.isClosed.isOpen_compl.mem_nhds out)
    rcases lt_or_gt_of_ne (nz out) with n|p
    · filter_upwards [keep,cf (Iio_mem_nhds n)] with s ks sign
      change f (y i s)<0 at sign
      exact ⟨ks,by simp [spinSignBit,n,sign]⟩
    · filter_upwards [keep,cf (Ioi_mem_nhds p)] with s ks sign
      change 0<f (y i s) at sign
      exact ⟨ks,by simp [spinSignBit,not_lt_of_gt sign,not_lt_of_gt p]⟩
  have keep0:=stay 0 ⟨le_rfl,zero_le_one⟩ (at0 ▸ pk)
  have keep1:=stay 1 ⟨zero_le_one,le_rfl⟩ (at1 ▸ qk)
  obtain ⟨r,rp,rsub⟩:=Metric.mem_nhds_iff.mp (keep0.and keep1)
  let B (j:J) (t:ℝ):=(e ((u j).curve.map (t:OrientationCircle))).im
  obtain ⟨s,hs,good⟩:=finite_curves_have_arbitrarily_small_regular_level B (min r (1/4)) (lt_min rp (by norm_num))
  have sb:|s|≤1/4:=by rw [abs_of_pos hs.1];exact hs.2.le.trans (min_le_right _ _)
  have keep:=rsub (show s∈ball (0:ℝ) r from (by rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hs.1];exact hs.2.trans_le (min_le_left _ _)))
  obtain ⟨⟨k0,b0⟩,⟨k1,b1⟩⟩:=keep
  let d:C(K,OrientationCircle):=⟨fun x=>spinSurfaceSlitCut e s x.val,continuous_iff_continuousAt.mpr (fun x=>
    (spinSurfaceSlitCut_continuousAt e big sb x.val (fun he=>k0 (show e.symm (spinSlitPoint 0 s)∈K by rw [←he];exact x.property)) (fun he=>k1 (show e.symm (spinSlitPoint 1 s)∈K by rw [←he];exact x.property))).comp continuous_subtype_val.continuousAt)⟩
  have law:=spin_slit_crossing_sign e big fw bw sb u apart f sf rz zero (nz k0) (nz k1)
    (fun j=>d.comp (V j)) (fun j t=>congrArg (spinSurfaceSlitCut e s) (lift j t)) (fun j t src eqv=>
      good j t (Complex.imCLM.differentiableAt.comp t ((((fw _ src).comp t (u j).smooth.contMDiffAt).contDiffAt).differentiableAt (by simp))) eqv)
  have h:∑j,spinOrientationDegreeCharacter (geometricCircleHomologyClass (d.comp (V j)))=0:=by
    have z:=congrArg (fun x=>spinOrientationDegreeCharacter (geometricSingularH1Map d x)) null
    simpa only [map_sum,map_zero,geometricCircleHomologyClass_map] using z
  rw [h] at law
  change spinSignBit (f (y 0 s))+spinSignBit (f (y 1 s))=0 at law
  rw [b0,b1,at0,at1] at law
  exact add_right_cancel (b:=spinSignBit (f q)) (by rw [law,ZModModule.add_self])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_exterior_sign_of_compact_filling
