import TwoAxisHelicoid.PaperSpinSlitTransverseDerivative
import TwoAxisHelicoid.PaperSimpleZeroSpinParity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex
open scoped Topology ContDiff Manifold BigOperators SmoothPlanarSpin
local notation "P" => 𝓘(ℝ,ℂ)
variable {Y J:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [Fintype J]

theorem spin_slit_crossing_sign (e:OpenPartialHomeomorph Y ℂ) (big:closedBall (0:ℂ) 2⊆e.target)
    (fw:∀x∈e.source,ContMDiffAt P P ∞ e x) (bw:∀z∈e.target,ContMDiffAt P P ∞ e.symm z)
    {s:ℝ} (sb:|s|≤1/4) (u:J→SpinEmbeddedCircle Y) (apart:spinEmbeddedFamilyApart u)
    (f:Y→ℝ) (sf:ContMDiff P 𝓘(ℝ) ∞ f) (rz:∀y,f y=0→spinSurfaceRegularAt f y) (zero:f ⁻¹' {0}=⋃j,range (u j).curve.map)
    (n0:f (e.symm (spinSlitPoint 0 s))≠0) (n1:f (e.symm (spinSlitPoint 1 s))≠0)
    (v:J→C(OrientationCircle,OrientationCircle)) (same:∀j t,v j t=spinSurfaceSlitCut e s ((u j).curve.map t))
    (transv:∀j (t:ℝ),(u j).curve.map (t:OrientationCircle)∈e.source→(e ((u j).curve.map (t:OrientationCircle))).im=s→
        deriv (fun w:ℝ=>(e ((u j).curve.map (w:OrientationCircle))).im) t≠0):
    spinSignBit (f (e.symm (spinSlitPoint 0 s))) +spinSignBit (f (e.symm (spinSlitPoint 1 s)))=
      ∑j,spinOrientationDegreeCharacter (geometricCircleHomologyClass (v j)):=by
  classical
  let z (j:J) (t:ℝ):=e ((u j).curve.map (t:OrientationCircle))
  have coords (j:J) (t:ℝ) (src:(u j).curve.map (t:OrientationCircle)∈e.source):DifferentiableAt ℝ (z j) t:=
    (((fw _ src).comp t (u j).smooth.contMDiffAt).contDiffAt).differentiableAt (by simp)
  have test (j:J):spinCircleZeroRegular (v j):=spin_slit_regular_pullback e (u j).curve.map (v j) (same j) (coords j) (transv j)
  let g (x:ℝ):=f (e.symm (spinSlitPoint x s))
  let T:Set ℝ:={x|x∈Ioo (0:ℝ) 1 ∧ g x=0}
  have counts:=spin_slit_count_disjoint_multicurve e big sb u apart f zero v same test
  have fin:T.Finite:=counts.1
  have line:Continuous (fun x:ℝ=>spinSlitPoint x s):=Complex.continuous_ofReal.add continuous_const
  have cont:ContinuousOn g (Icc 0 1):=sf.continuous.comp_continuousOn (e.continuousOn_symm.comp line.continuousOn
    (fun _ hx=>big (spin_slit_point_mem_disk hx sb)))
  have der (x:ℝ) (hx:x∈T):∃d,d≠0 ∧ HasDerivAt g d x:=by
    let p:=e.symm (spinSlitPoint x s)
    have zz:f p=0:=hx.2
    have tgt:=big (spin_slit_point_mem_disk ⟨hx.1.1.le,hx.1.2.le⟩ sb)
    have src:p∈e.source:=e.map_target tgt
    have chart:e p=spinSlitPoint x s:=e.right_inv tgt
    have on:p∈⋃j,range (u j).curve.map:=zero ▸ (show p∈f ⁻¹' {0} from zz)
    obtain ⟨j,t,eq⟩:=mem_iUnion.mp on
    obtain ⟨t,rfl⟩:=QuotientAddGroup.mk_surjective t
    have sm:(u j).curve.map (t:OrientationCircle)∈e.source:=eq ▸ src
    have point:z j t=spinSlitPoint x s:=(congrArg e eq).trans chart
    have vertical:=transv j t sm ((congrArg Complex.im point).trans (spin_slit_point_im x s))
    have near:(f ∘ e.symm) ∘ z j =ᶠ[𝓝 t] fun _=>0:=by
      have nearSrc:=((u j).curve.map.continuous.comp QuotientAddGroup.continuous_mk).continuousAt (e.open_source.mem_nhds sm)
      filter_upwards [nearSrc] with w hw
      change f (e.symm (e ((u j).curve.map (w:OrientationCircle))))=0
      change (u j).curve.map (w:OrientationCircle)∈e.source at hw
      rw [e.left_inv hw]
      exact (show (u j).curve.map (w:OrientationCircle)∈f ⁻¹' {0} by rw [zero];exact mem_iUnion.mpr ⟨j,mem_range_self _⟩)
    have kd:DifferentiableAt ℝ (f ∘ e.symm) (spinSlitPoint x s):=((sf.contMDiffAt.comp _ (bw _ tgt)).contDiffAt).differentiableAt (by simp)
    exact spin_slit_horizontal_hasDerivAt kd (chart ▸ spin_regular_in_smooth_chart e fw bw sf src (rz _ zz)) (coords j t sm) point vertical near
  have parity:=spinSignBit_crossing_count g fin.toFinset 0 1 (by norm_num) cont n0 n1
    (fun x=>fin.mem_toFinset) (fun x hx=>by
      have xt:=fin.mem_toFinset.mp hx
      obtain ⟨d,nz,dh⟩:=der x xt
      exact hasDerivAt_spinSignChangesAt dh nz xt.2)
  rw [←parity,←Set.ncard_eq_toFinset_card T fin]
  exact counts.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_slit_crossing_sign
