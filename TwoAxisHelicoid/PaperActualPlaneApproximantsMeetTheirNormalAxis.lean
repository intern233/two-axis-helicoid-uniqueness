import TwoAxisHelicoid.PaperActualPlaneLimitCollision
import TwoAxisHelicoid.TwoAxisHalfspaceLamination
import TwoAxisHelicoid.RectangleIntermediateValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric
open scoped Topology ContDiff RealInnerProductSpace

/-- A convergent family of continuous parametrizations of a full smooth
plane crosses its given normal axis on the same filter, using a single
square about the actual point where that axis intersects the plane. -/
theorem approximants_of_full_immersed_plane_intersect_normal_axis
    {ι:Type*}{l:Filter ι}{m:E3}(unit:‖m‖=1){c:ℝ}{W:ℂ→E3}(sm:ContDiff ℝ ∞ W)
    (imm:∀z,Injective (fderiv ℝ W z))(full:range W={y:E3|inner ℝ y m=c})
    (Z:ι→ℂ→E3)(conv:TendstoLocallyUniformly Z W l)
    (ct:∀K:Set ℂ,IsCompact K→∀ᶠ i in l,ContinuousOn (Z i) K):
    ∀ᶠ i in l,∃z:ℂ,∃t:ℝ,Z i z=t • m:=by
  obtain ⟨T,_,move,coord⟩:=exists_orthogonal_frame_sending_normal_to_e3 unit
  let E:=surfaceCartesianEquiv.trans T
  have em:E m=![0,0,1]:=by
    change T (m.ofLp)=_
    rw [←move,T.apply_symm_apply]
  have h(z:ℂ):inner ℝ (W z) m=c:=by
    have a:W z∈range W:=mem_range_self z
    rw [full] at a;exact a
  have cross:c • m∈range W:=by
    rw [full];change inner ℝ (c • m) m=c
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,unit];ring
  obtain ⟨z₀,at0⟩:=cross
  let Y:=E ∘ W
  have sy:ContDiffAt ℝ 1 Y z₀:=((E.contDiff.comp sm).of_le (by simp)).contDiffAt
  have der:fderiv ℝ Y z₀=E.toContinuousLinearMap.comp (fderiv ℝ W z₀):=
    (E.toContinuousLinearMap.hasFDerivAt.comp _ (sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt).fderiv
  have iy:Injective (fderiv ℝ Y z₀):=der ▸ E.injective.comp (imm z₀)
  have height:∀z,Y z 2=c:=fun z=>(coord (W z)).trans (h z)
  have yz:Y z₀=c • ![0,0,1]:=by change E (W z₀)=_;rw [at0,map_smul,em]
  obtain ⟨r,rp,χ,_,square⟩:=planar_chart_contains_physical_square sy iy (univ_mem : (univ:Set ℂ)∈𝓝 z₀)
    (.of_forall fun z=>(height z).trans (height z₀).symm)
  let K:=range χ
  have ck:IsCompact K:=isCompact_range χ.continuous
  have uni:=E.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact ck).mp (conv.tendstoLocallyUniformlyOn (s:=K)))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp uni r rp,ct K ck] with i close ci
  let F:=fun p:unitInterval×unitInterval=> (⟨E (Z i (χ p)) 0,E (Z i (χ p)) 1⟩:ℂ)
  have cc:Continuous (Z i ∘ χ):=ci.comp_continuous χ.continuous fun p=>mem_range_self p
  have ce:Continuous (E ∘ (Z i ∘ χ)):=E.continuous.comp cc
  have cf:Continuous F:=by
    have d₀ := Complex.continuous_ofReal.comp ((continuous_apply 0).comp ce)
    have d₁ := Complex.continuous_ofReal.comp ((continuous_apply 1).comp ce)
    convert d₀.add (d₁.mul (continuous_const (y:=Complex.I))) using 1
    funext p
    apply Complex.ext <;> simp [F,Function.comp_def]
  have err(p:unitInterval×unitInterval)(k:Fin 3):|Y (χ p) k-E (Z i (χ p)) k|<r:=
    (dist_le_pi_dist (Y (χ p)) (E (Z i (χ p))) k).trans_lt (close _ (mem_range_self p))
  have sq(p:unitInterval×unitInterval):Y (χ p) 0=(2*(p.1:ℝ)-1)*r ∧ Y (χ p) 1=(2*(p.2:ℝ)-1)*r:=by
    obtain ⟨q,w,_⟩:=square p
    rw [yz] at q w
    simpa using And.intro q w
  obtain ⟨p,root⟩:=rectangle_intermediate_value_two_coordinates F cf (fun y=>by
    have hr:=abs_lt.mp (err (0,y) 0);have hh:=(sq (0,y)).1
    norm_num at hh;change E (Z i (χ (0,y))) 0≤0;linarith) (fun y=>by
    have hr:=abs_lt.mp (err (1,y) 0);have hh:=(sq (1,y)).1
    norm_num at hh;change 0≤E (Z i (χ (1,y))) 0;linarith) (fun x=>by
    have hr:=abs_lt.mp (err (x,0) 1);have hh:=(sq (x,0)).2
    norm_num at hh;change E (Z i (χ (x,0))) 1<0;linarith) (fun x=>by
    have hr:=abs_lt.mp (err (x,1) 1);have hh:=(sq (x,1)).2
    norm_num at hh;change 0<E (Z i (χ (x,1))) 1;linarith)
  have h0:=congrArg Complex.re root
  have h1:=congrArg Complex.im root
  change E (Z i (χ p)) 0=0 at h0
  change E (Z i (χ p)) 1=0 at h1
  refine ⟨χ p,E (Z i (χ p)) 2,E.injective ?_⟩
  rw [map_smul,em]
  ext k;fin_cases k <;> simp [h0,h1]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.approximants_of_full_immersed_plane_intersect_normal_axis
