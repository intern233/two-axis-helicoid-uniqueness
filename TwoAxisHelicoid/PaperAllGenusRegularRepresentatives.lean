import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TwoAxisHelicoid.PaperRegularSurfaceCurveCollar
import TwoAxisHelicoid.PaperGeometricTangentRescaling
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Subpath

/-! Every singular H₁ class on a connected Riemann surface has a genuine regular smooth closed representative, via compactly supported regularization in the coordinate plane and splicing with smooth prescribed endpoint germs. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ContDiff ENNReal
set_option maxHeartbeats 900000

theorem planeCurve_regularizing_parameter (f ψ : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hψ : ContDiff ℝ ∞ ψ) (ε : ℝ) (hε : 0<ε) :
    ∃ z : ℂ,‖z‖<ε ∧ ∀ t : ℝ,(deriv f t≠0 ∨ deriv ψ t≠0) →
      deriv (fun t=>f t+ψ t*z) t≠0 := by
  let S := {t : ℝ | deriv ψ t≠0}
  let bad := fun t : ℝ=> -(deriv f t)/(deriv ψ t)
  have fd : ContDiff ℝ 1 (deriv f) := (contDiff_infty_iff_deriv.mp hf).2.of_le (by simp)
  have pd : ContDiff ℝ 1 (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2.of_le (by simp)
  have bd : DifferentiableOn ℝ bad S := fun t ht=>
    (((fd.differentiable (by simp) t).neg).div (pd.differentiable (by simp) t) ht).differentiableWithinAt
  have hd : dimH S<(Module.finrank ℝ ℂ : ℝ≥0∞) := by
    calc dimH S ≤ dimH (univ : Set ℝ) := dimH_mono (subset_univ S)
         _ < _ := by rw [Real.dimH_univ,Complex.finrank_real_complex];norm_num
  obtain ⟨z,hz,hzε⟩ := (bd.dense_compl_image_of_dimH_lt_finrank hd).exists_mem_open
    (isOpen_ball (x:=(0:ℂ)) (ε:=ε)) ⟨0,mem_ball_self hε⟩
  refine ⟨z,by simpa only [mem_ball,dist_zero_right] using hzε,?_⟩
  intro t ht
  have eq := (((hf.differentiable (by simp) t).hasDerivAt).add
    (((hψ.differentiable (by simp) t).hasDerivAt).mul_const z)).deriv
  change deriv (fun y=> f y + ψ y * z) t = _ at eq
  rw [eq]
  intro h
  by_cases dp : deriv ψ t=0
  · apply ht.resolve_right (not_not.mpr dp)
    simpa [dp] using h
  · apply hz
    refine ⟨t,dp,?_⟩
    apply (div_eq_iff dp).mpr
    linear_combination -h

def planeCurveBump (ρ : ℝ → ℝ) (t : ℝ) : ℂ := (ρ t : ℂ)*(1+(t:ℂ)*I)

theorem planeCurveBump_smooth (ρ : ℝ → ℝ) (hs : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (planeCurveBump ρ) := by
  exact (Complex.ofRealCLM.contDiff.comp hs).mul (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))

theorem planeCurveBump_velocity_ne_zero (ρ : ℝ → ℝ) (hs : ContDiff ℝ ∞ ρ) {t : ℝ}
    (ht : ρ t≠0) : deriv (planeCurveBump ρ) t≠0 := by
  have r := ((hs.differentiable (by simp) t).hasDerivAt).ofReal_comp
  have d : HasDerivAt (fun s : ℝ=>1+(s:ℂ)*I) I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (1:ℂ)
  have eq := (r.mul d).deriv
  change deriv (fun s : ℝ=>(ρ s:ℂ)*(1+(s:ℂ)*I)) t≠0
  change deriv ((fun s : ℝ=>(ρ s:ℂ))*(fun s : ℝ=>1+(s:ℂ)*I)) t≠0
  rw [eq]
  intro z
  have re := congrArg Complex.re z
  have im := congrArg Complex.im z
  simp [Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im] at re im
  exact ht (by simpa [re] using im)

theorem planeCurve_relative_immersion_perturbation (f : ℝ → ℂ) (ρ : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hs : ContDiff ℝ ∞ ρ) (ε : ℝ) (hε : 0<ε) :
    ∃ (z : ℂ) (g : ℝ → ℂ), ‖z‖<ε ∧ ContDiff ℝ ∞ g ∧
      (∀ t,g t=f t+planeCurveBump ρ t*z) ∧
      (∀ t,ρ t=0 → g t=f t) ∧
      ∀ t,deriv f t≠0 ∨ ρ t≠0 → deriv g t≠0 := by
  obtain ⟨z,zs,hz⟩ := planeCurve_regularizing_parameter f _ hf (planeCurveBump_smooth ρ hs) ε hε
  refine ⟨z,_,zs,hf.add ((planeCurveBump_smooth ρ hs).mul contDiff_const),fun _=>rfl,?_,?_⟩
  · intro t ht
    simp [planeCurveBump,ht]
  · intro t ht
    apply hz
    exact ht.imp_right (planeCurveBump_velocity_ne_zero ρ hs)

end TwoAxisHelicoid.Paper
end

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ContDiff ENNReal
set_option maxHeartbeats 1200000

theorem planeInterval_immersed_with_same_end_germs
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (start : deriv f 0≠0) (finish : deriv f 1≠0)
    {U : Set ℂ} (hU : IsOpen U) (inside : ∀ t∈Icc (0:ℝ) 1,f t∈U) :
    ∃ g : ℝ → ℂ,ContDiff ℝ ∞ g ∧
      g=ᶠ[𝓝 (0:ℝ)] f ∧ g=ᶠ[𝓝 (1:ℝ)] f ∧
      ∀ t∈Icc (0:ℝ) 1,g t∈U ∧ deriv g t≠0 := by
  have ds : ContDiff ℝ 1 (deriv f) := (contDiff_infty_iff_deriv.mp hf).2.of_le (by simp)
  obtain ⟨a,ap,az⟩ := Metric.mem_nhds_iff.mp (ds.continuous.continuousAt.eventually_ne start)
  obtain ⟨b,bp,bz⟩ := Metric.mem_nhds_iff.mp (ds.continuous.continuousAt.eventually_ne finish)
  let d := min (min (a/2) (b/2)) (1/4)
  have dp : 0<d := by dsimp [d]; positivity
  have da : d<a := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self ap)
  have db : d<b := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self bp)
  let ρ := fun t : ℝ=> expNegInvGlue ((t-d)*(1-d-t))
  have hs : ContDiff ℝ ∞ ρ := expNegInvGlue.contDiff.comp (show ContDiff ℝ ∞ (fun t : ℝ=>(t-d)*(1-d-t)) by fun_prop)
  have dd : d≤1/4 := min_le_right _ _
  have zeroL {t : ℝ} (h : t≤d) : ρ t=0 := expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have zeroR {t : ℝ} (h : 1-d≤t) : ρ t=0 := expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  have stay : ∀ᶠ z : ℂ in 𝓝 0,∀ t∈Icc (0:ℝ) 1,f t+planeCurveBump ρ t*z∈U := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have c : Continuous (fun v : ℂ×ℝ=>f v.2+planeCurveBump ρ v.2*v.1) :=
      (hf.continuous.comp continuous_snd).add (((planeCurveBump_smooth ρ hs).continuous.comp continuous_snd).mul continuous_fst)
    exact c.continuousAt.eventually (hU.mem_nhds (by simpa only [mul_zero,add_zero] using inside t ht))
  obtain ⟨ε,εp,kept⟩ := Metric.mem_nhds_iff.mp stay
  obtain ⟨z,g,nz,gs,eq,same,reg⟩ := planeCurve_relative_immersion_perturbation f ρ hf hs ε εp
  have preserve := kept (a:=z) (by simpa only [mem_ball,dist_zero_right] using nz)
  refine ⟨g,gs,?_,?_,?_⟩
  · filter_upwards [eventually_lt_nhds dp] with t ht using same t (zeroL ht.le)
  · filter_upwards [eventually_gt_nhds (show 1-d<1 by linarith)] with t ht using same t (zeroR ht.le)
  · intro t ht
    refine ⟨(eq t).symm ▸ preserve t ht,reg t ?_⟩
    rcases le_or_gt t d with h|h
    · left
      exact az (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1];linarith)
    rcases le_or_gt (1-d) t with h'|h'
    · left
      exact bz (by rw [mem_ball,Real.dist_eq,abs_of_nonpos (by linarith [ht.2] : t-1≤0)];linarith)
    · right
      exact (expNegInvGlue.pos_of_pos (mul_pos (sub_pos.mpr h) (sub_pos.mpr h'))).ne'

end TwoAxisHelicoid.Paper
end

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ContDiff ENNReal
set_option maxHeartbeats 1200000

private theorem planeGerm_smooth_globalize {F : ℝ → ℂ} {U : Set ℂ}
    (h : ∀ᶠ t in 𝓝 (0:ℝ),ContDiffAt ℝ ∞ F t ∧ F t∈U) :
    ∃ G : ℝ → ℂ,ContDiff ℝ ∞ G ∧ (∀ t,G t∈U) ∧ G=ᶠ[𝓝 0] F := by
  obtain ⟨d,dp,sub⟩ := Metric.mem_nhds_iff.mp h
  let β : ContDiffBump (0:ℝ) := ⟨d/2,d,half_pos dp,half_lt_self dp⟩
  let k := fun t : ℝ=>β t*t
  have ks : ContDiff ℝ ∞ k := β.contDiff.mul contDiff_id
  have kd (t : ℝ) : k t∈ball (0:ℝ) d := by
    rw [mem_ball,dist_zero_right]
    by_cases ht : dist t 0<d
    · rw [show ‖k t‖=|β t| * |t| by exact abs_mul ..,abs_of_nonneg β.nonneg]
      calc β t * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right β.le_one (abs_nonneg _)
           _ < _ := by simpa only [one_mul,Real.dist_eq,sub_zero] using ht
    · rw [show k t=0 from by dsimp [k];rw [β.zero_of_le_dist (not_lt.mp ht),zero_mul],norm_zero]
      exact dp
  refine ⟨F ∘ k,contDiff_iff_contDiffAt.mpr (fun t=>(sub (kd t)).1.comp t ks.contDiffAt),fun t=>(sub (kd t)).2,?_⟩
  filter_upwards [β.eventuallyEq_one_of_mem_ball (mem_ball_self β.rIn_pos)] with t ht
  change F (β t*t)=F t
  rw [show β t=1 from ht,one_mul]

theorem convexDisk_joins_prescribed_regular_germs {U : Set ℂ} (hU : IsOpen U) (cvx : Convex ℝ U)
    (a b : ℝ → ℂ) (ha : ∀ᶠ t in 𝓝 (0:ℝ),ContDiffAt ℝ ∞ a t ∧ a t∈U)
    (hb : ∀ᶠ t in 𝓝 (0:ℝ),ContDiffAt ℝ ∞ b t ∧ b t∈U)
    (ra : deriv a 0≠0) (rb : deriv b 0≠0) :
    ∃ g : ℝ → ℂ,ContDiff ℝ ∞ g ∧ g=ᶠ[𝓝 0] a ∧ g=ᶠ[𝓝 1] (fun t=>b (t-1)) ∧
      ∀ t∈Icc (0:ℝ) 1,g t∈U ∧ deriv g t≠0 := by
  obtain ⟨A,sA,mA,eA⟩ := planeGerm_smooth_globalize ha
  obtain ⟨B,sB,mB,eB⟩ := planeGerm_smooth_globalize hb
  let σ := fun t : ℝ=>Real.smoothTransition (2*t-1/2)
  have sσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun t : ℝ=>2*t-1/2) by fun_prop)
  let f := fun t : ℝ=>(1-σ t) • A t + σ t • B (t-1)
  have sf : ContDiff ℝ ∞ f := ((contDiff_const.sub sσ).smul sA).add (sσ.smul (sB.comp (contDiff_id.sub contDiff_const)))
  have inside (t : ℝ) : f t∈U := cvx (mA t) (mB _) (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    (Real.smoothTransition.nonneg _) (by ring)
  have e0 : f=ᶠ[𝓝 0] a := by
    filter_upwards [eA,eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num)] with t eq ht
    have zero : σ t=0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [f,zero,sub_zero,one_smul,zero_smul,add_zero,eq]
  have e1 : f=ᶠ[𝓝 1] (fun t=>b (t-1)) := by
    have sub : Tendsto (fun t : ℝ=>t-1) (𝓝 1) (𝓝 0) := by
      exact (show Tendsto (fun t : ℝ=>t-1) (𝓝 1) (𝓝 (1-1)) from (by fun_prop : Continuous (fun t : ℝ=>t-1)).continuousAt.tendsto) |> fun h=>by simpa only [sub_self] using h
    filter_upwards [sub.eventually eB,eventually_gt_nhds (show (3/4:ℝ)<1 by norm_num)] with t eq ht
    have one : σ t=1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [f,one,sub_self,zero_smul,one_smul,zero_add,eq]
  have fr : deriv f 1≠0 := by
    rw [e1.deriv_eq]
    have hder : HasDerivAt b (deriv b (1-1)) (1-1) := by
      simpa using (hb.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt
    have d : HasDerivAt (fun t : ℝ=>b (t-1)) ((1:ℝ) • deriv b ((1:ℝ)-1)) 1 :=
      hder.scomp (h:=fun t : ℝ=>t-1) (1:ℝ) (show HasDerivAt (fun t : ℝ=>t-1) 1 1 from (hasDerivAt_id (1:ℝ)).sub_const 1)
    rw [d.deriv]
    simpa using rb
  obtain ⟨g,sg,q0,q1,reg⟩ := planeInterval_immersed_with_same_end_germs f sf (e0.deriv_eq.symm ▸ ra) fr hU (fun t _=>inside t)
  exact ⟨g,sg,q0.trans e0,q1.trans e1,reg⟩

end TwoAxisHelicoid.Paper
end

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1600000
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def surfaceStandardGerm (x : Y) (t : ℝ) : Y := (chartAt ℂ x).symm (chartAt ℂ x x+(t:ℂ))

@[simp] theorem surfaceStandardGerm_zero (x : Y) : surfaceStandardGerm x 0=x := by
  simp only [surfaceStandardGerm,Complex.ofReal_zero,add_zero,(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]

theorem surfaceStandardGerm_regular (x : Y) :
    ∀ᶠ t in 𝓝 (0:ℝ),SmoothRegularSurfaceGerm (surfaceStandardGerm x) t := by
  let c := chartAt ℂ x
  let b := fun t : ℝ=> c x + (t:ℂ)
  have bs : ContDiff ℝ ∞ b := contDiff_const.add Complex.ofRealCLM.contDiff
  have target : ∀ᶠ t in 𝓝 (0:ℝ),b t∈c.target :=
    bs.continuous.continuousAt.eventually (by simpa [b] using c.open_target.mem_nhds (c.map_source (mem_chart_source ℂ x)))
  filter_upwards [target.eventually_nhds] with t ht
  have ct := contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) x)
    ht.self_of_nhds
  have cr : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ c.symm (b t) := by
    obtain ⟨cnt,der⟩ := contMDiffAt_iff.mp ct
    exact contMDiffAt_iff.mpr ⟨cnt,(der.restrict_scalars ℝ).of_le (by simp)⟩
  apply SmoothRegularSurfaceGerm.of_fixed_chart x (c.map_target ht.self_of_nhds) (cr.comp t (bs.contMDiff t))
  have eq : c ∘ surfaceStandardGerm x =ᶠ[𝓝 t] b := ht.mono (fun s hs=>c.right_inv hs)
  change deriv (c ∘ surfaceStandardGerm x) t≠0
  rw [eq.deriv_eq]
  have hb : HasDerivAt b 1 t := by simpa [b] using ((hasDerivAt_id t).ofReal_comp.const_add (c x))
  rw [hb.deriv]
  exact one_ne_zero

def surfaceSpliceTime (t : ℝ) : ℝ := t/2 + Real.smoothTransition (2*t-1/2)/2

theorem surfaceSpliceTime_smooth : ContDiff ℝ ∞ surfaceSpliceTime := by
  unfold surfaceSpliceTime
  fun_prop

theorem surfaceSpliceTime_velocity (t : ℝ) : 0<deriv surfaceSpliceTime t := by
  let k := fun s : ℝ=>Real.smoothTransition (2*s-1/2)
  have ks : ContDiff ℝ ∞ k := Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun s : ℝ=>2*s-1/2) by fun_prop)
  have km : Monotone k := Real.smoothTransition.monotone.comp (by intro s t h;dsimp;linarith)
  have e := (((hasDerivAt_id t).div_const 2).add
    (((ks.differentiable (by simp) t).hasDerivAt).div_const 2)).deriv
  change 0<deriv (fun s : ℝ=>s/2+k s/2) t
  change 0<deriv ((fun s : ℝ=>id s/2)+(fun s : ℝ=>k s/2)) t
  rw [e]
  linarith [km.deriv_nonneg (x:=t)]

theorem surfaceSpliceTime_start : surfaceSpliceTime=ᶠ[𝓝 (0:ℝ)] fun t=>t/2 := by
  filter_upwards [eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num)] with t ht
  rw [surfaceSpliceTime,Real.smoothTransition.zero_of_nonpos (by linarith),zero_div,add_zero]

theorem surfaceSpliceTime_end : surfaceSpliceTime=ᶠ[𝓝 (1:ℝ)] fun t=>(t+1)/2 := by
  filter_upwards [eventually_gt_nhds (show (3/4:ℝ)<1 by norm_num)] with t ht
  rw [surfaceSpliceTime,Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem surfaceSpliceTime_unit {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : surfaceSpliceTime t∈Icc (0:ℝ) 1 := by
  unfold surfaceSpliceTime
  exact ⟨by linarith [ht.1,Real.smoothTransition.nonneg (2*t-1/2)],by linarith [ht.2,Real.smoothTransition.le_one (2*t-1/2)]⟩

/-- A regular oriented path which agrees with the fixed native coordinate germs at its endpoints. -/
def SurfaceStandardRegularPath {x y : Y} (p : Path x y) : Prop :=
  ∃ f : ℝ → Y,(∀ t∈Icc (0:ℝ) 1,SmoothRegularSurfaceGerm f t) ∧
    f=ᶠ[𝓝 0] surfaceStandardGerm x ∧ f=ᶠ[𝓝 1] (fun t=>surfaceStandardGerm y (t-1)) ∧
    ∀ t : unitInterval,f t=p t

end TwoAxisHelicoid.Paper
end

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem surfaceStandardRegularPath_join {x y z : Y} {p : Path x y} {q : Path y z}
    (hp : SurfaceStandardRegularPath p) (hq : SurfaceStandardRegularPath q) :
    ∃ b : Path x z,SurfaceStandardRegularPath b ∧ (p.trans q).Homotopic b := by
  obtain ⟨a,sa,as,ae,av⟩ := hp
  obtain ⟨c,sc,cs,ce,cv⟩ := hq
  let raw := fun t : ℝ=>if t≤1/2 then a (2*t) else c (2*t-1)
  let l := fun t : ℝ=>2*t
  let r := fun t : ℝ=>2*t-1
  have ls : ContDiff ℝ ∞ l := by dsimp [l];fun_prop
  have rs : ContDiff ℝ ∞ r := by dsimp [r];fun_prop
  have ld (t : ℝ) : deriv l t=2 := by simpa [l] using ((hasDerivAt_id t).const_mul 2).deriv
  have rd (t : ℝ) : deriv r t=2 := by simpa [r] using (((hasDerivAt_id t).const_mul 2).sub_const 1).deriv
  have neL (t : ℝ) (ht : t<1/2) : raw=ᶠ[𝓝 t] a ∘ l := by
    filter_upwards [eventually_lt_nhds ht] with s h
    simp only [raw,if_pos h.le,l,Function.comp_apply]
  have neR (t : ℝ) (ht : 1/2<t) : raw=ᶠ[𝓝 t] c ∘ r := by
    filter_upwards [eventually_gt_nhds ht] with s h
    simp only [raw,if_neg (not_le.mpr h),r,Function.comp_apply]
  have midLeft : Tendsto l (𝓝 (1/2:ℝ)) (𝓝 1) := by convert (ls.continuous.continuousAt (x:=(1/2:ℝ))).tendsto using 1 <;> norm_num [l]
  have midRight : Tendsto r (𝓝 (1/2:ℝ)) (𝓝 0) := by convert (rs.continuous.continuousAt (x:=(1/2:ℝ))).tendsto using 1 <;> norm_num [r]
  have seam : raw=ᶠ[𝓝 (1/2:ℝ)] surfaceStandardGerm y ∘ r := by
    filter_upwards [midLeft.eventually ae,midRight.eventually cs] with t ht hs
    by_cases p : t≤1/2
    · exact (if_pos p : raw t=a (l t)).trans ht
    · exact (if_neg p : raw t=c (r t)).trans hs
  have sr (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : SmoothRegularSurfaceGerm raw t := by
    rcases lt_trichotomy t (1/2) with lt|eq|gt
    · exact ((sa (l t) ⟨by dsimp [l];linarith [ht.1],by dsimp [l];linarith⟩).reparam
        ls.contDiffAt (by rw [ld];norm_num)).congr (neL t lt)
    · subst t
      have sm : SmoothRegularSurfaceGerm (surfaceStandardGerm y) (r (1/2)) := by
        simpa [r] using (surfaceStandardGerm_regular y).self_of_nhds
      exact (sm.reparam rs.contDiffAt (by rw [rd];norm_num)).congr seam
    · exact ((sc (r t) ⟨by dsimp [r];linarith,by dsimp [r];linarith [ht.2]⟩).reparam
        rs.contDiffAt (by rw [rd];norm_num)).congr (neR t gt)
  let φ := surfaceSpliceTime
  have zφ : φ 0=0 := by simpa [φ] using surfaceSpliceTime_start.self_of_nhds
  have oφ : φ 1=1 := by convert surfaceSpliceTime_end.self_of_nhds using 1 <;> norm_num [φ]
  let h := fun t : unitInterval=>(⟨φ t,surfaceSpliceTime_unit t.2⟩ : unitInterval)
  have hcont : Continuous h := (surfaceSpliceTime_smooth.continuous.comp continuous_subtype_val).subtype_mk _
  have hz : h 0=0 := Subtype.ext zφ
  have ho : h 1=1 := Subtype.ext oφ
  let b := (p.trans q).reparam h hcont hz ho
  refine ⟨b,?_,⟨Path.Homotopy.reparam (p.trans q) h hcont hz ho⟩⟩
  refine ⟨raw ∘ φ,fun t ht=>(sr _ (surfaceSpliceTime_unit ht)).reparam surfaceSpliceTime_smooth.contDiffAt
    (surfaceSpliceTime_velocity t).ne',?_,?_,?_⟩
  · have h0 : Tendsto φ (𝓝 0) (𝓝 0) := by
      have hh : Tendsto φ (𝓝 0) (𝓝 (φ 0)) := surfaceSpliceTime_smooth.continuous.continuousAt.tendsto
      rwa [zφ] at hh
    have h2 : Tendsto l (𝓝 0) (𝓝 0) := by simpa [l] using (ls.continuous.continuousAt (x:=0)).tendsto
    filter_upwards [h0.eventually (neL 0 (by norm_num)),(h2.comp h0).eventually as,surfaceSpliceTime_start] with t ht ha hφ
    change raw (φ t)=surfaceStandardGerm x t
    refine (ht.trans ha).trans ?_
    change surfaceStandardGerm x (2*φ t)=_
    rw [show φ t=t/2 from hφ]
    congr 1
    ring
  · have h1 : Tendsto φ (𝓝 1) (𝓝 1) := by
      have hh : Tendsto φ (𝓝 1) (𝓝 (φ 1)) := surfaceSpliceTime_smooth.continuous.continuousAt.tendsto
      rwa [oφ] at hh
    have h2 : Tendsto r (𝓝 1) (𝓝 1) := by convert (rs.continuous.continuousAt (x:=(1:ℝ))).tendsto using 1 <;> norm_num [r]
    filter_upwards [h1.eventually (neR 1 (by norm_num)),(h2.comp h1).eventually ce,surfaceSpliceTime_end] with t ht ha hφ
    change raw (φ t)=surfaceStandardGerm z (t-1)
    refine (ht.trans ha).trans ?_
    change surfaceStandardGerm z (2*φ t-1-1)=_
    rw [show φ t=(t+1)/2 from hφ]
    congr 1
    ring
  · intro t
    change raw (φ t)=(p.trans q) (h t)
    rw [Path.trans_apply]
    split_ifs with ht
    · exact (if_pos ht : raw (φ t)=_).trans (av ⟨2*(h t).1,(unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨(h t).2.1,ht⟩⟩)
    · exact (if_neg ht : raw (φ t)=_).trans (cv ⟨2*(h t).1-1,unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.mp ht).le,(h t).2.2⟩⟩)

end TwoAxisHelicoid.Paper
end

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1700000
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

private theorem regularGerm_in_chart (p : Y) {f : ℝ → Y} {t : ℝ} (h : SmoothRegularSurfaceGerm f t)
    (ht : f t∈(chartAt ℂ p).source) :
    ContDiffAt ℝ ∞ (chartAt ℂ p ∘ f) t ∧ deriv (chartAt ℂ p ∘ f) t≠0 := by
  let c := chartAt ℂ p
  let e := chartAt ℂ (f t)
  have ch := contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) p) ht
  have cr : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ c (f t) := by
    obtain ⟨cnt,der⟩ := contMDiffAt_iff.mp ch
    exact contMDiffAt_iff.mpr ⟨cnt,(der.restrict_scalars ℝ).of_le (by simp)⟩
  have hc := (cr.comp t h.smooth).contDiffAt
  refine ⟨hc,?_⟩
  intro zero
  have de : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω e (c.symm (c (f t))) := by
    rw [c.left_inv ht]
    exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) (f t)) (mem_chart_source ℂ _)
  have di := contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) p) (c.map_source ht)
  have trans := ((de.comp _ di).contDiffAt.restrict_scalars ℝ).differentiableAt (by simp)
  have hz : HasDerivAt (c ∘ f) 0 t := zero ▸ (hc.differentiableAt (by simp)).hasDerivAt
  have hd := trans.hasFDerivAt.comp_hasDerivAt t hz
  apply h.regular
  have eq : e ∘ f =ᶠ[𝓝 t] (e ∘ c.symm) ∘ (c ∘ f) := by
    filter_upwards [h.smooth.continuousAt.eventually (c.open_source.mem_nhds ht)] with s hs
    exact congrArg e (c.left_inv hs).symm
  rw [eq.deriv_eq]
  simpa using hd.deriv

theorem surfaceChartBall_paths_homotopic (p : Y) {r : ℝ}
    (hb : ball (chartAt ℂ p p) r⊆(chartAt ℂ p).target)
    {x y : Y} (a b : Path x y)
    (ha : ∀ t : unitInterval,a t∈(chartAt ℂ p).source ∧ chartAt ℂ p (a t)∈ball (chartAt ℂ p p) r)
    (hb' : ∀ t : unitInterval,b t∈(chartAt ℂ p).source ∧ chartAt ℂ p (b t)∈ball (chartAt ℂ p p) r) :
    a.Homotopic b := by
  let c := chartAt ℂ p
  let D := ball (c p) r
  have xs : x∈c.source ∧ c x∈D := by simpa only [a.source,c,D] using ha 0
  have ys : y∈c.source ∧ c y∈D := by simpa only [a.target,c,D] using ha 1
  let X : D := ⟨c x,xs.2⟩
  let Z : D := ⟨c y,ys.2⟩
  let project (q : Path x y) (hq : ∀ t : unitInterval,q t∈c.source ∧ c (q t)∈D) : Path X Z := {
    toFun := fun t=>⟨c (q t),(hq t).2⟩
    continuous_toFun := (continuous_iff_continuousAt.mpr (fun t=>(c.continuousAt (hq t).1).comp q.continuous.continuousAt)).subtype_mk _
    source' := Subtype.ext (congrArg c q.source)
    target' := Subtype.ext (congrArg c q.target) }
  let inv : C(D,Y) := ⟨fun d=>c.symm d.1,continuous_iff_continuousAt.mpr
    (fun t=>(c.symm.continuousAt (hb t.2)).comp continuous_subtype_val.continuousAt)⟩
  letI : ContractibleSpace D := (convex_ball (c p) r).contractibleSpace ⟨c x,xs.2⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (project a ha) (project b hb')
  refine ⟨(H.compContinuousMap inv).cast ?_ ?_⟩
  · ext t; exact c.left_inv (ha t).1
  · ext t; exact c.left_inv (hb' t).1

theorem surfaceChartBall_regular_path_representative (p : Y) {r : ℝ}
    (hb : ball (chartAt ℂ p p) r⊆(chartAt ℂ p).target)
    {x y : Y} (a : Path x y)
    (ha : ∀ t : unitInterval,a t∈(chartAt ℂ p).source ∧ chartAt ℂ p (a t)∈ball (chartAt ℂ p p) r) :
    ∃ b : Path x y,SurfaceStandardRegularPath b ∧ a.Homotopic b := by
  let c := chartAt ℂ p
  let D := ball (c p) r
  let U := c.source ∩ c ⁻¹' D
  have uo : IsOpen U := c.isOpen_inter_preimage isOpen_ball
  have xs : x∈U := by simpa only [a.source,c,D,U,mem_inter_iff,mem_preimage] using ha 0
  have ys : y∈U := by simpa only [a.target,c,D,U,mem_inter_iff,mem_preimage] using ha 1
  let germ := fun v : Y=>c ∘ surfaceStandardGerm v
  have near (v : Y) (hv : v∈U) : ∀ᶠ t in 𝓝 (0:ℝ),surfaceStandardGerm v t∈U :=
    (surfaceStandardGerm_regular v).self_of_nhds.smooth.continuousAt.eventually
      (uo.mem_nhds (by simpa using hv))
  have coords (v : Y) (hv : v∈U) : ∀ᶠ t in 𝓝 (0:ℝ),ContDiffAt ℝ ∞ (germ v) t ∧ germ v t∈D := by
    filter_upwards [near v hv,surfaceStandardGerm_regular v] with t ht hr
    exact ⟨(regularGerm_in_chart p hr ht.1).1,ht.2⟩
  have vel (v : Y) (hv : v∈U) : deriv (germ v) 0≠0 :=
    (regularGerm_in_chart p (surfaceStandardGerm_regular v).self_of_nhds ((near v hv).self_of_nhds).1).2
  obtain ⟨g,sg,e0,e1,good⟩ := convexDisk_joins_prescribed_regular_germs isOpen_ball (convex_ball _ _)
    (germ x) (germ y) (coords x xs) (coords y ys) (vel x xs) (vel y ys)
  let f := c.symm ∘ g
  have near0 : f=ᶠ[𝓝 0] surfaceStandardGerm x := by
    filter_upwards [e0,near x xs] with t ht h
    exact (congrArg c.symm ht).trans (c.left_inv h.1)
  have tr : Tendsto (fun t : ℝ=>t-1) (𝓝 1) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ=>t-1) (𝓝 1) (𝓝 ((1:ℝ)-1)) := (by fun_prop : Continuous (fun t : ℝ=>t-1)).continuousAt.tendsto
    simpa only [sub_self] using h
  have near1 : f=ᶠ[𝓝 1] (fun t=>surfaceStandardGerm y (t-1)) := by
    filter_upwards [e1,tr.eventually (near y ys)] with t ht h
    exact (congrArg c.symm ht).trans (c.left_inv h.1)
  have reg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : SmoothRegularSurfaceGerm f t := by
    have gT := hb (good t ht).1
    have cm := contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) p) gT
    have cr : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ c.symm (g t) := by
      obtain ⟨cnt,der⟩ := contMDiffAt_iff.mp cm
      exact contMDiffAt_iff.mpr ⟨cnt,(der.restrict_scalars ℝ).of_le (by simp)⟩
    apply SmoothRegularSurfaceGerm.of_fixed_chart p (c.map_target gT) (cr.comp t (sg.contMDiff t))
    have eq : c ∘ f=ᶠ[𝓝 t] g := (sg.continuous.continuousAt.eventually (c.open_target.mem_nhds gT)).mono
      (fun s hs=>c.right_inv hs)
    exact eq.deriv_eq.symm ▸ (good t ht).2
  let b : Path x y := {
    toFun := fun t=>f t
    continuous_toFun := continuous_iff_continuousAt.mpr (fun t=>(reg t t.2).smooth.continuousAt.comp continuous_subtype_val.continuousAt)
    source' := near0.self_of_nhds.trans (surfaceStandardGerm_zero x)
    target' := by change f (1:ℝ)=y;simpa only [sub_self,surfaceStandardGerm_zero] using near1.self_of_nhds }
  refine ⟨b,⟨f,reg,near0,near1,fun _=>rfl⟩,surfaceChartBall_paths_homotopic p hb a b ha (fun t=>?_)⟩
  have mem := (good t t.2).1
  exact ⟨c.map_target (hb mem),(c.right_inv (hb mem)).symm ▸ mem⟩

end TwoAxisHelicoid.Paper
end

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1400000
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem surface_path_homotopic_standard_regular_path {x y : Y} (a : Path x y) :
    ∃ b : Path x y,SurfaceStandardRegularPath b ∧ a.Homotopic b := by
  classical
  have disks (p : Y) : ∃ r : ℝ,0<r ∧ ball (chartAt ℂ p p) r⊆(chartAt ℂ p).target :=
    Metric.mem_nhds_iff.mp ((chartAt ℂ p).open_target.mem_nhds ((chartAt ℂ p).map_source (mem_chart_source ℂ p)))
  choose r pos target using disks
  let U := fun p : Y=>(chartAt ℂ p).source ∩ (chartAt ℂ p) ⁻¹' ball (chartAt ℂ p p) (r p)
  have uo (p : Y) : IsOpen (U p) := (chartAt ℂ p).isOpen_inter_preimage isOpen_ball
  have up (p : Y) : p∈U p := ⟨mem_chart_source ℂ p,mem_ball_self (pos p)⟩
  obtain ⟨m,mz,mon,⟨N,Nend⟩,refineCover⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun p : Y=>(uo p).preimage a.continuous)
    (fun t _=>mem_iUnion.mpr ⟨a t,up (a t)⟩)
  have init (k : ℕ) : ∃ b : Path (a (m 0)) (a (m k)),SurfaceStandardRegularPath b ∧ (a.subpath (m 0) (m k)).Homotopic b := by
    induction k with
    | zero =>
      rw [Path.subpath_self]
      let w := a (m 0)
      apply surfaceChartBall_regular_path_representative w (target w) (Path.refl w)
      intro t
      exact up w
    | succ k ih =>
      obtain ⟨b,sb,hb⟩ := ih
      obtain ⟨p,seg⟩ := refineCover k
      let step := a.subpath (m k) (m (k+1))
      have ins (t : unitInterval) : step t∈U p := by
        have mem : step t∈range step := mem_range_self t
        rw [show range step=a '' Icc (m k) (m (k+1)) from a.range_subpath_of_le _ _ (mon (Nat.le_succ k))] at mem
        obtain ⟨v,hv,eq⟩ := mem
        exact eq ▸ seg hv
      obtain ⟨b',sb',hb'⟩ := surfaceChartBall_regular_path_representative p (target p) step ins
      obtain ⟨v,sv,joined⟩ := surfaceStandardRegularPath_join sb sb'
      exact ⟨v,sv,(Path.Homotopic.subpath_trans_subpath a (m 0) (m k) (m (k+1))).symm.trans ((hb.hcomp hb').trans joined)⟩
  have final := init N
  rw [mz,Nend N le_rfl,Path.subpath_zero_one] at final
  obtain ⟨b,sb,hb⟩ := final
  let b' := b.cast a.source.symm a.target.symm
  refine ⟨b',?_,?_⟩
  · obtain ⟨f,rf,s0,s1,pf⟩ := sb
    exact ⟨f,rf,by simpa only [a.source] using s0,by simpa only [a.target] using s1,pf⟩
  · exact hb.pathCast a.source.symm a.target.symm

/-- For every class of genuine singular H₁, obtain a smooth regular circle in that class
at any chosen base point. Self-intersections are allowed. -/
theorem surfaceSingularH1_representedByRegularSmoothClosedCurve
    {W : Type} [TopologicalSpace W] [ChartedSpace ℂ W] [IsManifold 𝓘(ℂ) ω W] [PathConnectedSpace W]
    (b : W) (c : geometricSingularH1 W) :
    ∃ u : RegularSpinCurve W,u.map 0=b ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ=>u.map (t : OrientationCircle)) ∧ geometricCircleHomologyClass u.map=c := by
  obtain ⟨p,hp⟩ := geometricSingularH1_representedByLoop b c
  obtain ⟨a,⟨f,reg,s0,s1,hf⟩,hom⟩ := surface_path_homotopic_standard_regular_path p
  have sh : Tendsto (fun t : ℝ=>t+1) (𝓝 0) (𝓝 1) := by
    have h : Tendsto (fun t : ℝ=>t+1) (𝓝 0) (𝓝 ((0:ℝ)+1)) := (by fun_prop : Continuous (fun t : ℝ=>t+1)).continuousAt.tendsto
    simpa only [zero_add] using h
  have seam : (fun t : ℝ=>f (t+1))=ᶠ[𝓝 0] f := by
    filter_upwards [sh.eventually s1,s0] with t he hs
    exact (he.trans (congrArg (surfaceStandardGerm b) (by ring : t+1-1=t))).trans hs.symm
  obtain ⟨u,smooth,ue,_⟩ := regular_surface_curve_of_closed_collar f reg seam
  have ev (t : unitInterval) : u.map (t.1 : OrientationCircle)=a t := (ue t t.2).trans (hf t)
  have at0 : u.map 0=b := by simpa using (ev 0).trans a.source
  refine ⟨u,at0,smooth,?_⟩
  calc
    geometricCircleHomologyClass u.map = geometricLoopHomologyClass a := by
      apply (ModuleCat.mono_iff_injective ((geometricSingularComplex W).homologyι 1)).mp inferInstance
      change (geometricSingularComplex W).homologyι 1 (geometricLoopHomologyClass (geometricOrientationCircleLoop u.map))=_
      rw [generalLoopClass_opcycles,generalLoopClass_opcycles]
      exact generalPathEdgeClass_congr_points (fun t=>ev t)
    _ = geometricLoopHomologyClass p := (generalLoopClass_homotopic hom).symm
    _ = c := hp

end TwoAxisHelicoid.Paper
end
