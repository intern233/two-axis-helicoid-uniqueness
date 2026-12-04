import TwoAxisHelicoid.PaperProjectedEmbeddedPathSpeed
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace NNReal

/-- The inward real half-step of an actual lifted logarithmic disk
is a physical Lipschitz path with constant at most its starting
radius, when the projected derivative controls the physical speed. -/
theorem inward_log_disk_has_uniform_physical_path
    (Z:ℂ→E3)(G:C(closedBall (0:ℂ) 1,E3))(P:E3→L[ℝ]ℂ)(p:ℂ)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧ Injective (fderiv ℝ Z w))
    (im:∀z, G z∈range (fun w:complexUnitDisk=>Z (w:ℂ)))
    (proj:∀z,P (G z)=Complex.exp z*p)
    (bound:∀z:closedBall (0:ℂ) 1,∀w∈complexUnitDisk,Z w=G z→∀v:ℂ,
      ‖fderiv ℝ Z w v‖≤2*‖P (fderiv ℝ Z w v)‖):
    let center:closedBall (0:ℂ) 1:=⟨0,by simp⟩
    let finish:closedBall (0:ℂ) 1:=⟨((-1/2:ℝ):ℂ),by rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs];norm_num⟩
    ∃γ:unitInterval→E3,LipschitzWith ‖p‖₊ γ ∧ γ 0=G center ∧ γ 1=G finish ∧ ∀t,γ t∈range (fun z=>G z):=by
  let B(t:ℝ):=max (-1:ℝ) (min t (3/2))
  have cb:Continuous B:=continuous_const.max (continuous_id.min continuous_const)
  have bs(t:ℝ):|-(B t)/2|≤1:=by
    have lo:-1≤B t:=le_max_left _ _
    have hi:B t≤3/2:=max_le (by norm_num) (min_le_right _ _)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  let v(t:ℝ):closedBall (0:ℂ) 1:=⟨((-(B t)/2:ℝ):ℂ),by
    rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs];exact bs _⟩
  have cv:Continuous v:=(Complex.continuous_ofReal.comp (cb.neg.div_const 2)).subtype_mk _
  let Y(t:ℝ):=G (v t)
  have cy:Continuous Y:=G.continuous.comp cv
  have speed(t:ℝ)(ht:t∈Icc (0:ℝ) 1):DifferentiableAt ℝ Y t ∧ ‖deriv Y t‖≤‖p‖:=by
    have germ:P ∘ Y=ᶠ[𝓝 t] (fun s:ℝ=>Real.exp (-s/2) • p):=by
      filter_upwards [lt_mem_nhds (show -1<t by linarith [ht.1]),gt_mem_nhds (show t<3/2 by linarith [ht.2])] with s low high
      have same:B s=s:=by dsimp [B];rw [min_eq_left high.le,max_eq_right low.le]
      change P (G (v s))=_
      rw [proj]
      change Complex.exp (((-(B s)/2:ℝ):ℂ))*p=_
      rw [same,←Complex.ofReal_exp,Complex.real_smul]
    have de:HasDerivAt (fun s:ℝ=>Real.exp (-s/2)) (-(Real.exp (-t/2))/2) t:=by
      have lin:HasDerivAt (fun s:ℝ=> -s/2) (-1/2) t:=((hasDerivAt_id t).neg.div_const 2)
      have dx:HasDerivAt (fun s:ℝ=>Real.exp (-s/2)) (Real.exp (-t/2)*(-1/2)) t:=lin.exp
      convert dx using 1;ring
    have der:HasDerivAt (P ∘ Y) ((-(Real.exp (-t/2))/2) • p) t:= (de.smul_const p).congr_of_eventuallyEq germ
    have sm:ContDiffAt ℝ ∞ (P ∘ Y) t:=by
      apply ContDiffAt.congr_of_eventuallyEq _ germ
      fun_prop
    obtain ⟨ys,bd⟩:=embedded_disk_projected_path_speed Z Y P emb geo cy (fun s=>im (v s)) sm (bound (v t))
    have ex:Real.exp (-t/2)≤1:=Real.exp_le_one_iff.mpr (by linarith [ht.1])
    rw [der.deriv,norm_smul,Real.norm_eq_abs,abs_of_nonpos (by have:=Real.exp_pos (-t/2);linarith)] at bd
    exact ⟨ys.differentiableAt (by simp),bd.trans (by nlinarith [mul_le_mul_of_nonneg_right ex (norm_nonneg p)])⟩
  have lip:LipschitzOnWith ‖p‖₊ Y (Icc (0:ℝ) 1):=(convex_Icc (0:ℝ) 1).lipschitzOnWith_of_nnnorm_deriv_le
    (fun t ht=>(speed t ht).1) (fun t ht=>(speed t ht).2)
  refine ⟨fun t=>Y (t:ℝ),LipschitzWith.of_dist_le_mul (fun s t=>lip.dist_le_mul s s.property t t.property),?_,?_,fun t=>mem_range_self (v (t:ℝ))⟩
  · apply congrArg G;apply Subtype.ext;change ((-(B 0)/2:ℝ):ℂ)=0;norm_num [B]
  · apply congrArg G;apply Subtype.ext;change ((-(B 1)/2:ℝ):ℂ)=((-1/2:ℝ):ℂ);norm_num [B]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.inward_log_disk_has_uniform_physical_path
