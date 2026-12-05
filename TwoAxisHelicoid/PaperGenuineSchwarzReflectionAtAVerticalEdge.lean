import TwoAxisHelicoid.PaperMoreraAcrossAVerticalSegment
import Mathlib.Analysis.Calculus.Deriv.Star
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ComplexConjugate

/-- Schwarz reflection on a straight imaginary boundary is constructed
from the two genuine holomorphic sides and Morera across the seam. -/
theorem analytic_reflection_of_a_pure_imaginary_trace {f:ℂ→ℂ}{D:ℝ}(dp:0<D)
    (cont:ContinuousOn f (ball 0 D))(diff:∀z∈ball 0 D,0<z.re→DifferentiableAt ℂ f z)
    (trace:∀z∈ball 0 D,z.re=0 → (f z).re=0):
    ∃F:ℂ→ℂ,AnalyticAt ℂ F 0 ∧ (∀z:ℂ,0≤z.re→F z=f z) ∧
      (∀z∈ball 0 D,F (-conj z)= -conj (F z)):=by
  let S:=ball (0:ℂ) D
  let m:=fun z:ℂ=> -conj z
  have cm:Continuous m:=Complex.continuous_conj.neg
  have im(z:ℂ):m (m z)=z:=by simp [m]
  have mm:MapsTo m S S:=by intro z hz;simpa [S,m,mem_ball_zero_iff] using hz
  have pure(z:ℂ)(h:z.re=0):m z=z:=by apply Complex.ext <;> simp [m,h]
  let F:=fun z:ℂ=>if 0≤z.re then f z else m (f (m z))
  have mirror(z:ℂ)(hz:z∈S)(h:z.re=0):f z=m (f (m z)):=by rw [pure z h,pure _ (trace z hz h)]
  have cf:ContinuousOn F S:=by
    apply ContinuousOn.if
    · intro z hz
      apply mirror z hz.1
      have fr:=hz.2
      have zero:=frontier_le_subset_eq (f:=fun _:ℂ=>(0:ℝ)) (g:=fun t:ℂ=>t.re) continuous_const Complex.continuous_re fr
      exact zero.symm
    · exact cont.mono inter_subset_left
    · exact (cm.comp_continuousOn (cont.comp cm.continuousOn mm)).mono inter_subset_left
  have df:DifferentiableOn ℂ F S:=by
    apply holomorphic_across_a_vertical_seam_of_continuous_matching isOpen_ball cf
    intro z hz nz
    rcases lt_or_gt_of_ne nz with neg|pos
    · have h:= (diff (m z) (mm hz) (by simp [m];linarith)).hasDerivAt.star_conj
      have der : DifferentiableAt ℂ (fun v:ℂ=>m (f (m v))) z:=by
        have zc:conj (m z)= -z:=by simp [m]
        rw [zc] at h
        exact (h.differentiableAt.comp z (differentiableAt_id.neg)).neg
      exact der.congr_of_eventuallyEq (by filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds (gt_mem_nhds neg)] with t ht;change t.re<0 at ht;simp [F,not_le.mpr ht])
    · exact (diff z hz pos).congr_of_eventuallyEq (by filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds pos)] with t ht;change 0<t.re at ht;simp [F,ht.le])
  refine ⟨F,df.analyticAt (isOpen_ball.mem_nhds (mem_ball_self dp)),fun z hz=>by simp [F,hz],?_⟩
  intro z hz
  change F (m z)=m (F z)
  rcases lt_trichotomy z.re 0 with neg|zero|pos
  · have ins:0≤(m z).re:=by simp [m];linarith
    simp [F,ins,not_le.mpr neg,im]
  · rw [pure z zero];simp [F,zero.ge,pure _ (trace z hz zero)]
  · have out:¬0≤(m z).re:=by simp [m];linarith
    simp [F,out,pos.le,im]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.analytic_reflection_of_a_pure_imaginary_trace
