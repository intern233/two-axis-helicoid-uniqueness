import Mathlib.Analysis.Complex.HasPrimitives
import TwoAxisHelicoid.PaperOnAnyActualShallowCartesianMinimalGraphDiskTheTrueGaussDerivativeInItsDominantHorizontalCoordinateIsBoundedLinearlyByItsSlopeSupremumDividedByThePhysicalRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology MeasureTheory
open scoped Topology Interval ContDiff
private theorem rect_mem {z w:ℂ}{x y:ℝ}(hx:x∈uIcc z.re w.re)(hy:y∈uIcc z.im w.im):((x:ℂ)+(y:ℂ)*I)∈Rectangle z w:=by
  simpa only [←Complex.mk_eq_add_mul_I] using (show (⟨x,y⟩:ℂ)∈Rectangle z w from ⟨hx,hy⟩)
private theorem compact_rect(z w:ℂ):IsCompact (Rectangle z w):=by
  have eq:Rectangle z w=Complex.equivRealProdCLM.symm '' ((uIcc z.re w.re) ×ˢ (uIcc z.im w.im)):=by
    ext v;constructor
    · intro hv;exact ⟨(v.re,v.im),hv,rfl⟩
    · rintro ⟨p,hp,rfl⟩;exact hp
  rw [eq]
  exact (isCompact_uIcc.prod isCompact_uIcc).image Complex.equivRealProdCLM.symm.continuous

/-- Green's identity estimates the integral around every rectangle directly
from the true Cauchy--Riemann error; corner order and degeneracy are unrestricted. -/
theorem the_rectangle_boundary_integral_of_a_physical_gauss_field_is_bounded_by_the_area_times_its_cauchy_riemann_error
    (f:ℂ→ℂ)(z w:ℂ){e:ℝ}(smooth:∀v∈Rectangle z w,ContDiffAt ℝ 1 f v)
    (small:∀v∈Rectangle z w,‖I*fderiv ℝ f v 1-fderiv ℝ f v I‖≤e):
    ‖wedgeIntegral z w f+wedgeIntegral w z f‖≤e*|w.im-z.im| * |w.re-z.re|:=by
  have df:DifferentiableOn ℝ f (Rectangle z w):=fun v hv=>((smooth v hv).differentiableAt one_ne_zero).differentiableWithinAt
  have cont(v:ℂ)(hv:v∈Rectangle z w)(j:ℂ):ContinuousAt (fun q:ℂ=>fderiv ℝ f q j) v:=
    (ContinuousLinearMap.apply ℝ ℂ j).continuous.continuousAt.comp ((smooth _ hv).continuousAt_fderiv one_ne_zero)
  have c:ContinuousOn (fun q=>I • fderiv ℝ f q 1-fderiv ℝ f q I) (Rectangle z w):=fun v hv=>(((continuousAt_const (y:=I)).smul (cont v hv 1)).sub (cont v hv I)).continuousWithinAt
  rw [wedgeIntegral_add_wedgeIntegral_eq,integral_boundary_rect_of_differentiableOn_real f z w df (c.integrableOn_compact (compact_rect z w))]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  exact small _ (rect_mem (uIoc_subset_uIcc hx) (uIoc_subset_uIcc hy))

private theorem wedge_diff_bound (f g:ℂ→ℂ)(z w:ℂ){c:ℝ}(cf:ContinuousOn f (Rectangle z w))(cg:ContinuousOn g (Rectangle z w))
    (dist:∀v∈Rectangle z w,‖f v-g v‖≤c):
    ‖wedgeIntegral z w f-wedgeIntegral z w g‖≤c*(|w.re-z.re|+|w.im-z.im|):=by
  let X:=fun x:ℝ=>(x:ℂ)+(z.im:ℂ)*I
  let Y:=fun y:ℝ=>(w.re:ℂ)+(y:ℂ)*I
  have xmem(x:ℝ)(hx:x∈uIcc z.re w.re):X x∈Rectangle z w:=rect_mem hx left_mem_uIcc
  have ymem(y:ℝ)(hy:y∈uIcc z.im w.im):Y y∈Rectangle z w:=rect_mem right_mem_uIcc hy
  have cx:Continuous X:=by dsimp [X];fun_prop
  have cy:Continuous Y:=by dsimp [Y];fun_prop
  have ix(h:ℂ→ℂ)(ch:ContinuousOn h (Rectangle z w)):IntervalIntegrable (h∘X) volume z.re w.re:=(ch.comp cx.continuousOn xmem).intervalIntegrable
  have iy(h:ℂ→ℂ)(ch:ContinuousOn h (Rectangle z w)):IntervalIntegrable (h∘Y) volume z.im w.im:=(ch.comp cy.continuousOn ymem).intervalIntegrable
  have eq:wedgeIntegral z w f-wedgeIntegral z w g=(∫x in z.re..w.re,f (X x)-g (X x))+I • (∫y in z.im..w.im,f (Y y)-g (Y y)):=by
    rw [intervalIntegral.integral_sub (f:=fun x=>f (X x)) (g:=fun x=>g (X x)) (ix f cf) (ix g cg),intervalIntegral.integral_sub (f:=fun y=>f (Y y)) (g:=fun y=>g (Y y)) (iy f cf) (iy g cg)]
    simp only [wedgeIntegral,X,Y,smul_sub];abel
  rw [eq]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_I,one_mul,mul_add]
  exact add_le_add (intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx=>dist _ (xmem _ (uIoc_subset_uIcc hx))))
    (intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy=>dist _ (ymem _ (uIoc_subset_uIcc hy))))

theorem local_uniform_limits_of_real_smooth_gauss_fields_with_vanishing_compact_cauchy_riemann_errors_are_holomorphic
    {ι:Type*}{l:Filter ι}[l.NeBot]{U:Set ℂ}(op:IsOpen U)(f:ι→ℂ→ℂ)(g:ℂ→ℂ)
    (cg:ContinuousOn g U)
    (limit:∀K:Set ℂ,IsCompact K→K⊆U→∀ε>0,∀ᶠ i in l,∀z∈K,‖f i z-g z‖≤ε)
    (control:∀K:Set ℂ,IsCompact K→K⊆U→∀ε>0,∀ᶠ i in l,∀z∈K,ContDiffAt ℝ 1 (f i) z ∧ ‖I*fderiv ℝ (f i) z 1-fderiv ℝ (f i) z I‖≤ε):
    DifferentiableOn ℂ g U:=by
  apply (isConservativeOn_and_continuousOn_iff_isDifferentiableOn op).mp
  refine ⟨?_,cg⟩
  intro z w sub
  let K:=Rectangle z w
  have sym:Rectangle w z=K:=by simp only [K,Rectangle,uIcc_comm w.re z.re,uIcc_comm w.im z.im]
  let a:=|w.re-z.re|
  let b:=|w.im-z.im|
  let L:=1+2*(a+b)+a*b
  have lp:0<L:=by dsimp [L,a,b];positivity
  have cost:∀ε>0,‖wedgeIntegral z w g+wedgeIntegral w z g‖≤ε:=by
    intro ε ep
    let t:=ε/L
    have tp:0<t:=div_pos ep lp
    obtain ⟨i,near,good⟩:=((limit K (compact_rect z w) sub t tp).and (control K (compact_rect z w) sub t tp)).exists
    have cf:ContinuousOn (f i) K:=fun v hv=>(good v hv).1.continuousAt.continuousWithinAt
    have est:=the_rectangle_boundary_integral_of_a_physical_gauss_field_is_bounded_by_the_area_times_its_cauchy_riemann_error (f i) z w (fun v hv=>(good v hv).1) (fun v hv=>(good v hv).2)
    have ca:=wedge_diff_bound (f i) g z w cf (cg.mono sub) near
    have cb:=wedge_diff_bound (f i) g w z (sym ▸ cf) (sym ▸ cg.mono sub) (sym ▸ near)
    rw [abs_sub_comm z.re w.re,abs_sub_comm z.im w.im] at cb
    have h:=norm_sub_norm_le (wedgeIntegral z w g+wedgeIntegral w z g) (wedgeIntegral z w (f i)+wedgeIntegral w z (f i))
    rw [show (wedgeIntegral z w g+wedgeIntegral w z g)-(wedgeIntegral z w (f i)+wedgeIntegral w z (f i))=(wedgeIntegral z w g-wedgeIntegral z w (f i))+(wedgeIntegral w z g-wedgeIntegral w z (f i)) by abel] at h
    have j:=norm_add_le (wedgeIntegral z w g-wedgeIntegral z w (f i)) (wedgeIntegral w z g-wedgeIntegral w z (f i))
    rw [norm_sub_rev (wedgeIntegral z w g),norm_sub_rev (wedgeIntegral w z g)] at j
    have eq:t*L=ε:=div_mul_cancel₀ _ lp.ne'
    dsimp [L,a,b] at eq
    nlinarith only [h,j,ca,cb,est,eq,tp]
  apply eq_neg_of_add_eq_zero_left
  exact norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add (fun ε ep=>by simpa only [zero_add] using cost ε ep)) (norm_nonneg _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.local_uniform_limits_of_real_smooth_gauss_fields_with_vanishing_compact_cauchy_riemann_errors_are_holomorphic
