import TwoAxisHelicoid.PaperACartesianDiskInAnyCentralAngleOfAnActualSpiralStripHasAQuantifiedContinuousPolarInverse
import TwoAxisHelicoid.PaperTheTrueInterleavedOriginalMacroscopicSheetsHaveSharpSmallVerticalSeparationOnEachCompleteTurn
import TwoAxisHelicoid.TwoAxisSingularLimitLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold

/-- On the actual second material sheet, every central angle and every
radius between twice the microscopic inner scale and one third of the
macroscopic radius inherit a quantitative small slope. The only input
slope is that of the first sheet. -/
theorem the_whole_central_band_of_the_oppositely_oriented_actual_second_sheet_has_small_cartesian_slope
    {s:PaperSurface}{ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {a:ℝ}(ap:0<a){q:s.carrier}{ℓ L σ:ℝ}{n:ℕ}
    (lp:0<ℓ)(turns:1≤n)(sp:0<σ)(small:102400*σ≤1)
    (P:OppositelyOrientedOriginalInterleavingSheets s ν a q ℓ L n σ)
    {r φ:ℝ}(inner:2*ℓ≤r)(outer:3*r≤L)
    (direction:P.first.α+Real.pi≤φ ∧ φ≤P.first.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi) :
    let z:ℂ:=(r:ℂ)*Complex.exp ((φ:ℂ)*I)
    let u:=P.secondHeight ∘ centralMaterialPolarInverse φ
    ContDiffAt ℝ ∞ u z ∧ MinimalGraphEquation u z ∧ ∀v:ℂ,|fderiv ℝ u z v|≤(102400*σ)*‖v‖ := by
  intro z u
  let xy:=centralMaterialPolarInverse φ
  let D:=ball z (r/4)
  have rp:0<r:=by linarith
  have lL:ℓ<L:=by linarith
  obtain ⟨ctr,cc,inv,quant⟩:=a_cartesian_disk_about_a_central_original_spiral_ray_has_a_quantified_continuous_polar_inverse φ rp
  change ∀w∈D,3*r/4<(xy w).1 ∧ (xy w).1<5*r/4 ∧ |(xy w).2-φ|<Real.pi/2 at quant
  have cin:z∈D:=mem_ball_self (by positivity)
  have radial(w:ℂ)(hw:w∈D):ℓ≤(xy w).1:=by linarith only [(quant w hw).1,inner,lp]
  have inside(w:ℂ)(hw:w∈D):xy w∈otherHalfBandStrip ((3/4:ℝ)*ℓ) ((7/12:ℝ)*L)
      (P.first.α+Real.pi/2) (P.first.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2):=by
    obtain ⟨_,endR,ang⟩:=quant w hw
    exact ⟨⟨by linarith only [radial w hw,lp],by linarith only [endR,outer,rp]⟩,
      ⟨by linarith only [(abs_lt.mp ang).1,direction.1],by linarith only [(abs_lt.mp ang).2,direction.2]⟩⟩
  have reg:=the_second_oppositely_oriented_original_sheet_is_a_classical_minimal_graph_in_each_cartesian_polar_chart normal ap P isOpen_ball cc inside (fun w _=>inv w)
  let W:=fun w:ℂ=>(Real.log (xy w).1:ℂ)+((xy w).2:ℂ)*I
  have Wlog(w:ℂ):localBranchLog φ w=W w:=by
    have en:‖Complex.exp (-((φ:ℂ)*I))‖=1:=by
      rw [show -((φ:ℂ)*I)=((-φ:ℝ):ℂ)*I by push_cast;ring,Complex.norm_exp_ofReal_mul_I]
    apply Complex.ext
    · simp only [W,xy,centralMaterialPolarInverse,localBranchLog,Complex.add_re,Complex.log_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,Complex.ofReal_re,norm_mul,en,mul_one]
    · simp only [W,xy,centralMaterialPolarInverse,localBranchLog,Complex.add_im,Complex.log_im,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,neg_mul,add_comm]
  have region(w:ℂ)(hw:w∈D):localBranchLog φ w ∈ almostFlatLogRegion (ℓ/4) L P.first.α n:=by
    rw [Wlog]
    have rin:ℓ/4<(xy w).1:=by linarith only [lp,radial w hw]
    have rout:(xy w).1<L:=by linarith only [(quant w hw).2.1,rp,outer]
    have hdir:= (inside w hw).2
    change (xy w).2∈Ioo _ _ at hdir
    have nsub:((n-1:ℕ):ℝ)≤n:=by exact_mod_cast Nat.sub_le n 1
    have nd:=mul_le_mul_of_nonneg_left nsub (by positivity:0≤2*Real.pi)
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [W,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,Complex.add_im,Complex.mul_I_im,zero_add]
    · exact Real.log_lt_log (by positivity) rin
    · exact Real.log_lt_log (lp.trans_le (radial w hw)) rout
    · linarith only [hdir.1,Real.pi_pos]
    · linarith only [hdir.2,nd,Real.pi_pos]
  have zn:‖z‖=r:=by simp only [z,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  have nz:z≠0:=norm_pos_iff.mp (zn ▸ rp)
  have eq:Complex.exp ((φ:ℂ)*I)=z/(‖z‖:ℂ):=by
    rw [zn,eq_div_iff (Complex.ofReal_ne_zero.mpr rp.ne')];exact mul_comm _ _
  have lip:= (almostFlatMultigraph_local_branch_lipschitz sp.le P.first.graph nz (by rw [zn];linarith:2*(r/4)≤‖z‖) eq region).2.2
  have gap(w:ℂ)(hw:w∈D): |P.first.u (W w)-u w|≤2*Real.pi*(σ*(xy w).1):=
    (the_primary_and_interleaving_actual_heights_are_close_and_uniformly_near_the_true_curvature_center lp lL turns sp.le P (inside w hw).1 (radial w hw) (inside w hw).2).1
  have osc(w:ℂ)(hw:w∈ball z (r/4/2)):|u w-u z|<25*σ*r:=by
    have inD:w∈D:=ball_subset_ball (by linarith:r/4/2≤r/4) hw
    have md:=lip w inD z cin
    change |P.first.u (localBranchLog φ w)-P.first.u (localBranchLog φ z)|≤σ*dist w z at md
    rw [Wlog,Wlog] at md
    have triangle:=abs_sub_le (u w) (P.first.u (W w)) (u z)
    have tri₂:=abs_sub_le (P.first.u (W w)) (P.first.u (W z)) (u z)
    rw [abs_sub_comm (u w) (P.first.u (W w))] at triangle
    have p4:2*Real.pi≤8:=by linarith only [Real.pi_lt_four]
    have upw:2*Real.pi*(σ*(xy w).1)≤8*(σ*(5*r/4)):=mul_le_mul p4 (mul_le_mul_of_nonneg_left (quant w inD).2.1.le sp.le)
      (mul_nonneg sp.le (lp.trans_le (radial w inD)).le) (by norm_num)
    have upz:2*Real.pi*(σ*(xy z).1)≤8*(σ*r):=by
      change xy z=(r,φ) at ctr
      rw [ctr];exact mul_le_mul_of_nonneg_right p4 (mul_nonneg sp.le rp.le)
    have hw':dist w z<r/4:=mem_ball.mp inD
    have ud:=mul_le_mul_of_nonneg_left hw'.le sp.le
    nlinarith only [triangle,tri₂,md,gap w inD,gap z cin,upw,upz,ud,mul_pos sp rp]
  have Dp:0<r/4:=by positivity
  have bnd:=every_minimal_graph_with_small_relative_height_oscillation_on_a_disk_has_small_cartesian_slope_at_the_center
    (a:=z) (R:=r/4) (H:=25*σ*r) Dp (by positivity)
    (by nlinarith only [mul_le_mul_of_nonneg_right small rp.le])
    (fun w hw=>(reg w hw).1) (fun w hw=>(reg w hw).2) osc
  have fac:1024*(25*σ*r)/(r/4)=102400*σ:=by field_simp;ring
  exact ⟨(reg z cin).1,(reg z cin).2,fun v=>by simpa only [fac] using bnd v⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_whole_central_band_of_the_oppositely_oriented_actual_second_sheet_has_small_cartesian_slope
