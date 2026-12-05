import TwoAxisHelicoid.PaperNoNonzeroCentralSingularFromWholeComponentHeights
import TwoAxisHelicoid.PaperOneSidedCentralScaleRawBlowdownAtlas
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

/-- The entire singular locus is confined in a genuine downward cone.
The full central plane away from its unique singular point is a single
regular leaf of the same atlas. -/
theorem OneSidedCentralRawBlowdown.singular_cone_and_entire_punctured_central_leaf
    {s:PaperSurface}{a:ℕ→ℝ}{n:E3}(B:OneSidedCentralRawBlowdown s a n)(shr:Tendsto a atTop (𝓝 0)):
    (∃σ>0,∀z∈B.P,inner ℝ z n≤ -σ*‖z‖) ∧
    B.P∩{z:E3|inner ℝ z n=0}={0} ∧
    ∀x:E3,x≠0→inner ℝ x n=0→x∈B.L\B.P ∧ B.atlas.leaf x={y:E3|inner ℝ y n=0}\{0}:=by
  have un:‖n‖=1:=B.flat.1
  obtain ⟨κ,kp,bd⟩:=component_positive_height_collapse_excludes_nonzero_central_blowup s a B.atlas.positive shr un B.positiveHeightCollapse
  have far(z:E3)(pin:z∈B.P)(w:E3)(wn:w≠0)(w0:inner ℝ w n=0):κ*‖w‖≤dist z w:=by
    by_contra! near
    let U:=ball w (κ*‖w‖)
    obtain ⟨i,control,q,small,large⟩:=((bd w wn w0).and (B.singular z pin U (isOpen_ball.mem_nhds near) (‖w‖/16)⁻¹)).exists
    exact large.not_ge (control q small)
  let σ:=κ/(1+κ)
  have sp:0<σ:=div_pos kp (by linarith)
  have cone(z:E3)(pin:z∈B.P):inner ℝ z n≤ -σ*‖z‖:=by
    let h:=inner ℝ z n
    let w:=z-h • n
    have wz:inner ℝ w n=0:=by
      dsimp [w,h];rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,un,one_pow,mul_one,sub_self]
    have sign:h≤0:=B.negative z pin
    have distW:dist z w= -h:=by rw [dist_eq_norm,show z-w=h • n from sub_sub_cancel _ _,norm_smul,Real.norm_eq_abs,abs_of_nonpos sign,un,mul_one]
    have sep:κ*‖w‖≤ -h:=by
      by_cases zz:w=0
      · rw [zz,norm_zero,mul_zero];linarith
      · exact (far z pin w zz wz).trans_eq distW
    have tri:=dist_triangle z w 0
    rw [dist_zero_right,dist_zero_right,distW] at tri
    have res:κ*‖z‖≤(-h)*(1+κ):=by nlinarith only [mul_le_mul_of_nonneg_left tri kp.le,sep]
    have div:κ*‖z‖/(1+κ)≤ -h:=(div_le_iff₀ (by linarith : 0<1+κ)).mpr res
    have id:σ*‖z‖=κ*‖z‖/(1+κ):=by dsimp [σ];ring
    change h≤ -σ*‖z‖
    rw [neg_mul,id];linarith
  have slice:B.P∩{z:E3|inner ℝ z n=0}={0}:=by
    ext z
    constructor
    · rintro ⟨pin,hz⟩
      have yes:=cone z pin
      rw [show inner ℝ z n=0 from hz,neg_mul] at yes
      exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right (by linarith only [yes]) sp)
    · rintro rfl
      exact ⟨B.origin,inner_zero_left _⟩
  refine ⟨⟨σ,sp,cone⟩,slice,?_⟩
  intro x nz zero
  have away:x∉B.P:=fun pin=>nz ((Set.ext_iff.mp slice x).mp ⟨pin,zero⟩)
  have xr:x∈B.L\B.P:=⟨B.flat.2.1 zero,away⟩
  refine ⟨xr,?_⟩
  have cnt:(B.P ∩ {y:E3|inner ℝ y n=inner ℝ x n}).Countable:=by rw [zero,slice];exact countable_singleton 0
  have pl:=raw_single_flat_leaf_fills_plane_of_preconnected B.finer B.atlas B.regular B.hits B.outside xr un
    (B.flat.2.2.2 x xr zero) (isPathConnected_plane_sdiff_of_countable_slice un cnt).isConnected.isPreconnected
  rw [pl,zero]
  ext z
  constructor
  · rintro ⟨zh,diff⟩
    refine ⟨zh,?_⟩
    rintro rfl;exact diff B.origin
  · rintro ⟨zh,diff⟩
    exact ⟨zh,fun pin=>diff ((Set.ext_iff.mp slice z).mp ⟨pin,zh⟩)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.OneSidedCentralRawBlowdown.singular_cone_and_entire_punctured_central_leaf
