import TwoAxisHelicoid.PaperSpinDiagonalCircleLifts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle Manifold Complex SmoothPlanarSpin Metric
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_saddle_diagonal_in_disk {a R:ℝ} (ap:0<a) (small:7*a<R) {r:ℝ} (bound:|r|≤3*a):
    spinSaddleDiagonal r∈ball 0 R := by
  rw [mem_ball,dist_zero_right,spinSaddleDiagonal,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have est:‖(1:ℂ)+I‖≤2:=by have m:=norm_add_le (1:ℂ) I;rw [norm_one,Complex.norm_I] at m;linarith
  calc
    _ ≤ (3*a)*2 := mul_le_mul bound est (norm_nonneg _) (by positivity)
    _ < R := by linarith

theorem spin_resolved_saddle_is_regular_level {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f)
    {h s η a R:ℝ} (positive:0<η) (compact:IsCompact (f ⁻¹' Icc (h-η) (h+η)))
    (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) {p:Y} (pc:p∈c.source) (center:c p=0)
    (disk:c.target=ball 0 R) (ss:s*s=1) (ap:0<a) (small:7*a<R)
    (model:∀x∈c.source,f x=h+s*((c x).re^2-(c x).im^2))
    (regular:∀y,f y∈Icc (h-η) (h+η)→y≠p→spinSurfaceRegularAt f y) (i:Bool) :
    ∃δ:ℝ,0<δ ∧ ∀e∈Ioo 0 δ,∃F:Y→ℝ,ContMDiff Rplane 𝓘(ℝ) ∞ F ∧
      spinSaddleResolvedFiber f h c a e i=F ⁻¹' {h} ∧ (∀x,F x=h→spinSurfaceRegularAt F x) ∧
      ∀r:ℝ,|r|=3*a→F ∘ c.symm =ᶠ[𝓝 (spinSaddleDiagonal r)] (fun z=>h+s*(z.re^2-z.im^2)) := by
  obtain ⟨w,sw,bw,pw,iw,ow⟩:=spin_actual_saddle_weight c disk ap small pc center i
  have height:f p=h:=by simpa only [center,zero_re,zero_im,sub_self,mul_zero,add_zero] using model p pc
  obtain ⟨d,dp,reg⟩:=spin_small_localized_level_regular sf sw bw positive compact height pw regular
  have sn:s≠0:=fun eq=>by rw [eq,zero_mul] at ss;exact zero_ne_one ss
  have as1:|s|=1:=by
    have both: (s-1)*(s+1)=0:=by nlinarith
    rcases mul_eq_zero.mp both with z|z
    · rw [show s=1 by linarith,abs_one]
    · rw [show s= -1 by linarith,abs_neg,abs_one]
  refine ⟨min d (a^2),lt_min dp (sq_pos_of_pos ap),?_⟩
  intro e he
  obtain ⟨ed,ea⟩:=lt_min_iff.mp he.2
  let l:=if i then s*e else -(s*e)
  have al:|l|=e:=by cases i <;> simp [l,abs_mul,as1,abs_of_pos he.1]
  have ln:l≠0:=fun eq=>he.1.ne' (by rw [←al,eq,abs_zero])
  let F (x:Y):=f x-w x*l
  refine ⟨F,sf.sub (sw.mul contMDiff_const),?_,fun x ex=>reg l ln (al ▸ ed) x (by change f x-w x*l=h at ex;linarith),?_⟩
  · ext x
    change _ ↔ f x-w x*l=h
    rw [sub_eq_iff_eq_add]
    by_cases xs:x∈c.source
    · simp only [spinSaddleResolvedFiber,mem_ofPred_eq,xs,not_true_eq_false,false_and,false_or,true_and]
      rw [model x xs,iw x xs,add_right_inj]
      cases i
      · rw [ite_eq_right (by decide : ¬false=true),←spinSaddleGraph_level ap he.1 ea.le]
        change _ ↔ s*((c x).re^2-(c x).im^2)=((spinSaddleBump a (c x).re)*(spinSaddleBump (3*a) (c x).im))*(-(s*e))
        rw [show s*((c x).re^2-(c x).im^2)=(-s)*((c x).im^2-(c x).re^2) by ring,
          show (spinSaddleBump a (c x).re*spinSaddleBump (3*a) (c x).im)*(-(s*e))=(-s)*(e*(spinSaddleBump a (c x).re*spinSaddleBump (3*a) (c x).im)) by ring]
        exact (mul_right_inj' (neg_ne_zero.mpr sn)).symm
      · rw [ite_eq_left rfl,←spinSaddleGraph_level ap he.1 ea.le]
        change _ ↔ s*((c x).re^2-(c x).im^2)=((spinSaddleBump a (c x).im)*(spinSaddleBump (3*a) (c x).re))*(s*e)
        rw [show (spinSaddleBump a (c x).im*spinSaddleBump (3*a) (c x).re)*(s*e)=s*(e*(spinSaddleBump a (c x).im*spinSaddleBump (3*a) (c x).re)) by ring]
        exact (mul_right_inj' sn).symm
    · simp [spinSaddleResolvedFiber,xs,ow x xs]
  · intro r er
    have rt:spinSaddleDiagonal r∈c.target:=disk ▸ spin_saddle_diagonal_in_disk ap small er.le
    obtain ⟨_,_,rx,ry⟩:=spin_saddle_diagonal_jet r
    have hx:2*a< |(spinSaddleDiagonal r).re|:=by rw [rx,er];linarith
    have hy:2*a< |(spinSaddleDiagonal r).im|:=by rw [ry,er];linarith
    filter_upwards [c.open_target.mem_nhds rt,(Complex.continuous_re.abs.continuousAt) (Ioi_mem_nhds hx),
      (Complex.continuous_im.abs.continuousAt) (Ioi_mem_nhds hy)] with z zt zx zy
    change f (c.symm z)-w (c.symm z)*l=_
    have zs:c.symm z∈c.source:=c.map_target zt
    have zi:c (c.symm z)=z:=c.right_inv zt
    rw [model (c.symm z) zs,iw (c.symm z) zs,zi]
    cases i <;> simp [spinSaddlePlaneWeight,spinSaddleBump_zero ap (le_of_lt zx),spinSaddleBump_zero ap (le_of_lt zy)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_resolved_saddle_is_regular_level
