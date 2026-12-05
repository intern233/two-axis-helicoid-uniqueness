import TwoAxisHelicoid.PaperDiagonalOuterScalesRemoveUnitHeightCutoff
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped RealInnerProductSpace
/-- The finite-scale signed estimates pass to every noncentral material
sample along every further filter on the same genuine outer rescalings. -/
theorem diagonal_signed_windows_control_all_limit_samples_on_both_open_halfspaces
    {Q:Type*}(X:Q→E3)(d:Q→ℂ){r:ℝ}(rp:0<r)(u:RoundEndIdealCircle r)
    (g:RoundEndIdealCircle r→ℝ)(ct:Continuous g)(m:E3)(b:ℕ→ℝ)
    (test:∀n:ℕ,∀q:Q,‖b n • X q‖≤(n:ℝ)+1 →
        (1/((n:ℝ)+1)≤ inner ℝ (b n • X q) m → -(1/((n:ℝ)+1))<g (roundMaterialDirection rp u (d q))) ∧
        (inner ℝ (b n • X q) m≤ -(1/((n:ℝ)+1)) → g (roundMaterialDirection rp u (d q))<1/((n:ℝ)+1)))
    (l:Filter ℕ)[l.NeBot](finer:l≤atTop){x:E3}{w:RoundEndIdealCircle r}
    (hw:(w:ℂ)∈materialLimitFiber l (fun i q=>b i • X q) d x):
    (0< inner ℝ x m → 0≤g w) ∧ (inner ℝ x m<0 → g w≤0):=by
  obtain ⟨q,sp,wa⟩:=hw
  let Y(n:ℕ):=b n • X (q n)
  let h(n:ℕ):=inner ℝ (Y n) m
  let G(n:ℕ):=g (roundMaterialDirection rp u (d (q n)))
  let e(n:ℕ):ℝ:=1/((n:ℝ)+1)
  have er:Tendsto e l (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat.mono_left finer
  have eh:Tendsto h l (𝓝 (inner ℝ x m)):=sp.inner tendsto_const_nhds
  obtain ⟨continuous,val⟩:=round_material_direction_continuous_at_ideal_point rp u w
  have eg:Tendsto G l (𝓝 (g w)):=by
    have lim:=ct.continuousAt.tendsto.comp (continuous.tendsto.comp wa)
    rw [val] at lim;exact lim
  have large:∀ᶠ i in l,‖Y i‖≤(i:ℝ)+1:=by
    have a:=sp.norm.eventually_lt_const (by linarith:‖x‖<‖x‖+1)
    have z:∀ᶠ i:ℕ in atTop,‖x‖≤(i:ℝ):=tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [a,finer z] with i hi big
    dsimp [Y];linarith
  constructor
  · intro positive
    have small:∀ᶠ i in l,e i<h i:=er.eventually_lt eh positive
    have ev:∀ᶠ i in l,-e i≤G i:=by filter_upwards [large,small] with i bi si;exact ((test i (q i) bi).1 si.le).le
    have res:=le_of_tendsto_of_tendsto er.neg eg ev
    simpa only [neg_zero] using res
  · intro negative
    have eh':Tendsto (fun n=> -e n) l (𝓝 0):=by simpa only [neg_zero] using er.neg
    have small:∀ᶠ i in l,h i< -e i:=eh.eventually_lt eh' negative
    have ev:∀ᶠ i in l,G i≤e i:=by filter_upwards [large,small] with i bi si;exact ((test i (q i) bi).2 si.le).le
    exact le_of_tendsto_of_tendsto eg er ev
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.diagonal_signed_windows_control_all_limit_samples_on_both_open_halfspaces
