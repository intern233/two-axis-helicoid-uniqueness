import TwoAxisHelicoid.PaperOriginalArcSimultaneouslyHasNonEquatorialRaysAndTiltedNormals
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Simultaneous cofinal samples on every ideal neighborhood give a
dense set of individual boundary labels with a non-equatorial spatial
limit and a genuinely tilted normal limit along the same original points. -/
theorem cofinal_arc_excursions_give_joint_ideal_spatial_and_normal_limits
    {Y:Type*} {r:ℝ} (X:Y→E3) (D:Y→ℂ) (N:E3→E3) (m:E3) (U:Set Y)
    (unit:∀p:Y,‖N (X p)‖=1) (outside:∀p∈U,r<‖D p‖)
    (excursions:∀u:ℂ,‖u‖=r → ∀V∈𝓝 u, ∃η>0,∃δ>0,∀B t:ℝ,r<t →
      ∃q∈U,D q∈V ∧ ‖D q‖<t ∧ B<‖X q‖ ∧ η≤‖N (X q)-m‖ ∧ η≤‖N (X q)+m‖ ∧ δ≤|inner ℝ (‖X q‖⁻¹ • X q) m|) :
    ∀u:ℂ,‖u‖=r → ∀V∈𝓝 u,∃w∈V,‖w‖=r ∧ ∃v b:E3,‖v‖=1 ∧ ‖b‖=1 ∧
      inner ℝ v m≠0 ∧ b≠m ∧ b≠ -m ∧ ∃q:ℕ→Y,(∀i,q i∈U) ∧
      Tendsto (D ∘ q) atTop (𝓝 w) ∧ Tendsto (fun i=>‖X (q i)‖) atTop atTop ∧
      Tendsto (fun i=>‖X (q i)‖⁻¹ • X (q i)) atTop (𝓝 v) ∧ Tendsto (fun i=>N (X (q i))) atTop (𝓝 b) := by
  intro u hu V nv
  obtain ⟨ρ,rp,ballV⟩:=Metric.mem_nhds_iff.mp nv
  obtain ⟨η,ep,δ,dp,rows⟩:=excursions u hu (ball u (ρ/2)) (ball_mem_nhds u (half_pos rp))
  let t:=fun i:ℕ=>1/((i:ℝ)+1)
  have tp(i:ℕ):0<t i:=by dsimp [t];positivity
  choose p inU ang thin far plus minus latitude using fun i:ℕ=>rows ((i:ℝ)+1) (r+t i) (lt_add_of_pos_right _ (tp i))
  let v:=fun i:ℕ=>‖X (p i)‖⁻¹ • X (p i)
  have pos(i:ℕ):0<‖X (p i)‖:=lt_trans (by positivity : 0<(i:ℝ)+1) (far i)
  have vn(i:ℕ):‖v i‖=1:=by simp only [v,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (pos i).le),inv_mul_cancel₀ (pos i).ne']
  let F:=fun i:ℕ=>(D (p i),v i,N (X (p i)))
  have cmp:=(isCompact_closedBall u (ρ/2)).prod ((isCompact_sphere (0:E3) 1).prod (isCompact_sphere (0:E3) 1))
  have inside(i:ℕ):F i∈closedBall u (ρ/2) ×ˢ (sphere (0:E3) 1 ×ˢ sphere (0:E3) 1):=
    ⟨ball_subset_closedBall (ang i),mem_sphere_zero_iff_norm.mpr (vn i),mem_sphere_zero_iff_norm.mpr (unit _)⟩
  obtain ⟨⟨w,z,b⟩,limK,φ,inc,lim⟩:=cmp.tendsto_subseq inside
  have dw:Tendsto (fun i=>D (p (φ i))) atTop (𝓝 w):=continuous_fst.continuousAt.tendsto.comp lim
  have dz:Tendsto (fun i=>v (φ i)) atTop (𝓝 z):=(continuous_fst.comp continuous_snd).continuousAt.tendsto.comp lim
  have db:Tendsto (fun i=>N (X (p (φ i)))) atTop (𝓝 b):=(continuous_snd.comp continuous_snd).continuousAt.tendsto.comp lim
  have seq:Tendsto (fun i=>‖X (p i)‖) atTop atTop:=tendsto_atTop_mono (fun i=>(by linarith [far i]: (i:ℝ)≤‖X (p i)‖)) tendsto_natCast_atTop_atTop
  have tlim:Tendsto t atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have rad:Tendsto (fun i=>‖D (p i)‖) atTop (𝓝 r):=by
    have add:Tendsto (fun i=>r+t i) atTop (𝓝 r):=by simpa only [add_zero] using (tendsto_const_nhds (x:=r)).add tlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds add (fun i=>(outside _ (inU i)).le) (fun i=>(thin i).le)
  have wv:w∈V:=ballV (closedBall_subset_ball (half_lt_self rp) limK.1)
  have zδ:δ≤|inner ℝ z m|:=le_of_tendsto_of_tendsto' tendsto_const_nhds ((dz.inner tendsto_const_nhds).abs) (fun i=>latitude (φ i))
  have be:η≤‖b-m‖:=le_of_tendsto_of_tendsto' tendsto_const_nhds ((db.sub tendsto_const_nhds).norm) (fun i=>plus (φ i))
  have be':η≤‖b+m‖:=le_of_tendsto_of_tendsto' tendsto_const_nhds ((db.add tendsto_const_nhds).norm) (fun i=>minus (φ i))
  refine ⟨w,wv,tendsto_nhds_unique dw.norm (rad.comp inc.tendsto_atTop),z,b,mem_sphere_zero_iff_norm.mp limK.2.1,
    mem_sphere_zero_iff_norm.mp limK.2.2,abs_pos.mp (dp.trans_le zδ),?_,?_,p ∘ φ,fun i=>inU (φ i),dw,seq.comp inc.tendsto_atTop,dz,db⟩
  · rintro rfl;simp only [sub_self,norm_zero,not_le.mpr ep] at be
  · rintro rfl;simp only [neg_add_cancel,norm_zero,not_le.mpr ep] at be'
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.cofinal_arc_excursions_give_joint_ideal_spatial_and_normal_limits
