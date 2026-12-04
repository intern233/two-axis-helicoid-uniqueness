import TwoAxisHelicoid.PaperSpinIncreasingArcBlend
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology ContDiff

private theorem blend_zero {b f g:ℝ→ℝ} {t:ℝ} (h:b=ᶠ[𝓝 t] 0) :
    spinArcBlend b f g=ᶠ[𝓝 t] f := by
  filter_upwards [h] with x hx
  simp [spinArcBlend,show b x=0 from hx]

private theorem blend_one {b f g:ℝ→ℝ} {t:ℝ} (h:b=ᶠ[𝓝 t] 1) :
    spinArcBlend b f g=ᶠ[𝓝 t] g := by
  filter_upwards [h] with x hx
  simp [spinArcBlend,show b x=1 from hx]

theorem spin_join_increasing_parameter_germs {f g:ℝ→ℝ} (order:f 0<g 1)
    (hf:∀ᶠ t in 𝓝 0,ContDiffAt ℝ ∞ f t ∧ 0<deriv f t)
    (hg:∀ᶠ t in 𝓝 1,ContDiffAt ℝ ∞ g t ∧ 0<deriv g t) :
    ∃H:ℝ→ℝ,H=ᶠ[𝓝 0] f ∧ H=ᶠ[𝓝 1] g ∧
      (∀t∈Icc 0 1,ContDiffAt ℝ ∞ H t ∧ 0<deriv H t) ∧ StrictMonoOn H (Icc 0 1) := by
  let L (x:ℝ):=f 0+(g 1-f 0)/4+((g 1-f 0)/2)*x
  have sl:ContDiff ℝ ∞ L := contDiff_const.add (contDiff_const.mul contDiff_id)
  have dl (x:ℝ):0<deriv L x := by
    change 0<deriv (fun t:ℝ=>(f 0+(g 1-f 0)/4)+((g 1-f 0)/2)*t) x
    have dv:=(((hasDerivAt_id x).const_mul ((g 1-f 0)/2)).const_add (f 0+(g 1-f 0)/4)).deriv
    have eq:deriv L x=((g 1-f 0)/2)*1:=dv
    change 0<deriv L x
    rw [eq];linarith
  have hfl:∀ᶠ x in 𝓝 0,f x<L x:=((hf.self_of_nhds.1.continuousAt).eventually_lt sl.continuous.continuousAt (by dsimp [L];linarith))
  have hlg:∀ᶠ x in 𝓝 1,L x<g x:=sl.continuous.continuousAt.eventually_lt hg.self_of_nhds.1.continuousAt (by dsimp [L];linarith)
  obtain ⟨rf,rfp,lef⟩:=Metric.mem_nhds_iff.mp (hf.and hfl)
  obtain ⟨rg,rgp,rig⟩:=Metric.mem_nhds_iff.mp (hg.and hlg)
  let r:=min (min rf rg) (1/8:ℝ)/3
  have rp:0<r:=div_pos (lt_min (lt_min rfp rgp) (by norm_num)) (by norm_num)
  have bd:3*r≤1/8 ∧ 3*r≤rf ∧ 3*r≤rg := by
    dsimp [r];constructor
    · linarith [min_le_right (min rf rg) (1/8:ℝ)]
    · constructor <;> linarith [min_le_left (min rf rg) (1/8:ℝ),min_le_left rf rg,min_le_right rf rg]
  let b:=spinArcTransition r (2*r)
  let c:=spinArcTransition (1-2*r) (1-r)
  obtain ⟨sb,db,b₀,b₁⟩:=spin_arc_transition_properties (show r<2*r by linarith)
  obtain ⟨sc,dc,c₀,c₁⟩:=spin_arc_transition_properties (show 1-2*r<1-r by linarith)
  let H₁:=spinArcBlend b f L
  let H:=spinArcBlend c H₁ g
  have transport {F G:ℝ→ℝ} {t:ℝ} (eq:F=ᶠ[𝓝 t] G)
      (h:ContDiffAt ℝ ∞ G t ∧ 0<deriv G t):ContDiffAt ℝ ∞ F t ∧ 0<deriv F t :=
    ⟨h.1.congr_of_eventuallyEq eq,eq.deriv_eq.symm ▸ h.2⟩
  have all (t:ℝ) (ht:t∈Icc 0 1):ContDiffAt ℝ ∞ H t ∧ 0<deriv H t := by
    by_cases left:t<1-2*r
    · apply transport (blend_zero (c₀ t left))
      by_cases mid:t≤2*r
      · have near:t∈ball (0:ℝ) rf := by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1];linarith [bd.2.1]
        obtain ⟨⟨sm,dp⟩,fl⟩:=lef near
        exact spin_arc_blend_positive sb.contDiffAt sm sl.contDiffAt (db t).1 (db t).2 dp (dl t) fl.le
      · exact transport (blend_one (b₁ t (lt_of_not_ge mid))) ⟨sl.contDiffAt,dl t⟩
    · have near:t∈ball (1:ℝ) rg := by rw [mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith [ht.2,bd.2.2]
      obtain ⟨⟨sm,dp⟩,lg⟩:=rig near
      have eq:H₁=ᶠ[𝓝 t] L:=blend_one (b₁ t (by linarith [bd.1]))
      have total:H=ᶠ[𝓝 t] spinArcBlend c L g := eq.mono (fun x hx=>by dsimp [H,spinArcBlend];rw [hx])
      exact transport total (spin_arc_blend_positive sc.contDiffAt sl.contDiffAt sm (dc t).1 (dc t).2 (dl t) dp lg.le)
  refine ⟨H,(blend_zero (c₀ 0 (by linarith [bd.1]))).trans (blend_zero (b₀ 0 rp)),
    blend_one (c₁ 1 (by linarith)),all,?_⟩
  exact strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x hx=>(all x hx).1.continuousAt.continuousWithinAt)
    (fun x hx=>(all x (interior_subset hx)).2)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_join_increasing_parameter_germs
