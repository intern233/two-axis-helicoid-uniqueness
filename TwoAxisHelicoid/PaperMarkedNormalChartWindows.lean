import TwoAxisHelicoid.PaperActualSmallSmoothDiskGraphs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Every sufficiently close prescribed material seed extends to a normal
graph with uniformly small first jet throughout a relatively compact chart
window. The threshold and eventual set work for all seeds at once. -/
theorem BlowdownRegularAtlas.marked_original_smooth_chart_windows
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x:E3} (reg:x∈L \ S) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    ∀ F:ℂ→IntrinsicBlowdownLeaf A x,∀ Ω:Set ℂ,IsOpen Ω →
      (∀ z∈Ω,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) →
      let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
      (∀ z∈Ω,ContDiffAt ℝ ∞ Y z ∧ Injective (fderiv ℝ Y z)) →
      let X:=coordinateToEuclidean ∘ Y
      let V:=euclideanUnitChartNormal Y
      ∀ z∈Ω, ∃ U:Set ℂ, IsOpen U ∧ z∈U ∧ U⊆Ω ∧
        ∀ W:Set ℂ, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
        ∀ ε>0, ∃ δ:ℝ, 0<δ ∧ ∀ᶠ i in (l:Filter ℕ),
        ∀ b∈W, ∀ p:s.carrier, ∀ t:ℝ, |t|<δ →
          a i • coordinateToEuclidean (s.position p)=X b+t • V b →
          ∃ u:ℂ→ℝ, ∃ f:ℂ→s.carrier, u b=t ∧ f b=p ∧
            ContDiffOn ℝ ∞ u W ∧ ContinuousOn f W ∧
            ∀ w∈W, |u w|+‖fderiv ℝ u w‖<ε ∧
              a i • coordinateToEuclidean (s.position (f w))=X w+u w • V w := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op sf geom z hz
  obtain ⟨U,ou,zu,uΩ,windows⟩ := A.original_normal_seed_windows_in_leaf_parameter
    hN_cont hN_unit hN_perp hfiner regular hits outside reg F Ω op sf
    (fun w hw => ⟨(geom w hw).1.of_le (by simp),(geom w hw).2⟩) z hz
  refine ⟨U,ou,zu,uΩ,?_⟩
  intro W ow kc clU ε ep
  let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  let X:=coordinateToEuclidean ∘ Y
  let V:=euclideanUnitChartNormal Y
  let K:=closure W
  let T:=fun (i:ℕ) (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  have within : K⊆Ω := clU.trans uΩ
  have ysm (w:ℂ) (hw:w∈Ω):ContDiffAt ℝ ∞ Y w:=(geom w hw).1
  have rx (w:ℂ) (hw:w∈Ω):Injective (fderiv ℝ Y w):=(geom w hw).2
  have sx (w:ℂ) (hw:w∈Ω):ContDiffAt ℝ ∞ X w:=coordinateToEuclidean.contDiff.contDiffAt.comp w (ysm w hw)
  have sv (w:ℂ) (hw:w∈Ω):ContDiffAt ℝ ∞ V w:=smooth_actual_chart_unit_normal (ysm w hw) (rx w hw)
  have normal (w:ℂ) (hw:w∈Ω) : ∀ j:ℂ,⟪fderiv ℝ X w j,V w⟫=0:=by
    intro j
    rw [show fderiv ℝ X w=coordinateToEuclidean.comp (fderiv ℝ Y w) from
      (coordinateToEuclidean.hasFDerivAt.comp w ((ysm w hw).differentiableAt (by simp)).hasFDerivAt).fderiv]
    let e:=OpenPartialHomeomorph.refl ℂ
    exact (chartEuclideanTangent_iff_unitNormal (F:=Y) (e:=e) (z:=w) (rx w hw) _).mp ⟨j,rfl⟩
  have cx:ContinuousOn (fun w=>‖fderiv ℝ X w‖) K:=fun w hw=>((sx w (within hw)).continuousAt_fderiv (by simp)).norm.continuousWithinAt
  have cv:ContinuousOn (fun w=>‖fderiv ℝ V w‖) K:=fun w hw=>((sv w (within hw)).continuousAt_fderiv (by simp)).norm.continuousWithinAt
  obtain ⟨B,Bd⟩:=kc.bddAbove_image (cx.add cv)
  let C:=max B 1
  have cp:0<C:=(zero_lt_one.trans_le (le_max_right _ _))
  have control (w:ℂ) (hw:w∈K):‖fderiv ℝ X w‖+‖fderiv ℝ V w‖≤C:=(Bd ⟨w,hw,rfl⟩).trans (le_max_left _ _)
  let κ:=min (1/4) (ε/(4*C+2))
  have kp:0<κ:=lt_min (by norm_num) (div_pos ep (by positivity))
  have kh:κ<1/2:=(min_le_left _ _).trans_lt (by norm_num)
  have numeric:κ+2*(κ*C)<ε:=by
    have a:κ*(4*C+2)≤ε:=(le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [mul_pos kp cp]
  have phys (w:ℂ):X w=(F w).position:=surfaceEuclidean_toCartesian _
  have fresh (w:ℂ) (_:w∈K):X w∈L \ S:=by rw [phys];exact A.leaf_subset_regular reg (F w).mem_leaf
  obtain ⟨δ,dp,angles⟩:=A.uniform_tangent_planes_near_compact_parameter hN_unit hN_perp hfiner regular hits outside kc X V
    (fun w hw=>(sx w (within hw)).continuousAt.continuousWithinAt) (fun w hw=>(sv w (within hw)).continuousAt) fresh
    (fun w hw=>by
      let patchNormal:=fun z:{v:E3 // v∈L \ S}=>euclideanUnitChartNormal (A.patches z.val z.property).position 0
      have same:(⟨X w,fresh w hw⟩ : {v:E3 // v∈L \ S})=⟨(F w).position,A.leaf_subset_regular reg (F w).mem_leaf⟩:=Subtype.ext (phys w)
      change V w=patchNormal ⟨X w,fresh w hw⟩ ∨ V w= -patchNormal ⟨X w,fresh w hw⟩
      rw [same]
      exact A.cover_chart_normal_at_center reg F w (sf w (within hw)) (rx w (within hw))) kp
  let η:=min κ δ
  have ηp:0<η:=lt_min kp dp
  obtain ⟨d,hd,raw⟩ := windows K kc clU η ηp
  refine ⟨d,hd,?_⟩
  filter_upwards [raw, angles] with i extend all
  intro b hb p t ht seed
  obtain ⟨u,f,cu,cf,atHeight,atPoint,message⟩ := extend b (subset_closure hb) p t ht seed
  have improve (w:ℂ) (hw:w∈W) : ContDiffAt ℝ ∞ u w ∧ |u w|+‖fderiv ℝ u w‖<ε:=by
    have wc:w∈K:=subset_closure hw
    have wn:K∈𝓝 w:=Filter.mem_of_superset (ow.mem_nhds hw) subset_closure
    have wu:w∈Ω:=within wc
    obtain ⟨us,hit⟩:=message w wc
    change T i (f w)=X w+u w • V w at hit
    have uv:‖V w‖=1:=euclideanUnitChartNormal_unit (rx w wu)
    have gap:dist (T i (f w)) (X w)=|u w|:=by rw [hit,dist_eq_norm,show X w+u w • V w-X w=u w • V w by abel,norm_smul,Real.norm_eq_abs,uv,mul_one]
    have near:=all w wc (f w) (show dist (T i (f w)) (X w)<δ by rw [gap];exact us.trans_le (min_le_right _ _))
    obtain ⟨sy,iy,ort⟩:=scaled_original_surface_smooth_normal_chart s hN_perp (A.positive i) (f w)
    obtain ⟨su,_,slope⟩:=smooth_height_and_slope_from_physical_normal (chartAt ℂ (f w)) (mem_chart_source ℂ (f w))
      (sx w wu) (sv w wu) sy iy ort (hN_unit _) uv (normal w wu) (near.trans kh)
      (cf.continuousAt (wn)) (cu.continuousAt (wn))
      (Filter.eventually_of_mem (wn) (fun y hy=>(message y hy).2))
    have uh:|u w|≤κ:=us.le.trans (min_le_left _ _)
    have upper:=add_le_add (mul_le_mul_of_nonneg_right near.le (norm_nonneg (fderiv ℝ X w)))
      (mul_le_mul_of_nonneg_right uh (norm_nonneg (fderiv ℝ V w)))
    rw [←mul_add] at upper
    have c:=mul_le_mul_of_nonneg_left (control w wc) kp.le
    exact ⟨su,lt_of_le_of_lt (add_le_add uh (slope.trans (mul_le_mul_of_nonneg_left (upper.trans c) (by norm_num)))) numeric⟩
  exact ⟨u,f,atHeight,atPoint,fun w hw => (improve w hw).1.contDiffWithinAt,cf.mono subset_closure,
    fun w hw => ⟨(improve w hw).2,(message w (subset_closure hw)).2⟩⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.marked_original_smooth_chart_windows
