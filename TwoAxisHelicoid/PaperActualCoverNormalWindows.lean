import TwoAxisHelicoid.PaperRawSeedExactNormalWindow
import TwoAxisHelicoid.PaperNormalWindowReparameterization
import TwoAxisHelicoid.PaperChartNormalPullbackSign
import TwoAxisHelicoid.PaperActualLeafInducedMetric

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace Manifold
open scoped Topology ContDiff RealInnerProductSpace Manifold

/-- On any real smooth parametrization of an actual regular blowdown leaf, normal-fiber continuation is available uniformly on each compact subdomain in a neighborhood of every parameter. Repeated physical points in the parametrization are allowed. -/
theorem BlowdownRegularAtlas.original_normal_seed_windows_in_leaf_parameter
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
      (∀ z∈Ω,ContDiffAt ℝ 2 Y z ∧ Injective (fderiv ℝ Y z)) →
      let X:=coordinateToEuclidean ∘ Y
      let V:=euclideanUnitChartNormal Y
      ∀ z∈Ω,∃ U:Set ℂ,IsOpen U ∧ z∈U ∧ U⊆Ω ∧
        ∀ K:Set ℂ,IsCompact K → K⊆U → ∀ ε>0,∃ δ:ℝ,0<δ ∧
        ∀ᶠ i in (l:Filter ℕ),∀ b∈K,∀ p:s.carrier,∀ t:ℝ,|t|<δ →
          a i • coordinateToEuclidean (s.position p)=X b+t • V b →
        ∃ u:ℂ→ℝ,∃ f:ℂ→s.carrier,ContinuousOn u K ∧ ContinuousOn f K ∧ u b=t ∧ f b=p ∧
          ∀ w∈K,|u w|<ε ∧ a i • coordinateToEuclidean (s.position (f w))=X w+u w • V w := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op sf geometry z hz
  let q:=F z
  let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  have hy:q.position∈L \ S:=A.leaf_subset_regular reg q.mem_leaf
  let P:=A.patches q.position hy
  obtain ⟨r,rp,rs,window⟩:=A.original_seed_extends_exactly_on_compact_plaque hN_cont hN_unit hN_perp hfiner regular hits outside hy
  let e:=chartAt ℂ q
  obtain ⟨re,rep,res,qe,center,tar,coord⟩:=Classical.choose_spec (A.intrinsicLeaf_chart_at reg q)
  change q∈e.source at qe
  change e q=0 at center
  change e.target=ball 0 re at tar
  change ∀ w∈ball (0:ℂ) re,(e.symm w).position=coordinateToEuclidean (P.position w) at coord
  let g:=e ∘ F
  have mem: e∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ (IntrinsicBlowdownLeaf A x):=IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ q)
  have cs:ContinuousAt F z:=(sf z hz).continuousAt
  have cg0:ContinuousAt g z:=(e.continuousAt qe).comp cs
  have g0:g z=0:=center
  have ng:∀ᶠ w in 𝓝 z,g w∈ball 0 (min r re):=cg0.preimage_mem_nhds (g0 ▸ ball_mem_nhds _ (lt_min rp rep))
  obtain ⟨U,sU,oU,inU⟩:=_root_.mem_nhds_iff.mp (inter_mem (op.mem_nhds hz) (inter_mem (cs.preimage_mem_nhds (e.open_source.mem_nhds qe)) ng))
  have uΩ:U⊆Ω:=fun _ h=>(sU h).1
  have src (w:ℂ) (hw:w∈U):F w∈e.source:=(sU hw).2.1
  have gr (w:ℂ) (hw:w∈U):g w∈ball 0 r:=ball_subset_ball (min_le_left _ _) (sU hw).2.2
  have gre (w:ℂ) (hw:w∈U):g w∈ball 0 re:=ball_subset_ball (min_le_right _ _) (sU hw).2.2
  have dm (w:ℂ) (hw:w∈U):DifferentiableAt ℝ g w:=((contMDiffAt_of_mem_maximalAtlas mem (src w hw)).comp w (sf w (uΩ hw))).contDiffAt.differentiableAt (by simp)
  have factor (w:ℂ) (hw:w∈U):Y w=P.position (g w):=by
    have h:=coord (g w) (gre w hw)
    change (e.symm (e (F w))).position =_ at h
    rw [e.left_inv (src w hw)] at h
    exact congrArg WithLp.ofLp h
  let PN:=euclideanUnitChartNormal P.position
  let V:=euclideanUnitChartNormal Y
  let sg:=fun w=>⟪V w,PN (g w)⟫
  have part (w:ℂ) (hw:w∈U):g w∈ball (0:ℂ) (1/4096):=ball_subset_ball rs (gr w hw)
  have orient (w:ℂ) (hw:w∈U):|sg w|=1 ∧ V w=sg w • PN (g w):=
    actual_normal_sign_of_chart_factor (Filter.eventually_of_mem (oU.mem_nhds hw) (fun w hw=>factor w hw))
      (dm w hw) (P.analytic _ (part w hw)).differentiableAt (geometry _ (uΩ hw)).2 (P.regular _ (part w hw))
  have sgc:ContinuousOn sg U:=by
    intro w hw
    have cv:ContinuousAt V w:=(euclideanUnitChartNormal_contDiffAt (geometry _ (uΩ hw)).1 (geometry _ (uΩ hw)).2).continuousAt
    have cp:ContinuousAt PN (g w):=(euclideanUnitChartNormal_contDiffAt (P.analytic _ (part w hw)).contDiffAt (P.regular _ (part w hw))).continuousAt
    exact (cv.inner (cp.comp (dm w hw).continuousAt)).continuousWithinAt
  refine ⟨U,oU,inU,uΩ,?_⟩
  intro K ck sub
  apply pullback_normal_seed_window (fun i p=>a i • coordinateToEuclidean (s.position p)) (coordinateToEuclidean ∘ P.position) PN ck g
    (fun w hw=>(dm w (sub hw)).continuousAt.continuousWithinAt) (coordinateToEuclidean ∘ Y) V sg (sgc.mono sub)
  · intro w hw
    exact ⟨(orient w (sub hw)).1,congrArg coordinateToEuclidean (factor w (sub hw)),(orient w (sub hw)).2⟩
  · intro ci
    exact window _ ci (by rintro _ ⟨w,hw,rfl⟩;exact gr w (sub hw))

end TwoAxisHelicoid.Paper
