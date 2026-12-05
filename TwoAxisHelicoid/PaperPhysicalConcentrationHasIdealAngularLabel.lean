import TwoAxisHelicoid.PaperCompactAwayFromIdealAngularConcentration
import TwoAxisHelicoid.PaperBlowdownUniformCollarLocalization
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped ENNReal Topology

/-- Fixing a spatial concentration point and shrinking its neighborhoods
produces a *single* angular label at which all spatial and angular tests
diverge together. Finite subcovers may not depend on the physical scale. -/
theorem physical_concentration_has_round_chart_label
    (s:PaperSurface) {M:Set E3} (j:s.carrier≃ₜM) (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ) (core:IsCompact d.sourceᶜ) {r R:ℝ}
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R}) (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (ap:∀i,0<a i) (shr:Tendsto a (l:Filter ℕ) (𝓝 0))
    {x:E3} (xn:x≠0) (xc:x∈areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ)):
    let T:=fun V:Set ℂ=>{q:s.carrier|j q∈d.source ∧ d (j q)∈V}
    ∃u∈closedBall (0:ℂ) R,∀V∈𝓝 u,x∈areaConcentrationSet (s.rescaledAreaFrom (T V) a) (l:Filter ℕ) := by
  intro T
  let K:=closedBall (0:ℂ) R
  have kc:IsCompact K:=isCompact_closedBall _ _
  let m:=fun (U:Set E3) (i:ℕ) (V:Set ℂ)=>s.rescaledAreaFrom (T V) a i U
  have hits(U:Set E3)(un:U∈𝓝 x):Tendsto (fun i=>m U i K) (l:Filter ℕ) (𝓝 ⊤):=by
    let e:=‖x‖/2
    have ep:0<e:=half_pos (norm_pos_iff.mpr xn)
    let W:=U∩ball x e
    have mW:=xc W (inter_mem un (ball_mem_nhds _ ep))
    have endin:=blowdown_points_away_from_origin_in_collar d core target lim ap shr ep (show (0:ℝ)<1 by norm_num)
    apply tendsto_nhds_top_mono mW
    filter_upwards [endin] with i away
    apply mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le
    intro q hq
    have hw:a i • coordinateToEuclidean (s.position q)∈W:=hq
    have z:=hw.2
    have tri:=dist_triangle x (a i • coordinateToEuclidean (s.position q)) 0
    rw [dist_zero_right,dist_zero_right,dist_comm x] at tri
    have low:e≤‖a i • ((j q):E3)‖:=by
      rw [jp]
      change dist (a i • coordinateToEuclidean (s.position q)) x<‖x‖/2 at z
      change ‖x‖/2≤‖a i • coordinateToEuclidean (s.position q)‖
      linarith
    have src: j q∈d.source:=(away (j q) low).1
    have inT:=d.map_source src
    rw [target] at inT
    exact ⟨⟨src,mem_closedBall_zero_iff.mpr inT.2.le⟩,hw.1⟩
  have mu(U:Set E3)(i:ℕ): Monotone (m U i):=by
    intro V W sub
    apply mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le
    exact inter_subset_inter_left _ (fun q h=>⟨h.1,sub h.2⟩)
  have union(U:Set E3)(i:ℕ)(V W:Set ℂ):m U i (V∪W) ≤ m U i V+m U i W:=by
    have te:T (V∪W)=T V∪T W:=by ext q; exact and_or_left
    dsimp only [m,PaperSurface.rescaledAreaFrom]
    rw [te,union_inter_distrib_right,←mul_add]
    exact mul_le_mul_of_nonneg_left (measure_union_le _ _) bot_le
  let F:=fun U:Set E3=>areaConcentrationSet (m U) (l:Filter ℕ)
  have hit(U:Set E3)(un:U∈𝓝 x):∃u∈K,u∈F U:=by
    apply compact_unbounded_mass_meets_concentration_set (m U) _ (mu U) (union U) l kc (hits U un)
    intro i
    simp [m,T,PaperSurface.rescaledAreaFrom]
  have mono:Monotone F:=by
    intro U W sub u iu V v
    apply tendsto_nhds_top_mono' (iu V v)
    intro i
    exact mul_le_mul_of_nonneg_left (measure_mono (inter_subset_inter_right _ (preimage_mono sub))) bot_le
  let rad(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have pos(i:ℕ):0<rad i:=by dsimp [rad];positivity
  choose u inK onBall using fun i=>hit (ball x (rad i)) (ball_mem_nhds x (pos i))
  obtain ⟨w,wm,φ,inc,conv⟩:=kc.tendsto_subseq inK
  refine ⟨w,wm,?_⟩
  intro V vn U un
  have closed:IsClosed (F U):=areaConcentrationSet_closed _ _
  obtain ⟨δ,dp,sub⟩:=Metric.mem_nhds_iff.mp un
  have zero:Tendsto (fun i:ℕ=>rad (φ i)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat.comp inc.tendsto_atTop
  have member:w∈F U:=by
    apply closed.mem_of_tendsto conv
    filter_upwards [zero.eventually_lt_const dp] with i hi
    exact mono ((ball_subset_ball hi.le).trans sub) (onBall (φ i))
  exact member V vn
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_concentration_has_round_chart_label
