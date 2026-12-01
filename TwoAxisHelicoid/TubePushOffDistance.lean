import TwoAxisHelicoid.TubeLocalDistance
import TwoAxisHelicoid.RegularChartNormalStability

/-!
Normal push-offs of a closed embedded regular surface.

Near a point of a regular chart, the push-off `X m + s N(e m)` of a surface
point by a small signed distance `s` along the chart unit normal is at
distance exactly `|s|` from the whole surface, and its base point is the only
surface point within distance `|s|`: such points lie in the chart (the
surface is closed and embedded), are nearest points, so the displacement to
them is normal (`tube_nearest_normal_representation`), and the left inverse
of the normal map (`normal_coordinate_data`) identifies them. On a compact
set of base points the admissible distance is uniform, for every unit normal
in every regular chart.

Reuses `normal_coordinate_data` (TubeNormalCoordinates), `tube_exists_nearest`,
`tube_nearest_normal_representation`, `tube_surface_isEmbedding`
(TubeNearestPoint), the chart lemmas of TubeChartShape, `chartEuclideanTangent_eq`
(ImmersedTangentProjection) and `regular_plane_unit_normal_choices`
(RegularChartNormalStability); the local argument follows the proof of
`tube_local_normal_distance` (TubeLocalDistance).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] {Y : M → Fin 3 → ℝ}

/-- A unit normal of the surface at `m`, read in some regular chart. -/
def TubeUnitNormalAt (Y : M → Fin 3 → ℝ) (m : M) (n : 𝔼) : Prop :=
  ‖n‖=1 ∧ ∃ d : OpenPartialHomeomorph M ℂ,RegularImmersionChart Y d ∧ m∈d.source ∧
    ∀ v,⟪n,fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ d.symm)) (d m) v⟫=0

/-- The chart unit normal is a unit normal. -/
theorem tubeUnitNormalAt_chart {e : OpenPartialHomeomorph M ℂ} (hr : RegularImmersionChart Y e)
    {m : M} (hm : m∈e.source) :
    TubeUnitNormalAt Y m (euclideanUnitChartNormal (Y ∘ e.symm) (e m)) :=
  ⟨tube_chart_normal_unit hr (e.map_source hm),e,hr,hm,
    tube_chart_normal_tangent hr (e.map_source hm)⟩

/-- A unit normal read in another regular chart is plus or minus the chart
unit normal. -/
theorem tubeUnitNormalAt_eq {e : OpenPartialHomeomorph M ℂ} (hr : RegularImmersionChart Y e)
    {m : M} (hm : m∈e.source) {n : 𝔼} (hn : TubeUnitNormalAt Y m n) :
    n=euclideanUnitChartNormal (Y ∘ e.symm) (e m) ∨
      n=-euclideanUnitChartNormal (Y ∘ e.symm) (e m) := by
  obtain ⟨un,d,hd,hmd,perp⟩ := hn
  have tangentEq := chartEuclideanTangent_eq hr hd hm hmd
  have perpE : ∀ v,⟪fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m) v,n⟫=0 := by
    intro v
    have mem : fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m) v∈
        chartEuclideanTangent Y e (e m) := by
      rw [tube_chart_position_fderiv hr (e.map_source hm)]
      exact ⟨v,rfl⟩
    rw [tangentEq] at mem
    obtain ⟨v',hv'⟩ := mem
    have h := perp v'
    rw [tube_chart_position_fderiv hd (d.map_source hmd)] at h
    rw [← hv',real_inner_comm]
    exact h
  have normalE : ∀ v,⟪fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m) v,
      euclideanUnitChartNormal (Y ∘ e.symm) (e m)⟫=0 := fun v => by
    rw [real_inner_comm]
    exact tube_chart_normal_tangent hr (e.map_source hm) v
  exact regular_plane_unit_normal_choices (tube_chart_position_injective hr (e.map_source hm))
    (tube_chart_normal_unit hr (e.map_source hm)) un normalE perpE

set_option maxHeartbeats 2000000 in
/-- Near a chart point, a normal push-off by a small `s` is at distance `|s|`
from the surface, and its base point is the only surface point within
distance `|s|`. -/
theorem tube_pushoff_local (embedded : IsClosedEmbedding Y)
    {e : OpenPartialHomeomorph M ℂ} (hr : RegularImmersionChart Y e) {m₀ : M}
    (hm₀ : m₀∈e.source) :
    ∃ W∈𝓝 m₀,W⊆e.source ∧ ∃ δ>0,∀ m∈W,∀ s : ℝ,|s|<δ →
      infDist (coordinateToEuclidean (Y m)+s•euclideanUnitChartNormal (Y ∘ e.symm) (e m))
          (range (coordinateToEuclidean ∘ Y))=|s| ∧
        ∀ m',dist (coordinateToEuclidean (Y m)+s•euclideanUnitChartNormal (Y ∘ e.symm) (e m))
          (coordinateToEuclidean (Y m'))≤|s| → m'=m := by
  have hz : e m₀∈e.target := e.map_source hm₀
  have nearTarget : ∀ᶠ w in 𝓝 (e m₀),w∈e.target := e.open_target.mem_nhds hz
  have parallel : Injective (fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m₀)+
      (0:ℝ)•fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) (e m₀)) := by
    intro a b hab
    apply tube_chart_position_injective hr hz
    have h1 : ∀ c,(fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m₀)+
        (0:ℝ)•fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) (e m₀)) c=
          fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m₀) c := fun c => by
      show fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m₀) c+
        (0:ℝ)•fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) (e m₀) c=_
      rw [zero_smul,add_zero]
    rw [h1,h1] at hab
    exact hab
  obtain ⟨D⟩ := normal_coordinate_data (P := coordinateToEuclidean ∘ (Y ∘ e.symm))
    (N := euclideanUnitChartNormal (Y ∘ e.symm)) (z₀ := e m₀) (t₀ := 0) (n := ∞) (by simp)
    (nearTarget.mono fun w hw => tube_chart_position_contDiffAt hr hw)
    (nearTarget.mono fun w hw => tube_chart_normal_contDiffAt hr hw)
    (nearTarget.mono fun w hw => tube_chart_normal_unit hr hw)
    (nearTarget.mono fun w hw => tube_chart_normal_tangent hr hw)
    parallel
  obtain ⟨U,hU,V,hV,sub⟩ := mem_nhds_prod_iff.mp D.left
  obtain ⟨δ,δpos,hδ⟩ := Metric.mem_nhds_iff.mp hV
  have emb := tube_surface_isEmbedding embedded
  have srcNhd : e.source∩e ⁻¹' U∈𝓝 m₀ :=
    Filter.inter_mem (e.open_source.mem_nhds hm₀) ((e.continuousAt hm₀).preimage_mem_nhds hU)
  have srcComap := srcNhd
  rw [emb.isInducing.nhds_eq_comap m₀] at srcComap
  obtain ⟨O,hO,hOsub⟩ := Filter.mem_comap.mp srcComap
  obtain ⟨ε,εpos,hε⟩ := Metric.mem_nhds_iff.mp hO
  have near : (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y m₀)) (ε/4)∈𝓝 m₀ :=
    emb.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (by positivity))
  refine ⟨e.source∩e ⁻¹' U∩(coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y m₀)) (ε/4),
    Filter.inter_mem srcNhd near,fun m hm => hm.1.1,min δ (ε/4),lt_min δpos (by positivity),?_⟩
  rintro m ⟨⟨hmsrc,hmU⟩,hmball⟩ s hs
  have hsδ : |s|<δ := hs.trans_le (min_le_left _ _)
  have hsε : |s|<ε/4 := hs.trans_le (min_le_right _ _)
  obtain ⟨y,hy⟩ : ∃ y,y=coordinateToEuclidean (Y m)+s•euclideanUnitChartNormal (Y ∘ e.symm) (e m) :=
    ⟨_,rfl⟩
  rw [← hy]
  have unitM := tube_chart_normal_unit hr (e.map_source hmsrc)
  have dym : dist y (coordinateToEuclidean (Y m))=|s| := by
    rw [hy,dist_eq_norm,add_sub_cancel_left,norm_smul,unitM,mul_one,Real.norm_eq_abs]
  have hmball' : dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y m₀))<ε/4 := hmball
  -- surface points within `|s|` of `y` lie in the good part of the chart
  have close : ∀ m',dist y (coordinateToEuclidean (Y m'))≤|s| → m'∈e.source∩e ⁻¹' U := by
    intro m' hm'
    have t1 := dist_triangle (coordinateToEuclidean (Y m')) y (coordinateToEuclidean (Y m₀))
    have t2 := dist_triangle y (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y m₀))
    rw [dist_comm (coordinateToEuclidean (Y m')) y] at t1
    have closeM : dist (coordinateToEuclidean (Y m')) (coordinateToEuclidean (Y m₀))<ε := by
      linarith
    exact hOsub (hε closeM)
  -- the normal coordinates of `y`
  have memY : (e m,s)∈U ×ˢ V :=
    ⟨hmU,hδ (by rw [mem_ball,dist_zero_right,Real.norm_eq_abs]; exact hsδ)⟩
  have phiY : normalMap (coordinateToEuclidean ∘ (Y ∘ e.symm))
      (euclideanUnitChartNormal (Y ∘ e.symm)) (e m,s)=y := by
    rw [hy]
    show (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m)+s•euclideanUnitChartNormal (Y ∘ e.symm) (e m)=_
    simp only [Function.comp_apply,e.left_inv hmsrc]
  have coordY : D.τ y=s ∧ D.ζ y=e m := by
    have hq := sub memY
    have h1 := hq.1
    have h2 := hq.2
    rw [phiY] at h1 h2
    exact ⟨h1,h2⟩
  -- a nearest surface point within `|s|` has the normal coordinates of `y`
  have nearestCoord : ∀ m',dist y (coordinateToEuclidean (Y m'))≤|s| →
      (∀ m'',dist y (coordinateToEuclidean (Y m'))≤dist y (coordinateToEuclidean (Y m''))) →
      D.ζ y=e m' ∧ D.τ y=⟪euclideanUnitChartNormal (Y ∘ e.symm) (e m'),y-coordinateToEuclidean (Y m')⟫ ∧
        |⟪euclideanUnitChartNormal (Y ∘ e.symm) (e m'),y-coordinateToEuclidean (Y m')⟫|=
          dist y (coordinateToEuclidean (Y m')) := by
    intro m' hm' nearest
    have m'In := close m' hm'
    have unit' := tube_chart_normal_unit hr (e.map_source m'In.1)
    have rep := tube_nearest_normal_representation hr m'In.1 nearest
    obtain ⟨s',hs'⟩ : ∃ s',s'=⟪euclideanUnitChartNormal (Y ∘ e.symm) (e m'),
        y-coordinateToEuclidean (Y m')⟫ := ⟨_,rfl⟩
    rw [← hs'] at rep ⊢
    have absEq : |s'|=dist y (coordinateToEuclidean (Y m')) := by
      rw [dist_eq_norm,rep,norm_smul,unit',mul_one,Real.norm_eq_abs]
    have sSmall : |s'|<δ := by rw [absEq]; linarith
    have mem : (e m',s')∈U ×ˢ V :=
      ⟨m'In.2,hδ (by rw [mem_ball,dist_zero_right,Real.norm_eq_abs]; exact sSmall)⟩
    have phi : normalMap (coordinateToEuclidean ∘ (Y ∘ e.symm))
        (euclideanUnitChartNormal (Y ∘ e.symm)) (e m',s')=y := by
      show (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m')+s'•euclideanUnitChartNormal (Y ∘ e.symm) (e m')=y
      simp only [Function.comp_apply,e.left_inv m'In.1]
      rw [← rep]
      abel
    have hq := sub mem
    have h1 := hq.1
    have h2 := hq.2
    rw [phi] at h1 h2
    exact ⟨h2,h1,absEq⟩
  -- the distance
  obtain ⟨m₁,hdist,nearest₁⟩ := tube_exists_nearest embedded ⟨m₀⟩ y
  have le₁ : dist y (coordinateToEuclidean (Y m₁))≤|s| := by
    rw [← dym]
    exact nearest₁ m
  obtain ⟨_,τ₁,abs₁⟩ := nearestCoord m₁ le₁ nearest₁
  have infEq : infDist y (range (coordinateToEuclidean ∘ Y))=|s| := by
    rw [hdist,← abs₁,← τ₁,coordY.1]
  refine ⟨infEq,fun m' hm' => ?_⟩
  have nearest' : ∀ m'',dist y (coordinateToEuclidean (Y m'))≤dist y (coordinateToEuclidean (Y m'')) := by
    intro m''
    have h := infDist_le_dist_of_mem (x := y)
      (show coordinateToEuclidean (Y m'')∈range (coordinateToEuclidean ∘ Y) from ⟨m'',rfl⟩)
    rw [infEq] at h
    exact hm'.trans h
  obtain ⟨ζ',_,_⟩ := nearestCoord m' hm' nearest'
  exact e.injOn (close m' hm').1 hmsrc (ζ'.symm.trans coordY.2)

variable [ChartedSpace ℂ M]

/-- Uniform normal push-offs over a compact set of base points: every unit
normal push-off by `s` with `|s| < r` is at distance `|s|` from the surface,
and its base point is the only surface point within distance `|s|`. -/
theorem tube_pushoff_compact (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q)) {K : Set M} (compact : IsCompact K) :
    ∃ r>0,∀ m∈K,∀ n : 𝔼,TubeUnitNormalAt Y m n → ∀ s : ℝ,|s|<r →
      infDist (coordinateToEuclidean (Y m)+s•n) (range (coordinateToEuclidean ∘ Y))=|s| ∧
        ∀ m',dist (coordinateToEuclidean (Y m)+s•n) (coordinateToEuclidean (Y m'))≤|s| → m'=m := by
  have locally : ∀ m₀∈K,∀ᶠ q : ℝ × M in 𝓝 ((0:ℝ),m₀),∀ n : 𝔼,TubeUnitNormalAt Y q.2 n →
      infDist (coordinateToEuclidean (Y q.2)+q.1•n) (range (coordinateToEuclidean ∘ Y))=|q.1| ∧
        ∀ m',dist (coordinateToEuclidean (Y q.2)+q.1•n) (coordinateToEuclidean (Y m'))≤|q.1| →
          m'=q.2 := by
    intro m₀ _
    obtain ⟨W,hW,Wsrc,δ,δpos,hloc⟩ :=
      tube_pushoff_local embedded (regular m₀) (mem_chart_source ℂ m₀)
    filter_upwards [prod_mem_nhds (ball_mem_nhds (0:ℝ) δpos) hW] with q hq
    obtain ⟨s,m⟩ := q
    obtain ⟨hs,hmW⟩ := hq
    dsimp only at hs hmW ⊢
    have hsδ : |s|<δ := by simpa [Real.dist_eq] using hs
    intro n hn
    rcases tubeUnitNormalAt_eq (regular m₀) (Wsrc hmW) hn with h|h
    · rw [h]
      exact hloc m hmW s hsδ
    · have := hloc m hmW (-s) (by rwa [abs_neg])
      rw [abs_neg] at this
      rw [h,smul_neg,← neg_smul]
      exact this
  obtain ⟨r,rpos,hr⟩ :=
    Metric.eventually_nhds_iff.mp (compact.eventually_forall_of_forall_eventually
      (P := fun (s : ℝ) (m : M) => ∀ n : 𝔼,TubeUnitNormalAt Y m n →
        infDist (coordinateToEuclidean (Y m)+s•n) (range (coordinateToEuclidean ∘ Y))=|s| ∧
          ∀ m',dist (coordinateToEuclidean (Y m)+s•n) (coordinateToEuclidean (Y m'))≤|s| → m'=m)
      locally)
  exact ⟨r,rpos,fun m hm n hn s hs => hr (by simpa [Real.dist_eq] using hs) m hm n hn⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tubeUnitNormalAt_chart
#print axioms TwoAxisHelicoid.tubeUnitNormalAt_eq
#print axioms TwoAxisHelicoid.tube_pushoff_local
#print axioms TwoAxisHelicoid.tube_pushoff_compact
