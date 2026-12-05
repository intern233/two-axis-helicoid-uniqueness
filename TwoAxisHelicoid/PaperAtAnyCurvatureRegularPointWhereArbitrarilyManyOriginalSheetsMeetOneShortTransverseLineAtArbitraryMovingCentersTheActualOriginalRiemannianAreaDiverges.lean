import TwoAxisHelicoid.PaperNormalLineUniqueInPhysicalComponent
import TwoAxisHelicoid.PaperPositiveAreaEachPhysicalComponent
import TwoAxisHelicoid.PaperDisjointPhysicalComponentMass
import TwoAxisHelicoid.PaperInfiniteSheetPathTransport
import TwoAxisHelicoid.PaperLocalCurvatureOnMovingWindowsOfArbitrarilyRecenteredOriginalSurfacesGivesUniformGenuineTangentDisksInAllTheSmallerWindows
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology MeasureTheory
open scoped ContDiff Manifold ENNReal RealInnerProductSpace

/-- Unbounded true normal multiplicity forces the normalized area of every fixed ambient
neighborhood to tend to infinity along the same filter. -/
theorem raw_infinite_normal_fiber_at_moving_centers_gives_regular_area_concentration
    (s:PaperSurface) {a:ℕ→ℝ} (ap:∀j,0<a j) {l:Filter ℕ} (x:ℕ→E3)
    (reg:∃R:ℝ,0<R ∧ ∃ B:ℝ,∀ᶠ j in l,∀p:s.carrier,dist (a j • coordinateToEuclidean (s.position p)) (x j)<R →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (n:E3) (un:‖n‖=1) (angle:∃v:ℝ,0<v ∧ ∀ᶠ j in l,∀p:s.carrier,dist (a j • coordinateToEuclidean (s.position p)) (x j)<v →
      ‖N p-n‖<1/4 ∨ ‖N p+n‖<1/4)
    (many:UnboundedHeightMultiplicity l (fun j t=>x j+t • n∈range (fun p=>a j • coordinateToEuclidean (s.position p)))):
    ∀u:ℝ,0<u→Tendsto (fun j=>s.rescaledPhysicalArea a j (ball (x j) u)) l (𝓝 ⊤):=by
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  let _ :LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨B,D,_,dp,_,disks⟩:=local_curvature_in_windows_with_moving_centers_gives_uniform_tangent_disks s ap x reg N nc unit orth
  obtain ⟨v,vp,ang⟩:=angle
  intro u up
  let ρ:=min (u/4) (min (v/3) (D/10))
  have ep:0<ρ:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ur:ρ≤u/4:=min_le_left _ _
  have vr:ρ≤v/3:=(min_le_right _ _).trans (min_le_left _ _)
  have dr:ρ≤D/10:=(min_le_right _ _).trans (min_le_right _ _)
  let b:=tangentDiskAreaLower ρ
  have bp:0<b:=tangentDiskAreaLower_pos ep
  have grow:Tendsto (fun k:ℕ=>(k:ℝ≥0∞)*b) atTop (𝓝 ⊤):=by
    simpa only [ENNReal.top_mul bp.ne'] using (ENNReal.Tendsto.mul_const (b:=b) ENNReal.tendsto_nat_nhds_top (Or.inl (by simp)))
  apply ENNReal.tendsto_nhds_top
  intro m
  obtain ⟨k,big⟩:=(grow.eventually (Ioi_mem_nhds (by simp:(m:ℝ≥0∞)<⊤))).exists
  filter_upwards [disks,ang,many ρ ep k] with j gs tilt hx
  obtain ⟨T,num,hit⟩:=hx
  let Z:=fun p:s.carrier=>a j • coordinateToEuclidean (s.position p)
  let V:=Z ⁻¹' ball (x j) (2*ρ)
  have op:IsOpen V:=isOpen_ball.preimage ((coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a j))
  choose p eq using (fun t:T=>(hit t.val t.property).2)
  have near(t:T):dist (Z (p t)) (x j)<ρ:=by
    rw [show Z (p t)=x j+t.val • n from eq t,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,un,mul_one]
    exact (hit t.val t.property).1
  let G(t:T):UniformTangentGraph (fun q=>a j • s.position q) N (p t) B D:=Classical.choice (gs (p t) ((near t).trans_le (by linarith)))
  have sign(t:T):∃σ:ℝ,‖n-σ • N (p t)‖≤1/4:=by
    rcases tilt (p t) ((near t).trans_le (by linarith)) with plus|minus
    · exact ⟨1,by simpa only [one_smul,norm_sub_rev n (N (p t))] using plus.le⟩
    · exact ⟨-1,by simpa only [neg_one_smul,sub_neg_eq_add,add_comm n (N (p t))] using minus.le⟩
  have split(i j':T)(same:p j'∈connectedComponentIn V (p i)):i=j':=by
    apply Subtype.ext
    obtain ⟨σ,close⟩:=sign i
    exact true_component_contains_only_one_transverse_normal_height (ap j) (G i) (unit (p i)) un close ep (by linarith) (near i) same (eq i) (eq j')
  have lower(i:T):b≤(ENNReal.ofReal (a j))^2*s.physicalRiemannianArea (connectedComponentIn V (p i)):=
    physical_component_contains_uniform_positive_area (ap j) (G i) (unit (p i)) dp ep (by linarith) (near i)
  have all:=finite_separate_components_force_area s.physicalRiemannianArea ((ENNReal.ofReal (a j))^2) b V op p
    (fun t=>show dist (Z (p t)) (x j)<2*ρ from (near t).trans (by linarith)) split lower
  rw [Fintype.card_coe,num] at all
  apply big.trans_le (all.trans (mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le))
  exact preimage_mono (ball_subset_ball (by linarith:2*ρ≤u))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_infinite_normal_fiber_at_moving_centers_gives_regular_area_concentration
