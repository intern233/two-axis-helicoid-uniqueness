import TwoAxisHelicoid.PaperNormalLineUniqueInPhysicalComponent
import TwoAxisHelicoid.PaperPositiveAreaEachPhysicalComponent
import TwoAxisHelicoid.PaperDisjointMarkedComponentMass
import TwoAxisHelicoid.PaperMarkedNormalizedAreaConcentration
import TwoAxisHelicoid.PaperInfiniteSheetPathTransport
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology MeasureTheory
open scoped ContDiff Manifold ENNReal RealInnerProductSpace

/-- Unbounded true normal multiplicity forces the normalized area of every fixed ambient
neighborhood to tend to infinity along the same filter. -/
theorem marked_normal_fiber_forces_marked_concentration
    (s:PaperSurface) {a:ℕ→ℝ} (ap:∀j,0<a j) {l:Filter ℕ} {x:E3}
    (reg:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in l,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (n:E3) (un:‖n‖=1) (angle:∃v:ℝ,0<v ∧ ∀ᶠ j in l,∀p:s.carrier,dist (a j • coordinateToEuclidean (s.position p)) x<v →
      ‖N p-n‖<1/4 ∨ ‖N p+n‖<1/4)
    (T W:Set s.carrier) {r₀:ℝ} (r₀p:0<r₀)
    (transfer:∀h:ℝ,0<h→h≤r₀→∀ᶠ i in l,
      let Z:=fun p:s.carrier=>a i • coordinateToEuclidean (s.position p)
      ∀p∈T,dist (Z p) x<h→connectedComponentIn (Z ⁻¹' ball x (2*h)) p⊆W)
    (many:UnboundedHeightMultiplicity l (fun j t=>∃q∈T, a j • coordinateToEuclidean (s.position q)=x+t • n)):
    x∈areaConcentrationSet (s.rescaledAreaFrom W a) l:=by
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  let _ :LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨B,D,_,dp,_,disks⟩:=local_curvature_gives_uniform_tangent_disks s ap reg N nc unit orth
  obtain ⟨v,vp,ang⟩:=angle
  intro U hU
  obtain ⟨u,up,sub⟩:=Metric.mem_nhds_iff.mp hU
  let ρ:=min (u/4) (min (v/3) (min (D/10) r₀))
  have ep:0<ρ:=lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) r₀p))
  have ur:ρ≤u/4:=min_le_left _ _
  have vr:ρ≤v/3:=(min_le_right _ _).trans (min_le_left _ _)
  have dr:ρ≤D/10:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have rr:ρ≤r₀:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let b:=tangentDiskAreaLower ρ
  have bp:0<b:=tangentDiskAreaLower_pos ep
  have grow:Tendsto (fun k:ℕ=>(k:ℝ≥0∞)*b) atTop (𝓝 ⊤):=by
    simpa only [ENNReal.top_mul bp.ne'] using (ENNReal.Tendsto.mul_const (b:=b) ENNReal.tendsto_nat_nhds_top (Or.inl (by simp)))
  apply ENNReal.tendsto_nhds_top
  intro m
  obtain ⟨k,big⟩:=(grow.eventually (Ioi_mem_nhds (by simp:(m:ℝ≥0∞)<⊤))).exists
  filter_upwards [disks,ang,many ρ ep k,transfer ρ ep rr] with j gs tilt hx color
  obtain ⟨F,num,hit⟩:=hx
  let Z:=fun p:s.carrier=>a j • coordinateToEuclidean (s.position p)
  let V:=Z ⁻¹' ball x (2*ρ)
  have op:IsOpen V:=isOpen_ball.preimage ((coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a j))
  choose p marked eq using (fun t:F=>(hit t.val t.property).2)
  have near(t:F):dist (Z (p t)) x<ρ:=by
    rw [show Z (p t)=x+t.val • n from eq t,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,un,mul_one]
    exact (hit t.val t.property).1
  let G(t:F):UniformTangentGraph (fun q=>a j • s.position q) N (p t) B D:=Classical.choice (gs (p t) ((near t).trans_le (by linarith)))
  have sign(t:F):∃σ:ℝ,‖n-σ • N (p t)‖≤1/4:=by
    rcases tilt (p t) ((near t).trans_le (by linarith)) with plus|minus
    · exact ⟨1,by simpa only [one_smul,norm_sub_rev n (N (p t))] using plus.le⟩
    · exact ⟨-1,by simpa only [neg_one_smul,sub_neg_eq_add,add_comm n (N (p t))] using minus.le⟩
  have split(i j':F)(same:p j'∈connectedComponentIn V (p i)):i=j':=by
    apply Subtype.ext
    obtain ⟨σ,close⟩:=sign i
    exact true_component_contains_only_one_transverse_normal_height (ap j) (G i) (unit (p i)) un close ep (by linarith) (near i) same (eq i) (eq j')
  have lower(i:F):b≤(ENNReal.ofReal (a j))^2*s.physicalRiemannianArea (connectedComponentIn V (p i)):=
    physical_component_contains_uniform_positive_area (ap j) (G i) (unit (p i)) dp ep (by linarith) (near i)
  have support(i:F):connectedComponentIn V (p i)⊆W∩(Z ⁻¹' U):=
    fun q h=>⟨color (p i) (marked i) (near i) h,
      sub (ball_subset_ball (by linarith:2*ρ≤u) (connectedComponentIn_subset V (p i) h))⟩
  have all:=finite_separate_components_force_marked_area s.physicalRiemannianArea ((ENNReal.ofReal (a j))^2) b V op p
    (fun t=>show dist (Z (p t)) x<2*ρ from (near t).trans (by linarith)) split _ support lower
  rw [Fintype.card_coe,num] at all
  exact big.trans_le all
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.marked_normal_fiber_forces_marked_concentration
