import TwoAxisHelicoid.PaperActualAreaConcentrationComponents
import TwoAxisHelicoid.PaperPhysicalComponentMeetsNormalLine
import TwoAxisHelicoid.PaperDistinctMarkedNormalHeights
import TwoAxisHelicoid.PaperMarkedNormalizedAreaConcentration
import TwoAxisHelicoid.PaperRawUniformNearbyUnorientedNormals
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology MeasureTheory
open scoped ContDiff Manifold ENNReal RealInnerProductSpace

/-- Concentration in a single labelled spatial window forces arbitrarily many
distinct original heights on every nearby normal fiber, with the same
radius and the same sufficiently late indices for all moving basepoints. -/
theorem marked_concentration_forces_uniform_multiplicity_on_all_nearby_normal_fibers
    (s:PaperSurface) {a:ℕ→ℝ} (ap:∀j,0<a j) {l:Filter ℕ} {x:E3}
    (T W:Set s.carrier) (conc:x∈areaConcentrationSet (s.rescaledAreaFrom T a) l)
    {r₀:ℝ} (r₀p:0<r₀) (transfer:∀h:ℝ,0<h→h≤r₀→∀ᶠ i in l,
      let Z:=fun p:s.carrier=>a i • coordinateToEuclidean (s.position p)
      ∀p∈T,dist (Z p) x<h→connectedComponentIn (Z ⁻¹' ball x (2*h)) p⊆W)
    (reg:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in l,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (n:E3) (un:‖n‖=1) (angle:∃v:ℝ,0<v ∧ ∀ᶠ j in l,∀p:s.carrier,dist (a j • coordinateToEuclidean (s.position p)) x<v →
      ‖N p-n‖<1/4 ∨ ‖N p+n‖<1/4):
    ∀ε:ℝ,0<ε→∃δ>0,∀k:ℕ,∀ᶠ j in l,∀y∈ball x δ,∃T:Finset ℝ,T.card=k ∧
      ∀t∈T,|t|<ε ∧ ∃q:s.carrier,a j • coordinateToEuclidean (s.position q)=y+t • n ∧ q∈W:=by
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  obtain ⟨B,D,bp,dp,small,disks⟩:=local_curvature_gives_uniform_tangent_disks s ap reg N nc unit orth
  obtain ⟨r,rp,components⟩:=local_curvature_gives_uniform_physical_component_area s ap reg N nc unit orth
  obtain ⟨v,vp,ang⟩:=angle
  intro ε ee
  let ρ:=min (ε/8) (min (D/24) (min (r/8) (min (v/2) (r₀/6))))
  have ep:0<ρ:=lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have h₁:ρ≤ε/8:=min_le_left _ _
  have h₂:ρ≤D/24:=(min_le_right _ _).trans (min_le_left _ _)
  have h₃:ρ≤r/8:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₄:ρ≤v/2:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h₅:ρ≤r₀/6:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨ρ,ep,?_⟩
  intro k
  obtain ⟨b,bt,cb⟩:=components (5*ρ) (by positivity) (by linarith)
  have big:=conc (ball x ρ) (ball_mem_nhds x ep)
  have fin:(k:ℝ≥0∞)*b<⊤:=ENNReal.mul_lt_top (by simp) bt
  filter_upwards [disks,cb,ang,big.eventually (Ioi_mem_nhds fin),transfer (5*ρ) (by positivity) (by linarith)] with j gs bd tilt high color
  let Z:=fun p:s.carrier=>a j • coordinateToEuclidean (s.position p)
  let U:=T∩(Z ⁻¹' ball x ρ)
  let V:=Z ⁻¹' ball x (10*ρ)
  have bound(p:s.carrier)(hp:p∈U):(ENNReal.ofReal (a j))^2*s.physicalRiemannianArea (connectedComponentIn V p)≤b:=by
    have pc:dist (Z p) x<ρ:=hp.2
    simpa only [show 2*(5*ρ)=10*ρ by ring] using bd p (by change dist (Z p) x<5*ρ;linarith)
  obtain ⟨F,card,real⟩:=many_real_components_of_large_weighted_area s.physicalRiemannianArea (U:=U) (V:=V)
    (inter_subset_right.trans (preimage_mono (ball_subset_ball (by linarith)))) bound k high
  have inj:Injective Z:=fun p q h=>s.closedEmbedding.injective (surfaceCartesianEquiv.symm.injective ((smul_right_injective E3 (ap j).ne') h))
  intro y ymem
  have dy:dist y x<ρ:=mem_ball.mp ymem
  have hits(p:s.carrier)(hp:p∈U):∃q∈connectedComponentIn V p,∃t:ℝ,|t|<ε ∧ Z q=y+t • n ∧ q∈W:=by
    have pc:dist (Z p) x<ρ:=hp.2
    obtain ⟨G⟩:=gs p (pc.trans_le (by linarith))
    have σ:∃α:ℝ,(α=1 ∨ α= -1) ∧ ‖n-α • N p‖≤1/4:=by
      rcases tilt p (pc.trans_le (by linarith)) with plus|minus
      · exact ⟨1,Or.inl rfl,by simpa only [one_smul,norm_sub_rev n (N p)] using plus.le⟩
      · exact ⟨-1,Or.inr rfl,by simpa only [neg_one_smul,sub_neg_eq_add,add_comm n (N p)] using minus.le⟩
    have py:dist (Z p) y<2*ρ:=by linarith only [dist_triangle_right (Z p) y x,pc,dy]
    obtain ⟨q,hq,t,close,eq⟩:=tangent_graph_component_meets_fixed_normal_line (ap j) G (unit p) bp small un σ orth (show 0<2*ρ by positivity) (by linarith) py
    have near:dist (Z p) x<5*ρ:=by linarith
    have inside:=color p hp.1 near
    rw [show 2*(5*ρ)=10*ρ by ring] at inside
    have incl:ball y (4*(2*ρ))⊆ball x (10*ρ):=by
      intro w hw
      exact mem_ball.mpr (by linarith only [dist_triangle w y x,mem_ball.mp hw,dy,ep])
    have hq':q∈connectedComponentIn V p:=connectedComponentIn_mono p (preimage_mono incl) hq
    exact ⟨q,hq',t,close.trans_le (by linarith),eq,inside hq'⟩
  obtain ⟨T,num,hit⟩:=distinct_marked_component_normal_heights Z inj y n U V (·∈W) F real hits
  exact ⟨T,num.trans card,hit⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.marked_concentration_forces_uniform_multiplicity_on_all_nearby_normal_fibers
