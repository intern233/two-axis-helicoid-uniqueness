import TwoAxisHelicoid.PaperLocalCurvatureOnMovingOriginalWindowsUniformlyBoundsTheTrueRiemannianAreaOfEveryConnectedPhysicalComponentMeetingItsSmallerConcentricBall
import TwoAxisHelicoid.PaperActualAreaConcentrationComponents
import TwoAxisHelicoid.PaperPhysicalComponentMeetsNormalLine
import TwoAxisHelicoid.PaperDistinctComponentFiberHeights
import TwoAxisHelicoid.PaperRawUniformNearbyUnorientedNormals
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology MeasureTheory
open scoped ContDiff Manifold ENNReal RealInnerProductSpace

/-- Along the same filter and on the fixed limiting normal itself, the real original
sheets attain arbitrarily many distinct heights in every height interval around zero. -/
theorem raw_regular_concentration_at_moving_centers_gives_infinite_normal_fiber
    (s:PaperSurface) {a:ℕ→ℝ} (ap:∀j,0<a j) {l:Filter ℕ} (x:ℕ→E3)
    (conc:∀ρ:ℝ,0<ρ→Tendsto (fun j=>s.rescaledPhysicalArea a j (ball (x j) ρ)) l (𝓝 ⊤))
    (reg:∃R:ℝ,0<R ∧ ∃ B:ℝ,∀ᶠ j in l,∀p:s.carrier,dist (a j • coordinateToEuclidean (s.position p)) (x j)<R →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (n:E3) (un:‖n‖=1) (angle:∃v:ℝ,0<v ∧ ∀ᶠ j in l,∀p:s.carrier,dist (a j • coordinateToEuclidean (s.position p)) (x j)<v →
      ‖N p-n‖<1/4 ∨ ‖N p+n‖<1/4):
    ∀ε:ℝ,0<ε→∀k:ℕ,∀ᶠ j in l,∃T:Finset ℝ,T.card=k ∧
      ∀t∈T,|t|<ε ∧ x j+t • n∈range (fun p=>a j • coordinateToEuclidean (s.position p)):=by
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  obtain ⟨B,D,bp,dp,small,disks⟩:=local_curvature_in_windows_with_moving_centers_gives_uniform_tangent_disks s ap x reg N nc unit orth
  obtain ⟨r,rp,components⟩:=local_curvature_in_windows_with_moving_centers_gives_uniform_physical_component_area s ap x reg N nc unit orth
  obtain ⟨v,vp,ang⟩:=angle
  intro ε ee k
  let ρ:=min (ε/4) (min (D/10) (min (r/4) (v/2)))
  have ep:0<ρ:=lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have h₁:ρ≤ε/4:=min_le_left _ _
  have h₂:ρ≤D/10:=(min_le_right _ _).trans (min_le_left _ _)
  have h₃:ρ≤r/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₄:ρ≤v/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨b,bt,cb⟩:=components (2*ρ) (by positivity) (by linarith)
  have big:=conc ρ ep
  have fin:(k:ℝ≥0∞)*b<⊤:=ENNReal.mul_lt_top (by simp) bt
  filter_upwards [disks,cb,ang,big.eventually (Ioi_mem_nhds fin)] with j gs bd tilt high
  let Z:=fun p:s.carrier=>a j • coordinateToEuclidean (s.position p)
  let U:=Z ⁻¹' ball (x j) ρ
  let V:=Z ⁻¹' ball (x j) (4*ρ)
  have bound(p:s.carrier)(hp:p∈U):(ENNReal.ofReal (a j))^2*s.physicalRiemannianArea (connectedComponentIn V p)≤b:=by
    have pc:dist (Z p) (x j)<ρ:=hp
    simpa only [show 2*(2*ρ)=4*ρ by ring] using bd p (by change dist (Z p) (x j)<2*ρ;linarith)
  obtain ⟨F,card,real⟩:=many_real_components_of_large_weighted_area s.physicalRiemannianArea (U:=U) (V:=V)
    (preimage_mono (ball_subset_ball (by linarith))) bound k high
  have inj:Injective Z:=fun p q h=>s.closedEmbedding.injective (surfaceCartesianEquiv.symm.injective ((smul_right_injective E3 (ap j).ne') h))
  have hits(p:s.carrier)(hp:p∈U):∃q∈connectedComponentIn V p,∃t:ℝ,|t|<ε ∧ Z q=x j+t • n:=by
    have pc:dist (Z p) (x j)<ρ:=hp
    obtain ⟨G⟩:=gs p (pc.trans_le (by linarith))
    have σ:∃α:ℝ,(α=1 ∨ α= -1) ∧ ‖n-α • N p‖≤1/4:=by
      rcases tilt p (pc.trans_le (by linarith)) with plus|minus
      · exact ⟨1,Or.inl rfl,by simpa only [one_smul,norm_sub_rev n (N p)] using plus.le⟩
      · exact ⟨-1,Or.inr rfl,by simpa only [neg_one_smul,sub_neg_eq_add,add_comm n (N p)] using minus.le⟩
    obtain ⟨q,hq,t,close,eq⟩:=tangent_graph_component_meets_fixed_normal_line (ap j) G (unit p) bp small un σ orth ep (by linarith) pc
    exact ⟨q,hq,t,close.trans_le (by linarith),eq⟩
  obtain ⟨T,num,hit⟩:=many_component_normal_hits_give_distinct_heights Z inj (x j) n U V F real hits
  exact ⟨T,num.trans card,hit⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_regular_concentration_at_moving_centers_gives_infinite_normal_fiber
