import TwoAxisHelicoid.PaperInvolutiveDiskPair
import TwoAxisHelicoid.RawPerpendicularAxis
import TwoAxisHelicoid.PaperBlowdownUniformDiskTopology
import TwoAxisHelicoid.PaperTwoAxisBlowdownStructure

namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section

private theorem third_axis_point_norm (t : ℝ) : ‖coordinateToEuclidean ![0,t,0]‖=|t| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [norm_coord_sq,sq_abs]
  simp

/-- Away from the compact core, every ball centred on the third axis pairs
its components into disjoint open disks by the actual half-turn. The paired
points have exactly equal spatial distances to the centre. -/
theorem raw_third_axis_exterior_ball_paired_disks (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3→ℝ)∈range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3→ℝ)∈range s.position) :
    let X:=coordinateToEuclidean ∘ s.position
    ∃ (D : ℝ) (J : s.carrier ≃ₜ s.carrier),0<D ∧ Involutive J ∧
      (∀ p,X (J p)=halfTurnY_E3 (X p)) ∧
      ∀ (t r : ℝ),D+r≤|t| →
        let c:=coordinateToEuclidean ![0,t,0]
        let V:=X ⁻¹' ball c r
        ∀ p∈V,dist (X (J p)) c=dist (X p) c ∧
          J '' connectedComponentIn V p=connectedComponentIn V (J p) ∧
          Disjoint (connectedComponentIn V p) (connectedComponentIn V (J p)) ∧
          Nonempty (connectedComponentIn V p ≃ₜ complexUnitDisk) ∧
          Nonempty (connectedComponentIn V (J p) ≃ₜ complexUnitDisk) := by
  intro X
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier:=s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨S,man,charts⟩:=punctured_torus_minimal_induced_harmonic_atlas
    s.topologicalType s.smooth s.immersion s.minimal
  let _ : ChartedSpace ℂ s.carrier:=S
  let _ : IsManifold 𝓘(ℂ,ℂ) ω s.carrier:=man
  obtain ⟨f,fa,_,fm⟩:=horizontal_schwarz_on_original_surface s.closedEmbedding charts horizontal
  obtain ⟨g,ga,_,gm⟩:=vertical_schwarz_on_original_surface s.closedEmbedding charts vertical
  let J:=g.trans f
  have hol : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J := fa.comp_contMDiff ga f.continuous g.continuous
  have act (p : s.carrier) : s.position (J p)=halfTurnY (s.position p) := by
    change s.position (f (g p))=_
    rw [fm,gm]
    ext j;fin_cases j <;> simp [halfTurnY,halfTurnX,halfTurnZ]
  have inv : Involutive J := by
    intro p
    apply s.closedEmbedding.injective
    rw [act,act]
    ext j;fin_cases j <;> simp [halfTurnY]
  have actE (p : s.carrier) : X (J p)=halfTurnY_E3 (X p) := congrArg coordinateToEuclidean (act p)
  obtain ⟨B,Bp,disks⟩:=paper_all_ball_components_outside_core_are_open_disks s
  obtain ⟨a,ap,three⟩:=third_axis_intersection_exactly_three s horizontal vertical
  refine ⟨max B a+1,J,by linarith [le_max_left B a],inv,actE,?_⟩
  intro t r far
  dsimp only
  let c:=coordinateToEuclidean ![0,t,0]
  let V:=X ⁻¹' ball c r
  have cn : ‖c‖=|t| := third_axis_point_norm t
  have fixed : halfTurnY_E3 c=c := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [c,halfTurnY_E3,halfTurnY]
  have distances (p : s.carrier) : dist (X (J p)) c=dist (X p) c := by
    rw [actE,←fixed,halfTurnY_E3.dist_map,fixed]
  have keep : MapsTo J V V := fun x hx=> (distances x).le.trans_lt hx
  have free (x : s.carrier) (hx : x∈V) : J x≠x := by
    intro eq
    have a1:=(act x).symm.trans (congrArg s.position eq)
    have h0:=congrFun a1 0
    have h2:=congrFun a1 2
    change -(s.position x 0)=s.position x 0 at h0
    change -(s.position x 2)=s.position x 2 at h2
    have h0' : s.position x 0=0 := by linarith
    have h2' : s.position x 2=0 := by linarith
    have rep : s.position x=![0,s.position x 1,0] := by ext i;fin_cases i <;> simp [h0',h2']
    have value:= (three (s.position x 1)).mp ⟨x,rep⟩
    have small : ‖X x‖≤a := by
      change ‖coordinateToEuclidean (s.position x)‖≤a
      conv_lhs => rw [rep,third_axis_point_norm]
      rcases value with v|v|v
      · rw [v,abs_zero]
        exact ap.le
      · rw [v,abs_of_pos ap]
      · rw [v,abs_neg,abs_of_pos ap]
    have tri:=dist_triangle c (X x) (0:E3)
    rw [dist_zero_right,dist_zero_right,dist_comm] at tri
    have inside : dist (X x) c<r := hx
    linarith [le_max_right B a]
  have openV : IsOpen V := isOpen_ball.preimage (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  intro p hp
  have room : B+r≤‖c‖ := by linarith [le_max_left B a]
  have disk := disks r c room p hp
  obtain ⟨map,disj⟩:=disjoint_rotated_open_disk_components J inv hol openV keep free hp disk
  exact ⟨distances p,map,disj,disk,disks r c room (J p) (keep hp)⟩
end
end TwoAxisHelicoid.Paper
