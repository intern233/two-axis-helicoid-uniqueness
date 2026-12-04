import TwoAxisHelicoid.PaperAnchoredTwoDiskStableSeparator
import TwoAxisHelicoid.PaperDilatedDiskCutWindow
import TwoAxisHelicoid.PaperScaledThirdAxisComponents
import TwoAxisHelicoid.PaperTheorem15

noncomputable section
set_option maxHeartbeats 480000
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Function Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- An actual smooth Morrey least-area disk in the complement of the given
surface, with boundary outside the intermediate sphere and an
intersection with the indicated compact anchor. -/
def HasAnchoredMorreySeparator (Surf:Set E3) (c:E3) (R B tol:ℝ) (anchor:Set E3):Prop:=
  let Ω:=ball c R \ Surf
  ∃ ℓ:ℝ,0<ℓ ∧ 3*ℓ<tol ∧
    ∃ h:IsTubeRegionBarrier Surf Ω c R (6*ℓ) (tubeBarrier Ω Surf c R (3*ℓ)),
      ∃ γ:freeLoop h.positive,IsSmoothEmbeddedLoop (E:=E3) γ ∧
      (∀ θ,B-tol < dist (γ θ:E3) c) ∧
      ∃ (q:C(closedDisk,h.positive)) (Q:ℂ→h.positive),
        IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E:=E3)) h.smooth h.positive h.mem_positive) γ q ∧
        ∃ _:SmoothDiskExtension (E:=E3) q Q,
          (∀ z∈closedBall (0:ℂ) 1,tubeBarrier Ω Surf c R (3*ℓ) (Q z)=1) ∧
          (∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w=>(Q w:E3)) z) ∧
          (∀ z∈closedBall (0:ℂ) 1,(Q z:E3)∈Ω) ∧
          (barrierRegularLocus Q:Set ℂ)=ball (0:ℂ) 1 ∧ ∃ z:closedDisk,(q z:E3)∈anchor

theorem HasAnchoredMorreySeparator.mono_anchor {Surf A B:Set E3} {c:E3} {R t ε:ℝ}
    (h:HasAnchoredMorreySeparator Surf c R t ε A) (ab:A⊆B) : HasAnchoredMorreySeparator Surf c R t ε B:=by
  obtain ⟨ℓ,lp,small,h,γ,smooth,far,q,Q,mor,ext,core,harm,inside,unbr,z,hit⟩:=h
  exact ⟨ℓ,lp,small,h,γ,smooth,far,q,Q,mor,ext,core,harm,inside,unbr,z,ab hit⟩

/-- A connected tracked set in any narrow exterior axial ball window,
with a fixed lower point and a rotated upper point, yields an actual
stable disk on the homothetically scaled paper surface. -/
theorem scaled_axial_ball_window_yields_anchored_morrey_disks
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position) :
    let X:=coordinateToEuclidean ∘ s.position
    ∃ (D:ℝ) (J:s.carrier ≃ₜ s.carrier),0<D ∧ (∀ p,X (J p)=halfTurnY_E3 (X p)) ∧
      ∀ a:ℝ,0<a → ∀ t r b tol:ℝ,0<r → r<b → a*D+b≤|t| → 0<tol →
      let Y:=fun p:s.carrier=>a • X p
      let c:=coordinateToEuclidean ![0,t,0]
      ∀ K:Set s.carrier,IsPreconnected K → MapsTo Y K (ball c r) → ∀ p₁∈K,∀ w∈K,
        dist (Y (J w)) c+dist (Y (J w)) (Y p₁)<r →
        ∃ ρ∈Ioo r b,HasAnchoredMorreySeparator (range Y) c ρ r tol (closedBall (Y (J w)) (dist (Y (J w)) (Y p₁))) := by
  intro X
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  obtain ⟨D,J,dp,act,pairs⟩:=scaled_third_axis_balls_have_disjoint_rotated_components s horizontal vertical
  obtain ⟨D',_,cuts⟩:=paper_dilated_transverse_disk_cuts_in_every_window s
  refine ⟨max D D',J,dp.trans_le (le_max_left _ _),act,?_⟩
  intro a ap t r b tol rp rb far tp Y c K kc maps p₁ p₁k w wk room
  have normc:‖c‖=|t|:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [show ‖c‖^2=(_ :ℝ) from norm_coord_sq _]
    simp
  have far':a*D'+b≤‖c‖:=by rw [normc];exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ap.le) le_rfl).trans far
  obtain ⟨ρ,bounds,tr,disks⟩:=cuts a ap c r b rp rb far'
  let V:=Y ⁻¹' ball c ρ
  let U:=connectedComponentIn V w
  have kin:K⊆V:=fun z zk=>ball_subset_ball bounds.1.le (maps zk)
  have win:w∈V:=kin wk
  have path:K⊆U:=kc.subset_connectedComponentIn wk kin
  have scaleFar:a*D+ρ≤|t|:=(add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ap.le) bounds.2.le).trans far
  obtain ⟨jw,disj⟩:=pairs a ap t ρ scaleFar w win
  have out:J w∉U:=fun bad=>Set.disjoint_left.mp disj bad (mem_connectedComponentIn jw)
  have cx:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  have cY:Continuous Y:=(continuous_const (y:=a)).smul cx
  have vopen:IsOpen V:=isOpen_ball.preimage cY
  let Vo:TopologicalSpace.Opens s.carrier:=⟨U,vopen.connectedComponentIn⟩
  have inc:MapsTo Y Vo (ball c ρ):=fun p hp=>(connectedComponentIn_subset V w hp : p∈V)
  obtain ⟨edge,Dc,interior⟩:=disks w (show a • X w∈ball c ρ from win)
  let ss:=s.scale a ap
  let Ys:=fun p:s.carrier=>a • s.position p
  have same:coordinateToEuclidean ∘ Ys=Y:=funext fun p=>map_smul _ _ _
  have reg:∀ p,RegularImmersionChart Ys (chartAt ℂ p):=ss.regular_charts
  have em:IsClosedEmbedding Ys:=ss.closedEmbedding
  have mc:∀ p,coordinateMeanCurvature (Ys ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0:=ss.minimal
  have transv:∀ q:s.carrier,dist (coordinateToEuclidean (Ys q)) c=ρ → ∃ p:s.carrier,q∈(chartAt ℂ p).source ∧ ∃ v:ℂ,
      inner ℝ (coordinateToEuclidean (fderiv ℝ (Ys ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) q) v)) (c-coordinateToEuclidean (Ys q))≠0:=by
    intro q hq
    have eq:coordinateToEuclidean (Ys q)=Y q:=congrFun same q
    rw [eq] at hq ⊢
    exact tr q hq
  have inc':MapsTo (coordinateToEuclidean ∘ Ys) Vo (ball c ρ):=by rw [same];exact inc
  have edge':∀ v∈frontier (Vo:Set s.carrier),(coordinateToEuclidean ∘ Ys) v∈sphere c ρ:=by rw [same];exact edge
  have room':dist ((coordinateToEuclidean ∘ Ys) (J w)) c+dist ((coordinateToEuclidean ∘ Ys) (J w)) ((coordinateToEuclidean ∘ Ys) p₁)<r:=by
    rw [same];exact room
  refine ⟨ρ,bounds,?_⟩
  rw [←same]
  exact anchored_two_disk_stable_separator (Y:=Ys) (c:=c) (R:=ρ) (B:=r) (tol:=tol) em reg mc bounds.1 tp transv
    Vo inc' edge' Dc interior (p₁:=p₁) (p₂:=J w) (path p₁k) out room' (fun p _=>PathConnectedSpace.joined _ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.scaled_axial_ball_window_yields_anchored_morrey_disks
