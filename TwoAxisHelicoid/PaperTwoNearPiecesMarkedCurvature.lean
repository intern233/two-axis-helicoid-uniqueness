import TwoAxisHelicoid.PaperTwoSheetsFlatComplementGraph
import TwoAxisHelicoid.PaperMarkedDiskFlatSeparatorEstimate
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace
noncomputable section
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The two-sheet curvature estimate at the near-center point of the disk.
The only other ball cuts used are regular cuts near that point. Its
constants depend only on the one-sided disk estimate and the universal
stable curvature constant. -/
theorem two_near_pieces_control_marked_disk_curvature (cm : OneSidedEmbeddedMinimalDiskEstimate) :
    ∃ k A : ℝ, 0<k ∧ k≤1/16 ∧ 1<A ∧
      ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
        {Y : M → Fin 3 → ℝ} (_ : IsClosedEmbedding Y) (_ : ∀ p,RegularImmersionChart Y (chartAt ℂ p))
        (_ : ∀ p,coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
        {c : E3} {r R : ℝ} (_ : 0<r) (_ : A*r<R) {p q : M} (_ : regularDiskCutAtPoint Y c R p),
        let X := coordinateToEuclidean ∘ Y
        let U := connectedComponentIn (X ⁻¹' ball c R) p
        X p∈ball c (k*r) → X q∈ball c (k*r) → q∉U → (∀ m∈U,Joined q m) →
        (∀ d∈ball c r,∃ ρ∈Ioo (2*r) (3*r),regularDiskCutAtPoint Y d ρ p) → surfaceCurvatureScale Y p≤r⁻¹ := by
  let ε:=cm.choose
  have ep : 0<ε := cm.choose_spec.1
  let k:= min ε 1 / 16
  have kp : 0<k := div_pos (lt_min ep one_pos) (by norm_num)
  have k1 : k≤1/16 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have kE : 16*k≤ε := by dsimp [k]; linarith [min_le_left ε 1]
  let C:=universalStableCurvatureConstant
  have c1 : 1≤C := universalStableCurvatureConstant_ge_one
  let l:=3200*C/k+120
  have kl : 3200*C≤k*l := by
    dsimp only [l]
    rw [mul_add, ←mul_div_assoc, mul_comm k (3200*C),mul_div_cancel_right₀ _ kp.ne']
    linarith
  have lbig : 120≤l := by
    have ha : 0≤3200*C/k := by positivity
    dsimp [l]; linarith
  have csmall : 160*C≤l := by nlinarith [mul_le_mul_of_nonneg_right k1 (show 0≤l by linarith)]
  let A:=3*l+8
  refine ⟨k,A,kp,k1,by dsimp [A]; linarith,?_⟩
  intro M _ _ _ _ Y emb reg minim c r R rp out p q cut X U pin qin apart path subcuts
  let L:=l*r
  have Lp : 0<L := mul_pos (by linarith) rp
  have rad : k*r<R := by dsimp [A] at out; nlinarith [mul_le_mul_of_nonneg_right k1 rp.le,mul_le_mul_of_nonneg_right lbig rp.le]
  have pm : X p∈ball c R := ball_subset_ball rad.le pin
  have openU : IsOpen U := by
    let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ _
    exact (isOpen_ball.preimage (tube_surface_isEmbedding emb).continuous).connectedComponentIn
  let V : TopologicalSpace.Opens M := ⟨U,openU⟩
  have maps : MapsTo X (V:Set M) (ball c R) := connectedComponentIn_subset _ _
  obtain ⟨edge,D,di⟩ := cut.2 pm
  let B:=3*L+7*r
  have Bsmall : B<R := by dsimp [A,B,L] at *; nlinarith
  have mult (v w : ℝ) (h : v≤w) : v*r≤w*r := mul_le_mul_of_nonneg_right h rp.le
  have nearfar : 3*(k*r)<B := by dsimp [B,L]; nlinarith [mult _ _ k1,mult _ _ lbig]
  have roof : 3*(k*r)+2*L≤B-r := by dsimp [B,L]; nlinarith [mult _ _ k1,mult _ _ lbig]
  have fit : 3*(40*r)≤2*L := by dsimp [L]; nlinarith [mult _ _ lbig]
  have inR : 40*r≤L := by dsimp [L]; nlinarith [mult _ _ lbig]
  have tilt : (2*C/L)*(40*r)≤1/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ Lp]
    dsimp [L]
    nlinarith [mult _ _ csmall]
  let h := (2*C/L)*(40*r)^2
  have hb : h≤k*r := by
    dsimp [h]
    rw [div_mul_eq_mul_div,div_le_iff₀ Lp]
    dsimp [L]
    nlinarith [mul_le_mul_of_nonneg_right kl (sq_nonneg r)]
  obtain ⟨n,G,center,unit,graph⟩ := actual_two_sheets_flat_complement_graph emb reg minim
    (mul_pos kp rp) nearfar Bsmall rp cut.1 V maps edge D di (mem_connectedComponentIn pm) apart pin qin path
    Lp (show 0<8*r by positivity) (show 4*(8*r)<40*r by linarith) roof fit inR tilt
  apply flat_complement_graph_controls_marked_disk_curvature cm emb reg minim rp (mul_pos kp rp)
    (show 0≤h by dsimp [h]; positivity) _ _ pin subcuts unit center graph
  · nlinarith [mult _ _ k1]
  · change 4*(k*r)+h<ε*r
    nlinarith [mult _ _ kE,mul_pos kp rp]
end
end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.two_near_pieces_control_marked_disk_curvature
