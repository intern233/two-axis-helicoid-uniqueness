import TwoAxisHelicoid.PaperPhysicalAxialTurnPreservesConnectedSections
import TwoAxisHelicoid.PaperPhysicalDiskConormalHalfTurnTranslation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Matrix
open scoped Topology RealInnerProductSpace ContDiff

/-- The actual polar axis forces the sign at the basepoint. The
centered conjugate height is therefore odd everywhere on the invariant
disk, and on the connected component of the horizontal slice through
the axis its image is symmetric about zero. -/
theorem true_axial_disk_has_odd_centered_conjugate_height
    {m:E3}(axis:m=e1 ∨ m=e3){D:Set E3}(R:PhysicalLeafConormalData D)
    (invariant:trueMaterialAxisHalfTurn m '' D=D){t:ℝ}(near:∀ᶠ q in 𝓝 t,q • m∈D)
    (W:ℂ→E3)(onto:W '' ball (0:ℂ) 1=D)
    (regular:∀z∈ball (0:ℂ) 1,DifferentiableAt ℝ W z ∧ Injective (fderiv ℝ W z)):
    let H:=trueMaterialAxisHalfTurn m
    let p:=t • m
    let v:=fun y:E3=>inner ℝ (coordinateToEuclidean (R.primitive y)) m-inner ℝ (coordinateToEuclidean (R.primitive p)) m
    let K:=connectedComponentIn {y:E3|y∈D ∧ inner ℝ y m=inner ℝ p m} p
    (∀y∈D,R.normal (H y)= -H (R.normal y) ∧ v (H y)= -v y) ∧ H '' K=K ∧
      (fun a:ℝ=>-a) '' (v '' K)=v '' K:=by
  intro H p v K
  let Q:=cartesianTrueMaterialAxisHalfTurn m
  obtain ⟨hm,_,formula,cart,cross⟩:=true_axis_half_turn_acts_on_positions_and_conormal_cross_products axis
  have fixed:H p=p:=by change H (t • m)=_;rw [map_smul,hm]
  have maps:MapsTo H D D:=image_subset_iff.mp invariant.subset
  have hp:p∈D:=near.self_of_nhds
  let T:=Complex.reCLM.smulRight m
  let f:=fun z:ℂ=>p+T z
  have df:HasFDerivAt f T 0:=T.hasFDerivAt.const_add p
  have nearTime:Tendsto (fun z:ℂ=>t+z.re) (𝓝 0) (𝓝 t):=by
    have h:Continuous (fun z:ℂ=>t+z.re):=continuous_const.add Complex.continuous_re
    simpa using h.continuousAt (x:=(0:ℂ)) |>.tendsto
  have contains:∀ᶠ z in 𝓝 (0:ℂ),f z∈D:=(nearTime.eventually near).mono (fun z hz=>by simpa [f,T,p,add_smul] using hz)
  have perp:inner ℝ m (R.normal p)=0:=by simpa [f,T] using R.euclidean_test_normal df contains 1
  have seed:R.normal (H p)= -H (R.normal p):=by
    have e:inner ℝ (R.normal p) m=0:=(real_inner_comm _ _).trans perp
    rw [fixed,formula,e];simp
  have signs:=conormal_on_invariant_physical_disk_has_constant_reversing_sign R H maps W onto regular hp seed
  have shift:=invariant_disk_primitive_reverses_up_to_one_translation R H Q cart cross maps W onto regular hp seed
  have qheight(z:RawSpatialCoordinates):inner ℝ (coordinateToEuclidean (Q z)) m=inner ℝ (coordinateToEuclidean z) m:=by
    have e:coordinateToEuclidean (Q z)=H (coordinateToEuclidean z):=congrArg coordinateToEuclidean (cart (coordinateToEuclidean z)).symm
    rw [e]
    exact ((congrArg (fun u=>inner ℝ (H (coordinateToEuclidean z)) u) hm).symm.trans (H.inner_map_map ..))
  have odd(y:E3)(hy:y∈D):v (H y)= -v y:=by
    have e:=congrArg (fun z:RawSpatialCoordinates=>inner ℝ (coordinateToEuclidean z) m) (shift y hy)
    simp only [map_add,inner_add_left,qheight,fixed] at e
    change inner ℝ (coordinateToEuclidean (R.primitive (H y))) m-inner ℝ (coordinateToEuclidean (R.primitive p)) m=
      -(inner ℝ (coordinateToEuclidean (R.primitive y)) m-inner ℝ (coordinateToEuclidean (R.primitive p)) m)
    linarith
  have keep:H '' K=K:=true_axial_half_turn_preserves_connected_height_section axis invariant hp
  have kd:K⊆D:=fun y hy=>(connectedComponentIn_subset _ _ hy).1
  have moved(y:E3)(hy:y∈K):H y∈K:=keep ▸ mem_image_of_mem H hy
  refine ⟨fun y hy=>⟨signs y hy,odd y hy⟩,keep,?_⟩
  ext q
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨H y,moved y hy,odd y (kd hy)⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨v (H y),⟨H y,moved y hy,rfl⟩,by change -v (H y)=v y;rw [odd y (kd hy),neg_neg]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_axial_disk_has_odd_centered_conjugate_height
