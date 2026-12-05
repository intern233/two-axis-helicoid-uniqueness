import TwoAxisHelicoid.PaperEveryTrueJointContactIsAnOriginalMaterialConjugateSample
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff

/-- A global choice of orientation identifies differences of analytic
conjugate heights with the real conormal differences on any physical unit disk. -/
theorem the_height_differences_of_any_analytic_disk_parameter_are_the_signed_geometric_conormal
    {D:Set E3}{Z:ℂ→E3}(maps:∀z∈complexUnitDisk,Z z∈D)
    (shape:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z))
    {m:E3}(R:PhysicalLeafConormalData D){H:ℂ→ℂ}(an:AnalyticOnNhd ℂ H complexUnitDisk)
    (height:∀z∈complexUnitDisk,(H z).re=inner ℝ (Z z) m):
    ∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∀z∈complexUnitDisk,∀w∈complexUnitDisk,
      (H z).im-(H w).im=σ*inner ℝ (coordinateToEuclidean (R.primitive (Z z))-
        coordinateToEuclidean (R.primitive (Z w))) m:=by
  let X:=surfaceCartesianEquiv ∘ Z
  let F:=R.primitive ∘ Z
  let V:=R.normal ∘ Z
  let U:=complexUnitDisk
  have diff(z:ℂ)(hz:z∈U):DifferentiableAt ℝ Z z:=(shape z hz).1.1.differentiableAt (by norm_num)
  have geo(z:ℂ)(hz:z∈U):(∀i,HarmonicAt (fun w=>X w i) z) ∧ ConformalCoordinateDerivatives X z ∧ Injective (fderiv ℝ X z):=by
    obtain ⟨ha,iso,reg⟩:=shape z hz
    obtain ⟨ha',iso'⟩:=euclidean_coordinate_data_of_harmonic_conformal ha iso
    refine ⟨ha',iso',?_⟩
    dsimp only [X]
    rw [fderiv_comp _ surfaceCartesianEquiv.differentiableAt (diff z hz),surfaceCartesianEquiv.fderiv]
    exact surfaceCartesianEquiv.injective.comp reg
  have localZ(z:ℂ)(hz:z∈U):∀ᶠ w in 𝓝 z,coordinateToEuclidean (X w)∈D:=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (fun w hw=>by simpa only [X,Function.comp_apply,surfaceEuclidean_toCartesian] using maps w hw)
  have xd(z:ℂ)(hz:z∈U):DifferentiableAt ℝ X z:=surfaceCartesianEquiv.differentiableAt.comp z (diff z hz)
  have nrm(z:ℂ)(hz:z∈U):∀v:ℂ,inner ℝ (coordinateToEuclidean (fderiv ℝ X z v)) (V z)=0:=by
    simpa only [V,X,Function.comp_apply,surfaceEuclidean_toCartesian] using R.orthogonal X z _ (xd z hz).hasFDerivAt (localZ z hz)
  have law(z:ℂ)(hz:z∈U):HasFDerivAt F ((-(rawCrossContinuous (surfaceCartesianEquiv (V z)))).comp (fderiv ℝ X z)) z:=by
    simpa only [F,V,X,Function.comp_def,surfaceEuclidean_toCartesian] using R.differential ℂ X z _ (xd z hz).hasFDerivAt (localZ z hz)
  have vc:ContinuousOn V U:=R.continuous_normal.comp (fun z hz=>(diff z hz).continuousAt.continuousWithinAt) maps
  obtain ⟨σ,sgn,analytic⟩:=actual_physical_height_pair_is_analytic_on_ball X geo V F vc (fun z hz=>R.unit _ (maps z hz)) nrm law (surfaceCartesianEquiv m)
  let G:=fun z=>((surfaceCartesianEquiv m ⬝ᵥ X z:ℝ):ℂ)+I*((σ*(surfaceCartesianEquiv m ⬝ᵥ F z):ℝ):ℂ)
  have dot(z:RawSpatialCoordinates):surfaceCartesianEquiv m ⬝ᵥ z=inner ℝ (coordinateToEuclidean z) m:=by
    rw [dotProduct_comm,←disk_cartesian_inner,surfaceEuclidean_toCartesian]
  have re(z:ℂ)(hz:z∈U):(G z-H z).re=0:=by
    simp only [G,add_re,mul_re,I_re,zero_mul,I_im,ofReal_im,mul_zero,add_zero,ofReal_re,sub_re,dot,X,Function.comp_apply,surfaceEuclidean_toCartesian,height z hz,sub_self]
  have isConn:IsConnected U:=isConnected_ball (by norm_num)
  have alg:AnalyticOnNhd ℂ (fun z=>G z-H z) U:=fun z hz=>(analytic z hz).sub (an z hz)
  obtain ⟨b,bc⟩:=alg.eq_const_of_re_eq_const re isOpen_ball isConn
  refine ⟨σ,sgn,?_⟩
  intro z hz w hw
  have eq:=congrArg Complex.im ((bc z hz).trans (bc w hw).symm)
  simp only [G,sub_im,add_im,mul_im,I_re,zero_mul,I_im,one_mul,ofReal_re,ofReal_im,zero_add,dot,F,Function.comp_apply] at eq
  rw [inner_sub_left,mul_sub]
  linarith only [eq]

/-- Any two finite joint contacts yield two samples of the original
end, with a limiting signed height-conjugate difference and no
additive normalization or moving reference sequence. -/
theorem each_pair_of_finite_joint_disk_contacts_is_realized_by_the_same_filter_original_end_companion_differences
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    (Y:s.carrier→RawSpatialCoordinates){D:Set E3}{Z:ℂ→E3}(maps:∀z∈complexUnitDisk,Z z∈D)
    (shape:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z))
    {m:E3}(R:PhysicalLeafConormalData D)(trace:OriginalEndCompanionTrace s a l Y D R.primitive)
    (hit:∀y∈D,∃p:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 y))
    {H:ℂ→ℂ}(an:AnalyticOnNhd ℂ H complexUnitDisk)(height:∀z∈complexUnitDisk,(H z).re=inner ℝ (Z z) m):
    ∃σ:ℝ,(σ=1 ∨ σ= -1) ∧
      ∀q:E3,∀v:ℂ,(q,v)∈closure ((fun z=>(Z z,H z)) '' complexUnitDisk) →
        ∀r:E3,∀w:ℂ,(r,w)∈closure ((fun z=>(Z z,H z)) '' complexUnitDisk) →
          ∃p b:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 q) ∧
            Tendsto (fun j=>a j • coordinateToEuclidean (s.position (b j))) (l:Filter ℕ) (𝓝 r) ∧
            Tendsto (fun j=>inner ℝ (a j • coordinateToEuclidean (Y (p j))-a j • coordinateToEuclidean (Y (b j))) m)
              (l:Filter ℕ) (𝓝 (σ*(v.im-w.im))):=by
  obtain ⟨σ,sign,exactH⟩:=the_height_differences_of_any_analytic_disk_parameter_are_the_signed_geometric_conormal maps shape R an height
  let X:=fun j (p:s.carrier)=>a j • coordinateToEuclidean (s.position p)
  let V:=fun j (p:s.carrier)=>a j • coordinateToEuclidean (Y p)
  have zero:(0:ℂ)∈complexUnitDisk:=by simp
  obtain ⟨base,cb⟩:=hit (Z 0) (maps 0 zero)
  let _:Nonempty s.carrier:=⟨base 0⟩
  let T:=fun j (p:s.carrier)=>(X j p,inner ℝ (V j p-V j (base j)) m)
  let P:(E3 × ℂ) → (E3 × ℝ):=fun y=>(y.1,σ*(y.2.im-(H 0).im))
  have pc:Continuous P:=continuous_fst.prodMk (continuous_const.mul ((Complex.continuous_im.comp continuous_snd).sub continuous_const))
  let C:Set (E3 × ℝ):={x|∃p:ℕ→s.carrier,Tendsto (fun j=>T j (p j)) (l:Filter ℕ) (𝓝 x)}
  have closed:IsClosed (P ⁻¹' C):=(all_same_filter_material_selection_limits_are_closed l finer T).preimage pc
  have contains:(fun z=>(Z z,H z)) '' complexUnitDisk⊆P ⁻¹' C:=by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨p,cp⟩:=hit (Z z) (maps z hz)
    have lim:Tendsto (fun j=>inner ℝ (V j (p j)-V j (base j)) m) (l:Filter ℕ) (𝓝 (inner ℝ (coordinateToEuclidean (R.primitive (Z z))-coordinateToEuclidean (R.primitive (Z 0))) m)):=(trace _ _ (maps z hz) (maps 0 zero) p base cp cb).inner (tendsto_const_nhds (x:=m))
    have eq:=exactH z hz 0 zero
    have e:σ*((H z).im-(H 0).im)=inner ℝ (coordinateToEuclidean (R.primitive (Z z))-coordinateToEuclidean (R.primitive (Z 0))) m:=by
      rw [eq];rcases sign with rfl|rfl <;> ring
    exact ⟨p,cp.prodMk_nhds (e ▸ lim)⟩
  refine ⟨σ,sign,?_⟩
  intro q v qv r w rw'
  obtain ⟨p,cp⟩:=closed.closure_subset_iff.mpr contains qv
  obtain ⟨b,cb'⟩:=closed.closure_subset_iff.mpr contains rw'
  obtain ⟨cp₁,cp₂⟩:=(Prod.tendsto_iff _ _).mp cp
  obtain ⟨cb₁,cb₂⟩:=(Prod.tendsto_iff _ _).mp cb'
  refine ⟨p,b,cp₁,cb₁,?_⟩
  change Tendsto (fun j=>inner ℝ (V j (p j)-V j (base j)) m) _ (𝓝 (σ*(v.im-(H 0).im))) at cp₂
  change Tendsto (fun j=>inner ℝ (V j (b j)-V j (base j)) m) _ (𝓝 (σ*(w.im-(H 0).im))) at cb₂
  simpa only [inner_sub_left,sub_sub_sub_cancel_right,←mul_sub,V] using cp₂.sub cb₂
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_height_differences_of_any_analytic_disk_parameter_are_the_signed_geometric_conormal
#print axioms TwoAxisHelicoid.Paper.each_pair_of_finite_joint_disk_contacts_is_realized_by_the_same_filter_original_end_companion_differences
