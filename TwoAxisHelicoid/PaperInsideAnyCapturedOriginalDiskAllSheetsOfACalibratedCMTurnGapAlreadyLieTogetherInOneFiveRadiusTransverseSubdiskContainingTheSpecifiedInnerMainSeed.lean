import TwoAxisHelicoid.PaperAnEntireContinuouslyParametrizedSectorOfExistingOriginalMaterialInOneSpatialWindowLiesInASingleMaterialComponentAndItsTruePolarCoordinatesHaveUniformRadialSize
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem all_the_material_sheets_of_a_calibrated_colding_minicozzi_band_in_a_captured_original_disk_lie_in_one_transverse_subdisk_of_radius_between_four_and_five_times_the_calibration_radius_based_at_the_prescribed_inner_main_seed
    {M:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M][ChartedSpace ℂ M]
    (Y:M→Fin 3→ℝ)(emb:IsClosedEmbedding Y)(paths:∀p q:M,Joined p q)
    (reg:∀q,RegularImmersionChart Y (chartAt ℂ q))(min:∀q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {V:Set M}(op:IsOpen V)(K:closedBall (0:ℂ) 1≃ₜclosure V)(boundary:∀z:closedBall (0:ℂ) 1,z.val∈ball (0:ℂ) 1 ↔ (K z).val∈V)
    {lo ρ μ:ℝ}(lp:0<lo)(rp:0<ρ)(ls:3*lo≤2*ρ)(inRad:otherHalfCs*lo≤ρ/4)(small:μ≤ρ)
    (fence:∀q∈frontier V,5*ρ<dist (coordinateToEuclidean (Y q)) 0)
    {j:ℕ}{u:ℝ×ℝ→ℝ}{g:Fin j→ℝ×ℝ→ℝ}
    (sheets:OtherHalfOrderedSheets lo (2*ρ) 0 (10*Real.pi) u g)(two:OtherHalfTwoValuedGraph lo ((0+10*Real.pi)/2-Real.pi) u)
    (main:∀x∈Icc lo (2*ρ) ×ˢ Icc 0 (10*Real.pi+2*Real.pi),|u x|<μ ∧ ∃q∈V,Y q=otherHalfBandMap (x.1,x.2,u x))
    (mid:∀t:Fin j,∀x∈otherHalfBandStrip lo (2*ρ) 0 (10*Real.pi),∃q∈V,Y q=otherHalfBandMap (x.1,x.2,g t x))
    (p:M)(p0:Y p=otherHalfBandMap (lo,0,u (lo,0))):
    let X:=coordinateToEuclidean ∘ Y
    ∃T∈Ioo (4*ρ) (5*ρ),let A:=connectedComponentIn (V ∩ X ⁻¹' ball 0 T) p
      IsOpen A ∧ p∈A ∧ A⊆V ∧ MapsTo X A (ball 0 T) ∧ (∀q∈frontier A,4*ρ<dist (X q) 0) ∧
      (∃K':closedBall (0:ℂ) 1≃ₜclosure A,∀z:closedBall (0:ℂ) 1,z.val∈ball (0:ℂ) 1 ↔ (K' z).val∈A) ∧
      (∀x∈Icc lo (2*ρ) ×ˢ Icc 0 (10*Real.pi+2*Real.pi),∀q:M,Y q=otherHalfBandMap (x.1,x.2,u x) → q∈A) ∧
      ∀t:Fin j,∀x∈otherHalfBandStrip lo (2*ρ) 0 (10*Real.pi),∀q:M,Y q=otherHalfBandMap (x.1,x.2,g t x) → q∈A:=by
  classical
  intro X
  obtain ⟨T,Tlim,_,cut⟩:=thin_slab_transverse_subball_closed_disk_generic emb.continuous reg min op K boundary 0 (by positivity:0<4*ρ) (by linarith only [rp]:4*ρ<5*ρ) fence
  let O:=V ∩ X ⁻¹' ball 0 T
  let A:=connectedComponentIn O p
  let D:=Icc lo (2*ρ) ×ˢ Icc (0:ℝ) (10*Real.pi+2*Real.pi)
  let W:=otherHalfBandStrip lo (2*ρ) 0 (10*Real.pi)
  let Xb:=fun (h:ℝ×ℝ→ℝ)(x:ℝ×ℝ)=>otherHalfBandMap (x.1,x.2,h x)
  let o:D:=⟨(lo,0),⟨le_rfl,sheets.band.radii.le⟩,le_rfl,by linarith only [Real.pi_pos]⟩
  have nb(q:M)(r φ h:ℝ)(rr:r∈Icc lo (2*ρ))(low:|h|<μ)(eq:Y q=otherHalfBandMap (r,φ,h)):X q∈ball (0:E3) T:=by
    apply mem_ball_zero_iff.mpr
    change ‖coordinateToEuclidean (Y q)‖<T
    rw [eq];exact (the_physical_norm_of_a_true_polar_band_point_is_at_most_its_nonnegative_radius_plus_its_absolute_height r φ h (lp.le.trans rr.1)).trans_lt (by linarith only [rr.2,low,small,Tlim.1,rp])
  have primary(x:D):∃q∈O,Y q=Xb u x.val:=by
    obtain ⟨low,q,v,eq⟩:=main x.val x.property
    exact ⟨q,⟨v,nb q _ _ _ x.property.1 low eq⟩,eq⟩
  obtain ⟨q₀,base,eq₀⟩:=primary o
  have qp:q₀=p:=emb.injective (eq₀.trans p0.symm)
  have pp:p∈O:=qp ▸ base
  obtain ⟨opA,pA,_,_,maps,away,K',bd⟩:=cut p pp.1 pp.2
  let _ : ContractibleSpace D:=(show Convex ℝ D from (convex_Icc _ _).prod (convex_Icc _ _)).contractibleSpace ⟨o.val,o.property⟩
  have uCont:Continuous (fun x:D=>Xb u x.val):=otherHalfBandMap_continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk ((continuous_snd.comp continuous_subtype_val).prodMk (continuousOn_iff_continuous_domRestrict.mp sheets.band.continuousU)))
  have inA(x:ℝ×ℝ)(hx:x∈D)(q:M)(eq:Y q=Xb u x):q∈A:=a_continuously_parametrized_sector_of_existing_original_material_in_one_spatial_window_lies_in_the_same_material_component_as_every_one_of_its_points emb.isEmbedding _ uCont primary (x:=o) (y:=⟨x,hx⟩) p0 eq
  refine ⟨T,Tlim,opA,pA,(connectedComponentIn_subset _ _).trans inter_subset_left,maps,fun q hq=>Tlim.1.trans_eq (mem_sphere.mp (away q hq)).symm,⟨K',bd⟩,inA,?_⟩
  let φ:=5*Real.pi
  let θ:=(0+10*Real.pi)/2-Real.pi
  let x₀:ℝ×ℝ:=(3*lo/2,φ)
  have sx:x₀∈W:=⟨⟨by change lo<3*lo/2;linarith only [lp],by change 3*lo/2<2*ρ;linarith only [ls,lp]⟩,by change 0<5*Real.pi;positivity,by change 5*Real.pi<10*Real.pi;linarith only [Real.pi_pos]⟩
  have xx:x₀∈Icc lo (3*lo) ×ˢ Icc θ (θ+4*Real.pi):=by
    dsimp only [x₀,φ,θ];constructor <;> constructor <;> linarith only [lp,Real.pi_pos]
  have sub:Icc lo (3*lo) ×ˢ Icc θ (θ+4*Real.pi)⊆D:=by
    intro x hx;refine ⟨⟨hx.1.1,hx.1.2.trans ls⟩,?_,?_⟩ <;> have r:=hx.2.1 <;> have s:=hx.2.2 <;> dsimp only [θ] at r s <;> linarith only [r,s,Real.pi_pos]
  obtain ⟨_,a,av,ae⟩:=main x₀ (sub xx)
  have ac:a∈A:=inA _ (sub xx) a ae
  have image:otherHalfTwoValuedImage lo θ u ⊆ X '' V:=by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨_,b,bv,eb⟩:=main x (sub hx)
    exact ⟨b,bv,congrArg coordinateToEuclidean eb⟩
  have sd:X a∈otherHalfTwoValuedImage lo θ u:=⟨x₀,xx,congrArg coordinateToEuclidean ae.symm⟩
  have near:=otherHalf_lemmaII11 emb paths reg min op K boundary two (fun q hq=>(by linarith only [inRad,rp]:otherHalfCs*lo≤5*ρ).trans_lt (fence q hq)) image av sd
  intro t
  have secondary(x:W):∃q∈O,Y q=Xb (g t) x.val:=by
    obtain ⟨q,qv,eq⟩:=mid t x.val x.property
    have rr:x.val.1∈Icc lo (2*ρ):=⟨x.property.1.1.le,x.property.1.2.le⟩
    have bot:=abs_lt.mp (main (x.val.1,x.val.2+2*Real.pi) ⟨rr,by linarith only [x.property.2.1,Real.pi_pos],by linarith only [x.property.2.2]⟩).1
    have top:=abs_lt.mp (main x.val ⟨rr,x.property.2.1.le,by linarith only [x.property.2.2,Real.pi_pos]⟩).1
    have be:=sheets.between t _ x.property
    exact ⟨q,⟨qv,nb q _ _ _ rr (abs_lt.mpr ⟨bot.1.trans be.1,be.2.trans top.2⟩) eq⟩,eq⟩
  obtain ⟨b,bO,be⟩:=secondary ⟨x₀,sx⟩
  have ib:X b∈otherHalfInnerE0 lo θ u:=by
    refine ⟨Xb (g t) x₀,⟨(x₀.1,x₀.2,g t x₀),⟨⟨sx.1.1,?_⟩,⟨?_,?_⟩,(sheets.between t _ sx).1,(sheets.between t _ sx).2⟩,rfl⟩,congrArg coordinateToEuclidean be.symm⟩
    · change 3*lo/2<2*lo;linarith only [lp]
    · dsimp only [x₀,φ,θ];linarith only [Real.pi_pos]
    · dsimp only [x₀,φ,θ];linarith only [Real.pi_pos]
  have bc:b∈connectedComponentIn O a:=connectedComponentIn_mono a (inter_subset_inter_right V (preimage_mono (ball_subset_ball (by linarith only [inRad,Tlim.1,rp]:otherHalfCs*lo≤T)))) (near b bO.1 ib).1
  have bA:b∈A:=by change b∈connectedComponentIn O p;rw [connectedComponentIn_eq ac];exact bc
  let _ : ContractibleSpace W:=(show Convex ℝ W from (convex_Ioo _ _).prod (convex_Ioo _ _)).contractibleSpace ⟨x₀,sx⟩
  have gc:Continuous (fun x:W=>Xb (g t) x.val):=otherHalfBandMap_continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk ((continuous_snd.comp continuous_subtype_val).prodMk (continuousOn_iff_continuous_domRestrict.mp (sheets.continuousG t))))
  intro x hx q eq
  change q∈A
  rw [show A=connectedComponentIn O b from connectedComponentIn_eq bA]
  exact a_continuously_parametrized_sector_of_existing_original_material_in_one_spatial_window_lies_in_the_same_material_component_as_every_one_of_its_points emb.isEmbedding _ gc secondary (x:=⟨x₀,sx⟩) (y:=⟨x,hx⟩) be eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_the_material_sheets_of_a_calibrated_colding_minicozzi_band_in_a_captured_original_disk_lie_in_one_transverse_subdisk_of_radius_between_four_and_five_times_the_calibration_radius_based_at_the_prescribed_inner_main_seed
