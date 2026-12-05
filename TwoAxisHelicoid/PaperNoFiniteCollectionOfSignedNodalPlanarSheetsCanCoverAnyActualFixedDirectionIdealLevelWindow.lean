import TwoAxisHelicoid.PaperFiniteNodalDomainsOnAnyPlanarPatchOfAnActualAnalyticHeightBoundItsEntireFiber
import TwoAxisHelicoid.PaperAtEachPrescribedPhysicalHeightPlaneResidualExactConjugatesOccurEverywhereOnTheIdealCircle
import TwoAxisHelicoid.PaperHalfspacePhysicalCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- For the identical, arbitrarily prescribed physical unit normal and
holomorphic completion, a finite family of genuine planar patches with
finite signed nodal domains cannot cover even one far ideal window's
real height plane. The argument counts full fibers including critical
points and applies to any chosen real height, in particular zero. -/
theorem no_finite_family_of_planar_patches_with_finite_signed_nodal_domains_covers_one_actual_ideal_height_window
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rR:r<R)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀ K : Set M, IsCompact K → ∃ t > r, ∀ z : ℂ, r < ‖z‖ → ‖z‖ < t → d.symm z ∉ K)
    (t:ℝ)(rt:r<t)(tr:t≤R)(m:E3)(unit:‖m‖=1)(H:ℂ→ℂ)
    (hol:AnalyticOnNhd ℂ H {z:ℂ|r<‖z‖ ∧ ‖z‖<t})
    (height:∀z:ℂ,r<‖z‖→‖z‖<t→(H z).re=inner ℝ m (d.symm z:E3))
    (c:ℝ)(u:ℂ)(hu:‖u‖=r)(V:Set ℂ)(nv:V∈𝓝 u)(b B:ℝ)(rb:r<b)
    {ι:Type*}[Finite ι](f:ι→Schoenflies.Plane→ℂ)
    (emb:∀i,IsOpenEmbedding (f i))(within:∀i,range (f i)⊆{z:ℂ|r<‖z‖ ∧ ‖z‖<t})
    (plus:∀i,((connectedComponentIn {p:Schoenflies.Plane | c < (H (f i p)).re}) '' {p | c < (H (f i p)).re}).Finite)
    (minus:∀i,((connectedComponentIn {p:Schoenflies.Plane | (H (f i p)).re < c}) '' {p | (H (f i p)).re < c}).Finite)
    (cover:∀z∈V,r<‖z‖→‖z‖< min t b→B<‖(d.symm z:E3)‖→inner ℝ m (d.symm z:E3)=c→∃i,z∈range (f i)):False:=by
  classical
  let Ω:Set ℂ:={z|r<‖z‖ ∧ ‖z‖<t}
  obtain ⟨O,coord⟩:=exists_isometry_with_prescribed_third_coordinate m unit
  have geom(z:ℂ)(lo:r<‖z‖)(hi:‖z‖<t):(H z).re=(O (d.symm z:E3)-0) 2:=by
    rw [sub_zero,coord,real_inner_comm,height z lo hi]
  obtain ⟨G,_,gd,all⟩:=each_exact_physical_height_plane_has_a_residual_set_of_exact_conjugate_values_at_every_ideal_mark_of_the_original_end
    s hs j jp normal hS d rp rR ad target cofinal t rt tr O 0 H hol geom c
  obtain ⟨lo,loG,below⟩:=gd.exists_mem_open isOpen_Iio (show (Iio (0:ℝ)).Nonempty from ⟨-1,by norm_num⟩)
  obtain ⟨hi,hiG,above⟩:=gd.exists_mem_open isOpen_Ioi (show (Ioi (0:ℝ)).Nonempty from ⟨1,by norm_num⟩)
  obtain ⟨x,_,xr,xt,_,_,_,_,xv⟩:=(all lo loG u hu V nv b rb B).nonempty
  obtain ⟨z,_,zr,zt,_,_,_,_,zv⟩:=(all hi hiG u hu V nv b rb B).nonempty
  have non:∃a∈Ω,∃q∈Ω,H a≠H q:=by
    refine ⟨x,⟨xr,xt.trans_le (min_le_left _ _)⟩,z,⟨zr,zt.trans_le (min_le_left _ _)⟩,?_⟩
    rw [xv,zv]
    intro eq
    have same:=congrArg Complex.im eq
    simp at same
    exact (lt_trans below above).ne same
  let w:ℂ:=(c:ℂ)+I*(lo:ℂ)
  have wr:w.re=c:=by simp [w]
  have finite(i:ι):{p:Schoenflies.Plane | H (f i p)=w}.Finite:=by
    apply finite_signed_nodal_domains_on_a_planar_patch_of_a_nonconstant_holomorphic_height_give_finite_full_fibers
      (complex_open_annulus_isPreconnected rp.le) H hol non (f i) (emb i) (within i) w
    · simpa only [wr] using plus i
    · simpa only [wr] using minus i
  have joined:(⋃i:ι,f i '' {p:Schoenflies.Plane | H (f i p)=w}).Finite:=Set.finite_iUnion (fun i=>(finite i).image (f i))
  apply all lo loG u hu V nv b rb B
  apply joined.subset
  rintro z ⟨zV,low,cut,_,_,far,ax,val⟩
  have hh:inner ℝ m (d.symm z:E3)=c:=by rw [←height z low (cut.trans_le (min_le_left _ _)),geom z low (cut.trans_le (min_le_left _ _))];exact ax
  obtain ⟨i,p,rfl⟩:=cover z zV low cut far hh
  exact mem_iUnion.mpr ⟨i,p,val,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_finite_family_of_planar_patches_with_finite_signed_nodal_domains_covers_one_actual_ideal_height_window
