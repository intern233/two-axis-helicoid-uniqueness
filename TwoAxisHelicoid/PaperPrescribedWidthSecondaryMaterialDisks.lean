import TwoAxisHelicoid.PaperPointDependentEquatorialNormalEvents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- The secondary zoom and requested geometric thickness can be prescribed
independently, including secondary zooms towards the primary singular origin. -/
theorem BlowdownRegularAtlas.secondary_actual_disk_with_prescribed_zoom_and_width
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    {N:s.carrier→E3} (nc:Continuous N) (uN:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (finer:(l:Filter ℕ)≤atTop) (iso:P⊆{0})
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {n:E3} (un:‖n‖=1)
    (planes:∀y:E3,inner ℝ y n=0→y∉P→A.leaf y={z:E3|inner ℝ z n=0}\P)
    (mult:∀y:E3,inner ℝ y n=0→y∉P→A.HasUnboundedNormalFiber y)
    {v:E3} (eq:inner ℝ v n=0) (vn:v≠0) (R ε:ℝ) (rp:0<R) (ep:0<ε) (k:ℕ):
    ∀ᶠ j in (l:Filter ℕ),Nonempty (PhysicalPlanarDiskFamily (fun q=>(a j/R) • coordinateToEuclidean (s.position q))
      v un (‖v‖/4) ε k):=by
  let y:=R • v
  have level:inner ℝ y n=0:=by simp only [y,real_inner_smul_left,eq,mul_zero]
  have yn:y≠0:=smul_ne_zero rp.ne' vn
  have out:y∉P:=fun h=>yn (iso h)
  have yp:0<‖y‖:=norm_pos_iff.mpr yn
  have norm:‖y‖=R*‖v‖:=by change ‖R • v‖=_;rw [norm_smul,Real.norm_of_nonneg rp.le]
  have emb:=mult y level out
  have plane:=planes y level out
  have flat(z:E3)(hz:z∈A.leaf y):inner ℝ z n=inner ℝ y n:=((Set.ext_iff.mp plane z).mp hz).1.trans level.symm
  have domain(w:ℂ)(hw:w∈ball (0:ℂ) (‖y‖/2)):y+concentrationPlaneInclusion un w∈A.leaf y:=by
    rw [plane]
    have zero:inner ℝ (concentrationPlaneInclusion un w) n=0:=(normalReferencePlane_mem n _).mp ((normalReferencePlaneCoordinates un) w).property
    refine ⟨by change inner ℝ (_+_) n=0;rw [inner_add_left,zero,add_zero,level],?_⟩
    intro p
    have s:y= -(concentrationPlaneInclusion un w):=eq_neg_of_add_eq_zero_left (iso p)
    have nw:‖y‖=‖w‖:=by rw [s,norm_neg,(concentrationPlaneProjection_properties un).2.2.2]
    linarith only [nw,mem_ball_zero_iff.mp hw,yp]
  have raw:=A.unbounded_fiber_gives_actual_ordered_euclidean_disks nc uN orth finer regular hits outside emb.choose un flat emb (‖y‖/4)
    (by linarith) (‖y‖/2) (by linarith) domain (R*ε) (mul_pos rp ep) k
  filter_upwards [raw] with j ⟨u,f,cont,data⟩
  obtain ⟨F⟩:=physical_planar_disk_family_of_actual_graphs (A.positive j) un u f cont data
  have rad:R⁻¹*(‖y‖/4)=‖v‖/4:=by rw [norm];field_simp
  have width:R⁻¹*(R*ε)=ε:=by field_simp
  have par:R⁻¹ • y=v:=inv_smul_smul₀ rp.ne' v
  have coeff:R⁻¹*a j=a j/R:=by rw [div_eq_inv_mul]
  exact ⟨by simpa only [rad,width,par,smul_smul,coeff] using F.dilate (inv_pos.mpr rp)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.secondary_actual_disk_with_prescribed_zoom_and_width
