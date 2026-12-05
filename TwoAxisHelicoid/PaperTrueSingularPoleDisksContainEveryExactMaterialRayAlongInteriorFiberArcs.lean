import TwoAxisHelicoid.PaperSpatiallyConfinedOriginalDisksRealizeEveryIntermediateMaterialValue
import TwoAxisHelicoid.PaperRealCoordinateOffTwoIdealEndpoints
import TwoAxisHelicoid.PaperRoundAnnularRadialClusterMaximality
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- Interior points of a proper singular material fiber have a whole fixed ideal arc whose
exact rays penetrate each smaller spatial ball. Uniformity over the arc is along the
original filter, while the depth on each individual ray is permitted to vary. -/
theorem every_exact_material_ray_in_an_interior_ideal_arc_reaches_the_true_singular_point
    (s:PaperSurface){M:Set E3}(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ)(core:IsCompact d.sourceᶜ)
    {r R:ℝ}(rp:0<r)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    (a:ℕ→ℝ)(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (l:Ultrafilter ℕ)(fine:(l:Filter ℕ)≤atTop){z:E3}(nz:z≠0)
    (sing:∀U∈𝓝 z,∀C:ℝ,∀ᶠ i in atTop,∃q:s.carrier,
      a i • coordinateToEuclidean (s.position q)∈U ∧ C<surfaceCurvatureScale (fun w=>a i • s.position w) q)
    (w p:RoundEndIdealCircle r):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let F:=materialLimitFiber l X (d ∘ j) z
    (p:ℂ)∉F → {v:RoundEndIdealCircle r|(v:ℂ)∈F}∈𝓝 w →
    ∃V:Set ℂ,V∈𝓝 (w:ℂ) ∧ ∀t>r,∀b>0,∀ᶠ i in (l:Filter ℕ),∀v:RoundEndIdealCircle r,(v:ℂ)∈V →
      ∃q:s.carrier,X i q∈ball z b ∧ j q∈d.source ∧ r<‖d (j q)‖ ∧ ‖d (j q)‖<t ∧
        d (j q)=roundIdealRadialPoint v ‖d (j q)‖:=by
  intro X F miss inside
  have wf:(w:ℂ)∈F:=show w∈{v:RoundEndIdealCircle r|(v:ℂ)∈F} from mem_of_mem_nhds inside
  have wp:(w:ℂ)≠p:=fun eq=>miss (eq ▸ wf)
  have pn:(p:ℂ)≠0:=norm_pos_iff.mp (rp.trans_eq p.property.symm)
  let f:=roundBoundaryReal (w:ℂ) p
  let g:=roundBoundaryRealInverse (w:ℂ) p
  obtain ⟨cg,fg,gf⟩:=round_boundary_real_coordinate_inverse pn wp (w.property.trans p.property.symm)
  have fw:f w=0:=by simp [f,roundBoundaryReal,roundBoundaryLeft]
  have gw:g 0=(w:ℂ):=by rw [←fw];exact (gf _ (w.property.trans p.property.symm) wp).1
  let G(t:ℝ):RoundEndIdealCircle r:=⟨g t,(fg t).1.trans p.property⟩
  have cG:Continuous G:=cg.subtype_mk _
  have G0:G 0=w:=Subtype.ext gw
  have coverNear:{t:ℝ|(G t:ℂ)∈F}∈𝓝 (0:ℝ):=cG.continuousAt.preimage_mem_nhds (G0 ▸ inside)
  obtain ⟨ε,ep,localF⟩:=Metric.mem_nhds_iff.mp coverNear
  let k:=ε/2
  have kp:0<k:=half_pos ep
  have L:g (-k)∈F:=localF (by rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_neg,abs_of_pos kp];exact half_lt_self ep)
  have H:g k∈F:=localF (by rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos kp];exact half_lt_self ep)
  let V:={v:ℂ|v≠p ∧ f v∈Ioo (-k/2) (k/2)}
  have fc:ContinuousAt f (w:ℂ):= (gf _ (w.property.trans p.property.symm) wp).2
  have nv:V∈𝓝 (w:ℂ):=inter_mem (eventually_ne_nhds wp) (fc.preimage_mem_nhds
    (Ioo_mem_nhds (by rw [fw];linarith) (by rw [fw];linarith)))
  refine ⟨V,nv,?_⟩
  intro t rt b bp
  let P:=fun y:ℂ=>(r/‖y‖) • y
  have cP{y:ℂ}(yn:y≠0):ContinuousAt P y:=(continuousAt_const.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr yn)).smul continuousAt_id
  have normP{y:ℂ}(yn:y≠0):‖P y‖=r:=by
    rw [show P y=(r/‖y‖) • y from rfl,norm_smul,Real.norm_of_nonneg (div_nonneg rp.le (norm_nonneg _)),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr yn)]
  have fixed{y:ℂ}(h:‖y‖=r):P y=y:=by simp [P,h,rp.ne']
  let O:={y:ℂ|y≠0 ∧ P y≠p ∧ ‖y‖<t}
  have op:IsOpen O:=isOpen_iff_mem_nhds.mpr fun y hy=>inter_mem (eventually_ne_nhds hy.1)
    (inter_mem ((cP hy.1).preimage_mem_nhds (eventually_ne_nhds hy.2.1)) (continuous_norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds hy.2.2)))
  have hc:ContinuousOn (f ∘ P) O:=fun y hy=>((gf _ ((normP hy.1).trans p.property.symm) hy.2.1).2.comp (cP hy.1)).continuousWithinAt
  have round: F⊆sphere 0 r:=(raw_nonzero_singular_point_has_compact_connected_material_ideal_fiber s j jp d core rad a ap shr l fine nz sing).2.2
  have good:F⊆O:=by
    intro y hy
    have eq:=mem_sphere_zero_iff_norm.mp (round hy)
    exact ⟨norm_pos_iff.mp (eq ▸ rp),fun bad=>miss (( (fixed eq).symm.trans bad) ▸ hy),eq.trans_lt rt⟩
  have val(k:ℝ):(f ∘ P) (g k)=k:=by
    change f (P (g k))=k
    rw [fixed (show ‖g k‖=r from (fg k).1.trans p.property)]
    exact (fg k).2.2
  have samples:=actual_singular_disks_uniformly_realize_intermediate_material_values s j jp d core rad a ap shr l fine nz sing O op (f ∘ P) hc
    (g (-k)) (g k) (-k/2) (k/2) (by rw [val];linarith) (by rw [val];linarith) b bp good L H
  filter_upwards [samples] with i hit
  intro v hv
  obtain ⟨q,ball,src,loc,eq⟩:=hit (f v) ⟨hv.2.1.le,hv.2.2.le⟩
  let y:=d (j q)
  have yr:r<‖y‖:=((Set.ext_iff.mp target _).mp (d.map_source src)).1
  have py:P y=(v:ℂ):=((gf _ ((normP loc.1).trans p.property.symm) loc.2.1).1).symm.trans
    ((congrArg g eq).trans ((gf _ (v.property.trans p.property.symm) hv.1).1))
  refine ⟨q,ball,src,yr,loc.2.2,?_⟩
  change y=(‖y‖/r) • (v:ℂ)
  rw [←py,show P y=(r/‖y‖) • y from rfl,smul_smul]
  have eq:‖y‖/r*(r/‖y‖)=1:=by field_simp [rp.ne',(rp.trans yr).ne']
  rw [eq,one_smul]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_exact_material_ray_in_an_interior_ideal_arc_reaches_the_true_singular_point
