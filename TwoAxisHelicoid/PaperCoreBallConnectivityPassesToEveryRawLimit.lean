import TwoAxisHelicoid.PaperConnectedSupportCompactLimit
import TwoAxisHelicoid.PaperDeepNoncoreRadiusSequence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology RealInnerProductSpace
/-- Uniform relative connectivity to the original core gives an actual
compact connected bridge to every limit point, in every shrinking blowdown. -/
theorem core_connectivity_gives_quantitatively_connected_blowdown_support
    (s:PaperSurface)(core:s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    (∃ε>0,∃B>0,∀R:ℝ,B≤R→∀q:s.carrier,‖X q‖<ε*R→q∈connectedComponentIn (X ⁻¹' ball 0 R) core)→
    ∃C:ℝ,1<C ∧ ∀(a:ℕ→ℝ),(∀i,0<a i)→Tendsto a atTop (𝓝 0)→
      ∀L:Set E3,IsClosed L→(∀x∈L,∀V∈𝓝 x,∀ᶠ i:ℕ in atTop,∃q:s.carrier,a i • X q∈V)→
        (∀x∉L,∃V∈𝓝 x,∀ᶠ i:ℕ in atTop,∀q:s.carrier,a i • X q∉V)→
        ∀x∈L,∀r:ℝ,‖x‖<r→x∈connectedComponentIn (closedBall 0 (C*r)∩L) 0:=by
  intro X conn
  obtain ⟨ε,ep,B,bp,all⟩:=conn
  let C:=1+ε⁻¹
  have cp:1<C:=by dsimp [C];exact lt_add_of_pos_right 1 (inv_pos.mpr ep)
  have ec:1<ε*C:=by dsimp [C];rw [mul_add,mul_one,mul_inv_cancel₀ ep.ne'];linarith
  refine ⟨C,cp,?_⟩
  intro a ap sh L cl hits outside x xl r room
  have rp:0<r:=(norm_nonneg x).trans_lt room
  let Y:=fun i (q:s.carrier)=>a i • X q
  have ycont(i):Continuous (Y i):=(coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a i)
  have near:Tendsto (fun i=>Y i core) atTop (𝓝 0):=by simpa only [Y,zero_smul] using sh.smul_const (X core)
  have zl:(0:E3)∈L:=by
    by_contra miss
    obtain ⟨V,v,avoid⟩:=outside 0 miss
    obtain ⟨i,hit,off⟩:=((near.eventually v).and avoid).exists
    exact off core hit
  have cr:0<C*r:=mul_pos (zero_lt_one.trans cp) rp
  let T:=fun i=>C*r/a i
  have large:∀ᶠ i in atTop,B≤T i:=by
    filter_upwards [sh.eventually (gt_mem_nhds (div_pos cr bp))] with i hi
    exact (le_div_iff₀ (ap i)).mpr (by rw [mul_comm];exact ((lt_div_iff₀ bp).mp hi).le)
  have yc(i)(q:s.carrier):‖Y i q‖=a i*‖X q‖:=by change ‖a i • X q‖=_;rw [norm_smul,Real.norm_of_nonneg (ap i).le]
  let K:=closedBall (0:E3) (C*r)
  have h0:(0:E3)∈K:=mem_closedBall_self cr.le
  have hx:x∈K:=by apply mem_closedBall_zero_iff.mpr;exact room.le.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right cp.le rp.le)
  apply connected_component_of_confined_surface_bridges Y L cl outside (isCompact_closedBall _ _) ⟨h0,zl⟩ ⟨hx,xl⟩
  intro U un V vn
  have cross:=hits x xl (V∩ball 0 r) (inter_mem vn (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr room)))
  apply Filter.Eventually.frequently
  filter_upwards [near.eventually un,large,cross] with i start big mark
  obtain ⟨q,hv,hr⟩:=mark
  let D:=connectedComponentIn (X ⁻¹' ball 0 (T i)) core
  have qin:q∈D:=by
    apply all (T i) big
    apply (mul_lt_mul_iff_right₀ (ap i)).mp
    have loc:a i*‖X q‖<r:=yc i q ▸ mem_ball_zero_iff.mp hr
    have cmp:r<ε*C*r:=by simpa only [one_mul] using mul_lt_mul_of_pos_right ec rp
    have eq:a i*(ε*T i)=ε*C*r:=by dsimp [T];field_simp [(ap i).ne']
    rw [eq];exact loc.trans cmp
  have root:core∈D:=mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨q,qin⟩)
  refine ⟨Y i '' D,isPreconnected_connectedComponentIn.image _ (ycont i).continuousOn,?_,⟨_,mem_image_of_mem _ root,start⟩,⟨_,mem_image_of_mem _ qin,hv⟩⟩
  rintro z ⟨p,hp,rfl⟩
  refine ⟨mem_closedBall_zero_iff.mpr ?_,mem_range_self p⟩
  have small:‖X p‖<T i:=mem_ball_zero_iff.mp (connectedComponentIn_subset (X ⁻¹' ball 0 (T i)) core hp)
  rw [yc]
  exact ((mul_comm _ _).trans_lt ((lt_div_iff₀ (ap i)).mp small)).le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.core_connectivity_gives_quantitatively_connected_blowdown_support
