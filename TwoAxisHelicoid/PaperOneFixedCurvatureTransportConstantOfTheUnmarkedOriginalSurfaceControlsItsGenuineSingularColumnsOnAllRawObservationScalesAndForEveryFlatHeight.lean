import TwoAxisHelicoid.PaperSingleFlatDiskCurvature
import TwoAxisHelicoid.PaperRawEndLimit

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Matrix InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

private theorem uniform_regular_planar_disk_curvature
    (s:PaperSurface) {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V):
    let ε:=(dilated_surface_curvature_of_single_shallow_graph s).choose
    0<ε ∧ ε≤1 ∧ ∀(m:E3)(c:ℝ),IsFlatBlowdownPlane A m c →
      ∀(y:E3),inner ℝ y m=c→∀r:ℝ,0<r→12*r<‖y‖ →
      (∀u∈closedBall y (12*r),inner ℝ u m=c → u∉S) →
      ∀ᶠ n in (l:Filter ℕ),∀q:s.carrier,dist (a n • coordinateToEuclidean (s.position q)) y<ε*r/4 →
        surfaceCurvatureScale (fun t=>a n • s.position t) q≤1/r :=by
  intro ε
  obtain ⟨B,ep,el,bp,bound⟩:=(dilated_surface_curvature_of_single_shallow_graph s).choose_spec
  obtain ⟨N,nc,nu,no⟩:=paper_surface_exists_continuous_unit_normal s
  refine ⟨ep,el,?_⟩
  intro m c flat y yc r rp large avoid
  obtain ⟨T,orth,_,height⟩:=exists_orthogonal_frame_sending_normal_to_e3 flat.1
  let w:ℂ:=spatialGraphProjection 0 1 (T y.ofLp)
  let E(z:ℂ):E3:=coordinateToEuclidean (T.symm ![z.re,z.im,c])
  have h(z):inner ℝ (E z) m=c:=by rw [←height];change (T (T.symm _)) 2=c;simp
  have base:E w=y:=by
    have eq:(![w.re,w.im,c]:Fin 3→ℝ)=T y.ofLp:=by
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact ((height y).trans yc).symm
    change coordinateToEuclidean (T.symm _)=y
    rw [eq,T.symm_apply_apply];rfl
  have reg(z)(hz:z∈closedBall w (12*r)):E z∈L \ S:=by
    refine ⟨flat.2.1 (h z),avoid _ ?_ (h z)⟩
    change dist (E z) y≤12*r
    rw [←base]
    exact ((rotated_flat_slice_distance T orth c z w).le.trans hz)
  have tan(z)(hz:z∈closedBall w (12*r))(b)(hb:b∈A.leaf (E z))(v)(hv:v∈A.tangentPlane b):(T v) 2=0:=
    (height (coordinateToEuclidean v)).trans (flat.2.2.2 _ (reg z hz) (h z) b hb v hv)
  have graph:=regular_rotated_graph_on_compact_disk nc nu no A finer regular hits outside T orth w c (12*r) (ε*r/8)
    (by positivity) (by positivity) reg tan
  have far:∀ᶠ n in (l:Filter ℕ),a n*B+12*r≤‖y‖:=by
    apply finer
    have t:0<(‖y‖-12*r)/B:=div_pos (sub_pos.mpr large) bp
    filter_upwards [shrinks.eventually (eventually_lt_nhds t)] with n hn
    have :=(lt_div_iff₀ bp).mp hn;linarith
  filter_upwards [far,graph] with n fn gn
  obtain ⟨Φ,g,cΦ,sg,small,data⟩:=gn
  exact bound (a n) r (A.positive _) rp y fn T orth Φ g cΦ sg
    (by simpa only [height,yc] using small) data
/-- A single constant works for the original surface on all scales and
ultrafilters. Each sufficiently nearby true plane traps a physical curvature
singularity within that fixed multiple of its distance to the given one. -/
theorem on_each_unmarked_original_surface_one_spatial_transport_constant_works_simultaneously_on_every_true_blowdown_and_every_genuine_flat_height
    (s:PaperSurface):
    ∃C:ℝ,1≤C ∧ ∀{a:ℕ→ℝ} (D:RawEndLimit s a) {n:E3} {c:ℝ}, IsFlatBlowdownPlane D.atlas n c →
      ∀o∈D.P,o≠0 → C*|c-inner ℝ o n| < ‖o‖ →
        ∃w∈D.P,inner ℝ w n=c ∧ dist w o≤C*|c-inner ℝ o n| := by
  let ε:=(dilated_surface_curvature_of_single_shallow_graph s).choose
  have ep:0<ε:=(dilated_surface_curvature_of_single_shallow_graph s).choose_spec.choose_spec.1
  let G:ℝ:=8/ε
  have gp:0<G:=div_pos (by norm_num) ep
  let C:ℝ:=12*G+1
  have c1:1≤C:=by dsimp [C];linarith
  refine ⟨C,c1,?_⟩
  intro a D
  have estimate := (uniform_regular_planar_disk_curvature s D.atlas D.finer D.shrinks D.regular D.hits D.outside).2.2
  intro n c flat o so _ small
  let d:=|c-inner ℝ o n|
  by_cases same:c=inner ℝ o n
  · exact ⟨o,so,same.symm,by simp [same]⟩
  have dp:0<d:=abs_pos.mpr (sub_ne_zero.mpr same)
  let y:=o+(c-inner ℝ o n) • n
  have yc:inner ℝ y n=c:=by
    simp only [y,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1,one_pow,mul_one]
    ring
  have dy:dist y o=d:=by
    rw [dist_eq_norm,show y-o=(c-inner ℝ o n) • n by dsimp [y];abel,norm_smul,Real.norm_eq_abs,flat.1,mul_one]
  let r:=G*d
  have rp:0<r:=mul_pos gp dp
  have rad:12*r+d=C*d:=by dsimp [r,C];ring
  have origin:‖o‖≤d+‖y‖:=by simpa only [dist_zero_right,dist_comm o y,dy] using dist_triangle o y 0
  have room:12*r<‖y‖:=by change C*d<‖o‖ at small;linarith only [rad,origin,small]
  have threshold:ε*r/4=2*d:=by dsimp [r,G];field_simp;ring
  by_contra! no
  have avoid:∀w∈closedBall y (12*r),inner ℝ w n=c → w∉D.P:=by
    intro w hw height sw
    have upper:dist w o≤C*d:=calc
      dist w o≤dist w y+dist y o:=dist_triangle _ _ _
      _≤12*r+d:=add_le_add (mem_closedBall.mp hw) dy.le
      _=C*d:=rad
    exact (no _ sw height).not_ge upper
  have bd:=estimate n c flat y yc r rp room avoid
  have caught:=D.finer (D.singular o so (ball o (d/2)) (ball_mem_nhds _ (half_pos dp)) (1/r))
  obtain ⟨i,b,⟨q,near,high⟩⟩:=(bd.and caught).exists
  have close:dist (a i • coordinateToEuclidean (s.position q)) y<ε*r/4:=by
    have t:=dist_triangle (a i • coordinateToEuclidean (s.position q)) o y
    rw [dist_comm o y,dy] at t
    rw [threshold]
    linarith only [t,mem_ball.mp near,dp]
  exact high.not_ge (b q close)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_each_unmarked_original_surface_one_spatial_transport_constant_works_simultaneously_on_every_true_blowdown_and_every_genuine_flat_height
