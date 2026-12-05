import TwoAxisHelicoid.PaperIndependentPhysicalScaleForDeepDetachedMaterialGraphs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- A disk of original material passing near the raw origin. Its
orthogonal projection to the plane at its center is exactly one-to-one.
Every point stays detached from the genus core on the chosen window. -/
structure DetachedFlatMaterialDisk {M:Type*}[TopologicalSpace M](Y N:M→E3)(core:M)(A T ε:ℝ) where
  p:M
  chart:E3→M
  center:‖Y p‖<ε
  root:chart 0=p
  continuous:ContinuousOn chart (ball 0 T)
  graph:∀u∈ball 0 T,inner ℝ u (N p)=0→
    chart u∉connectedComponentIn (Y ⁻¹' ball 0 A) core ∧
      dist (Y (chart u)) u<ε ∧ ‖N (chart u)-N p‖<ε ∧
      fixedNormalProjection (N p) (Y (chart u)-Y p)=u

/-- Arbitrarily deep detached points converging to the normalized origin
produce one genuine, nearly flat graph of arbitrary fixed radius passing
across the origin on the same sequence, with its entire graph detached. -/
theorem detached_marks_at_the_origin_give_genuine_whole_material_disks
    (s:PaperSurface)(core:s.carrier){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (a:ℕ→ℝ)(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0)):
    let X:=coordinateToEuclidean ∘ s.position
    (∀A ρ:ℝ,0<ρ→∀ᶠ i:ℕ in atTop,let Y:=fun w=>a i • X w
      ∃p:s.carrier,dist (Y p) 0<ρ ∧ p∉connectedComponentIn (Y ⁻¹' ball 0 A) core)→
    ∀A T ε:ℝ,0<T→0<ε→∀ᶠ i:ℕ in atTop,
      Nonempty (DetachedFlatMaterialDisk (fun w=>a i • X w) (N ∘ X) core A T ε):=by
  intro X detached A T ε tp hp
  obtain ⟨e,C,ep,cp,data⟩:=detached_material_graph_in_arbitrary_physical_scale
  obtain ⟨B,bp,rows⟩:=data s core normal
  have lim(c:ℝ):Tendsto (fun v:ℝ=>c/v) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul c
  obtain ⟨S,sp,sa,room,angle,flat,turn⟩:=((eventually_gt_atTop (0:ℝ)).and ((eventually_ge_atTop A).and
    (((lim (1+4*T)).eventually_lt_const ep).and (((lim (4*C*T)).eventually_lt_const (show (0:ℝ)<1/4 by norm_num)).and
    (((lim (16*C*T^2)).eventually_lt_const (half_pos hp)).and ((lim (4*C*T)).eventually_lt_const hp)))))).exists
  have l:Tendsto (fun i=>B*a i) atTop (𝓝 0):=by simpa only [mul_zero] using shr.const_mul B
  filter_upwards [detached S (min 1 (ε/2)) (lt_min zero_lt_one (half_pos hp)),l.eventually_lt_const sp] with i marks size
  let Y:=fun w=>a i • X w
  let R:=S/a i
  have ai:=ap i
  have big:B≤R:=((lt_div_iff₀ ai).mpr size).le
  have eq:a i*R=S:=by dsimp [R];field_simp
  have sets:Y ⁻¹' ball 0 S=X ⁻¹' ball 0 R:=by
    ext w
    change a i • X w∈ball 0 S ↔ X w∈ball 0 R
    rw [mem_ball_zero_iff,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ai.le]
    exact (mul_comm (a i) ‖X w‖) ▸ (lt_div_iff₀ ai).symm
  obtain ⟨p,small,miss⟩:=marks
  change dist (Y p) 0< min 1 (ε/2) at small
  rw [dist_zero_right] at small
  change p∉connectedComponentIn (Y ⁻¹' ball 0 S) core at miss
  rw [sets] at miss
  have room':‖Y p‖+4*T<e*(a i*R):=by rw [eq];linarith only [small,min_le_left (1:ℝ) (ε/2),(div_lt_iff₀ sp).mp room]
  have tilt:4*C*T/(a i*R)≤1/4:=by rw [eq];exact angle.le
  obtain ⟨f,f0,fc,graph⟩:=rows (a i) R T p ai big tp miss room' tilt
  have cent:‖Y p‖<ε/2:=small.trans_le (min_le_right _ _)
  refine ⟨⟨p,f,by linarith only [cent,hp],f0,fc,?_⟩⟩
  intro u hu ort
  obtain ⟨inV,err,tiltU,pr⟩:=graph u hu ort
  rw [eq] at err tiltU
  have us:‖u‖≤T:=(mem_ball_zero_iff.mp hu).le
  have non:0≤16*C/S:=by positivity
  have upper:16*C/S*‖u‖^2≤16*C*T^2/S:=by calc
    _ ≤16*C/S*T^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) us 2) non
    _ =_:=by ring
  have nor:4*C/S*‖u‖≤4*C*T/S:=(mul_le_mul_of_nonneg_left us (show 0≤4*C/S by positivity)).trans_eq (by ring)
  refine ⟨?_,?_,tiltU.trans_lt (nor.trans_lt turn),pr⟩
  · intro reached
    have sub:Y ⁻¹' ball 0 A⊆X ⁻¹' ball 0 R:=sets ▸ (preimage_mono (ball_subset_ball sa))
    have hit:=connectedComponentIn_mono core sub reached
    have same:connectedComponentIn (X ⁻¹' ball 0 R) p=connectedComponentIn (X ⁻¹' ball 0 R) core:=
      (connectedComponentIn_eq inV).trans (connectedComponentIn_eq hit).symm
    exact miss (same ▸ mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_,inV⟩))
  · have deviation:dist (Y (f u)) (Y p+u)<ε/2:=err.trans_lt (upper.trans_lt flat)
    have gap:dist (Y p+u) u=‖Y p‖:=by rw [dist_eq_norm,add_sub_cancel_right]
    exact (dist_triangle (Y (f u)) (Y p+u) u).trans_lt (by rw [gap];linarith only [deviation,cent])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.detached_marks_at_the_origin_give_genuine_whole_material_disks

