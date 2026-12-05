import TwoAxisHelicoid.PaperAllMaterialCurvatureVanishesOnOneFlatLeaf
import TwoAxisHelicoid.PaperSameFilterMaterialNormalLimitOnFlatLevel
import TwoAxisHelicoid.PaperEquatorialOriginalRescaledCurvatureVanishes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Every original scaling admits a coupled atlas whose off-axis
physical points lie on regular flat levels normal to the fixed axis. -/
def HasFullPuncturedFlatLevelsAtEveryOriginalScale (s:PaperSurface)(m:E3):Prop:=
  ∀a:ℕ→ℝ,(∀j,0<a j)→Tendsto a atTop (𝓝 0)→
    ∃(k:ℕ→ℕ)(S L:Set E3)(l:Ultrafilter ℕ)(A:BlowdownRegularAtlas s (a ∘ k) l S L),
      StrictMono k ∧ (l:Filter ℕ)≤atTop ∧
      (∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a (k j) • coordinateToEuclidean (s.position p)∈V→
        surfaceCurvatureScale (fun q=>a (k j) • s.position q) p≤B) ∧
      (∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a (k j) • coordinateToEuclidean (s.position p)∈V) ∧
      (∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a (k j) • coordinateToEuclidean (s.position p)∉V) ∧
      ∀x:E3,x≠inner ℝ x m • m→x∈L\S ∧ IsFlatBlowdownPlane A m (inner ℝ x m)

/-- A common full foliation on all raw scales forces both the actual
unoriented normal and radius times curvature to flatten uniformly on
every original cone whose directions stay away from the polar axis. -/
theorem full_regular_levels_on_all_scales_force_uniform_original_flattening_outside_every_axial_cone
    (s:PaperSurface){N:s.carrier→E3}(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (m:E3)(all:HasFullPuncturedFlatLevelsAtEveryOriginalScale s m){κ ε:ℝ}(kp:0<κ)(ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    ∃R>0,∀p:s.carrier,R≤‖X p‖→κ≤‖‖X p‖⁻¹ • X p-inner ℝ (‖X p‖⁻¹ • X p) m • m‖→
      ‖X p‖*surfaceCurvatureScale s.position p<ε ∧ (‖N p-m‖<ε ∨ ‖N p+m‖<ε):=by
  classical
  intro X
  let good:=fun (p:s.carrier)=>‖X p‖*surfaceCurvatureScale s.position p<ε ∧ (‖N p-m‖<ε ∨ ‖N p+m‖<ε)
  let off:=fun x:E3=>‖x-inner ℝ x m • m‖
  have hh:Continuous (fun x:E3=>inner ℝ x m):=continuous_id.inner continuous_const
  have cp:Continuous (fun x:E3=>inner ℝ x m • m):=hh.smul continuous_const
  have oc:Continuous off:=(continuous_id.sub cp).norm
  by_contra no
  have bad(i:ℕ):∃p:s.carrier,(i:ℝ)+1≤‖X p‖ ∧ κ≤off (‖X p‖⁻¹ • X p) ∧ ¬good p:=by
    by_contra! never
    exact no ⟨(i:ℝ)+1,by positivity,fun p far away=>never p far away⟩
  choose p far away fail using bad
  let a(i:ℕ):=(‖X (p i)‖)⁻¹
  let f(i:ℕ):=a i • X (p i)
  have rp(i:ℕ):0<‖X (p i)‖:=lt_of_lt_of_le (by positivity:0<(i:ℝ)+1) (far i)
  have ap(i:ℕ):0<a i:=inv_pos.mpr (rp i)
  have sh:Tendsto a atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (fun i=>(by linarith:(i:ℝ)≤(i:ℝ)+1).trans (far i)) tendsto_natCast_atTop_atTop)
  have nm(i:ℕ):‖f i‖=1:=by
    change ‖a i • X (p i)‖=1
    rw [norm_smul,Real.norm_of_nonneg (ap i).le];exact inv_mul_cancel₀ (rp i).ne'
  obtain ⟨x,_,k,inc,conv⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq
    (show ∀i,f i∈sphere (0:E3) 1 from fun i=>mem_sphere_zero_iff_norm.mpr (nm i))
  have kx:κ≤off x:=le_of_tendsto_of_tendsto' tendsto_const_nhds (oc.continuousAt.tendsto.comp conv) (fun i=>away (k i))
  have non:x≠inner ℝ x m • m:=by
    intro e
    have vanish:off x=0:=by dsimp [off];rw [sub_eq_zero.mpr e,norm_zero]
    linarith
  obtain ⟨j,S,L,l,A,mono,finer,reg,hits,outside,planes⟩:=all (a ∘ k) (fun i=>ap _) (sh.comp inc.tendsto_atTop)
  let q:=p ∘ k ∘ j
  have cv:Tendsto (fun i=>(a ∘ k ∘ j) i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 x):=
    (conv.comp mono.tendsto_atTop).mono_left finer
  obtain ⟨xr,flat⟩:=planes x non
  obtain ⟨d,dp,small⟩:=all_actual_sheets_near_one_flat_leaf_have_vanishing_rescaled_curvature A finer reg outside xr flat.1
    (flat.2.2.2 x xr rfl) ep
  let n:=N ∘ q
  have sphereEvent:∀ᶠ i in (l:Filter ℕ),n i∈sphere (0:E3) 1:=.of_forall fun i=>mem_sphere_zero_iff_norm.mpr (unit _)
  obtain ⟨b,_,nb⟩:=(isCompact_sphere (0:E3) 1).ultrafilter_le_nhds' (l.map n) sphereEvent
  have bn:Tendsto n (l:Filter ℕ) (𝓝 b):=nb
  have signs:=same_filter_material_normal_limit_on_flat_level unit orth A finer reg hits outside xr flat rfl cv bn
  have near:∀ᶠ i in (l:Filter ℕ),‖N (q i)-m‖<ε ∨ ‖N (q i)+m‖<ε:=by
    have close:=Metric.tendsto_nhds.mp bn ε ep
    filter_upwards [close] with i hi
    rcases signs with h|h
    · exact Or.inl (by simpa only [h,n,dist_eq_norm,Function.comp_apply] using hi)
    · exact Or.inr (by simpa only [h,n,dist_eq_norm,sub_neg_eq_add,Function.comp_apply] using hi)
  have nearby:=Metric.tendsto_nhds.mp cv d dp
  obtain ⟨i,cur,here,tilt⟩:=(small.and (nearby.and near)).exists
  apply fail (k (j i))
  refine ⟨?_,tilt⟩
  have bound:=cur (q i) here
  have scaled:surfaceCurvatureScale s.position (q i)<ε/‖X (q i)‖:=by
    simpa only [Function.comp_apply,a,div_eq_mul_inv,q] using bound
  exact (mul_comm (‖X (q i)‖) _).trans_lt ((lt_div_iff₀ (rp _)).mp scaled)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.full_regular_levels_on_all_scales_force_uniform_original_flattening_outside_every_axial_cone
