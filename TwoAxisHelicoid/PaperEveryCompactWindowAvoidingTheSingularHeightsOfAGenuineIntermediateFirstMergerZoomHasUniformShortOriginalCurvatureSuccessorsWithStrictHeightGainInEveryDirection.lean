import TwoAxisHelicoid.PaperEveryGenuineNonplanarRegularPointOfATranslatedOriginalSequenceHasPositiveHeightGainAndPersistentCurvatureOnTheSameArbitrarilyShortOriginalPathInEveryPrescribedDirection
import TwoAxisHelicoid.PaperAtEveryRegularPointOfAnIntermediateZoomAtAFirstMergerCurvatureCoreAllPlanarGermsHaveTheCommonNormalAndOccurExactlyAtTheTrueSingularHeights

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- Uniform simultaneous height and curvature lower bounds in every direction,
with arbitrarily small prescribed actual path budget. The compact window
may meet any number of components of the regular height gaps. -/
theorem uniformly_on_every_compact_window_avoiding_the_true_singular_heights_all_material_marks_have_short_curved_successors_with_definite_gain_in_every_direction
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (q:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (q i))
    let b:=fun i=>a i/t i
    let Z:=fun i=>coordinateToEuclidean ∘ centeredCurvatureDilation s.position (q i) (b i)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun x:E3=>inner ℝ n x
    Tendsto o (D.l:Filter ℕ) (𝓝 w) →
    Tendsto (fun i=>t i*surfaceCurvatureScale (fun z=>a i • s.position z) (q i)) (D.l:Filter ℕ) atTop →
    ∀K:Set E3,IsCompact K→(∀x∈K,H x∉H '' S) →∀R>0,∃c>0,∀ᶠ i in (D.l:Filter ℕ),
      ∀p:s.carrier,Z i p∈K →∀m:E3,‖m‖=1→∃v:s.carrier,HasShortPhysicalPath (Z i) p v R ∧
        c ≤ inner ℝ m (Z i v-Z i p) ∧ c ≤ surfaceCurvatureScale (fun z=>b i • s.position z) v := by
  classical
  intro o b Z S H ow high K compact gap R rp
  have classification:=all_flat_germs_at_regular_points_of_an_intermediate_first_merger_zoom_are_horizontal_and_occur_exactly_at_its_actual_singular_heights D nz wh flat normal q tp tz ow high
  let e:=fun k:ℕ=>1/((k:ℝ)+1)
  let B:=fun (k i:ℕ)(v:s.carrier×sphere (0:E3) 1)=>Z i v.1∈K ∧
    ¬∃z:s.carrier,HasShortPhysicalPath (Z i) v.1 z R ∧
      e k ≤ inner ℝ (v.2:E3) (Z i z-Z i v.1) ∧ e k ≤ surfaceCurvatureScale (fun w=>b i • s.position w) z
  by_contra fail
  have each(k:ℕ):∀ᶠ i in (D.l:Filter ℕ),∃v,B k i v:=by
    have ep:0<e k:=by dsimp only [e];positivity
    have no:¬∀ᶠ i in (D.l:Filter ℕ),∀p:s.carrier,Z i p∈K→∀m:E3,‖m‖=1→
        ∃v:s.carrier,HasShortPhysicalPath (Z i) p v R ∧ e k ≤ inner ℝ m (Z i v-Z i p) ∧ e k ≤ surfaceCurvatureScale (fun z=>b i • s.position z) v:=fun good=>fail ⟨e k,ep,good⟩
    filter_upwards [Ultrafilter.eventually_not.mpr no] with i bad
    push Not at bad
    obtain ⟨p,inside,m,mu,bad⟩:=bad
    exact ⟨(p,⟨m,mem_sphere_zero_iff_norm.mpr mu⟩),inside,fun ⟨v,path,gain,curved⟩=>(bad v path gain).not_ge curved⟩
  obtain ⟨k,far,ex⟩:=diverging_diagonal_of_eventually_each D.finer (fun k i=>∃v,B k i v) each
  let pair:=fun i=>if ok:∃v,B (k i) i v then ok.choose else (q i,⟨n,mem_sphere_zero_iff_norm.mpr flat.1⟩)
  let p:=fun i=>(pair i).1
  let m:=fun i=>((pair i).2:E3)
  have bad:∀ᶠ i in (D.l:Filter ℕ),B (k i) i (pair i):=ex.mono (fun i hi=>by simpa only [pair,dite_eq_left hi] using hi.choose_spec)
  obtain ⟨y,inK,cv⟩:=compact.ultrafilter_le_nhds' (D.l.map (fun i=>Z i (p i))) (bad.mono fun i hi=>hi.1)
  have unit(i:ℕ):‖m i‖=1:=mem_sphere_zero_iff_norm.mp (pair i).2.property
  have onSphere:∀ᶠ i in (D.l:Filter ℕ),m i∈sphere (0:E3) 1:=.of_forall fun i=>(pair i).2.property
  obtain ⟨u,inu,ml⟩:=(isCompact_sphere (0:E3) 1).ultrafilter_le_nhds' (D.l.map m) onSphere
  have free:y∉S:=fun h=>gap y inK (mem_image_of_mem H h)
  have nonflat(m:E3)(un:‖m‖=1)(g:HasCenteredOriginalFlatGerm s q b D.l m (inner ℝ m y) y):False:=gap y inK (((classification y free).1 m un g).2)
  obtain ⟨c,cp,good⟩:=every_mark_converging_to_a_regular_nonplanar_germ_has_a_true_curved_successor_with_positive_gain_in_any_converging_direction_within_arbitrarily_small_physical_length s q p D.l a t D.marks.positive tp normal m (mem_sphere_zero_iff_norm.mp inu) unit ml rp free cv nonflat
  have small:=((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp far).eventually_lt_const cp
  obtain ⟨i,no,⟨⟨v,path,gain,curve⟩,sm⟩⟩:=(bad.and (good.and small)).exists
  exact no.2 ⟨v,path,sm.le.trans gain,sm.le.trans curve⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniformly_on_every_compact_window_avoiding_the_true_singular_heights_all_material_marks_have_short_curved_successors_with_definite_gain_in_every_direction
