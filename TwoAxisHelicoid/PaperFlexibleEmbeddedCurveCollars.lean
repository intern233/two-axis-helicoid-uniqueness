import TwoAxisHelicoid.PaperDisjointCompactCollarBands
import TwoAxisHelicoid.PaperAdditiveCollarCutCharacters

/-! The collar of each smooth embedded circle may be chosen in any open
neighborhood, retaining its actual singular intersection character. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology ContDiff Manifold BigOperators
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spinNormalCollar_character (gen : spinEmbeddedCirclesGenerate Y) (u : SpinEmbeddedCircle Y)
    (K : SpinAnnularCollar u.curve.map) (F : SpinThickMap Y) {a : OrientationCircle→ℝ} {δ : ℝ}
    (h : SpinNormalThickening u.curve F a) (pos : ∀ q,0<a q) (dp : 0<δ) (eq : ∀ p,K.chart p=F (p.1,δ*p.2)) :
    spinCutCharacter K.cut=u.dual := by
  apply gen.ext_duals
  intro v
  obtain ⟨w,hom,sw,iw,tr,count⟩ := embedded_pair_has_common_regular_parallel v.curve v.curve.smooth v.injective u.curve K F h pos dp eq
  have cmp := smoothEmbeddedCurveDual_eval v.curve v.smooth v.injective w sw iw tr.swap
  rw [inter_comm,←geometricCircleHomologyClass_of_free_homotopy hom] at cmp
  exact count.symm.trans (cmp.trans (v.dual_commute u))

theorem embedded_circle_collar_in_open (gen : spinEmbeddedCirclesGenerate Y) (u : SpinEmbeddedCircle Y)
    (W : Set Y) (op : IsOpen W) (core : range u.curve.map ⊆ W) :
    ∃ K : SpinAnnularCollar u.curve.map,K.closedBand⊆W ∧ spinCutCharacter K.cut=u.dual := by
  obtain ⟨K,F,a,δ,h,pos,dp,eq⟩ := smooth_embedded_circle_has_annular_collar u.curve u.smooth u.injective
  obtain ⟨L,d,dl,scaled,band⟩ := K.shrink_into_open W op core
  refine ⟨L,band,spinNormalCollar_character gen u L F h pos (mul_pos dp dl) (fun p=>?_)⟩
  rw [scaled,eq]
  simp only [mul_assoc]

theorem embedded_multicurve_has_disjoint_intersection_collars (gen : spinEmbeddedCirclesGenerate Y)
    {J : Type} [Finite J] (u : J→SpinEmbeddedCircle Y) (apart : Pairwise (fun i j=>Disjoint (range (u i).curve.map) (range (u j).curve.map))) :
    ∃ K : (i : J)→SpinAnnularCollar (u i).curve.map,Pairwise (fun i j=>Disjoint (K i).closedBand (K j).closedBand) ∧
      ∀ i,spinCutCharacter (K i).cut=(u i).dual := by
  obtain ⟨W,op,inside,sep⟩ := finite_disjoint_compacts_have_disjoint_opens _ (fun i=>isCompact_range (u i).curve.map.continuous) apart
  choose K inc k using fun i=>embedded_circle_collar_in_open gen (u i) (W i) (op i) (inside i)
  exact ⟨K,fun i j d=>(sep d).mono (inc i) (inc j),k⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.embedded_multicurve_has_disjoint_intersection_collars
